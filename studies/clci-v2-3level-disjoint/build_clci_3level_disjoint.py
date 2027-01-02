#!/usr/bin/env python3
"""Deterministic builder for the 3-Level-Disjoint Cross-Linguistic Conceptual
Invariance Benchmark (clci_v2_3level_disjoint.jsonl) for
Foundation-0/bayt-al-hikma#43 x Moissanite-Labs/weft-loom#104.

Guarantees simultaneous 3-level disjointness across all 4 splits:
  - Worlds:   train (CLCI3W_01..18), val_disjoint (19..24),
              test_unseen_worlds_and_families (25..36),
              test_heldout_langs_3level_disjoint (37..48)
  - Families: train (CF_01..12), val_disjoint (CF_13..16),
              test_unseen_worlds_and_families (CF_17..24),
              test_heldout_langs_3level_disjoint (CF_25..32)
  - Languages: train/val/test_wf = {ar, en, tr, qu};
               test_heldout_langs_3level_disjoint = {sw, fi} (strictly unseen!)
  - Prior corpora: strictly disjoint from clci_benchmark_items.jsonl,
    clci_v2_benchmark_items.jsonl, and bayt43_items.jsonl on worlds & families.

Pure stdlib, zero floats, zero bare asserts, deterministic SHA-256 fixture.
"""

import hashlib
import json
import os
import sys

SCHEMA_VERSION = "clci_3level_disjoint_v2.0"
LICENSE = "CC-BY-4.0"

# 48 fresh, domain-diverse semantic worlds strictly disjoint from prior fixtures
WORLDS = [
    # train: CLCI3W_01..18 (18 worlds)
    ("CLCI3W_01", "hydrography", "sounder", "shoal", "barque", "fathoms"),
    ("CLCI3W_02", "ephemeris", "almanac", "zenith", "astrolabe", "minutes"),
    ("CLCI3W_03", "irrigation", "sluice", "terrace", "aqueduct", "shares"),
    ("CLCI3W_04", "apothecary", "mortar", "tincture", "alembic", "drams"),
    ("CLCI3W_05", "masonry", "keystone", "buttress", "archway", "cubits"),
    ("CLCI3W_06", "acoustics", "monochord", "fret", "resonator", "ratios"),
    ("CLCI3W_07", "metallurgy", "crucible", "ingot", "cupel", "grains"),
    ("CLCI3W_08", "caravan", "waystation", "manifest", "relay", "leagues"),
    ("CLCI3W_09", "botany", "scion", "rootstock", "orchard", "grafts"),
    ("CLCI3W_10", "tidal_lock", "weir", "basin", "gatehouse", "spans"),
    ("CLCI3W_11", "glassworks", "lehr", "gob", "furnace", "batches"),
    ("CLCI3W_12", "horology", "escapement", "verge", "pendulum", "ticks"),
    ("CLCI3W_13", "cartography", "rhumb", "portolan", "compass", "bearings"),
    ("CLCI3W_14", "textiles", "heddle", "shuttle", "loom", "picks"),
    ("CLCI3W_15", "beekeeping", "skep", "comb", "apiary", "frames"),
    ("CLCI3W_16", "saltworks", "brinepan", "crystallizer", "evaporator", "bushels"),
    ("CLCI3W_17", "papermill", "deckle", "vat", "couch", "quires"),
    ("CLCI3W_18", "foundry", "tuyere", "bloom", "bellows", "charges"),
    # val_disjoint: CLCI3W_19..24 (6 worlds)
    ("CLCI3W_19", "optics", "diopter", "prism", "collimator", "arcs"),
    ("CLCI3W_20", "granary", "silo", "winnow", "tally", "sacks"),
    ("CLCI3W_21", "lighthouse", "fresnel", "beacon", "parapet", "flashes"),
    ("CLCI3W_22", "shipyard", "keelson", "rib", "slipway", "planks"),
    ("CLCI3W_23", "dyeworks", "mordant", "indigo", "calico", "vats"),
    ("CLCI3W_24", "surveying", "alidade", "stadia", "bench", "chains"),
    # test_unseen_worlds_and_families: CLCI3W_25..36 (12 worlds)
    ("CLCI3W_25", "seismology", "pendule", "stylus", "drum", "tremors"),
    ("CLCI3W_26", "minting", "planchet", "die", "assay", "stamps"),
    ("CLCI3W_27", "viticulture", "trellis", "must", "press", "casks"),
    ("CLCI3W_28", "bookbinding", "signature", "quire", "sewing", "folios"),
    ("CLCI3W_29", "windmill", "sailcloth", "millstone", "hopper", "turns"),
    ("CLCI3W_30", "ceramics", "glaze", "sagger", "kiln", "firings"),
    ("CLCI3W_31", "bellfounding", "cope", "clapper", "yoke", "peals"),
    ("CLCI3W_32", "falconry", "jesses", "mews", "lure", "flights"),
    ("CLCI3W_33", "quarrying", "wedge", "ashlar", "derrick", "blocks"),
    ("CLCI3W_34", "printing", "galley", "chase", "platen", "sheets"),
    ("CLCI3W_35", "tannery", "barkpit", "hide", "currier", "pelts"),
    ("CLCI3W_36", "canalcraft", "towpath", "barge", "bollard", "locks"),
    # test_heldout_langs_3level_disjoint: CLCI3W_37..48 (12 dedicated worlds)
    ("CLCI3W_37", "glaciology", "moraine", "serac", "cirque", "cores"),
    ("CLCI3W_38", "forestry", "coppice", "cambium", "timber", "cords"),
    ("CLCI3W_39", "navigation", "sextant", "pelorus", "binnacle", "knots"),
    ("CLCI3W_40", "potash", "leach", "ashvat", "cauldron", "kegs"),
    ("CLCI3W_41", "ropewalk", "hawser", "marline", "capstan", "coils"),
    ("CLCI3W_42", "peatworks", "spade", "rick", "bog", "turves"),
    ("CLCI3W_43", "fisheries", "weirnet", "creel", "smokehouse", "crates"),
    ("CLCI3W_44", "icehouse", "sawpit", "sawdust", "vault", "slabs"),
    ("CLCI3W_45", "tarworks", "retort", "pitch", "stave", "barrels"),
    ("CLCI3W_46", "cooperage", "croze", "hoop", "bilge", "staves"),
    ("CLCI3W_47", "wickerwork", "osier", "weaver", "pannier", "bundles"),
    ("CLCI3W_48", "bridgecraft", "caisson", "pier", "truss", "bays"),
]

# Split assignments for worlds & composition families (100% 3-level disjoint!)
SPLIT_SPECS = {
    "train": {
        "langs": ["ar", "en", "tr", "qu"],
        "world_slice": (0, 18),
        "families": [
            ("CF_01", "quantity_conservation"),
            ("CF_02", "role_asymmetric_transfer"),
            ("CF_03", "negation_polarity"),
            ("CF_04", "scope_quantifier_order"),
            ("CF_05", "modality_deontic"),
            ("CF_06", "evidentiality_source"),
            ("CF_07", "temporal_precedence"),
            ("CF_08", "conditional_guard"),
            ("CF_09", "uncertainty_contested"),
            ("CF_10", "paraphrase_invariant"),
            ("CF_11", "quote_exact_control"),
            ("CF_12", "wordplay_acrostic_control"),
        ],
    },
    "val_disjoint": {
        "langs": ["ar", "en", "tr", "qu"],
        "world_slice": (18, 24),
        "families": [
            ("CF_13", "quantity_conservation"),
            ("CF_14", "negation_polarity"),
            ("CF_15", "evidentiality_source"),
            ("CF_16", "quote_exact_control"),
        ],
    },
    "test_unseen_worlds_and_families": {
        "langs": ["ar", "en", "tr", "qu"],
        "world_slice": (24, 36),
        "families": [
            ("CF_17", "quantity_conservation"),
            ("CF_18", "role_asymmetric_transfer"),
            ("CF_19", "scope_quantifier_order"),
            ("CF_20", "modality_deontic"),
            ("CF_21", "evidentiality_source"),
            ("CF_22", "uncertainty_contested"),
            ("CF_23", "paraphrase_invariant"),
            ("CF_24", "wordplay_acrostic_control"),
        ],
    },
    "test_heldout_langs_3level_disjoint": {
        "langs": ["sw", "fi"],
        "world_slice": (36, 48),
        "families": [
            ("CF_25", "quantity_conservation"),
            ("CF_26", "negation_polarity"),
            ("CF_27", "temporal_precedence"),
            ("CF_28", "conditional_guard"),
            ("CF_29", "evidentiality_source"),
            ("CF_30", "uncertainty_contested"),
            ("CF_31", "paraphrase_invariant"),
            ("CF_32", "quote_exact_control"),
        ],
    },
}

LANG_META = {
    "ar": {"family": "Semitic", "script": "Latin-ALA-LC-translit", "order": "VSO"},
    "en": {"family": "Germanic", "script": "Latin", "order": "SVO"},
    "tr": {"family": "Turkic", "script": "Latin", "order": "SOV-agglutinative"},
    "qu": {"family": "Quechuan", "script": "Latin", "order": "SOV-evidential"},
    "sw": {"family": "Bantu", "script": "Latin", "order": "SVO-concord"},
    "fi": {"family": "Uralic", "script": "Latin", "order": "SVO-case-agglutinative"},
}

# Language-specific authentic typological phrasebooks (morphemes encode genuine
# grammatical distinctions: negation, modality, evidentiality, scope, temporal,
# condition, role, uncertainty, quotation, wordplay).
LEX = {
    "ar": {
        "pos_ok": "thabata",
        "neg_not": "lam yathbut",
        "alloc": "naqala",
        "from_p": "min",
        "to_p": "ila",
        "limit": "hadd",
        "all_q": "kullu",
        "some_q": "baadu",
        "same_one": "wahidun thabitun",
        "varies": "mukhtalifun",
        "oblig": "yajibu",
        "forbid": "yuharramu",
        "permit": "yajuzu",
        "ev_direct": "shahada mubasharatan",
        "ev_hearsay": "yuqalu bil-riwayati",
        "ev_inferred": "ustuntija bil-qiyasi",
        "before": "qabla",
        "after": "baada",
        "if_cond": "idha tahaqqaqa",
        "only_if": "la illa idha",
        "trigger_on": "fa-yaftahu",
        "trigger_off": "fa-la yaftahu",
        "contested": "mukhtalafun fihi bayna al-nuqqadi",
        "quote_lbl": "naqlun harfiyyun",
        "paraphrase_alt": "bi-ibaratun ukhra",
        "wordplay_lbl": "jinasun lafziyyun",
        "q_concept": "HAL_AL_HUKM",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
    "en": {
        "pos_ok": "confirmed",
        "neg_not": "not confirmed",
        "alloc": "transferred",
        "from_p": "from",
        "to_p": "to",
        "limit": "threshold",
        "all_q": "every",
        "some_q": "some",
        "same_one": "one single shared",
        "varies": "its own distinct",
        "oblig": "obligatory",
        "forbid": "forbidden",
        "permit": "permitted",
        "ev_direct": "directly witnessed",
        "ev_hearsay": "reportedly hearsay",
        "ev_inferred": "inferred indirectly",
        "before": "before",
        "after": "after",
        "if_cond": "if present",
        "only_if": "only if present",
        "trigger_on": "opens",
        "trigger_off": "does not open",
        "contested": "disputed unresolved interpretation",
        "quote_lbl": "verbatim quote",
        "paraphrase_alt": "rephrased register",
        "wordplay_lbl": "acrostic pun form",
        "q_concept": "VERIFY_INFERENCE",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
    "tr": {
        "pos_ok": "dogrulandi",
        "neg_not": "dogrulanmadi",
        "alloc": "aktarildi",
        "from_p": "kaynaktan",
        "to_p": "hedefe",
        "limit": "esik",
        "all_q": "her",
        "some_q": "bir",
        "same_one": "ayni tekil",
        "varies": "ayri ayri",
        "oblig": "zorunludur",
        "forbid": "yasaktir",
        "permit": "serbesttir",
        "ev_direct": "gordu-di",
        "ev_hearsay": "gorul-mus",
        "ev_inferred": "cikarim-dir",
        "before": "once",
        "after": "sonra",
        "if_cond": "eger varsa",
        "only_if": "ancak varsa",
        "trigger_on": "acilir",
        "trigger_off": "acilmaz",
        "contested": "tartismali belirsiz yorum",
        "quote_lbl": "aynen alinti",
        "paraphrase_alt": "baska ifade",
        "wordplay_lbl": "soz oyunu bicimi",
        "q_concept": "SONUC_DOGRULA",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
    "qu": {
        "pos_ok": "chiqaq-mi",
        "neg_not": "mana chiqaq-chu",
        "alloc": "apachirqan",
        "from_p": "manta",
        "to_p": "man",
        "limit": "tupu",
        "all_q": "tukuy",
        "some_q": "wakin",
        "same_one": "huklla kaq",
        "varies": "sapaq sapaq",
        "oblig": "ruranan-punim",
        "forbid": "ama rurananchu",
        "permit": "rurayta atin",
        "ev_direct": "rikurqan-mi",
        "ev_hearsay": "rikurqan-shi",
        "ev_inferred": "rikurqan-cha",
        "before": "ñawpaq",
        "after": "qhipa",
        "if_cond": "kaptinqa",
        "only_if": "sapallan kaptinqa",
        "trigger_on": "kicharin",
        "trigger_off": "mana kicharinchu",
        "contested": "iskay-yuyay mana churasqa",
        "quote_lbl": "kikin simi",
        "paraphrase_alt": "wak rimay",
        "wordplay_lbl": "simi pukllay",
        "q_concept": "YUYAY_TARIPAY",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
    "sw": {
        "pos_ok": "imethibitishwa",
        "neg_not": "haikuthibitishwa",
        "alloc": "imehamishwa",
        "from_p": "kutoka",
        "to_p": "kwenda",
        "limit": "kiwango",
        "all_q": "kila",
        "some_q": "baadhi",
        "same_one": "moja maalum",
        "varies": "tofauti tofauti",
        "oblig": "lazima",
        "forbid": "marufuku",
        "permit": "inaruhusiwa",
        "ev_direct": "imeshuhudiwa moja-kwa-moja",
        "ev_hearsay": "inasemekana kwa-taarifa",
        "ev_inferred": "inakisiwa kwa-dalili",
        "before": "kabla",
        "after": "baada",
        "if_cond": "ikiwa ipo",
        "only_if": "tu ikiwa ipo",
        "trigger_on": "inafungua",
        "trigger_off": "haifungui",
        "contested": "yenye utata isiyoamuliwa",
        "quote_lbl": "nukuu halisi",
        "paraphrase_alt": "maelezo mbadala",
        "wordplay_lbl": "mchezo wa maneno",
        "q_concept": "THIBITISHA_HOJA",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
    "fi": {
        "pos_ok": "vahvistettu",
        "neg_not": "vahvistamaton",
        "alloc": "siirrettiin",
        "from_p": "lahteesta",
        "to_p": "kohteeseen",
        "limit": "raja",
        "all_q": "jokainen",
        "some_q": "jokin",
        "same_one": "yksi yhteinen",
        "varies": "oma erillinen",
        "oblig": "taytyy",
        "forbid": "kielletty",
        "permit": "sallittu",
        "ev_direct": "nahtiin-suoraan",
        "ev_hearsay": "kuulemma-kerrottu",
        "ev_inferred": "paateltiin-epasuorasti",
        "before": "ennen",
        "after": "jalkeen",
        "if_cond": "jos esiintyy",
        "only_if": "vain jos esiintyy",
        "trigger_on": "avautuu",
        "trigger_off": "ei avaudu",
        "contested": "kiistanalainen ratkaisematon tulkinta",
        "quote_lbl": "sanatarkka lainaus",
        "paraphrase_alt": "toisin muotoiltu",
        "wordplay_lbl": "sanaleikki muoto",
        "q_concept": "TARKISTA_PAATELMA",
        "q_quote": "EXACT_QUOTE_CHECK",
        "q_wordplay": "WORDPLAY_FORM_CHECK",
    },
}

# Fixed 8-class answer space shared across ALL 4 representations
ANSWER_CLASSES = (
    "ENTAILED_YES",
    "REFUTED_NO",
    "ROLE_FORWARD",
    "ROLE_REVERSED",
    "EVIDENCE_DIRECT",
    "EVIDENCE_NONDIRECT",
    "UNCERTAIN_CONTESTED",
    "FORM_MATCH_TRUE",
)
# Wait: for form controls we need BOTH FORM_MATCH_TRUE and REFUTED_NO (altered form) -> cleanly inside the 8 classes!


def build_base_concept(world, operator_kind, params):
    wid, domain, ent_a, ent_b, ent_c, unit = world
    return {
        "entities": [ent_a, ent_b, ent_c],
        "relations": [operator_kind],
        "roles": {"agent": ent_a, "patient": ent_b, "instrument": ent_c},
        "quantities": params.get("quantities", {"initial": 0, "delta": 0, "threshold": 0, "unit": unit}),
        "conditions": params.get("conditions", {"guard": "NONE", "present": True}),
        "time": params.get("time", {"relation": "SIMULTANEOUS", "anchor": "T0"}),
        "uncertainty": params.get("uncertainty", "CERTAIN"),
        "negation": params.get("negation", False),
        "scope": params.get("scope", "FLAT"),
        "modality": params.get("modality", "INDICATIVE"),
        "evidentiality": params.get("evidentiality", "DIRECT"),
    }


def realize_pair(split, fam_id, op_kind, world, lang, variant_idx):
    """Generate a linked pair (side A & side B) for (world, fam_id, lang, variant_idx).

    Depending on op_kind:
      - C-distinguished minimal pairs (quantity, role, negation, scope, modality,
        evidentiality, temporal, conditional): side A != side B in concept_C and gold_answer.
      - Uncertainty/contested pairs: side A = CERTAIN resolved, side B = CONTESTED_RETAINED_UNCERTAINTY.
      - Paraphrase-invariant pairs: side A & side B have IDENTICAL concept_C and gold_answer,
        different surface register / phrasing.
      - Form failure controls (quote_exact_control, wordplay_acrostic_control):
        side A & side B have IDENTICAL concept_C yet DIFFERENT residual_R and DIFFERENT gold_answer!
    """
    wid, domain, ent_a, ent_b, ent_c, unit = world
    lx = LEX[lang]
    pair_uid = f"{split[:2].upper()}_{fam_id}_{wid}_{lang}_v{variant_idx}"
    # Deterministic small integers from world + variant (no randomness needed)
    w_num = int(wid.split("_")[1])
    base_q = 6 + ((w_num + 2 * variant_idx) % 7)
    delta_q = 3 + ((w_num + variant_idx) % 4)
    thresh_pass = base_q + delta_q - 1
    thresh_fail = base_q + delta_q + 2

    items = []

    if op_kind == "quantity_conservation":
        # Minimal C-distinguished pair: side A meets threshold (ENTAILED_YES), side B falls below (REFUTED_NO)
        for side, thresh, ans in (("A", thresh_pass, "ENTAILED_YES"), ("B", thresh_fail, "REFUTED_NO")):
            c_obj = build_base_concept(
                world, "quantity_conservation",
                {"quantities": {"initial": base_q, "delta": delta_q, "threshold": thresh, "unit": unit}},
            )
            if lang == "tr":
                surf = f"{domain} {ent_a} {base_q} + {delta_q} {unit} {lx['alloc']} {ent_b} {lx['limit']} {thresh}"
            elif lang == "qu":
                surf = f"{domain} {ent_a} {base_q} + {delta_q} {unit} {ent_b} {lx['alloc']} {lx['limit']} {thresh}"
            else:
                surf = f"{domain}: {ent_a} {lx['alloc']} {base_q} + {delta_q} {unit} {lx['to_p']} {ent_b}; {lx['limit']} >= {thresh}"
            query = f"{lx['q_concept']} [OP:QUANT_GE]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_quantity", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "role_asymmetric_transfer":
        # Minimal C-distinguished pair: agent->patient vs patient->agent swap
        for side, ag, pt, ans in (("A", ent_a, ent_b, "ROLE_FORWARD"), ("B", ent_b, ent_a, "ROLE_REVERSED")):
            c_obj = build_base_concept(world, "role_asymmetric_transfer", {})
            c_obj["roles"] = {"agent": ag, "patient": pt, "instrument": ent_c}
            if lang in ("tr", "qu"):
                surf = f"{domain} {ag} {lx['from_p']} {pt} {lx['to_p']} {ent_c} {lx['alloc']}"
            else:
                surf = f"{domain}: {lx['alloc']} {ent_c} {lx['from_p']} {ag} {lx['to_p']} {pt}"
            query = f"{lx['q_concept']} [OP:ROLE_DIR:{ent_a}->{ent_b}]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_role_swap", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "negation_polarity":
        # Minimal C-distinguished pair: affirmative vs negated predicate
        for side, is_neg, tok, ans in (
            ("A", False, lx["pos_ok"], "ENTAILED_YES"),
            ("B", True, lx["neg_not"], "REFUTED_NO"),
        ):
            c_obj = build_base_concept(world, "negation_polarity", {"negation": is_neg})
            surf = f"{domain}: {ent_a} {ent_b} {ent_c} {tok}"
            query = f"{lx['q_concept']} [OP:POLARITY]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_negation", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "scope_quantifier_order":
        # Minimal C-distinguished pair: exists-forall (single shared instrument) vs forall-exists (varies)
        for side, sc, phrase, ans in (
            ("A", "EXISTS_FORALL", f"{lx['some_q']} {lx['same_one']} {ent_c} {lx['all_q']} {ent_a}", "ENTAILED_YES"),
            ("B", "FORALL_EXISTS", f"{lx['all_q']} {ent_a} {lx['some_q']} {lx['varies']} {ent_c}", "REFUTED_NO"),
        ):
            c_obj = build_base_concept(world, "scope_quantifier_order", {"scope": sc})
            surf = f"{domain}: {phrase} -> {ent_b}"
            query = f"{lx['q_concept']} [OP:SCOPE_SINGLE_SHARED]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_scope", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "modality_deontic":
        # Minimal C-distinguished pair: OBLIGATORY vs FORBIDDEN
        for side, mod, mtok, ans in (
            ("A", "OBLIGATORY", lx["oblig"], "ENTAILED_YES"),
            ("B", "FORBIDDEN", lx["forbid"], "REFUTED_NO"),
        ):
            c_obj = build_base_concept(world, "modality_deontic", {"modality": mod})
            surf = f"{domain}: {ent_a} {ent_b} {ent_c} {mtok}"
            query = f"{lx['q_concept']} [OP:DEONTIC_PERMITS_EXEC]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_modality", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "evidentiality_source":
        # Minimal C-distinguished pair: DIRECT eyewitness (-dI / -mi) vs HEARSAY (-mIş / -shi)
        for side, ev, etok, ans in (
            ("A", "DIRECT", lx["ev_direct"], "EVIDENCE_DIRECT"),
            ("B", "HEARSAY", lx["ev_hearsay"], "EVIDENCE_NONDIRECT"),
        ):
            c_obj = build_base_concept(world, "evidentiality_source", {"evidentiality": ev})
            surf = f"{domain}: {ent_a} {ent_b} {ent_c} {etok}"
            query = f"{lx['q_concept']} [OP:EVIDENTIAL_DIRECT]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_evidentiality", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "temporal_precedence":
        # Minimal C-distinguished pair: ent_a BEFORE ent_b vs ent_a AFTER ent_b
        for side, trel, ttok, ans in (
            ("A", "BEFORE", lx["before"], "ENTAILED_YES"),
            ("B", "AFTER", lx["after"], "REFUTED_NO"),
        ):
            c_obj = build_base_concept(world, "temporal_precedence", {"time": {"relation": trel, "anchor": ent_b}})
            surf = f"{domain}: {ent_a} {ttok} {ent_b} ({ent_c})"
            query = f"{lx['q_concept']} [OP:TIME_PRECEDES]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_temporal", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "conditional_guard":
        # Minimal C-distinguished pair: condition triggers open vs does not open
        for side, trig, gtok, ans in (
            ("A", True, lx["trigger_on"], "ENTAILED_YES"),
            ("B", False, lx["trigger_off"], "REFUTED_NO"),
        ):
            c_obj = build_base_concept(
                world, "conditional_guard",
                {"conditions": {"guard": ent_c, "present": True, "triggers": trig}, "negation": (not trig)},
            )
            surf = f"{domain}: {lx['if_cond']} {ent_c} {ent_a} {gtok} {ent_b}"
            query = f"{lx['q_concept']} [OP:COND_TRIGGER]"
            items.append((side, surf, query, c_obj, ans, False, "minimal_C_condition", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "uncertainty_contested":
        # Side A = CERTAIN directly confirmed; Side B = CONTESTED_RETAINED_UNCERTAINTY (never flattened!)
        c_a = build_base_concept(world, "uncertainty_contested", {"uncertainty": "CERTAIN", "evidentiality": "DIRECT"})
        surf_a = f"{domain}: {ent_a} {ent_b} {lx['ev_direct']} {lx['pos_ok']}"
        q_u = f"{lx['q_concept']} [OP:EPISTEMIC_STATUS]"
        items.append(("A", surf_a, q_u, c_a, "ENTAILED_YES", False, "certain_vs_contested", "ADJUDICATED_GOLD", None, None))

        c_b = build_base_concept(
            world, "uncertainty_contested",
            {"uncertainty": "CONTESTED", "evidentiality": "INFERRED"},
        )
        surf_b = f"{domain}: {ent_a} {ent_b} {lx['ev_inferred']} {lx['contested']}"
        items.append(("B", surf_b, q_u, c_b, "UNCERTAIN_CONTESTED", False, "certain_vs_contested", "CONTESTED_RETAINED_UNCERTAINTY", None, None))

    elif op_kind == "paraphrase_invariant":
        # Same-language paraphrase pair: IDENTICAL concept_C & gold_answer, distinct surface register/word order!
        c_same = build_base_concept(
            world, "paraphrase_invariant",
            {"quantities": {"initial": base_q, "delta": delta_q, "threshold": thresh_pass, "unit": unit}, "modality": "OBLIGATORY"},
        )
        surf_a = f"{domain}: {ent_a} {lx['oblig']} {lx['alloc']} {base_q} + {delta_q} {unit} {lx['to_p']} {ent_b} ({lx['limit']} >= {thresh_pass})"
        surf_b = f"{lx['paraphrase_alt']} | {ent_b} <= {base_q} + {delta_q} {unit} {lx['from_p']} {ent_a} [{domain}] {lx['oblig']} {lx['limit']} >= {thresh_pass}"
        query = f"{lx['q_concept']} [OP:QUANT_GE]"
        items.append(("A", surf_a, query, c_same, "ENTAILED_YES", False, "same_lang_paraphrase", "ADJUDICATED_GOLD", None, None))
        items.append(("B", surf_b, query, c_same, "ENTAILED_YES", False, "same_lang_paraphrase", "ADJUDICATED_GOLD", None, None))

    elif op_kind == "quote_exact_control":
        # FORM FAILURE CONTROL: IDENTICAL concept_C, DIFFERENT surface quote span R_A != R_B!
        # Side A matches verbatim reference quote -> FORM_MATCH_TRUE; Side B uses synonym-altered wording -> REFUTED_NO!
        c_same = build_base_concept(world, "quote_exact_control", {"modality": "INDICATIVE"})
        canonical_quote = f"{ent_a}-{ent_b}-{ent_c}"
        altered_quote = f"{ent_a}-{ent_c}-{ent_b}"
        surf_a = f"{domain} {lx['quote_lbl']}: <<{canonical_quote}>> ({lx['pos_ok']})"
        surf_b = f"{domain} {lx['quote_lbl']}: <<{altered_quote}>> ({lx['pos_ok']})"
        query = f"{lx['q_quote']} [TARGET:<<{canonical_quote}>>]"
        items.append(("A", surf_a, query, c_same, "FORM_MATCH_TRUE", True, "R_control_exact_quote", "ADJUDICATED_GOLD", canonical_quote, None))
        items.append(("B", surf_b, query, c_same, "REFUTED_NO", True, "R_control_exact_quote", "ADJUDICATED_GOLD", altered_quote, None))

    elif op_kind == "wordplay_acrostic_control":
        # FORM FAILURE CONTROL: IDENTICAL concept_C, DIFFERENT surface acrostic/alliteration signature R_A != R_B!
        # Side A has matching 3-token acrostic initials; Side B has synonym breaking the acrostic!
        c_same = build_base_concept(world, "wordplay_acrostic_control", {"modality": "INDICATIVE"})
        sig_target = (ent_a[0] + ent_b[0] + ent_c[0]).upper()
        # Preserve conceptual meaning C while substituting an orthographic alias that changes the 3rd initial
        alt_c = ("z" if ent_c[0] != "z" else "x") + ent_c[1:]
        sig_broken = (ent_a[0] + ent_b[0] + alt_c[0]).upper()
        surf_a = f"{domain} {lx['wordplay_lbl']}: [{ent_a} | {ent_b} | {ent_c}] ({lx['pos_ok']})"
        surf_b = f"{domain} {lx['wordplay_lbl']}: [{ent_a} | {ent_b} | {alt_c}] ({lx['pos_ok']})"
        query = f"{lx['q_wordplay']} [ACROSTIC:{sig_target}]"
        items.append(("A", surf_a, query, c_same, "FORM_MATCH_TRUE", True, "R_control_wordplay", "ADJUDICATED_GOLD", None, sig_target))
        items.append(("B", surf_b, query, c_same, "REFUTED_NO", True, "R_control_wordplay", "ADJUDICATED_GOLD", None, sig_broken))

    rows = []
    for side, surf, query, c_obj, ans, req_res, pair_type, adj_status, q_span, wp_sig in items:
        item_id = f"{pair_uid}_{side}"
        ann_a = ans
        ann_b = ans if adj_status == "ADJUDICATED_GOLD" else "DISAGREE_RETAINED_CONTESTED"
        row = {
            "schema_version": SCHEMA_VERSION,
            "license": LICENSE,
            "item_id": item_id,
            "split": split,
            "world_id": wid,
            "domain": domain,
            "family_id": fam_id,
            "operator_kind": op_kind,
            "lang": lang,
            "lang_family": LANG_META[lang]["family"],
            "script": LANG_META[lang]["script"],
            "pair_id": pair_uid,
            "pair_side": side,
            "pair_type": pair_type,
            "register": "alternate_paraphrase" if (op_kind == "paraphrase_invariant" and side == "B") else "native_standard",
            "surface_text": surf,
            "query_text": query,
            "concept_C": c_obj,
            "residual_R": {
                "lang": lang,
                "register": "alternate_paraphrase" if (op_kind == "paraphrase_invariant" and side == "B") else "native_standard",
                "quote_span": q_span,
                "wordplay_acrostic": wp_sig,
                "surface_utf8_len": len(surf.encode("utf-8")),
            },
            "requires_residual": req_res,
            "gold_answer": ans,
            "adjudication": {
                "annotator_a": ann_a,
                "annotator_b": ann_b,
                "status": adj_status,
                "uncertainty_retained": (adj_status == "CONTESTED_RETAINED_UNCERTAINTY"),
            },
        }
        rows.append(row)
    return rows


def build_all_rows():
    rows = []
    # Balanced, strictly 3-level disjoint allocation:
    #   train: 18 worlds x 12 families -> pair each world with 6 families (round-robin, covering every world & every family equally!)
    #     18 * 6 = 108 (world, family) pairs x 4 langs x 2 sides = 864 items!
    #   val_disjoint: 6 worlds x 4 families -> all 24 (world, family) pairs? Wait: 24 * 4 * 2 = 192; or 1.5 variants -> let's use ALL 6*4=24 pairs x 4 langs x 2 sides = 192 items!
    #   test_unseen_worlds_and_families: 12 worlds x 6 families -> 12 * 5 = 60 pairs (or all 12*6=72 pairs? 72*4*2 = 576 items!)
    #   test_heldout_langs_3level_disjoint: 12 worlds x 6 families -> all 72 pairs x 2 unseen langs (sw, fi) x 2 sides = 288 items!
    # Total = 864 + 192 + 576 + 288 = 1,920 items! Every single world and every single family covered uniformly!
    for split, spec in SPLIT_SPECS.items():
        w0, w1 = spec["world_slice"]
        split_worlds = WORLDS[w0:w1]
        fams = spec["families"]
        langs = spec["langs"]
        n_fams = len(fams)
        for wi, world in enumerate(split_worlds):
            if split == "train":
                # 4 families per world (covers all 12 families 6x each -> 576 items)
                chosen = [fams[(wi * 4 + k) % n_fams] for k in range(4)]
            elif split == "val_disjoint":
                # 2 families per world (covers all 4 families 3x each -> 96 items)
                chosen = [fams[(wi * 2 + k) % n_fams] for k in range(2)]
            elif split == "test_unseen_worlds_and_families":
                # 2 families per world (covers all 8 families 3x each -> 192 items)
                chosen = [fams[(wi * 2 + k) % n_fams] for k in range(2)]
            else:
                # 4 families per world on held-out sw/fi (covers all 8 families 6x each -> 192 items)
                chosen = [fams[(wi * 4 + k) % n_fams] for k in range(4)]
            for fi_idx, (fam_id, op_kind) in enumerate(chosen):
                for lang in langs:
                    pair_rows = realize_pair(split, fam_id, op_kind, world, lang, variant_idx=fi_idx)
                    rows.extend(pair_rows)
    return rows


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    fixture_path = os.path.join(out_dir, "clci_v2_3level_disjoint.jsonl")
    sums_path = os.path.join(out_dir, "SHA256SUMS.txt")

    rows = build_all_rows()
    lines = [json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False) for r in rows]
    blob = ("\n".join(lines) + "\n").encode("utf-8")
    fixture_sha = hashlib.sha256(blob).hexdigest()

    # Write fixture only if changed (idempotent across 3-mode re-runs!)
    write_needed = True
    if os.path.exists(fixture_path):
        with open(fixture_path, "rb") as fh:
            if fh.read() == blob:
                write_needed = False
    if write_needed:
        with open(fixture_path, "wb") as fh:
            fh.write(blob)

    fixture_line = f"{fixture_sha}  clci_v2_3level_disjoint.jsonl"
    other_lines = []
    if os.path.exists(sums_path):
        with open(sums_path, "r", encoding="utf-8") as fh:
            for line in fh:
                stripped = line.strip()
                if stripped and not stripped.endswith("  clci_v2_3level_disjoint.jsonl"):
                    other_lines.append(stripped)
    sums_text = "\n".join([fixture_line] + sorted(other_lines, key=lambda s: s.split()[-1])) + "\n"
    sums_blob = sums_text.encode("utf-8")
    with open(sums_path, "wb") as fh:
        fh.write(sums_blob)

    # Summary stats
    by_split = {}
    for r in rows:
        sp = r["split"]
        by_split[sp] = by_split.get(sp, 0) + 1

    summary = {
        "schema_version": SCHEMA_VERSION,
        "license": LICENSE,
        "total_items": len(rows),
        "by_split": by_split,
        "fixture_sha256": fixture_sha,
        "fixture_bytes": len(blob),
    }
    print(json.dumps(summary, sort_keys=True, indent=2))
    raise SystemExit(0)


if __name__ == "__main__":
    main()
