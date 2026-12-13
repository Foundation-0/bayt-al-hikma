structure QFrac where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEq (x y : QFrac) : Prop := x.num * Int.ofNat y.den = y.num * Int.ofNat x.den
def QLe (x y : QFrac) : Prop := x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den
def QLt (x y : QFrac) : Prop := x.num * Int.ofNat y.den < y.num * Int.ofNat x.den

def qOfNats (n d : Nat) (hd : 0 < d) : QFrac := ⟨Int.ofNat n, d, hd⟩
def qOfIntNat (n : Int) (d : Nat) (hd : 0 < d) : QFrac := ⟨n, d, hd⟩
def qZero : QFrac := qOfNats 0 1 (by decide)
def qOne : QFrac := qOfNats 1 1 (by decide)

def QAdd (x y : QFrac) : QFrac :=
  ⟨x.num * Int.ofNat y.den + y.num * Int.ofNat x.den,
   x.den * y.den,
   Nat.mul_pos x.den_pos y.den_pos⟩

def QNeg (x : QFrac) : QFrac := ⟨-x.num, x.den, x.den_pos⟩

def QSub (x y : QFrac) : QFrac := QAdd x (QNeg y)

def QMul (x y : QFrac) : QFrac :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def QDivPos (x d : QFrac) (hdabs : 0 < d.num.natAbs) (_hdpos : 0 < d.num) : QFrac :=
  ⟨x.num * Int.ofNat d.den, x.den * d.num.natAbs, Nat.mul_pos x.den_pos hdabs⟩

def QAbs (x : QFrac) : QFrac := ⟨Int.ofNat x.num.natAbs, x.den, x.den_pos⟩

def QPow (x : QFrac) : Nat → QFrac
  | 0 => qOne
  | n+1 => QMul (QPow x n) x

def QCube (x : QFrac) : QFrac := QPow x 3

theorem shiftNN (p n:Nat) : Int.subNatNat p.succ n.succ = Int.subNatNat p n := by
  rw [Int.subNatNat.eq_def, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, ← Int.subNatNat.eq_def]

theorem subNN_zero_right (p:Nat) : Int.subNatNat p 0 = Int.ofNat p := by
  rw [Int.subNatNat.eq_def, Nat.zero_sub, Nat.sub_zero]

theorem ofNat_addNN (m n:Nat) : Int.ofNat m + Int.ofNat n = Int.ofNat (m+n) := rfl
theorem negSucc_addNN (m n:Nat) : Int.negSucc m + Int.negSucc n = Int.negSucc (m+n).succ := rfl

theorem pos_addNN : ∀ (p q m:Nat),
    Int.subNatNat p 0 + Int.subNatNat q m = Int.subNatNat (p+q) m
  | p,q+1,m+1 => by
      rw [shiftNN q m]
      have hr : Int.subNatNat (p+(q+1)) (m+1) = Int.subNatNat (p+q) m := by
        rw [Nat.add_succ, shiftNN]
      rw [hr]
      exact pos_addNN p q m
  | p,q,0 => by
      rw [subNN_zero_right p, subNN_zero_right q, subNN_zero_right (p+q), ofNat_addNN]
  | p,0,m+1 => by
      rw [subNN_zero_right p]
      exact rfl

theorem negSucc_add_subNN : ∀ (n q m:Nat),
    Int.subNatNat 0 (n+1) + Int.subNatNat q m = Int.subNatNat q ((n+1)+m)
  | n,q+1,m+1 => by
      rw [shiftNN q m]
      have hr : Int.subNatNat (q+1) ((n+1)+(m+1)) = Int.subNatNat q ((n+1)+m) := by
        change Int.subNatNat q.succ ((n+1)+(m+1)) = Int.subNatNat q ((n+1)+m)
        rw [Nat.add_succ, shiftNN]
      rw [hr]
      exact negSucc_add_subNN n q m
  | n,q,0 => by
      rw [subNN_zero_right q]
      exact rfl
  | n,0,m+1 => by
      change Int.negSucc n + Int.negSucc m = Int.subNatNat 0 ((n+1)+(m+1))
      rw [negSucc_addNN]
      have hn : (n+1)+(m+1)=(n+m).succ.succ := by
        rw [Nat.add_succ, Nat.succ_add]
      rw [hn]
      exact rfl

theorem addNN : ∀ (p n q m:Nat),
    Int.subNatNat p n + Int.subNatNat q m = Int.subNatNat (p+q) (n+m)
  | p+1,n+1,q,m => by
      rw [shiftNN p n]
      have hr : Int.subNatNat ((p+1)+q) ((n+1)+m) = Int.subNatNat (p+q) (n+m) := by
        rw [Nat.succ_add, Nat.succ_add, shiftNN]
      rw [hr]
      exact addNN p n q m
  | p,0,q,m => by
      rw [Nat.zero_add]
      exact pos_addNN p q m
  | 0,n+1,q,m => by
      rw [Nat.zero_add]
      exact negSucc_add_subNN n q m

theorem negof_subNN (k:Nat) : -Int.ofNat k = Int.subNatNat 0 k := by
  cases k with
  | zero => exact rfl
  | succ n => exact rfl

theorem negNN : ∀ (p n:Nat), -Int.subNatNat p n = Int.subNatNat n p
  | p+1,n+1 => by
      rw [shiftNN p n, shiftNN n p]
      exact negNN p n
  | p,0 => by
      rw [subNN_zero_right p]
      exact negof_subNN p
  | 0,n+1 => by
      change -Int.negSucc n = Int.subNatNat (n+1) 0
      rw [subNN_zero_right]
      exact rfl

private def zpos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

private def zneg : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n+1

theorem int_eq_diff (z : Int) : z = Int.subNatNat (zpos z) (zneg z) := by
  cases z with
  | ofNat n =>
      change Int.ofNat n = Int.subNatNat n 0
      exact (subNN_zero_right n).symm
  | negSucc n => exact rfl

theorem int_add_diff (x y : Int) :
    x + y = Int.subNatNat (zpos x + zpos y) (zneg x + zneg y) := by
  cases x with
  | ofNat p =>
      cases y with
      | ofNat q =>
          change Int.ofNat p + Int.ofNat q = Int.subNatNat (p+q) 0
          rw [ofNat_addNN]
          exact (subNN_zero_right (p+q)).symm
      | negSucc q =>
          change Int.ofNat p + Int.negSucc q = Int.subNatNat (p+0) (0+(q+1))
          rw [Nat.zero_add]
          exact rfl
  | negSucc p =>
      cases y with
      | ofNat q =>
          change Int.negSucc p + Int.ofNat q = Int.subNatNat (0+q) ((p+1)+0)
          rw [Nat.zero_add]
          exact rfl
      | negSucc q =>
          change Int.negSucc p + Int.negSucc q = Int.subNatNat 0 ((p+1)+(q+1))
          rw [negSucc_addNN]
          have hn : (p+1)+(q+1)=(p+q).succ.succ := by
            rw [Nat.add_succ, Nat.succ_add]
          rw [hn]
          exact rfl

theorem int_neg_diff (x : Int) :
    -x = Int.subNatNat (zneg x) (zpos x) := by
  cases x with
  | ofNat n =>
      change -Int.ofNat n = Int.subNatNat 0 n
      exact negof_subNN n
  | negSucc n =>
      change -Int.negSucc n = Int.subNatNat (n+1) 0
      rw [subNN_zero_right]
      exact rfl


theorem int_mul_pp (p q:Nat) : Int.ofNat p * Int.ofNat q = Int.ofNat (p*q) := rfl
theorem int_mul_pn (p q:Nat) : Int.ofNat p * Int.negSucc q = -Int.ofNat (p*(q+1)) :=
  Int.ofNat_mul_negSucc p q
theorem int_mul_np (p q:Nat) : Int.negSucc p * Int.ofNat q = -Int.ofNat ((p+1)*q) :=
  Int.negSucc_mul_ofNat p q
theorem int_mul_nn (p q:Nat) : Int.negSucc p * Int.negSucc q = Int.ofNat ((p+1)*(q+1)) :=
  Eq.trans (Int.negSucc_mul_negSucc p q) rfl

theorem int_mul_diff (x y : Int) :
    x * y = Int.subNatNat
      (zpos x * zpos y + zneg x * zneg y)
      (zpos x * zneg y + zneg x * zpos y) := by
  cases x with
  | ofNat p =>
      cases y with
      | ofNat q =>
          change Int.ofNat p * Int.ofNat q =
            Int.subNatNat (p*q+0*0) (p*0+0*q)
          rw [int_mul_pp, Nat.zero_mul 0, Nat.zero_mul q, Nat.mul_zero p]
          exact (subNN_zero_right (p*q)).symm
      | negSucc q =>
          change Int.ofNat p * Int.negSucc q =
            Int.subNatNat (p*0+0*(q+1)) (p*(q+1)+0*0)
          rw [int_mul_pn, Nat.mul_zero p, Nat.zero_mul (q+1), Nat.zero_mul 0]
          exact negof_subNN (p*(q+1))
  | negSucc p =>
      cases y with
      | ofNat q =>
          change Int.negSucc p * Int.ofNat q =
            Int.subNatNat (0*q+(p+1)*0) (0*0+(p+1)*q)
          rw [int_mul_np, Nat.zero_mul q, Nat.mul_zero (p+1), Nat.zero_mul 0, Nat.zero_add ((p+1)*q)]
          exact negof_subNN ((p+1)*q)
      | negSucc q =>
          change Int.negSucc p * Int.negSucc q =
            Int.subNatNat (0*0+(p+1)*(q+1)) (0*(q+1)+(p+1)*0)
          rw [int_mul_nn, Nat.zero_mul 0, Nat.zero_mul (q+1), Nat.mul_zero (p+1), Nat.zero_add ((p+1)*(q+1))]
          exact (subNN_zero_right ((p+1)*(q+1))).symm

theorem nat_mul_assoc_clean (a b c:Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih =>
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, ← ih]

theorem nat_add_mul_clean (a b c:Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm a c, Nat.mul_comm b c]

theorem int_add_comm_clean (x y : Int) : x+y=y+x := by
  rw [int_add_diff x y, int_add_diff y x,
    Nat.add_comm (zpos x) (zpos y), Nat.add_comm (zneg x) (zneg y)]

theorem int_add_assoc_clean (x y z : Int) : x+y+z=x+(y+z) := by
  rw [int_eq_diff x, int_eq_diff y, int_eq_diff z]
  rw [addNN, addNN, addNN, addNN]
  rw [Nat.add_assoc (zpos x) (zpos y) (zpos z), Nat.add_assoc (zneg x) (zneg y) (zneg z)]


theorem subNN_same : ∀ p:Nat, Int.subNatNat p p = Int.ofNat 0
  | 0 => rfl
  | p+1 => by
      rw [shiftNN p p]
      exact subNN_same p

theorem int_add_zero_clean (x : Int) : x+0=x := by
  rw [int_eq_diff x]
  change Int.subNatNat (zpos x) (zneg x) + Int.ofNat 0 = Int.subNatNat (zpos x) (zneg x)
  rw [← subNN_zero_right 0, addNN]
  exact rfl

theorem int_zero_add_clean (x : Int) : 0+x=x := by
  rw [int_add_comm_clean]
  exact int_add_zero_clean x

theorem int_neg_add_cancel_clean (x : Int) : -x+x=0 := by
  rw [int_eq_diff x]
  change -Int.subNatNat (zpos x) (zneg x) + Int.subNatNat (zpos x) (zneg x) = Int.ofNat 0
  rw [← subNN_zero_right 0]
  rw [negNN, addNN]
  rw [Nat.add_comm (zneg x) (zpos x)]
  change Int.subNatNat (zpos x + zneg x) (zpos x + zneg x) = Int.ofNat 0
  exact subNN_same _

theorem int_add_neg_cancel_clean (x : Int) : x+(-x)=0 := by
  rw [int_add_comm_clean]
  exact int_neg_add_cancel_clean x


theorem int_mul_comm_clean (x y : Int) : x*y=y*x := by
  rw [int_mul_diff x y, int_mul_diff y x]
  rw [Nat.mul_comm (zpos y) (zpos x), Nat.mul_comm (zneg y) (zneg x),
    Nat.mul_comm (zpos y) (zneg x), Nat.mul_comm (zneg y) (zpos x),
    Nat.add_comm (zneg x * zpos y) (zpos x * zneg y)]


theorem subNN_pos_or_neg : ∀ (p n:Nat),
    (Int.subNatNat p n = Int.ofNat (p-n) ∧ n-p = 0) ∨
    (Int.subNatNat p n = Int.negSucc (n-p).pred ∧ p-n = 0)
  | p,0 => by
      left
      constructor
      · rw [subNN_zero_right p, Nat.sub_zero]
      · exact Nat.zero_sub p
  | 0,n+1 => by
      right
      constructor
      · change Int.negSucc n = Int.negSucc (n+1-0).pred
        rw [Nat.sub_zero]
        exact rfl
      · exact Nat.zero_sub (n+1)
  | p+1,n+1 => by
      rw [shiftNN p n, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact subNN_pos_or_neg p n

def T (c D x : QFrac) (hDabs : 0 < D.num.natAbs) (hDpos : 0 < D.num) : QFrac :=
  QDivPos (QAdd (QCube x) c) D hDabs hDpos

def rho (D B : QFrac) (hDabs : 0 < D.num.natAbs) (hDpos : 0 < D.num) : QFrac :=
  QDivPos (QMul (qOfNats 3 1 (by decide)) (QMul B B)) D hDabs hDpos

def orbit (c D : QFrac) (hDabs : 0 < D.num.natAbs) (hDpos : 0 < D.num) : Nat → QFrac
  | 0 => qZero
  | n + 1 => T c D (orbit c D hDabs hDpos n) hDabs hDpos

def geometricSum (r : QFrac) : Nat → QFrac
  | 0 => qZero
  | n + 1 => QAdd qOne (QMul r (geometricSum r n))

def weightedDefectSum (r : QFrac) (eps : Nat → QFrac) : Nat → QFrac
  | 0 => qZero
  | j + 1 => QAdd (QMul r (weightedDefectSum r eps j)) (eps j)

def PerturbedOrbit (F : QFrac → QFrac) (eps : Nat → QFrac) : Nat → QFrac
  | 0 => qZero
  | n + 1 => QAdd (F (PerturbedOrbit F eps n)) (eps n)

def qHalf : QFrac := qOfNats 1 2 (by decide)
def qD45 : QFrac := qOfNats 45 1 (by decide)
def qB1_6 : QFrac := qOfNats 1 6 (by decide)
def qRho1_540 : QFrac := qOfNats 1 540 (by decide)
def qInv60 : QFrac := qOfNats 1 60 (by decide)
def qInv100 : QFrac := qOfNats 1 100 (by decide)
def qB7_50 : QFrac := qOfNats 7 50 (by decide)
def qRho49_37500 : QFrac := qOfNats 49 37500 (by decide)
def qInv600 : QFrac := qOfNats 1 600 (by decide)
def qD2700 : QFrac := qOfNats 2700 1 (by decide)
def qB6_5 : QFrac := qOfNats 6 5 (by decide)
def qD3_4 : QFrac := qOfNats 3 4 (by decide)
def qB1_50 : QFrac := qOfNats 1 50 (by decide)
def qInv625 : QFrac := qOfNats 1 625 (by decide)
def qInv10 : QFrac := qOfNats 1 10 (by decide)

theorem rho_D45_B1_6_exact :
    QEq (rho qD45 qB1_6 (by decide) (by decide)) qRho1_540 := by
  unfold QEq; decide

theorem rho_D45_B1_6_lt_inv60 :
    QLt (rho qD45 qB1_6 (by decide) (by decide)) qInv60 := by
  unfold QLt; decide

theorem rho_D45_B1_6_lt_inv100 :
    QLt (rho qD45 qB1_6 (by decide) (by decide)) qInv100 := by
  unfold QLt; decide

theorem rho_D45_B7_50_exact :
    QEq (rho qD45 qB7_50 (by decide) (by decide)) qRho49_37500 := by
  unfold QEq; decide

theorem rho_D45_B7_50_lt_inv600 :
    QLt (rho qD45 qB7_50 (by decide) (by decide)) qInv600 := by
  unfold QLt; decide

theorem rho_D2700_B6_5_exact :
    QEq (rho qD2700 qB6_5 (by decide) (by decide)) qInv625 := by
  unfold QEq; decide

theorem rho_D3_4_B1_50_exact :
    QEq (rho qD3_4 qB1_50 (by decide) (by decide)) qInv625 := by
  unfold QEq; decide

theorem inv625_lt_inv60 : QLt qInv625 qInv60 := by
  unfold QLt; decide

theorem inv625_sq_lt_inv60_cube :
    QLt (QPow qInv625 2) (QPow qInv60 3) := by
  unfold QLt; decide

theorem inv625_pow6_lt_inv10_pow16 :
    QLt (QPow qInv625 6) (QPow qInv10 16) := by
  unfold QLt; decide

theorem scaled_inv625_pow6_lt_inv60_pow9 :
    QLt (QMul qB6_5 (QPow qInv625 6)) (QPow qInv60 9) := by
  unfold QLt; decide

theorem scaled_inv625_pow6_lt_inv10_pow16 :
    QLt (QMul qB6_5 (QPow qInv625 6)) (QPow qInv10 16) := by
  unfold QLt; decide

theorem inv625_pow2_positive_bound :
    QLt qZero (QPow qInv625 2) := by
  unfold QLt; decide

theorem inv625_pow3_positive_bound :
    QLt qZero (QPow qInv625 3) := by
  unfold QLt; decide

theorem inv625_pow6_positive_bound :
    QLt qZero (QPow qInv625 6) := by
  unfold QLt; decide

def qCounterexampleS : QFrac := qOfNats 1 20 (by decide)
def qThree : QFrac := qOfNats 3 1 (by decide)
def qFour : QFrac := qOfNats 4 1 (by decide)
def qTwenty : QFrac := qOfNats 20 1 (by decide)
def qC900scaled : QFrac := QMul (qOfNats 900 1 (by decide)) qCounterexampleS
def qC54000scaled : QFrac := QMul (qOfNats 54000 1 (by decide)) qCounterexampleS
def qUnitC : QFrac := QDivPos qCounterexampleS qFour (by decide) (by decide)
def qThirdCounterexampleS : QFrac := QDivPos qCounterexampleS qThree (by decide) (by decide)
def qTwentyCounterexampleS : QFrac := QMul qTwenty qCounterexampleS

theorem counterexample_c900_evaluates_to_s_over_3 :
    QEq (T qC900scaled qD2700 qZero (by decide) (by decide)) qThirdCounterexampleS := by
  unfold QEq; decide

theorem counterexample_c900_does_not_evaluate_to_20s :
    ¬ QEq (T qC900scaled qD2700 qZero (by decide) (by decide)) qTwentyCounterexampleS := by
  unfold QEq; decide

theorem counterexample_20s_is_one :
    QEq qTwentyCounterexampleS qOne := by
  unfold QEq; decide

theorem counterexample_s_over_3_is_not_one :
    ¬ QEq qThirdCounterexampleS qOne := by
  unfold QEq; decide

theorem corrected_c54000_evaluates_to_20s :
    QEq (T qC54000scaled qD2700 qZero (by decide) (by decide)) qTwentyCounterexampleS := by
  unfold QEq; decide

theorem corrected_c54000_value :
    QEq qC54000scaled qD2700 := by
  unfold QEq; decide

theorem unit_c_is_s_over_4 :
    QEq qUnitC (qOfNats 1 80 (by decide)) := by
  unfold QEq; decide

theorem unit_fixed_point_input_at_zero_is_s_over_3 :
    QEq (T qUnitC qD3_4 qZero (by decide) (by decide)) qThirdCounterexampleS := by
  unfold QEq; decide

def scaleRoot : Nat := 1000000000000
def qScale (n : Nat) : QFrac := qOfNats n scaleRoot (by decide)
def sqrt2Lower : QFrac := qScale 1414213562373
def sqrt2Upper : QFrac := qScale 1414213562374
def sqrt3Lower : QFrac := qScale 1732050807568
def sqrt3Upper : QFrac := qScale 1732050807569
def sqrt5Lower : QFrac := qScale 2236067977499
def sqrt5Upper : QFrac := qScale 2236067977500
def nestedRootLower : QFrac := qScale 3804226065180
def nestedRootUpper : QFrac := qScale 3804226065181
def qTwo : QFrac := qOfNats 2 1 (by decide)
def qTen : QFrac := qOfNats 10 1 (by decide)
def qSixteen : QFrac := qOfNats 16 1 (by decide)

theorem sqrt2_lower_square_lt_two :
    QLt (QPow sqrt2Lower 2) qTwo := by
  unfold QLt; decide

theorem two_lt_sqrt2_upper_square :
    QLt qTwo (QPow sqrt2Upper 2) := by
  unfold QLt; decide

theorem sqrt3_lower_square_lt_three :
    QLt (QPow sqrt3Lower 2) qThree := by
  unfold QLt; decide

theorem three_lt_sqrt3_upper_square :
    QLt qThree (QPow sqrt3Upper 2) := by
  unfold QLt; decide

theorem sqrt5_lower_square_lt_five :
    QLt (QPow sqrt5Lower 2) (qOfNats 5 1 (by decide)) := by
  unfold QLt; decide

theorem five_lt_sqrt5_upper_square :
    QLt (qOfNats 5 1 (by decide)) (QPow sqrt5Upper 2) := by
  unfold QLt; decide

def nestedRadicandLower : QFrac :=
  QAdd qTen (QMul qTwo sqrt5Lower)

def nestedRadicandUpper : QFrac :=
  QAdd qTen (QMul qTwo sqrt5Upper)

theorem nested_lower_square_lt_radicand_lower :
    QLt (QPow nestedRootLower 2) nestedRadicandLower := by
  unfold QLt; decide

theorem radicand_upper_lt_nested_upper_square :
    QLt nestedRadicandUpper (QPow nestedRootUpper 2) := by
  unfold QLt; decide

def sinPositivePartLower : QFrac :=
  QMul (QSub sqrt5Lower qOne) (QMul sqrt2Lower (QAdd sqrt3Lower qOne))

def sinPositivePartUpper : QFrac :=
  QMul (QSub sqrt5Upper qOne) (QMul sqrt2Upper (QAdd sqrt3Upper qOne))

def sinNegativePartLowerOuter : QFrac :=
  QMul nestedRootUpper (QMul sqrt2Upper (QSub sqrt3Upper qOne))

def sinNegativePartUpperInner : QFrac :=
  QMul nestedRootLower (QMul sqrt2Lower (QSub sqrt3Lower qOne))

def sinLowerWitnessExpression : QFrac :=
  QDivPos (QSub sinPositivePartLower sinNegativePartLowerOuter) qSixteen (by decide) (by decide)

def sinUpperWitnessExpression : QFrac :=
  QDivPos (QSub sinPositivePartUpper sinNegativePartUpperInner) qSixteen (by decide) (by decide)

def sinLowerWitness : QFrac := qScale 52335956242
def sinUpperWitness : QFrac := qScale 52335956244

theorem sin_lower_witness_below_outer_expression :
    QLt sinLowerWitness sinLowerWitnessExpression := by
  unfold QLt; decide

theorem sin_upper_outer_expression_below_witness :
    QLt sinUpperWitnessExpression sinUpperWitness := by
  unfold QLt; decide

theorem sin_witness_endpoints_ordered :
    QLt sinLowerWitness sinUpperWitness := by
  unfold QLt; decide

def Tunit (s x : QFrac) : QFrac :=
  T (QDivPos s qFour (by decide) (by decide)) qD3_4 x (by decide) (by decide)

structure QInterval where
  lo : QFrac
  hi : QFrac

def trajI0 : QInterval := ⟨qZero, qB1_50⟩
def trajI1 : QInterval := ⟨qScale 17445318747, qScale 17455985415⟩
def trajI2 : QInterval := ⟨qScale 17452397805, qScale 17452410799⟩
def trajI3 : QInterval := ⟨qScale 17452406426, qScale 17452406443⟩
def trajI4 : QInterval := ⟨qScale 17452406436, qScale 17452406438⟩

theorem trajectory_I0_ordered : QLt trajI0.lo trajI0.hi := by
  unfold QLt; decide

theorem trajectory_I1_ordered : QLt trajI1.lo trajI1.hi := by
  unfold QLt; decide

theorem trajectory_I2_ordered : QLt trajI2.lo trajI2.hi := by
  unfold QLt; decide

theorem trajectory_I3_ordered : QLt trajI3.lo trajI3.hi := by
  unfold QLt; decide

theorem trajectory_I4_ordered : QLt trajI4.lo trajI4.hi := by
  unfold QLt; decide

theorem trajectory_step0_lower :
    QLt trajI1.lo (Tunit sinLowerWitness trajI0.lo) := by
  unfold QLt; decide

theorem trajectory_step0_upper :
    QLt (Tunit sinUpperWitness trajI0.hi) trajI1.hi := by
  unfold QLt; decide

theorem trajectory_step1_lower :
    QLt trajI2.lo (Tunit sinLowerWitness trajI1.lo) := by
  unfold QLt; decide

theorem trajectory_step1_upper :
    QLt (Tunit sinUpperWitness trajI1.hi) trajI2.hi := by
  unfold QLt; decide

theorem trajectory_step2_lower :
    QLt trajI3.lo (Tunit sinLowerWitness trajI2.lo) := by
  unfold QLt; decide

theorem trajectory_step2_upper :
    QLt (Tunit sinUpperWitness trajI2.hi) trajI3.hi := by
  unfold QLt; decide

theorem trajectory_step3_lower :
    QLt trajI4.lo (Tunit sinLowerWitness trajI3.lo) := by
  unfold QLt; decide

theorem trajectory_step3_upper :
    QLt (Tunit sinUpperWitness trajI3.hi) trajI4.hi := by
  unfold QLt; decide

def qSixty : QFrac := qOfNats 60 1 (by decide)
def sexagesimalCellLower : QFrac := qOfNats 814259474 777600000 (by decide)
def sexagesimalCellUpper : QFrac := qOfNats 814259475 777600000 (by decide)

theorem final_interval_times_60_above_cell_lower :
    QLt sexagesimalCellLower (QMul qSixty trajI4.lo) := by
  unfold QLt; decide

theorem final_interval_times_60_below_cell_upper :
    QLt (QMul qSixty trajI4.hi) sexagesimalCellUpper := by
  unfold QLt; decide

theorem qeq_refl (x : QFrac) : QEq x x := rfl

theorem qeq_symm (x y : QFrac) (h : QEq x y) : QEq y x := by
  unfold QEq at h ⊢
  exact h.symm

theorem orbit_zero (c D : QFrac) (hDabs : 0 < D.num.natAbs) (hDpos : 0 < D.num) :
    orbit c D hDabs hDpos 0 = qZero := rfl

theorem orbit_succ (c D : QFrac) (hDabs : 0 < D.num.natAbs) (hDpos : 0 < D.num) (n : Nat) :
    orbit c D hDabs hDpos (n + 1) = T c D (orbit c D hDabs hDpos n) hDabs hDpos := rfl

theorem geometricSum_zero (r : QFrac) : geometricSum r 0 = qZero := rfl

theorem geometricSum_succ (r : QFrac) (n : Nat) :
    geometricSum r (n + 1) = QAdd qOne (QMul r (geometricSum r n)) := rfl

theorem weightedDefectSum_zero (r : QFrac) (eps : Nat → QFrac) :
    weightedDefectSum r eps 0 = qZero := rfl

theorem weightedDefectSum_succ (r : QFrac) (eps : Nat → QFrac) (j : Nat) :
    weightedDefectSum r eps (j + 1) = QAdd (QMul r (weightedDefectSum r eps j)) (eps j) := rfl

theorem perturbedOrbit_zero (F : QFrac → QFrac) (eps : Nat → QFrac) :
    PerturbedOrbit F eps 0 = qZero := rfl

theorem perturbedOrbit_succ (F : QFrac → QFrac) (eps : Nat → QFrac) (n : Nat) :
    PerturbedOrbit F eps (n + 1) = QAdd (F (PerturbedOrbit F eps n)) (eps n) := rfl

theorem sqrt2_endpoints_ordered : QLt sqrt2Lower sqrt2Upper := by
  unfold QLt; decide

theorem sqrt3_endpoints_ordered : QLt sqrt3Lower sqrt3Upper := by
  unfold QLt; decide

theorem sqrt5_endpoints_ordered : QLt sqrt5Lower sqrt5Upper := by
  unfold QLt; decide

theorem nested_root_endpoints_ordered : QLt nestedRootLower nestedRootUpper := by
  unfold QLt; decide

theorem sqrt2_lower_positive : QLt qZero sqrt2Lower := by
  unfold QLt; decide

theorem sqrt3_lower_positive : QLt qZero sqrt3Lower := by
  unfold QLt; decide

theorem sqrt5_lower_positive : QLt qZero sqrt5Lower := by
  unfold QLt; decide

theorem nested_root_lower_positive : QLt qZero nestedRootLower := by
  unfold QLt; decide

theorem sqrt5_lower_minus_one_positive : QLt qZero (QSub sqrt5Lower qOne) := by
  unfold QLt; decide

theorem sqrt3_lower_minus_one_positive : QLt qZero (QSub sqrt3Lower qOne) := by
  unfold QLt; decide

theorem nested_radicand_endpoints_ordered :
    QLt nestedRadicandLower nestedRadicandUpper := by
  unfold QLt; decide

theorem sin_outer_expressions_ordered :
    QLt sinLowerWitnessExpression sinUpperWitnessExpression := by
  unfold QLt; decide

theorem sin_lower_witness_positive : QLt qZero sinLowerWitness := by
  unfold QLt; decide

theorem sin_upper_witness_positive : QLt qZero sinUpperWitness := by
  unfold QLt; decide

theorem shiftNN_add : ∀ (k p n:Nat),
    Int.subNatNat (p+k) (n+k) = Int.subNatNat p n
  | 0,p,n => rfl
  | k+1,p,n => by
      rw [Nat.add_succ, Nat.add_succ, shiftNN]
      exact shiftNN_add k p n

theorem pos_mulNN : ∀ (p q m:Nat),
    Int.subNatNat p 0 * Int.subNatNat q m = Int.subNatNat (p*q) (p*m)
  | p,q+1,m+1 => by
      rw [shiftNN q m]
      have hr : Int.subNatNat (p*(q+1)) (p*(m+1)) = Int.subNatNat (p*q) (p*m) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one p]
        exact shiftNN_add p (p*q) (p*m)
      rw [hr]
      exact pos_mulNN p q m
  | p,q,0 => by
      rw [subNN_zero_right p, subNN_zero_right q, int_mul_pp]
      exact (subNN_zero_right (p*q)).symm
  | p,0,m+1 => by
      rw [subNN_zero_right p]
      change Int.ofNat p * Int.negSucc m = Int.subNatNat (p*0) (p*(m+1))
      rw [int_mul_pn, Nat.mul_zero]
      exact negof_subNN (p*(m+1))

theorem negSucc_mulNN : ∀ (n q m:Nat),
    Int.subNatNat 0 (n+1) * Int.subNatNat q m = Int.subNatNat ((n+1)*m) ((n+1)*q)
  | n,q+1,m+1 => by
      rw [shiftNN q m]
      have hr : Int.subNatNat ((n+1)*(m+1)) ((n+1)*(q+1)) =
          Int.subNatNat ((n+1)*m) ((n+1)*q) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one (n+1)]
        exact shiftNN_add (n+1) ((n+1)*m) ((n+1)*q)
      rw [hr]
      exact negSucc_mulNN n q m
  | n,q,0 => by
      rw [subNN_zero_right q]
      change Int.negSucc n * Int.ofNat q = Int.subNatNat ((n+1)*0) ((n+1)*q)
      rw [int_mul_np, Nat.mul_zero]
      exact negof_subNN ((n+1)*q)
  | n,0,m+1 => by
      change Int.negSucc n * Int.negSucc m = Int.subNatNat ((n+1)*(m+1)) ((n+1)*0)
      rw [int_mul_nn, Nat.mul_zero]
      exact (subNN_zero_right ((n+1)*(m+1))).symm

theorem mulNN_succ_pos_parts (p n q m:Nat) :
    (p+1)*q+(n+1)*m = (p*q+n*m)+(q+m) := by
  change (p.succ*q+n.succ*m) = (p*q+n*m)+(q+m)
  rw [Nat.succ_mul, Nat.succ_mul, Nat.add_add_add_comm]

theorem mulNN_succ_neg_parts (p n q m:Nat) :
    (p+1)*m+(n+1)*q = (p*m+n*q)+(q+m) := by
  change (p.succ*m+n.succ*q) = (p*m+n*q)+(q+m)
  rw [Nat.succ_mul, Nat.succ_mul, Nat.add_add_add_comm, Nat.add_comm m q]


theorem mulNN : ∀ (p n q m:Nat),
    Int.subNatNat p n * Int.subNatNat q m =
      Int.subNatNat (p*q+n*m) (p*m+n*q)
  | p+1,n+1,q,m => by
      rw [shiftNN p n]
      have hr : Int.subNatNat ((p+1)*q+(n+1)*m) ((p+1)*m+(n+1)*q) =
          Int.subNatNat (p*q+n*m) (p*m+n*q) := by
        rw [mulNN_succ_pos_parts, mulNN_succ_neg_parts]
        exact shiftNN_add (q+m) (p*q+n*m) (p*m+n*q)
      rw [hr]
      exact mulNN p n q m
  | p,0,q,m => by
      rw [pos_mulNN p q m]
      rw [Nat.zero_mul m, Nat.zero_mul q, Nat.add_zero, Nat.add_zero]
  | 0,n+1,q,m => by
      rw [negSucc_mulNN n q m]
      rw [Nat.zero_mul q, Nat.zero_mul m, Nat.zero_add, Nat.zero_add]

theorem nat_mul_assoc_parts (p n q m r s:Nat) :
    (p*q+n*m)*r + (p*m+n*q)*s =
    p*(q*r+m*s)+n*(q*s+m*r) := by
  rw [nat_add_mul_clean, nat_add_mul_clean, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_clean, nat_mul_assoc_clean, nat_mul_assoc_clean, nat_mul_assoc_clean,
    Nat.add_add_add_comm, Nat.add_comm (n*(m*r)) (n*(q*s))]

theorem int_mul_assoc_clean (x y z : Int) : x*y*z=x*(y*z) := by
  rw [int_eq_diff x, int_eq_diff y, int_eq_diff z]
  rw [mulNN, mulNN, mulNN, mulNN]
  rw [nat_mul_assoc_parts (zpos x) (zneg x) (zpos y) (zneg y) (zpos z) (zneg z)]
  rw [nat_mul_assoc_parts (zpos x) (zneg x) (zpos y) (zneg y) (zneg z) (zpos z)]

theorem nat_mul_add_parts (a d b c e f:Nat) :
    a*(b+c)+d*(e+f) = a*b+d*e+(a*c+d*f) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.add_add_add_comm]

theorem int_mul_add_clean (x y z : Int) : x*(y+z)=x*y+x*z := by
  rw [int_eq_diff x, int_eq_diff y, int_eq_diff z]
  rw [addNN, mulNN, mulNN, mulNN, addNN]
  rw [nat_mul_add_parts (zpos x) (zneg x) (zpos y) (zpos z) (zneg y) (zneg z)]
  rw [nat_mul_add_parts (zpos x) (zneg x) (zneg y) (zneg z) (zpos y) (zpos z)]


theorem int_add_mul_clean (x y z : Int) : (x+y)*z=x*z+y*z := by
  rw [int_mul_comm_clean, int_mul_add_clean, int_mul_comm_clean x z, int_mul_comm_clean y z]

theorem int_mul_one_clean (x : Int) : x*1=x := by
  rw [int_eq_diff x]
  change Int.subNatNat (zpos x) (zneg x) * 1 = Int.subNatNat (zpos x) (zneg x)
  rw [int_eq_diff (1:Int)]
  rw [mulNN]
  change Int.subNatNat (zpos x*1+zneg x*0) (zpos x*0+zneg x*1) = Int.subNatNat (zpos x) (zneg x)
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem int_one_mul_clean (x : Int) : 1*x=x := by
  rw [int_mul_comm_clean]
  exact int_mul_one_clean x



theorem qfrac_eq (x y : QFrac) (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x; cases y
  cases hn; cases hd; rfl

theorem int_neg_neg_clean (x : Int) : -(-x)=x := by
  rw [int_eq_diff x, negNN, negNN]

theorem int_mul_zero_clean (x : Int) : x*0=0 := by
  rw [int_eq_diff x]
  change Int.subNatNat (zpos x) (zneg x) * 0 = 0
  rw [int_eq_diff (0:Int)]
  rw [mulNN]
  change Int.subNatNat (zpos x*0+zneg x*0) (zpos x*0+zneg x*0) = Int.ofNat 0
  rw [Nat.mul_zero, Nat.mul_zero]
  exact subNN_same _

theorem int_zero_mul_clean (x : Int) : 0*x=0 := by
  rw [int_mul_comm_clean]
  exact int_mul_zero_clean x

theorem int_mul_ofNat_one (x : Int) : x*Int.ofNat 1=x :=
  int_mul_one_clean x

theorem int_ofNat_zero_mul (x : Int) : Int.ofNat 0*x=0 :=
  int_zero_mul_clean x

theorem qadd_comm (x y : QFrac) : QAdd x y = QAdd y x := by
  apply qfrac_eq
  · unfold QAdd
    exact int_add_comm_clean _ _
  · unfold QAdd
    exact Nat.mul_comm _ _

theorem int_mul_right_comm_clean (a b c : Int) : a*b*c=a*c*b := by
  rw [int_mul_assoc_clean, int_mul_comm_clean b c, ← int_mul_assoc_clean]

theorem qadd_assoc (x y z : QFrac) : QAdd (QAdd x y) z = QAdd x (QAdd y z) := by
  cases x with
  | mk xn xd xh =>
  cases y with
  | mk yn yd yh =>
  cases z with
  | mk zn zd zh =>
  apply qfrac_eq
  · change (xn * Int.ofNat yd + yn * Int.ofNat xd) * Int.ofNat zd +
        zn * Int.ofNat (xd * yd) =
      xn * Int.ofNat (yd * zd) +
        (yn * Int.ofNat zd + zn * Int.ofNat yd) * Int.ofNat xd
    rw [← int_mul_pp xd yd, ← int_mul_pp yd zd]
    rw [int_add_mul_clean, int_add_mul_clean]
    rw [int_mul_assoc_clean xn (Int.ofNat yd) (Int.ofNat zd)]
    rw [int_mul_right_comm_clean yn (Int.ofNat zd) (Int.ofNat xd)]
    rw [int_mul_right_comm_clean zn (Int.ofNat yd) (Int.ofNat xd)]
    rw [← int_mul_assoc_clean zn (Int.ofNat xd) (Int.ofNat yd)]
    exact int_add_assoc_clean _ _ _
  · change (xd * yd) * zd = xd * (yd * zd)
    exact nat_mul_assoc_clean _ _ _

theorem qmul_comm (x y : QFrac) : QMul x y = QMul y x := by
  apply qfrac_eq
  · unfold QMul
    exact int_mul_comm_clean _ _
  · unfold QMul
    exact Nat.mul_comm _ _

theorem qmul_assoc (x y z : QFrac) : QMul (QMul x y) z = QMul x (QMul y z) := by
  apply qfrac_eq
  · unfold QMul
    exact int_mul_assoc_clean _ _ _
  · unfold QMul
    exact nat_mul_assoc_clean _ _ _

theorem qneg_neg (x : QFrac) : QNeg (QNeg x) = x := by
  apply qfrac_eq
  · unfold QNeg
    exact int_neg_neg_clean x.num
  · rfl

theorem qadd_zero (x : QFrac) : QAdd x qZero = x := by
  apply qfrac_eq
  · unfold QAdd qZero qOfNats
    change x.num * Int.ofNat 1 + Int.ofNat 0 * Int.ofNat x.den = x.num
    rw [int_mul_ofNat_one, int_ofNat_zero_mul, int_add_zero_clean]
  · unfold QAdd qZero qOfNats
    change x.den * 1 = x.den
    exact Nat.mul_one x.den

theorem qadd_zero_left (x : QFrac) : QAdd qZero x = x := by
  rw [qadd_comm]
  exact qadd_zero x

theorem qmul_one (x : QFrac) : QMul x qOne = x := by
  apply qfrac_eq
  · unfold QMul qOne qOfNats
    change x.num * Int.ofNat 1 = x.num
    exact int_mul_one_clean x.num
  · unfold QMul qOne qOfNats
    exact Nat.mul_one x.den

theorem qmul_one_left (x : QFrac) : QMul qOne x = x := by
  rw [qmul_comm]
  exact qmul_one x


theorem int_mul_neg_clean (x y : Int) : x*(-y)=-(x*y) := by
  rw [int_eq_diff x, int_eq_diff y]
  rw [negNN, mulNN, mulNN, negNN]

theorem int_mul_sub_clean (x y z : Int) : x*(y-z)=x*y-x*z := by
  change x*(y+(-z))=x*y+ -(x*z)
  rw [int_mul_add_clean, int_mul_neg_clean]

theorem int_nonneg_add_aux {a b : Int} (ha : a.NonNeg) (hb : b.NonNeg) : (a+b).NonNeg := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m+n)

theorem int_nonneg_mul_aux {a b : Int} (ha : a.NonNeg) (hb : b.NonNeg) : (a*b).NonNeg := by
  cases ha with
  | mk m =>
    cases hb with
    | mk n => exact Int.NonNeg.mk (m*n)

theorem int_sub_sub_move_aux (a b c : Int) : c-a=(c-b)+(b-a) := by
  change c+(-a)=(c+(-b))+(b+(-a))
  rw [int_eq_diff a, int_eq_diff b, int_eq_diff c]
  rw [negNN, negNN, addNN, addNN, addNN, addNN]
  have hp : zpos c + zneg b + (zpos b + zneg a) = zpos c + zneg a + (zneg b + zpos b) := by
    rw [Nat.add_comm (zpos b) (zneg a), Nat.add_add_add_comm]
  have hn : zneg c + zpos b + (zneg b + zpos a) = zneg c + zpos a + (zneg b + zpos b) := by
    rw [Nat.add_comm (zneg b) (zpos a), Nat.add_add_add_comm, Nat.add_comm (zpos b) (zneg b)]
  rw [hp, hn]
  exact (shiftNN_add (zneg b + zpos b) (zpos c + zneg a) (zneg c + zpos a)).symm

theorem int_le_trans_clean {a b c : Int} (hab : a≤b) (hbc : b≤c) : a≤c := by
  change (c-a).NonNeg
  rw [int_sub_sub_move_aux]
  exact int_nonneg_add_aux hbc hab

theorem int_nonneg_of_pos_mul_aux (k : Nat) (hk : 0 < k) (z : Int) :
    (Int.ofNat k * z).NonNeg → z.NonNeg := by
  cases z with
  | ofNat n =>
      intro _h
      exact Int.NonNeg.mk n
  | negSucc n =>
      intro h
      rw [int_mul_pn] at h
      have hp : 0 < k*(n+1) := Nat.mul_pos hk (Nat.succ_pos n)
      cases hm : k*(n+1) with
      | zero =>
          rw [hm] at hp
          contradiction
      | succ r =>
          rw [hm] at h
          change (Int.negSucc r).NonNeg at h
          cases h

theorem int_le_of_pos_mul_le_aux (k : Nat) (hk : 0 < k) (a b : Int) :
    Int.ofNat k * a ≤ Int.ofNat k * b → a ≤ b := by
  intro h
  change (b-a).NonNeg
  change (Int.ofNat k * b - Int.ofNat k * a).NonNeg at h
  rw [← int_mul_sub_clean] at h
  exact int_nonneg_of_pos_mul_aux k hk (b-a) h

theorem int_nonneg_mul_le_aux (k : Nat) (a b : Int) :
    a ≤ b → Int.ofNat k * a ≤ Int.ofNat k * b := by
  intro h
  change (Int.ofNat k * b - Int.ofNat k * a).NonNeg
  rw [← int_mul_sub_clean]
  exact int_nonneg_mul_aux (Int.NonNeg.mk k) h

theorem int_mul_rotate_aux (c a b : Int) : c*(a*b)=(a*c)*b := by
  rw [← int_mul_assoc_clean, int_mul_comm_clean c a]

theorem qle_trans (x y z : QFrac) (hxy : QLe x y) (hyz : QLe y z) : QLe x z := by
  unfold QLe at hxy hyz ⊢
  have h1 := int_nonneg_mul_le_aux z.den _ _ hxy
  have h2 := int_nonneg_mul_le_aux x.den _ _ hyz
  rw [int_mul_rotate_aux] at h1
  rw [int_mul_rotate_aux] at h1
  rw [int_mul_comm_clean (Int.ofNat x.den) (y.num * Int.ofNat z.den)] at h2
  rw [int_mul_rotate_aux] at h2
  have hmid : x.num * Int.ofNat z.den * Int.ofNat y.den ≤ z.num * Int.ofNat x.den * Int.ofNat y.den :=
    int_le_trans_clean h1 h2
  rw [int_mul_comm_clean (x.num * Int.ofNat z.den) (Int.ofNat y.den)] at hmid
  rw [int_mul_comm_clean (z.num * Int.ofNat x.den) (Int.ofNat y.den)] at hmid
  exact int_le_of_pos_mul_le_aux y.den y.den_pos _ _ hmid


theorem int_pos_ne_negscaled_aux (m n r : Nat) :
    ¬ (Int.ofNat m = -Int.ofNat ((r+1)*(n+1))) := by
  intro h
  have hp : 0 < (r+1)*(n+1) := Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos n)
  cases hm : (r+1)*(n+1) with
  | zero =>
      rw [hm] at hp
      contradiction
  | succ q =>
      rw [hm] at h
      change Int.ofNat m = Int.negSucc q at h
      contradiction

theorem int_pos_mul_cancel_aux (k : Nat) (hk : 0 < k) (a b : Int) :
    Int.ofNat k * a = Int.ofNat k * b → a = b := by
  cases k with
  | zero =>
      contradiction
  | succ k0 =>
      cases a with
      | ofNat pa =>
          cases b with
          | ofNat pb =>
              intro h
              rw [int_mul_pp, int_mul_pp] at h
              have hn : pa = pb := Nat.eq_of_mul_eq_mul_left hk (Int.ofNat.inj h)
              rw [hn]
          | negSucc pb =>
              intro h
              rw [int_mul_pp, int_mul_pn] at h
              exact False.elim (int_pos_ne_negscaled_aux ((k0+1)*pa) pb k0 h)
      | negSucc pa =>
          cases b with
          | ofNat pb =>
              intro h
              rw [int_mul_pn, int_mul_pp] at h
              have h' := h.symm
              exact False.elim (int_pos_ne_negscaled_aux ((k0+1)*pb) pa k0 h')
          | negSucc pb =>
              intro h
              rw [int_mul_pn, int_mul_pn] at h
              have hp := (Int.neg_inj).mp h
              have hn : pa+1 = pb+1 := Nat.eq_of_mul_eq_mul_left hk (Int.ofNat.inj hp)
              have hn' := Nat.succ.inj hn
              rw [hn']

theorem qeq_trans (x y z : QFrac) (hxy : QEq x y) (hyz : QEq y z) : QEq x z := by
  unfold QEq at hxy hyz ⊢
  have h1 := congrArg (fun t => Int.ofNat z.den * t) hxy
  have h2 := congrArg (fun t => Int.ofNat x.den * t) hyz
  rw [int_mul_rotate_aux, int_mul_rotate_aux] at h1
  rw [int_mul_comm_clean (Int.ofNat x.den) (y.num * Int.ofNat z.den)] at h2
  rw [int_mul_rotate_aux] at h2
  have hmid : x.num * Int.ofNat z.den * Int.ofNat y.den = z.num * Int.ofNat x.den * Int.ofNat y.den :=
    h1.trans h2
  rw [int_mul_comm_clean (x.num * Int.ofNat z.den) (Int.ofNat y.den)] at hmid
  rw [int_mul_comm_clean (z.num * Int.ofNat x.den) (Int.ofNat y.den)] at hmid
  exact int_pos_mul_cancel_aux y.den y.den_pos _ _ hmid

theorem int_sub_self_clean (x : Int) : x-x=0 := by
  change x+(-x)=0
  exact int_add_neg_cancel_clean x

theorem qle_refl (x : QFrac) : QLe x x := by
  unfold QLe
  change (x.num * Int.ofNat x.den - x.num * Int.ofNat x.den).NonNeg
  rw [int_sub_self_clean]
  exact Int.NonNeg.mk 0

theorem int_mul_left_swap_clean (a b c : Int) : a*(b*c)=b*(a*c) := by
  rw [← int_mul_assoc_clean, int_mul_comm_clean a b, int_mul_assoc_clean]

theorem int_add_left_swap_clean (a b c : Int) : a+(b+c)=b+(a+c) := by
  rw [← int_add_assoc_clean, int_add_comm_clean a b, int_add_assoc_clean]

theorem int_neg_add_clean (x y : Int) : -(x+y)=-x+-y := by
  rw [int_eq_diff x, int_eq_diff y]
  rw [addNN, negNN, negNN, negNN, addNN]

theorem int_neg_mul_clean (x y : Int) : (-x)*y=-(x*y) := by
  rw [int_mul_comm_clean, int_mul_neg_clean, int_mul_comm_clean y x]

abbrev ZMon := List Nat
abbrev ZTerm := Int × ZMon
abbrev ZPoly := List ZTerm

def evalZMon (env : Nat → Int) : ZMon → Int
  | [] => 1
  | i::ms => env i * evalZMon env ms

def evalZTerm (env : Nat → Int) (t : ZTerm) : Int :=
  t.1 * evalZMon env t.2

def evalZPoly (env : Nat → Int) : ZPoly → Int
  | [] => 0
  | t::ts => evalZTerm env t + evalZPoly env ts

def insertZMon (x : Nat) : ZMon → ZMon
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertZMon x ys

theorem eval_insertZMon (env : Nat → Int) (x : Nat) (ms : ZMon) :
    evalZMon env (insertZMon x ms) = env x * evalZMon env ms := by
  induction ms with
  | nil => rfl
  | cons y ys ih =>
      by_cases hxy : x ≤ y
      · unfold insertZMon
        rw [ite_eq_left hxy]
        rfl
      · unfold insertZMon
        rw [ite_eq_right hxy]
        change env y * evalZMon env (insertZMon x ys) = env x * (env y * evalZMon env ys)
        rw [ih]
        exact int_mul_left_swap_clean (env y) (env x) (evalZMon env ys)

def mulZMon : ZMon → ZMon → ZMon
  | [], ys => ys
  | x::xs, ys => insertZMon x (mulZMon xs ys)

theorem eval_mulZMon (env : Nat → Int) (ms ns : ZMon) :
    evalZMon env (mulZMon ms ns) = evalZMon env ms * evalZMon env ns := by
  induction ms with
  | nil =>
      change evalZMon env ns = 1 * evalZMon env ns
      exact (int_one_mul_clean (evalZMon env ns)).symm
  | cons x xs ih =>
      change evalZMon env (insertZMon x (mulZMon xs ns)) =
        (env x * evalZMon env xs) * evalZMon env ns
      rw [eval_insertZMon, ih]
      exact (int_mul_assoc_clean (env x) (evalZMon env xs) (evalZMon env ns)).symm

def zmonBefore : ZMon → ZMon → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys =>
      if x < y then true
      else if x = y then zmonBefore xs ys
      else false

def insertZTerm (c : Int) (m : ZMon) : ZPoly → ZPoly
  | [] => if c = 0 then [] else [(c,m)]
  | (c',m')::ts =>
      if c = 0 then (c',m')::ts
      else if m = m' then
        if c+c' = 0 then ts
        else (c+c',m)::ts
      else if zmonBefore m m' = true then (c,m)::(c',m')::ts
      else (c',m')::insertZTerm c m ts

theorem eval_insertZTerm (env : Nat → Int) (c : Int) (m : ZMon) (p : ZPoly) :
    evalZPoly env (insertZTerm c m p) = c * evalZMon env m + evalZPoly env p := by
  induction p with
  | nil =>
      by_cases hc : c = 0
      · unfold insertZTerm
        rw [ite_eq_left hc]
        change (0:Int) = c * evalZMon env m + 0
        rw [hc, int_zero_mul_clean, int_add_zero_clean]
      · unfold insertZTerm
        rw [ite_eq_right hc]
        change c * evalZMon env m + 0 = c * evalZMon env m + 0
        rfl
  | cons t ts ih =>
      cases t with
      | mk c' m' =>
          by_cases hc : c = 0
          · unfold insertZTerm
            rw [ite_eq_left hc]
            change evalZTerm env (c',m') + evalZPoly env ts =
              c * evalZMon env m + (evalZTerm env (c',m') + evalZPoly env ts)
            rw [hc, int_zero_mul_clean, int_zero_add_clean]
          · unfold insertZTerm
            rw [ite_eq_right hc]
            by_cases hm : m = m'
            · rw [ite_eq_left hm]
              by_cases hs : c+c' = 0
              · rw [ite_eq_left hs]
                change evalZPoly env ts =
                  c * evalZMon env m + (evalZTerm env (c',m') + evalZPoly env ts)
                rw [hm]
                change evalZPoly env ts =
                  c * evalZMon env m' + (c' * evalZMon env m' + evalZPoly env ts)
                have e : c * evalZMon env m' + (c' * evalZMon env m' + evalZPoly env ts) =
                    evalZPoly env ts := by
                  rw [← int_add_assoc_clean, ← int_add_mul_clean, hs,
                    int_zero_mul_clean, int_zero_add_clean]
                exact e.symm
              · rw [ite_eq_right hs]
                change (c+c') * evalZMon env m + evalZPoly env ts =
                  c * evalZMon env m + (evalZTerm env (c',m') + evalZPoly env ts)
                rw [hm]
                change (c+c') * evalZMon env m' + evalZPoly env ts =
                  c * evalZMon env m' + (c' * evalZMon env m' + evalZPoly env ts)
                rw [← int_add_assoc_clean, ← int_add_mul_clean]
            · rw [ite_eq_right hm]
              by_cases ho : zmonBefore m m' = true
              · rw [ite_eq_left ho]
                rfl
              · rw [ite_eq_right ho]
                change evalZTerm env (c',m') + evalZPoly env (insertZTerm c m ts) =
                  c * evalZMon env m + (evalZTerm env (c',m') + evalZPoly env ts)
                rw [ih]
                change c' * evalZMon env m' + (c * evalZMon env m + evalZPoly env ts) =
                  c * evalZMon env m + (c' * evalZMon env m' + evalZPoly env ts)
                exact int_add_left_swap_clean _ _ _

def addZPoly : ZPoly → ZPoly → ZPoly
  | [], q => q
  | t::p, q => insertZTerm t.1 t.2 (addZPoly p q)

theorem eval_addZPoly (env : Nat → Int) (p q : ZPoly) :
    evalZPoly env (addZPoly p q) = evalZPoly env p + evalZPoly env q := by
  induction p with
  | nil => exact (int_zero_add_clean (evalZPoly env q)).symm
  | cons t p ih =>
      cases t with
      | mk c m =>
          change evalZPoly env (insertZTerm c m (addZPoly p q)) =
            (evalZTerm env (c,m) + evalZPoly env p) + evalZPoly env q
          rw [eval_insertZTerm, ih]
          change c * evalZMon env m + (evalZPoly env p + evalZPoly env q) =
            (c * evalZMon env m + evalZPoly env p) + evalZPoly env q
          exact (int_add_assoc_clean _ _ _).symm

def negZPoly : ZPoly → ZPoly
  | [] => []
  | (c,m)::ts => (-c,m)::negZPoly ts

theorem eval_negZPoly (env : Nat → Int) (p : ZPoly) :
    evalZPoly env (negZPoly p) = -evalZPoly env p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      cases t with
      | mk c m =>
          change (-c) * evalZMon env m + evalZPoly env (negZPoly ts) =
            -(c * evalZMon env m + evalZPoly env ts)
          rw [ih, int_neg_add_clean, int_neg_mul_clean]

theorem int_mul_mul_swap_clean (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [int_mul_assoc_clean a b (c*d), int_mul_left_swap_clean b c d,
    ← int_mul_assoc_clean a c (b*d)]

def mulZTermPoly (c : Int) (m : ZMon) : ZPoly → ZPoly
  | [] => []
  | (c2,m2)::ts =>
      insertZTerm (c*c2) (mulZMon m m2) (mulZTermPoly c m ts)

theorem eval_mulZTermPoly (env : Nat → Int) (c : Int) (m : ZMon) (p : ZPoly) :
    evalZPoly env (mulZTermPoly c m p) = (c * evalZMon env m) * evalZPoly env p := by
  induction p with
  | nil =>
      change (0:Int) = (c * evalZMon env m) * 0
      exact (int_mul_zero_clean _).symm
  | cons t ts ih =>
      cases t with
      | mk c2 m2 =>
          change evalZPoly env (insertZTerm (c*c2) (mulZMon m m2) (mulZTermPoly c m ts)) =
            (c * evalZMon env m) * (evalZTerm env (c2,m2) + evalZPoly env ts)
          rw [eval_insertZTerm, eval_mulZMon, ih]
          rw [int_mul_add_clean]
          have hperm : (c*c2) * (evalZMon env m * evalZMon env m2) =
              (c * evalZMon env m) * (c2 * evalZMon env m2) := by
            exact int_mul_mul_swap_clean c c2 (evalZMon env m) (evalZMon env m2)
          rw [hperm]
          change c * evalZMon env m * (c2 * evalZMon env m2) + c * evalZMon env m * evalZPoly env ts =
            c * evalZMon env m * (c2 * evalZMon env m2) + c * evalZMon env m * evalZPoly env ts
          rfl

def mulZPoly : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | t::p, q => addZPoly (mulZTermPoly t.1 t.2 q) (mulZPoly p q)

theorem eval_mulZPoly (env : Nat → Int) (p q : ZPoly) :
    evalZPoly env (mulZPoly p q) = evalZPoly env p * evalZPoly env q := by
  induction p with
  | nil =>
      change (0:Int) = 0 * evalZPoly env q
      exact (int_zero_mul_clean _).symm
  | cons t p ih =>
      cases t with
      | mk c m =>
          change evalZPoly env (addZPoly (mulZTermPoly c m q) (mulZPoly p q)) =
            (evalZTerm env (c,m) + evalZPoly env p) * evalZPoly env q
          rw [eval_addZPoly, eval_mulZTermPoly, ih]
          change (c * evalZMon env m) * evalZPoly env q + evalZPoly env p * evalZPoly env q =
            (c * evalZMon env m + evalZPoly env p) * evalZPoly env q
          exact (int_add_mul_clean _ _ _).symm

inductive ZExpr where
  | const : Int → ZExpr
  | var : Nat → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | neg : ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr

def evalZExpr (env : Nat → Int) : ZExpr → Int
  | .const c => c
  | .var i => env i
  | .add x y => evalZExpr env x + evalZExpr env y
  | .neg x => -evalZExpr env x
  | .mul x y => evalZExpr env x * evalZExpr env y

def normZExpr : ZExpr → ZPoly
  | .const c => insertZTerm c [] []
  | .var i => insertZTerm 1 [i] []
  | .add x y => addZPoly (normZExpr x) (normZExpr y)
  | .neg x => negZPoly (normZExpr x)
  | .mul x y => mulZPoly (normZExpr x) (normZExpr y)

theorem eval_normZExpr (env : Nat → Int) (e : ZExpr) :
    evalZPoly env (normZExpr e) = evalZExpr env e := by
  induction e with
  | const c =>
      change evalZPoly env (insertZTerm c [] []) = c
      rw [eval_insertZTerm]
      change c * 1 + 0 = c
      rw [int_mul_one_clean, int_add_zero_clean]
  | var i =>
      change evalZPoly env (insertZTerm 1 [i] []) = env i
      rw [eval_insertZTerm]
      change 1 * (env i * 1) + 0 = env i
      rw [int_mul_one_clean, int_one_mul_clean, int_add_zero_clean]
  | add x y ihx ihy =>
      change evalZPoly env (addZPoly (normZExpr x) (normZExpr y)) =
        evalZExpr env x + evalZExpr env y
      rw [eval_addZPoly, ihx, ihy]
  | neg x ih =>
      change evalZPoly env (negZPoly (normZExpr x)) = -evalZExpr env x
      rw [eval_negZPoly, ih]
  | mul x y ihx ihy =>
      change evalZPoly env (mulZPoly (normZExpr x) (normZExpr y)) =
        evalZExpr env x * evalZExpr env y
      rw [eval_mulZPoly, ihx, ihy]

theorem zexpr_eq_of_norm_eq (env : Nat → Int) (x y : ZExpr)
    (h : normZExpr x = normZExpr y) : evalZExpr env x = evalZExpr env y := by
  rw [← eval_normZExpr env x, ← eval_normZExpr env y, h]

def zlookup : List Int → Nat → Int
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => zlookup xs n

def zenvOfList (xs : List Int) : Nat → Int := fun n => zlookup xs n

theorem zlist_eq (xs : List Int) (x y : ZExpr) (h : normZExpr x = normZExpr y) :
    evalZExpr (zenvOfList xs) x = evalZExpr (zenvOfList xs) y :=
  zexpr_eq_of_norm_eq _ x y h

def zv : Nat → ZExpr := .var
def za : ZExpr → ZExpr → ZExpr := .add
def zm : ZExpr → ZExpr → ZExpr := .mul
def zn : ZExpr → ZExpr := .neg
def zs (x y : ZExpr) : ZExpr := .add x (.neg y)

theorem int_qadd_cross_expand (a A b B u v : Int) :
    (a*B + b*A)*(u*v) = (a*u)*(B*v) + (b*v)*(A*u) := by
  exact zlist_eq [a,A,b,B,u,v]
    (zm (za (zm (zv 0) (zv 3)) (zm (zv 2) (zv 1)))
      (zm (zv 4) (zv 5)))
    (za
      (zm (zm (zv 0) (zv 4)) (zm (zv 3) (zv 5)))
      (zm (zm (zv 2) (zv 5)) (zm (zv 1) (zv 4)))) rfl

theorem int_add_congr_clean {a b c d : Int} (h1 : a=b) (h2 : c=d) : a+c=b+d := by
  rw [h1,h2]

theorem qeq_mul_congr (x x' y y' : QFrac) (hx : QEq x x') (hy : QEq y y') :
    QEq (QMul x y) (QMul x' y') := by
  unfold QEq at hx hy ⊢
  unfold QMul
  change (x.num*y.num) * (Int.ofNat x'.den * Int.ofNat y'.den) =
    (x'.num*y'.num) * (Int.ofNat x.den * Int.ofNat y.den)
  rw [int_mul_mul_swap_clean x.num y.num (Int.ofNat x'.den) (Int.ofNat y'.den),
    int_mul_mul_swap_clean x'.num y'.num (Int.ofNat x.den) (Int.ofNat y.den)]
  have h1 := congrArg (fun t => t * (y.num * Int.ofNat y'.den)) hx
  have h2 := congrArg (fun t => (x'.num * Int.ofNat x.den) * t) hy
  exact h1.trans h2

theorem qeq_add_congr (x x' y y' : QFrac) (hx : QEq x x') (hy : QEq y y') :
    QEq (QAdd x y) (QAdd x' y') := by
  unfold QEq at hx hy ⊢
  unfold QAdd
  change (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) *
      (Int.ofNat x'.den * Int.ofNat y'.den) =
    (x'.num * Int.ofNat y'.den + y'.num * Int.ofNat x'.den) *
      (Int.ofNat x.den * Int.ofNat y.den)
  rw [int_qadd_cross_expand, int_qadd_cross_expand]
  have h1 := congrArg (fun t => t * (Int.ofNat y.den * Int.ofNat y'.den)) hx
  have h2 := congrArg (fun t => t * (Int.ofNat x.den * Int.ofNat x'.den)) hy
  rw [int_mul_comm_clean (Int.ofNat y'.den) (Int.ofNat y.den),
    int_mul_comm_clean (Int.ofNat x'.den) (Int.ofNat x.den)]
  exact int_add_congr_clean h1 h2

theorem nat_pow_three_clean (n:Nat) : n^3 = n*n*n := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem int_pow_three_clean (z:Int) : z^3 = z*z*z := by
  cases z with
  | ofNat n =>
      change Int.ofNat (n^3) = Int.ofNat n * Int.ofNat n * Int.ofNat n
      rw [nat_pow_three_clean]
      rfl
  | negSucc n =>
      change -Int.ofNat ((n+1)^3) = Int.negSucc n * Int.negSucc n * Int.negSucc n
      rw [nat_pow_three_clean]
      rw [int_mul_nn, int_mul_pn]

theorem qcube_eq_mul (x : QFrac) : QCube x = QMul (QMul x x) x := by
  apply qfrac_eq
  · unfold QCube
    change (QMul (QMul (QMul qOne x) x) x).num = (QMul (QMul x x) x).num
    unfold QMul qOne qOfNats
    change ((1 * x.num) * x.num) * x.num = (x.num * x.num) * x.num
    rw [int_one_mul_clean]
  · unfold QCube
    change (QMul (QMul (QMul qOne x) x) x).den = (QMul (QMul x x) x).den
    unfold QMul qOne qOfNats
    change ((1 * x.den) * x.den) * x.den = (x.den * x.den) * x.den
    rw [Nat.one_mul]
def qzenv (env : Nat → QFrac) : Nat → Int
  | 0 => (env 0).num
  | 1 => Int.ofNat (env 0).den
  | n+2 => qzenv (fun i => env (i+1)) n

def qznumIdx : Nat → Nat
  | 0 => 0
  | i+1 => qznumIdx i + 2

def qzdenIdx (i : Nat) : Nat := qznumIdx i + 1

theorem qzenv_even (env : Nat → QFrac) (i : Nat) :
    qzenv env (qznumIdx i) = (env i).num := by
  induction i generalizing env with
  | zero => rfl
  | succ i ih =>
      change qzenv env (qznumIdx i + 2) = (env (i+1)).num
      change qzenv (fun j => env (j+1)) (qznumIdx i) = (env (i+1)).num
      exact ih (fun j => env (j+1))

theorem qzenv_odd (env : Nat → QFrac) (i : Nat) :
    qzenv env (qzdenIdx i) = Int.ofNat (env i).den := by
  induction i generalizing env with
  | zero => rfl
  | succ i ih =>
      change qzenv env ((qznumIdx i + 2) + 1) = Int.ofNat (env (i+1)).den
      change qzenv env ((qznumIdx i + 1) + 2) = Int.ofNat (env (i+1)).den
      change qzenv (fun j => env (j+1)) (qzdenIdx i) = Int.ofNat (env (i+1)).den
      exact ih (fun j => env (j+1))

inductive QXExpr where
  | var : Nat → QXExpr
  | zero : QXExpr
  | one : QXExpr
  | add : QXExpr → QXExpr → QXExpr
  | neg : QXExpr → QXExpr
  | mul : QXExpr → QXExpr → QXExpr

def evalQX (env : Nat → QFrac) : QXExpr → QFrac
  | .var i => env i
  | .zero => qZero
  | .one => qOne
  | .add x y => QAdd (evalQX env x) (evalQX env y)
  | .neg x => QNeg (evalQX env x)
  | .mul x y => QMul (evalQX env x) (evalQX env y)

structure ZFrac where
  n : ZExpr
  d : ZExpr

def zc : Int → ZExpr := .const

def normQX : QXExpr → ZFrac
  | .var i => ⟨zv (qznumIdx i), zv (qzdenIdx i)⟩
  | .zero => ⟨zc 0, zc 1⟩
  | .one => ⟨zc 1, zc 1⟩
  | .add x y =>
      let nx := normQX x
      let ny := normQX y
      ⟨za (zm nx.n ny.d) (zm ny.n nx.d), zm nx.d ny.d⟩
  | .neg x =>
      let nx := normQX x
      ⟨zn nx.n, nx.d⟩
  | .mul x y =>
      let nx := normQX x
      let ny := normQX y
      ⟨zm nx.n ny.n, zm nx.d ny.d⟩

theorem eval_normQX_correct (env : Nat → QFrac) (e : QXExpr) :
    evalZExpr (qzenv env) (normQX e).n = (evalQX env e).num ∧
    Int.ofNat (evalQX env e).den = evalZExpr (qzenv env) (normQX e).d := by
  induction e with
  | var i =>
      constructor
      · change evalZExpr (qzenv env) (zv (qznumIdx i)) = (env i).num
        exact qzenv_even env i
      · change Int.ofNat (env i).den = evalZExpr (qzenv env) (zv (qzdenIdx i))
        exact (qzenv_odd env i).symm
  | zero => constructor <;> rfl
  | one => constructor <;> rfl
  | neg x ih =>
      constructor
      · change evalZExpr (qzenv env) (zn (normQX x).n) = -(evalQX env x).num
        change -evalZExpr (qzenv env) (normQX x).n = -(evalQX env x).num
        rw [ih.1]
      · exact ih.2
  | add x y ihx ihy =>
      constructor
      · change evalZExpr (qzenv env)
            (za (zm (normQX x).n (normQX y).d) (zm (normQX y).n (normQX x).d)) =
          (evalQX env x).num * Int.ofNat (evalQX env y).den +
            (evalQX env y).num * Int.ofNat (evalQX env x).den
        change evalZExpr (qzenv env) (zm (normQX x).n (normQX y).d) +
            evalZExpr (qzenv env) (zm (normQX y).n (normQX x).d) =
          (evalQX env x).num * Int.ofNat (evalQX env y).den +
            (evalQX env y).num * Int.ofNat (evalQX env x).den
        change evalZExpr (qzenv env) (normQX x).n * evalZExpr (qzenv env) (normQX y).d +
            evalZExpr (qzenv env) (normQX y).n * evalZExpr (qzenv env) (normQX x).d =
          (evalQX env x).num * Int.ofNat (evalQX env y).den +
            (evalQX env y).num * Int.ofNat (evalQX env x).den
        rw [ihx.1, ihy.1, ihx.2, ihy.2]
      · change Int.ofNat ((evalQX env x).den * (evalQX env y).den) =
          evalZExpr (qzenv env) (zm (normQX x).d (normQX y).d)
        change Int.ofNat (evalQX env x).den * Int.ofNat (evalQX env y).den =
          evalZExpr (qzenv env) (normQX x).d * evalZExpr (qzenv env) (normQX y).d
        rw [ihx.2, ihy.2]
  | mul x y ihx ihy =>
      constructor
      · change evalZExpr (qzenv env) (zm (normQX x).n (normQX y).n) =
          (evalQX env x).num * (evalQX env y).num
        change evalZExpr (qzenv env) (normQX x).n * evalZExpr (qzenv env) (normQX y).n =
          (evalQX env x).num * (evalQX env y).num
        rw [ihx.1, ihy.1]
      · change Int.ofNat ((evalQX env x).den * (evalQX env y).den) =
          evalZExpr (qzenv env) (zm (normQX x).d (normQX y).d)
        change Int.ofNat (evalQX env x).den * Int.ofNat (evalQX env y).den =
          evalZExpr (qzenv env) (normQX x).d * evalZExpr (qzenv env) (normQX y).d
        rw [ihx.2, ihy.2]

theorem eval_normQX_num (env : Nat → QFrac) (e : QXExpr) :
    evalZExpr (qzenv env) (normQX e).n = (evalQX env e).num :=
  (eval_normQX_correct env e).1

theorem eval_normQX_den (env : Nat → QFrac) (e : QXExpr) :
    Int.ofNat (evalQX env e).den = evalZExpr (qzenv env) (normQX e).d :=
  (eval_normQX_correct env e).2

theorem qexpr_zcross_sound (env : Nat → QFrac) (x y : QXExpr)
    (h : evalZExpr (qzenv env) (normQX x).n * evalZExpr (qzenv env) (normQX y).d =
      evalZExpr (qzenv env) (normQX y).n * evalZExpr (qzenv env) (normQX x).d) :
    QEq (evalQX env x) (evalQX env y) := by
  unfold QEq
  rw [← eval_normQX_num env x, eval_normQX_den env y,
    ← eval_normQX_num env y, eval_normQX_den env x]
  exact h

theorem qexpr_eq_of_norms (env : Nat → QFrac) (x y : QXExpr)
    (h : normZExpr (zm (normQX x).n (normQX y).d) =
      normZExpr (zm (normQX y).n (normQX x).d)) :
    QEq (evalQX env x) (evalQX env y) := by
  apply qexpr_zcross_sound
  exact zexpr_eq_of_norm_eq (qzenv env)
    (zm (normQX x).n (normQX y).d)
    (zm (normQX y).n (normQX x).d) h

def qxv : Nat → QXExpr := .var
def qxa : QXExpr → QXExpr → QXExpr := .add
def qxn : QXExpr → QXExpr := .neg
def qxm : QXExpr → QXExpr → QXExpr := .mul
def qxs (x y : QXExpr) : QXExpr := qxa x (qxn y)
def qxc (x : QXExpr) : QXExpr := qxm (qxm x x) x

theorem qcube_sub_factor (u v : QFrac) :
    QEq (QSub (QCube u) (QCube v))
      (QMul (QSub u v) (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v))) := by
  rw [qcube_eq_mul u, qcube_eq_mul v]
  let env : Nat → QFrac := fun n => match n with | 0 => u | _ => v
  change QEq (evalQX env (qxs (qxc (qxv 0)) (qxc (qxv 1))))
    (evalQX env (qxm (qxs (qxv 0) (qxv 1))
      (qxa (qxa (qxm (qxv 0) (qxv 0)) (qxm (qxv 0) (qxv 1))) (qxm (qxv 1) (qxv 1)))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qzero_le_iff_num_nonneg (x : QFrac) : QLe qZero x ↔ (0:Int) ≤ x.num := by
  unfold QLe qZero qOfNats
  change (0:Int) * Int.ofNat x.den ≤ x.num * Int.ofNat 1 ↔ (0:Int) ≤ x.num
  rw [int_zero_mul_clean, int_mul_ofNat_one]

theorem int_nonneg_of_zero_le (z:Int) (hz:(0:Int)≤z) : z.NonNeg := by
  change (z - 0).NonNeg at hz
  change (z + 0).NonNeg at hz
  rw [int_add_zero_clean] at hz
  exact hz

theorem int_zero_le_of_nonneg (z:Int) (hz:z.NonNeg) : (0:Int)≤z := by
  change (z - 0).NonNeg
  change (z + 0).NonNeg
  rw [int_add_zero_clean]
  exact hz

theorem int_nonneg_mul_le (z a b : Int) (hz : (0:Int) ≤ z) (hab : a ≤ b) :
    z*a ≤ z*b := by
  change (z*b - z*a).NonNeg
  rw [← int_mul_sub_clean]
  exact int_nonneg_mul_aux (int_nonneg_of_zero_le z hz) hab

theorem int_mul_mono_align (zn xn zd yd : Int) :
    (zn*xn)*(zd*yd) = zd*(zn*(xn*yd)) := by
  exact zlist_eq [zn,xn,zd,yd]
    (zm (zm (zv 0) (zv 1)) (zm (zv 2) (zv 3)))
    (zm (zv 2) (zm (zv 0) (zm (zv 1) (zv 3)))) rfl

theorem qmul_nonneg_mono (z x y : QFrac) (hz : QLe qZero z) (hxy : QLe x y) :
    QLe (QMul z x) (QMul z y) := by
  have hzint : (0:Int) ≤ z.num := (qzero_le_iff_num_nonneg z).mp hz
  have hzd : (0:Int) ≤ Int.ofNat z.den := int_zero_le_of_nonneg _ (Int.NonNeg.mk z.den)
  have h1 := int_nonneg_mul_le z.num _ _ hzint hxy
  have h2 := int_nonneg_mul_le (Int.ofNat z.den) _ _ hzd h1
  unfold QLe
  unfold QMul
  change (z.num*x.num) * (Int.ofNat z.den * Int.ofNat y.den) ≤
    (z.num*y.num) * (Int.ofNat z.den * Int.ofNat x.den)
  rw [int_mul_mono_align, int_mul_mono_align]
  exact h2

theorem int_le_refl_clean (x : Int) : x ≤ x := by
  change (x-x).NonNeg
  rw [int_sub_self_clean]
  exact Int.NonNeg.mk 0

theorem int_le_of_eq_clean {a b : Int} (h : a=b) : a ≤ b := by
  change (b-a).NonNeg
  rw [← h]
  rw [int_sub_self_clean]
  exact Int.NonNeg.mk 0

theorem qle_of_qeq (x y : QFrac) (h : QEq x y) : QLe x y := by
  unfold QLe
  exact int_le_of_eq_clean h

theorem qle_congr (x x' y y' : QFrac) (hx : QEq x x') (hy : QEq y y') :
    QLe x y → QLe x' y' := by
  intro h
  exact qle_trans x' x y' (qle_of_qeq x' x (qeq_symm x x' hx))
    (qle_trans x y y' h (qle_of_qeq y y' hy))

theorem int_add_nonneg_move (a b c d : Int) : (b+d)-(a+c)=(b-a)+(d-c) := by
  exact zlist_eq [a,b,c,d]
    (zs (za (zv 1) (zv 3)) (za (zv 0) (zv 2)))
    (za (zs (zv 1) (zv 0)) (zs (zv 3) (zv 2))) rfl

theorem int_add_le_add_clean {a b c d : Int} (h1 : a≤b) (h2 : c≤d) : a+c≤b+d := by
  change ((b+d)-(a+c)).NonNeg
  rw [int_add_nonneg_move]
  exact int_nonneg_add_aux h1 h2

theorem int_mul_nonneg_nonneg (x y : Int) (hx : (0:Int)≤x) (hy : (0:Int)≤y) :
    (0:Int)≤x*y := by
  exact int_zero_le_of_nonneg _ (int_nonneg_mul_aux (int_nonneg_of_zero_le x hx) (int_nonneg_of_zero_le y hy))

theorem int_qadd_le_left_form (a A b B c C : Int) :
    (a*C+c*A)*(B*C) = (C*C)*(a*B) + (c*C)*(A*B) := by
  apply zlist_eq [a,A,b,B,c,C]
    (zm (za (zm (zv 0) (zv 5)) (zm (zv 4) (zv 1))) (zm (zv 3) (zv 5)))
    (za (zm (zm (zv 5) (zv 5)) (zm (zv 0) (zv 3)))
      (zm (zm (zv 4) (zv 5)) (zm (zv 1) (zv 3))))
  rfl

theorem int_qadd_le_right_form (a A b B c C : Int) :
    (b*C+c*B)*(A*C) = (C*C)*(b*A) + (c*C)*(A*B) := by
  apply zlist_eq [a,A,b,B,c,C]
    (zm (za (zm (zv 2) (zv 5)) (zm (zv 4) (zv 3))) (zm (zv 1) (zv 5)))
    (za (zm (zm (zv 5) (zv 5)) (zm (zv 2) (zv 1)))
      (zm (zm (zv 4) (zv 5)) (zm (zv 1) (zv 3))))
  rfl

theorem qadd_le_right (z x y : QFrac) (hxy : QLe x y) :
    QLe (QAdd x z) (QAdd y z) := by
  unfold QLe at hxy ⊢
  unfold QAdd
  change (x.num * Int.ofNat z.den + z.num * Int.ofNat x.den) *
      (Int.ofNat y.den * Int.ofNat z.den) ≤
    (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) *
      (Int.ofNat x.den * Int.ofNat z.den)
  rw [int_qadd_le_left_form x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) z.num (Int.ofNat z.den),
    int_qadd_le_right_form x.num (Int.ofNat x.den) y.num (Int.ofNat y.den) z.num (Int.ofNat z.den)]
  have hC0 : (0:Int) ≤ Int.ofNat z.den := int_zero_le_of_nonneg _ (Int.NonNeg.mk z.den)
  have hCC : (0:Int) ≤ Int.ofNat z.den * Int.ofNat z.den :=
    int_mul_nonneg_nonneg _ _ hC0 hC0
  have hmain := int_nonneg_mul_le (Int.ofNat z.den * Int.ofNat z.den) _ _ hCC hxy
  exact int_add_le_add_clean hmain (int_le_refl_clean (z.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat y.den)))

def QInvPos (d : QFrac) (hdabs : 0 < d.num.natAbs) (_hdpos : 0 < d.num) : QFrac :=
  ⟨Int.ofNat d.den, d.num.natAbs, hdabs⟩

theorem qdivpos_eq_mul_inv (x d : QFrac) (hdabs : 0 < d.num.natAbs) (hdpos : 0 < d.num) :
    QDivPos x d hdabs hdpos = QMul x (QInvPos d hdabs hdpos) := rfl

theorem cubicOp_diff_factor (c D u v : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num) :
    QEq (QSub (T c D u a b) (T c D v a b))
      (QMul (QSub u v)
        (QDivPos (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v)) D a b)) := by
  unfold T
  rw [qdivpos_eq_mul_inv (QAdd (QCube u) c) D a b,
    qdivpos_eq_mul_inv (QAdd (QCube v) c) D a b,
    qdivpos_eq_mul_inv (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v)) D a b,
    qcube_eq_mul u, qcube_eq_mul v]
  let r := QInvPos D a b
  let env : Nat → QFrac := fun n => match n with | 0 => u | 1 => v | 2 => c | _ => r
  change QEq
    (evalQX env (qxs
      (qxm (qxa (qxc (qxv 0)) (qxv 2)) (qxv 3))
      (qxm (qxa (qxc (qxv 1)) (qxv 2)) (qxv 3))))
    (evalQX env (qxm (qxs (qxv 0) (qxv 1))
      (qxm (qxa (qxa (qxm (qxv 0) (qxv 0)) (qxm (qxv 0) (qxv 1))) (qxm (qxv 1) (qxv 1))) (qxv 3))))
  exact qexpr_eq_of_norms env _ _ rfl

def iterateQ (F : QFrac → QFrac) (x0 : QFrac) : Nat → QFrac
  | 0 => x0
  | k+1 => F (iterateQ F x0 k)

def perturbedOrbit (F : QFrac → QFrac) (δ : Nat → QFrac) (x0 : QFrac) : Nat → QFrac
  | 0 => x0
  | k+1 => QAdd (F (perturbedOrbit F δ x0 k)) (δ k)

theorem qeq_neg_congr (x x' : QFrac) (hx : QEq x x') :
    QEq (QNeg x) (QNeg x') := by
  unfold QEq at hx ⊢
  unfold QNeg
  change (-x.num) * Int.ofNat x'.den = (-x'.num) * Int.ofNat x.den
  rw [int_neg_mul_clean, int_neg_mul_clean]
  exact congrArg (fun z => -z) hx

theorem qeq_sub_congr (x x' y y' : QFrac) (hx : QEq x x') (hy : QEq y y') :
    QEq (QSub x y) (QSub x' y') := by
  unfold QSub
  exact qeq_add_congr x x' (QNeg y) (QNeg y') hx (qeq_neg_congr y y' hy)

theorem qsub_zero (x : QFrac) : QSub x qZero = x := by
  apply qfrac_eq
  · unfold QSub QNeg QAdd qZero qOfNats
    change x.num * Int.ofNat 1 + Int.ofNat 0 * Int.ofNat x.den = x.num
    rw [int_mul_ofNat_one, int_ofNat_zero_mul, int_add_zero_clean]
  · unfold QSub QNeg QAdd qZero qOfNats
    change x.den * 1 = x.den
    exact Nat.mul_one x.den

theorem qmul_zero_qeq (x : QFrac) : QEq (QMul x qZero) qZero := by
  let env : Nat → QFrac := fun _ => x
  change QEq (evalQX env (qxm (qxv 0) QXExpr.zero)) (evalQX env QXExpr.zero)
  exact qexpr_eq_of_norms env _ _ rfl

theorem qmul_zero_left_qeq (x : QFrac) : QEq (QMul qZero x) qZero := by
  rw [qmul_comm]
  exact qmul_zero_qeq x

theorem qadd_le_left (z x y : QFrac) (hxy : QLe x y) :
    QLe (QAdd z x) (QAdd z y) := by
  rw [qadd_comm z x, qadd_comm z y]
  exact qadd_le_right z x y hxy

theorem qadd_le_add (x y z w : QFrac) (hxy : QLe x y) (hzw : QLe z w) :
    QLe (QAdd x z) (QAdd y w) := by
  exact qle_trans (QAdd x z) (QAdd y z) (QAdd y w)
    (qadd_le_right z x y hxy) (qadd_le_left y z w hzw)

theorem qmul_nonneg_mono_right (z x y : QFrac) (hz : QLe qZero z) (hxy : QLe x y) :
    QLe (QMul x z) (QMul y z) := by
  rw [qmul_comm x z, qmul_comm y z]
  exact qmul_nonneg_mono z x y hz hxy

theorem qmul_nonneg (x y : QFrac) (hx : QLe qZero x) (hy : QLe qZero y) :
    QLe qZero (QMul x y) := by
  have h := qmul_nonneg_mono x qZero y hx hy
  exact qle_congr (QMul x qZero) qZero (QMul x y) (QMul x y)
    (qmul_zero_qeq x) (qeq_refl _) h

theorem qmul_le_mul_nonneg (a b c d : QFrac)
    (ha : QLe qZero a) (hab : QLe a b) (hc : QLe qZero c) (hcd : QLe c d) :
    QLe (QMul a c) (QMul b d) := by
  have hb : QLe qZero b := qle_trans qZero a b ha hab
  exact qle_trans (QMul a c) (QMul b c) (QMul b d)
    (qmul_nonneg_mono_right c a b hc hab)
    (qmul_nonneg_mono b c d hb hcd)

theorem subNN_add_left_cancel : ∀ (p k:Nat), Int.subNatNat (p+k) p = Int.ofNat k
  | 0,k => by
      rw [Nat.zero_add]
      exact subNN_zero_right k
  | p+1,k => by
      rw [Nat.succ_add, shiftNN (p+k) p]
      exact subNN_add_left_cancel p k

theorem int_ofNat_le_ofNat_clean {a b:Nat} (h:a≤b) : Int.ofNat a ≤ Int.ofNat b := by
  rcases Nat.le.dest h with ⟨k,hk⟩
  rw [← hk]
  change (Int.ofNat (a+k) - Int.ofNat a).NonNeg
  cases a with
  | zero =>
      change (Int.ofNat (0+k) + -Int.ofNat 0).NonNeg
      rw [Nat.zero_add]
      change (Int.ofNat k + 0).NonNeg
      change (Int.ofNat k).NonNeg
      exact Int.NonNeg.mk k
  | succ a0 =>
      change (Int.ofNat ((a0+1)+k) + Int.negSucc a0).NonNeg
      change (Int.subNatNat ((a0+1)+k) (a0+1)).NonNeg
      rw [subNN_add_left_cancel (a0+1) k]
      exact Int.NonNeg.mk k

theorem int_natAbs_neg_clean (z : Int) : (-z).natAbs = z.natAbs := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem int_natAbs_mul_clean (a b : Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat p =>
    cases b with
    | ofNat q => rfl
    | negSucc q =>
      have h : Int.ofNat p * Int.negSucc q = -Int.ofNat (p*(q+1)) := rfl
      rw [h, int_natAbs_neg_clean]
      rfl
  | negSucc p =>
    cases b with
    | ofNat q =>
      have h : Int.negSucc p * Int.ofNat q = -Int.ofNat ((p+1)*q) := rfl
      rw [h, int_natAbs_neg_clean]
      rfl
    | negSucc q =>
      have h : Int.negSucc p * Int.negSucc q = Int.ofNat ((p+1)*(q+1)) := rfl
      rw [h]
      change (p+1)*(q+1) = (p+1)*(q+1)
      rfl

theorem qabs_mul (x y : QFrac) : QEq (QAbs (QMul x y)) (QMul (QAbs x) (QAbs y)) := by
  unfold QEq QAbs QMul
  change Int.ofNat ((x.num*y.num).natAbs) * Int.ofNat (x.den*y.den) =
    (Int.ofNat x.num.natAbs*Int.ofNat y.num.natAbs) * Int.ofNat (x.den*y.den)
  rw [int_natAbs_mul_clean]
  rfl

theorem natAbs_subNN_le_add : ∀ (p n:Nat), (Int.subNatNat p n).natAbs ≤ p+n
  | p,0 => by
      rw [subNN_zero_right p, Nat.add_zero]
      exact Nat.le_refl p
  | 0,n+1 => by
      change (Int.negSucc n).natAbs ≤ 0+(n+1)
      rw [Nat.zero_add]
      exact Nat.le_refl (n+1)
  | p+1,n+1 => by
      rw [shiftNN p n]
      have ih := natAbs_subNN_le_add p n
      have hstep : p+n ≤ (p+1)+(n+1) := by
        rw [Nat.add_succ, Nat.succ_add]
        exact Nat.le_trans (Nat.le_add_right (p+n) 1) (Nat.le_add_right (p+n+1) 1)
      exact Nat.le_trans ih hstep

def zabsI (z:Int) : Int := Int.ofNat z.natAbs

theorem int_abs_add_le_clean (a b:Int) : zabsI (a+b) ≤ zabsI a+zabsI b := by
  cases a with
  | ofNat p =>
    cases b with
    | ofNat q =>
      change Int.ofNat (p+q) ≤ Int.ofNat (p+q)
      exact int_le_refl_clean _
    | negSucc q =>
      change Int.ofNat (Int.subNatNat p (q+1)).natAbs ≤ Int.ofNat (p+(q+1))
      exact int_ofNat_le_ofNat_clean (natAbs_subNN_le_add p (q+1))
  | negSucc p =>
    cases b with
    | ofNat q =>
      change Int.ofNat (Int.subNatNat q (p+1)).natAbs ≤ Int.ofNat ((p+1)+q)
      have h := int_ofNat_le_ofNat_clean (natAbs_subNN_le_add q (p+1))
      have hs : q+(p+1) = (p+1)+q := Nat.add_comm q (p+1)
      have htarget : Int.ofNat (Int.subNatNat q (p+1)).natAbs ≤ Int.ofNat ((p+1)+q) := by
        rw [← hs]
        exact h
      exact htarget
    | negSucc q =>
      have hs : Int.negSucc p + Int.negSucc q = Int.negSucc (p+q).succ := rfl
      rw [hs]
      change Int.ofNat ((p+q).succ+1) ≤ Int.ofNat ((p+1)+(q+1))
      have hn : (p+q).succ+1 = (p+1)+(q+1) := by
        change (p+q+1)+1 = (p+1)+(q+1)
        rw [Nat.add_assoc (p+q) 1 1]
        exact Nat.add_add_add_comm p q 1 1
      rw [hn]
      exact int_le_refl_clean _

theorem qabs_triangle (x y : QFrac) : QLe (QAbs (QAdd x y)) (QAdd (QAbs x) (QAbs y)) := by
  unfold QLe QAbs QAdd
  change Int.ofNat (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den).natAbs *
      (Int.ofNat x.den * Int.ofNat y.den) ≤
    (Int.ofNat x.num.natAbs * Int.ofNat y.den +
      Int.ofNat y.num.natAbs * Int.ofNat x.den) *
      (Int.ofNat x.den * Int.ofNat y.den)
  have hcore := int_abs_add_le_clean (x.num*Int.ofNat y.den) (y.num*Int.ofNat x.den)
  unfold zabsI at hcore
  rw [int_natAbs_mul_clean, int_natAbs_mul_clean] at hcore
  have hdennonneg : (0:Int) ≤ Int.ofNat x.den * Int.ofNat y.den :=
    int_mul_nonneg_nonneg _ _ (int_zero_le_of_nonneg _ (Int.NonNeg.mk x.den))
      (int_zero_le_of_nonneg _ (Int.NonNeg.mk y.den))
  have hscaled := int_nonneg_mul_le (Int.ofNat x.den * Int.ofNat y.den) _ _ hdennonneg hcore
  rw [int_mul_comm_clean (Int.ofNat x.den * Int.ofNat y.den)
      (Int.ofNat (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den).natAbs),
    int_mul_comm_clean (Int.ofNat x.den * Int.ofNat y.den)
      (Int.ofNat (x.num.natAbs * (Int.ofNat y.den).natAbs) + Int.ofNat (y.num.natAbs * (Int.ofNat x.den).natAbs))] at hscaled
  exact hscaled

theorem int_not_nonneg_negSucc (n : Nat) (h : (0:Int) ≤ Int.negSucc n) : False := by
  change (Int.negSucc n - 0).NonNeg at h
  change (Int.negSucc n).NonNeg at h
  cases h

theorem qabs_nonneg (x : QFrac) : QLe qZero (QAbs x) := by
  apply (qzero_le_iff_num_nonneg (QAbs x)).mpr
  unfold QAbs
  exact int_zero_le_of_nonneg _ (Int.NonNeg.mk x.num.natAbs)

theorem qabs_of_nonneg (x : QFrac) (h : QLe qZero x) : QAbs x = x := by
  cases x with
  | mk num den hp =>
    cases num with
    | ofNat n => rfl
    | negSucc n =>
      have hz : (0:Int)≤Int.negSucc n := (qzero_le_iff_num_nonneg ⟨Int.negSucc n,den,hp⟩).mp h
      exact False.elim (int_not_nonneg_negSucc n hz)

theorem qabs_neg (x : QFrac) : QAbs (QNeg x) = QAbs x := by
  apply qfrac_eq
  · unfold QAbs QNeg
    change Int.ofNat ((-x.num).natAbs) = Int.ofNat x.num.natAbs
    rw [int_natAbs_neg_clean]
  · rfl

theorem qabs_congr (x y : QFrac) (h : QEq x y) : QEq (QAbs x) (QAbs y) := by
  unfold QEq at h ⊢
  unfold QAbs
  have hnat := congrArg Int.natAbs h
  rw [int_natAbs_mul_clean, int_natAbs_mul_clean] at hnat
  change Int.ofNat (x.num.natAbs * y.den) = Int.ofNat (y.num.natAbs * x.den)
  exact congrArg Int.ofNat hnat

theorem qeq_zero_mul_right (x : QFrac) : QEq qZero (QMul x qZero) :=
  qeq_symm _ _ (qmul_zero_qeq x)

theorem qsub_self_qeq (x : QFrac) : QEq (QSub x x) qZero := by
  let env : Nat → QFrac := fun _ => x
  change QEq (evalQX env (qxs (qxv 0) (qxv 0))) (evalQX env QXExpr.zero)
  exact qexpr_eq_of_norms env _ _ rfl

theorem qsub_add_move_qeq (a b c : QFrac) :
    QEq (QSub c a) (QAdd (QSub c b) (QSub b a)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => a | 1 => b | _ => c
  change QEq (evalQX env (qxs (qxv 2) (qxv 0)))
    (evalQX env (qxa (qxs (qxv 2) (qxv 1)) (qxs (qxv 1) (qxv 0))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qadd_sub_assoc_qeq (a b c : QFrac) :
    QEq (QSub (QAdd a b) c) (QAdd (QSub a c) b) := by
  let env : Nat → QFrac := fun n => match n with | 0 => a | 1 => b | _ => c
  change QEq (evalQX env (qxs (qxa (qxv 0) (qxv 1)) (qxv 2)))
    (evalQX env (qxa (qxs (qxv 0) (qxv 2)) (qxv 1)))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qsub_distrib_mul_qeq (r a b : QFrac) :
    QEq (QMul r (QSub a b)) (QSub (QMul r a) (QMul r b)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => a | _ => b
  change QEq (evalQX env (qxm (qxv 0) (qxs (qxv 1) (qxv 2))))
    (evalQX env (qxs (qxm (qxv 0) (qxv 1)) (qxm (qxv 0) (qxv 2))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qmul_add_distrib_qeq (r a b : QFrac) :
    QEq (QMul r (QAdd a b)) (QAdd (QMul r a) (QMul r b)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => a | _ => b
  change QEq (evalQX env (qxm (qxv 0) (qxa (qxv 1) (qxv 2))))
    (evalQX env (qxa (qxm (qxv 0) (qxv 1)) (qxm (qxv 0) (qxv 2))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qmul_assoc_qeq (a b c : QFrac) :
    QEq (QMul (QMul a b) c) (QMul a (QMul b c)) := by
  rw [qmul_assoc]
  exact qeq_refl _

theorem qmul_comm_qeq (a b : QFrac) : QEq (QMul a b) (QMul b a) := by
  rw [qmul_comm]
  exact qeq_refl _

theorem qadd_comm_qeq (a b : QFrac) : QEq (QAdd a b) (QAdd b a) := by
  rw [qadd_comm]
  exact qeq_refl _

theorem qmul_one_qeq (x : QFrac) : QEq (QMul x qOne) x := by
  rw [qmul_one]
  exact qeq_refl _

theorem qone_mul_qeq (x : QFrac) : QEq (QMul qOne x) x := by
  rw [qmul_one_left]
  exact qeq_refl _

theorem qadd_zero_qeq (x : QFrac) : QEq (QAdd x qZero) x := by
  rw [qadd_zero]
  exact qeq_refl _

theorem qzero_add_qeq (x : QFrac) : QEq (QAdd qZero x) x := by
  rw [qadd_zero_left]
  exact qeq_refl _

theorem qpow_zero (x : QFrac) : QPow x 0 = qOne := rfl

theorem qpow_succ (x : QFrac) (n : Nat) :
    QPow x (n+1) = QMul (QPow x n) x := rfl

theorem int_pow_succ_nonneg (z : Int) (n : Nat) (hz : (0:Int) ≤ z) :
    z ^ (n+1) = z^n * z := by
  cases z with
  | ofNat m =>
      exact congrArg Int.ofNat (Nat.pow_succ m n)
  | negSucc m =>
      exact False.elim (int_not_nonneg_negSucc m hz)

theorem qpow_succ_nonneg (x : QFrac) (n : Nat) (_hx : QLe qZero x) :
    QPow x (n+1) = QMul (QPow x n) x := rfl

theorem qpow_nonneg (x : QFrac) (n : Nat) (hx : QLe qZero x) :
    QLe qZero (QPow x n) := by
  induction n with
  | zero =>
      rw [qpow_zero]
      unfold QLe qZero qOne qOfNats
      change (0:Int) * Int.ofNat 1 ≤ Int.ofNat 1 * Int.ofNat 1
      rw [int_zero_mul_clean]
      exact int_zero_le_of_nonneg _ (Int.NonNeg.mk 1)
  | succ n ih =>
      rw [qpow_succ_nonneg x n hx]
      exact qmul_nonneg _ _ ih hx

theorem qpow_monotone_nonneg (x y : QFrac) (hx : QLe qZero x) (hxy : QLe x y) :
    ∀ n : Nat, QLe (QPow x n) (QPow y n)
  | 0 => by
      rw [qpow_zero x, qpow_zero y]
      exact qle_refl qOne
  | n+1 => by
      have hy : QLe qZero y := qle_trans qZero x y hx hxy
      rw [qpow_succ_nonneg x n hx, qpow_succ_nonneg y n hy]
      have hxp : QLe qZero (QPow x n) := qpow_nonneg x n hx
      exact qmul_le_mul_nonneg _ _ _ _ hxp (qpow_monotone_nonneg x y hx hxy n) hx hxy

theorem int_mul_self_nonneg (z : Int) : (0:Int) ≤ z*z := by
  cases z with
  | ofNat n =>
      exact int_zero_le_of_nonneg _ (Int.NonNeg.mk (n*n))
  | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n+1)*(n+1)) := rfl
      rw [h]
      exact int_zero_le_of_nonneg _ (Int.NonNeg.mk ((n+1)*(n+1)))

theorem qsquare_nonneg (x : QFrac) : QLe qZero (QMul x x) := by
  apply (qzero_le_iff_num_nonneg (QMul x x)).mpr
  unfold QMul
  exact int_mul_self_nonneg x.num

theorem qinvpos_nonneg (d : QFrac) (hdabs : 0 < d.num.natAbs) (hdpos : 0 < d.num) :
    QLe qZero (QInvPos d hdabs hdpos) := by
  apply (qzero_le_iff_num_nonneg _).mpr
  unfold QInvPos
  exact int_zero_le_of_nonneg _ (Int.NonNeg.mk d.den)

theorem qdivpos_nonneg (x d : QFrac) (hdabs : 0 < d.num.natAbs) (hdpos : 0 < d.num)
    (hx : QLe qZero x) : QLe qZero (QDivPos x d hdabs hdpos) := by
  rw [qdivpos_eq_mul_inv]
  exact qmul_nonneg _ _ hx (qinvpos_nonneg d hdabs hdpos)

theorem qdivpos_mono (x y d : QFrac) (hdabs : 0 < d.num.natAbs) (hdpos : 0 < d.num)
    (hxy : QLe x y) : QLe (QDivPos x d hdabs hdpos) (QDivPos y d hdabs hdpos) := by
  rw [qdivpos_eq_mul_inv x d hdabs hdpos, qdivpos_eq_mul_inv y d hdabs hdpos]
  exact qmul_nonneg_mono_right _ _ _ (qinvpos_nonneg d hdabs hdpos) hxy

theorem cubicOp_monotone (c D u v : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hu : QLe qZero u) (huv : QLe u v) :
    QLe (T c D u a b) (T c D v a b) := by
  unfold T
  apply qdivpos_mono _ _ D a b
  apply qadd_le_right c
  exact qpow_monotone_nonneg u v hu huv 3

theorem cubicOp_self_map (c D B x : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B)
    (hxI : QLe qZero x ∧ QLe x B) :
    QLe qZero (T c D x a b) ∧ QLe (T c D x a b) B := by
  constructor
  · unfold T
    apply qdivpos_nonneg _ D a b
    have hcube : QLe qZero (QCube x) := qpow_nonneg x 3 hxI.1
    have hzc : QLe (QAdd qZero qZero) (QAdd (QCube x) c) :=
      qadd_le_add _ _ _ _ hcube hc
    rw [qadd_zero qZero] at hzc
    exact hzc
  · exact qle_trans _ (T c D B a b) _
      (cubicOp_monotone c D x B a b hxI.1 hxI.2) hBmap

theorem cubicOp_iter_invariant (c D B : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B) :
    ∀ k : Nat,
      QLe qZero (orbit c D a b k) ∧ QLe (orbit c D a b k) B ∧
      QLe (orbit c D a b k) (orbit c D a b (k+1)) ∧
      QLe (orbit c D a b (k+1)) B
  | 0 => by
      have h0 : QLe qZero qZero := qle_refl qZero
      have hmap0 := cubicOp_self_map c D B qZero a b hc hBmap ⟨h0,hB⟩
      have h01 : QLe qZero (orbit c D a b 1) := hmap0.1
      have h1B : QLe (orbit c D a b 1) B := hmap0.2
      exact ⟨h0,hB,h01,h1B⟩
  | k+1 => by
      have ih := cubicOp_iter_invariant c D B a b hB hc hBmap k
      have hmapk := cubicOp_self_map c D B (orbit c D a b k) a b hc hBmap ⟨ih.1,ih.2.1⟩
      have lower1 : QLe qZero (orbit c D a b (k+1)) := hmapk.1
      have upper1 : QLe (orbit c D a b (k+1)) B := hmapk.2
      have inc12 : QLe (orbit c D a b (k+1)) (orbit c D a b ((k+1)+1)) :=
        cubicOp_monotone c D (orbit c D a b k) (orbit c D a b (k+1)) a b ih.1 ih.2.2.1
      have hmapnext := cubicOp_self_map c D B (orbit c D a b (k+1)) a b hc hBmap ⟨lower1,upper1⟩
      exact ⟨lower1,upper1,inc12,hmapnext.2⟩

theorem cubicOp_iter_monotone (c D B : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B) (k : Nat) :
    QLe (orbit c D a b k) (orbit c D a b (k+1)) ∧ QLe (orbit c D a b (k+1)) B := by
  have h := cubicOp_iter_invariant c D B a b hB hc hBmap k
  exact ⟨h.2.2.1,h.2.2.2⟩

theorem qadd_nonneg (x y : QFrac) (hx : QLe qZero x) (hy : QLe qZero y) :
    QLe qZero (QAdd x y) := by
  have h := qadd_le_add qZero x qZero y hx hy
  rw [qadd_zero qZero] at h
  exact h

theorem qthree_eq_ones : QEq qThree (QAdd qOne (QAdd qOne qOne)) := by
  unfold QEq qThree qOne qOfNats QAdd
  decide

theorem qsum_three_squares_qeq (B : QFrac) :
    QEq (QAdd (QAdd (QMul B B) (QMul B B)) (QMul B B))
      (QMul qThree (QMul B B)) := by
  apply qeq_trans _ (QMul (QAdd qOne (QAdd qOne qOne)) (QMul B B)) _
  · let env : Nat → QFrac := fun _ => B
    change QEq
      (evalQX env (qxa (qxa (qxm (qxv 0) (qxv 0)) (qxm (qxv 0) (qxv 0))) (qxm (qxv 0) (qxv 0))))
      (evalQX env (qxm (qxa QXExpr.one (qxa QXExpr.one QXExpr.one)) (qxm (qxv 0) (qxv 0))))
    exact qexpr_eq_of_norms env _ _ rfl
  · exact qeq_mul_congr _ _ _ _ (qeq_symm _ _ qthree_eq_ones) (qeq_refl _)

theorem qsecant_nonneg (u v : QFrac) (hu : QLe qZero u) (hv : QLe qZero v) :
    QLe qZero (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v)) := by
  exact qadd_nonneg _ _
    (qadd_nonneg _ _ (qmul_nonneg _ _ hu hu) (qmul_nonneg _ _ hu hv))
    (qmul_nonneg _ _ hv hv)

theorem qsecant_le_three_squares (u v B : QFrac)
    (hu : QLe qZero u) (huB : QLe u B) (hv : QLe qZero v) (hvB : QLe v B) :
    QLe (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v))
      (QMul qThree (QMul B B)) := by
  have hB : QLe qZero B := qle_trans qZero u B hu huB
  have huu : QLe (QMul u u) (QMul B B) := qmul_le_mul_nonneg _ _ _ _ hu huB hu huB
  have huv : QLe (QMul u v) (QMul B B) := qmul_le_mul_nonneg _ _ _ _ hu huB hv hvB
  have hvv : QLe (QMul v v) (QMul B B) := qmul_le_mul_nonneg _ _ _ _ hv hvB hv hvB
  have hsum1 : QLe (QAdd (QMul u u) (QMul u v)) (QAdd (QMul B B) (QMul B B)) :=
    qadd_le_add _ _ _ _ huu huv
  have hsum : QLe (QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v))
      (QAdd (QAdd (QMul B B) (QMul B B)) (QMul B B)) :=
    qadd_le_add _ _ _ _ hsum1 hvv
  exact qle_congr _ _ _ _ (qeq_refl _) (qsum_three_squares_qeq B) hsum

theorem qabs_divpos_of_nonneg (x d : QFrac) (hdabs : 0 < d.num.natAbs) (hdpos : 0 < d.num)
    (hx : QLe qZero x) : QAbs (QDivPos x d hdabs hdpos) = QDivPos x d hdabs hdpos :=
  qabs_of_nonneg _ (qdivpos_nonneg x d hdabs hdpos hx)

theorem cubicOp_contraction (c D B u v : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (huI : QLe qZero u ∧ QLe u B) (hvI : QLe qZero v ∧ QLe v B) :
    QLe (QAbs (QSub (T c D u a b) (T c D v a b)))
      (QMul (rho D B a b) (QAbs (QSub u v))) := by
  let S : QFrac := QAdd (QAdd (QMul u u) (QMul u v)) (QMul v v)
  let A : QFrac := QDivPos S D a b
  have hfactor : QEq (QSub (T c D u a b) (T c D v a b)) (QMul (QSub u v) A) :=
    cubicOp_diff_factor c D u v a b
  have hSnonneg : QLe qZero S := qsecant_nonneg u v huI.1 hvI.1
  have hAnonneg : QLe qZero A := qdivpos_nonneg S D a b hSnonneg
  have habsA : QAbs A = A := qabs_of_nonneg A hAnonneg
  have habsprod0 : QEq (QAbs (QMul (QSub u v) A)) (QMul (QAbs (QSub u v)) (QAbs A)) :=
    qabs_mul (QSub u v) A
  have habsprod : QEq (QAbs (QMul (QSub u v) A)) (QMul (QAbs (QSub u v)) A) := by
    exact qeq_trans _ _ _ habsprod0
      (qeq_mul_congr _ _ _ _ (qeq_refl _) (by rw [habsA]; exact qeq_refl A))
  have habsdiff : QEq (QAbs (QSub (T c D u a b) (T c D v a b))) (QMul (QAbs (QSub u v)) A) :=
    qeq_trans _ _ _ (qabs_congr _ _ hfactor) habsprod
  have hSbound : QLe S (QMul qThree (QMul B B)) :=
    qsecant_le_three_squares u v B huI.1 huI.2 hvI.1 hvI.2
  have hAr : QLe A (rho D B a b) := by
    unfold rho A
    exact qdivpos_mono _ _ D a b hSbound
  have hmul : QLe (QMul (QAbs (QSub u v)) A) (QMul (QAbs (QSub u v)) (rho D B a b)) :=
    qmul_nonneg_mono _ _ _ (qabs_nonneg _) hAr
  have hcomm : QEq (QMul (QAbs (QSub u v)) (rho D B a b)) (QMul (rho D B a b) (QAbs (QSub u v))) :=
    qmul_comm_qeq _ _
  exact qle_congr _ _ _ _ (qeq_symm _ _ habsdiff) hcomm hmul


theorem geometric_identity_step_factor (r g : QFrac) :
    QEq (QMul (QSub qOne r) (QAdd qOne (QMul r g)))
      (QAdd (QSub qOne r) (QMul r (QMul (QSub qOne r) g))) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | _ => g
  change QEq
    (evalQX env (qxm (qxs QXExpr.one (qxv 0)) (qxa QXExpr.one (qxm (qxv 0) (qxv 1)))))
    (evalQX env (qxa (qxs QXExpr.one (qxv 0))
      (qxm (qxv 0) (qxm (qxs QXExpr.one (qxv 0)) (qxv 1)))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem geometric_identity_step_combine (r p : QFrac) :
    QEq (QAdd (QSub qOne r) (QMul r (QSub qOne p)))
      (QSub qOne (QMul p r)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | _ => p
  change QEq
    (evalQX env (qxa (qxs QXExpr.one (qxv 0)) (qxm (qxv 0) (qxs QXExpr.one (qxv 1)))))
    (evalQX env (qxs QXExpr.one (qxm (qxv 1) (qxv 0))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem geometric_sum_identity (r : QFrac) (m : Nat) :
    QEq (QMul (QSub qOne r) (geometricSum r m)) (QSub qOne (QPow r m)) := by
  induction m with
  | zero =>
      rw [geometricSum_zero, qpow_zero]
      let env : Nat → QFrac := fun _ => r
      change QEq (evalQX env (qxm (qxs QXExpr.one (qxv 0)) QXExpr.zero))
        (evalQX env (qxs QXExpr.one QXExpr.one))
      exact qexpr_eq_of_norms env _ _ rfl
  | succ m ih =>
      rw [geometricSum_succ, qpow_succ]
      have h1 : QEq (QMul (QSub qOne r) (QAdd qOne (QMul r (geometricSum r m))))
          (QAdd (QSub qOne r) (QMul r (QMul (QSub qOne r) (geometricSum r m)))) :=
        geometric_identity_step_factor r (geometricSum r m)
      have hsub : QEq (QMul r (QMul (QSub qOne r) (geometricSum r m)))
          (QMul r (QSub qOne (QPow r m))) :=
        qeq_mul_congr _ _ _ _ (qeq_refl _) ih
      have h2 : QEq (QAdd (QSub qOne r) (QMul r (QMul (QSub qOne r) (geometricSum r m))))
          (QAdd (QSub qOne r) (QMul r (QSub qOne (QPow r m)))) :=
        qeq_add_congr _ _ _ _ (qeq_refl _) hsub
      have h3 : QEq (QAdd (QSub qOne r) (QMul r (QSub qOne (QPow r m))))
          (QSub qOne (QMul (QPow r m) r)) :=
        geometric_identity_step_combine r (QPow r m)
      exact qeq_trans _ _ _ (qeq_trans _ _ _ h1 h2) h3


theorem qthree_nonneg : QLe qZero qThree := by
  unfold QLe qZero qThree qOfNats
  decide

theorem rho_nonneg (D B : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) : QLe qZero (rho D B a b) := by
  unfold rho
  apply qdivpos_nonneg _ D a b
  exact qmul_nonneg _ _ qthree_nonneg (qmul_nonneg _ _ hB hB)

theorem cubicOp_iterate_invariant (c D B x0 : QFrac) (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B)
    (hx0I : QLe qZero x0 ∧ QLe x0 B) :
    ∀ k : Nat, QLe qZero (iterateQ (fun x => T c D x a b) x0 k) ∧
      QLe (iterateQ (fun x => T c D x a b) x0 k) B
  | 0 => hx0I
  | k+1 => by
      have ih := cubicOp_iterate_invariant c D B x0 a b hc hBmap hx0I k
      exact cubicOp_self_map c D B (iterateQ (fun x => T c D x a b) x0 k) a b hc hBmap ih

theorem fixed_point_error_step (c D B x xstar : QFrac)
    (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hxI : QLe qZero x ∧ QLe x B)
    (hxstarI : QLe qZero xstar ∧ QLe xstar B)
    (hfixed : QEq (T c D xstar a b) xstar) :
    QLe (QAbs (QSub (T c D x a b) xstar))
      (QMul (rho D B a b) (QAbs (QSub x xstar))) := by
  have hc := cubicOp_contraction c D B x xstar a b hxI hxstarI
  have hsubeq : QEq (QSub (T c D x a b) (T c D xstar a b)) (QSub (T c D x a b) xstar) :=
    qeq_sub_congr _ _ _ _ (qeq_refl _) hfixed
  have habs : QEq (QAbs (QSub (T c D x a b) (T c D xstar a b)))
      (QAbs (QSub (T c D x a b) xstar)) := qabs_congr _ _ hsubeq
  exact qle_congr _ _ _ _ habs (qeq_refl _) hc

theorem qmul_pow_succ_rotate (r p e : QFrac) :
    QEq (QMul r (QMul p e)) (QMul (QMul p r) e) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => p | _ => e
  change QEq (evalQX env (qxm (qxv 0) (qxm (qxv 1) (qxv 2))))
    (evalQX env (qxm (qxm (qxv 1) (qxv 0)) (qxv 2)))
  exact qexpr_eq_of_norms env _ _ rfl

theorem fixed_point_error_iter (c D B x0 xstar : QFrac)
    (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B)
    (hx0I : QLe qZero x0 ∧ QLe x0 B)
    (hxstarI : QLe qZero xstar ∧ QLe xstar B)
    (hfixed : QEq (T c D xstar a b) xstar) (k : Nat) :
    QLe (QAbs (QSub (iterateQ (fun x => T c D x a b) x0 k) xstar))
      (QMul (QPow (rho D B a b) k) (QAbs (QSub x0 xstar))) := by
  induction k with
  | zero =>
      rw [qpow_zero, qmul_one_left]
      exact qle_refl _
  | succ k ih =>
      let F : QFrac → QFrac := fun x => T c D x a b
      have hxkI : QLe qZero (iterateQ F x0 k) ∧ QLe (iterateQ F x0 k) B :=
        cubicOp_iterate_invariant c D B x0 a b hc hBmap hx0I k
      have hstep : QLe (QAbs (QSub (iterateQ F x0 (k+1)) xstar))
          (QMul (rho D B a b) (QAbs (QSub (iterateQ F x0 k) xstar))) := by
        change QLe (QAbs (QSub (T c D (iterateQ F x0 k) a b) xstar))
          (QMul (rho D B a b) (QAbs (QSub (iterateQ F x0 k) xstar)))
        exact fixed_point_error_step c D B (iterateQ F x0 k) xstar a b hxkI hxstarI hfixed
      have hr : QLe qZero (rho D B a b) := rho_nonneg D B a b hB
      have hscaled : QLe (QMul (rho D B a b) (QAbs (QSub (iterateQ F x0 k) xstar)))
          (QMul (rho D B a b) (QMul (QPow (rho D B a b) k) (QAbs (QSub x0 xstar)))) :=
        qmul_nonneg_mono _ _ _ hr ih
      have hbound : QLe (QAbs (QSub (iterateQ F x0 (k+1)) xstar))
          (QMul (rho D B a b) (QMul (QPow (rho D B a b) k) (QAbs (QSub x0 xstar)))) :=
        qle_trans _ _ _ hstep hscaled
      have hrot : QEq (QMul (rho D B a b) (QMul (QPow (rho D B a b) k) (QAbs (QSub x0 xstar))))
          (QMul (QMul (QPow (rho D B a b) k) (rho D B a b)) (QAbs (QSub x0 xstar))) :=
        qmul_pow_succ_rotate _ _ _
      rw [← qpow_succ (rho D B a b) k] at hrot
      exact qle_congr _ _ _ _ (qeq_refl _) hrot hbound


theorem cauchy_step_bound (c D B : QFrac)
    (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B) (k : Nat) :
    QLe (QAbs (QSub (orbit c D a b (k+1)) (orbit c D a b k)))
      (QMul (QPow (rho D B a b) k)
        (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))) := by
  induction k with
  | zero =>
      rw [qpow_zero, qmul_one_left]
      exact qle_refl _
  | succ k ih =>
      have hkI : QLe qZero (orbit c D a b k) ∧ QLe (orbit c D a b k) B :=
        ⟨(cubicOp_iter_invariant c D B a b hB hc hBmap k).1,
         (cubicOp_iter_invariant c D B a b hB hc hBmap k).2.1⟩
      have hk1I : QLe qZero (orbit c D a b (k+1)) ∧ QLe (orbit c D a b (k+1)) B :=
        ⟨(cubicOp_iter_invariant c D B a b hB hc hBmap (k+1)).1,
         (cubicOp_iter_invariant c D B a b hB hc hBmap (k+1)).2.1⟩
      have hcontract : QLe (QAbs (QSub (orbit c D a b ((k+1)+1)) (orbit c D a b (k+1))))
          (QMul (rho D B a b) (QAbs (QSub (orbit c D a b (k+1)) (orbit c D a b k)))) := by
        change QLe (QAbs (QSub (T c D (orbit c D a b (k+1)) a b) (T c D (orbit c D a b k) a b)))
          (QMul (rho D B a b) (QAbs (QSub (orbit c D a b (k+1)) (orbit c D a b k))))
        exact cubicOp_contraction c D B (orbit c D a b (k+1)) (orbit c D a b k) a b hk1I hkI
      have hr : QLe qZero (rho D B a b) := rho_nonneg D B a b hB
      have hscaled := qmul_nonneg_mono _ _ _ hr ih
      have hbound := qle_trans _ _ _ hcontract hscaled
      have hrot : QEq (QMul (rho D B a b) (QMul (QPow (rho D B a b) k)
          (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))))
        (QMul (QMul (QPow (rho D B a b) k) (rho D B a b))
          (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))) :=
        qmul_pow_succ_rotate _ _ _
      rw [← qpow_succ (rho D B a b) k] at hrot
      exact qle_congr _ _ _ _ (qeq_refl _) hrot hbound


theorem qabs_zero : QAbs qZero = qZero := rfl

theorem qsub_add_cancel_qeq (x y : QFrac) :
    QEq (QAdd (QSub x y) y) x := by
  let env : Nat → QFrac := fun n => match n with | 0 => x | _ => y
  change QEq (evalQX env (qxa (qxs (qxv 0) (qxv 1)) (qxv 1))) (evalQX env (qxv 0))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qle_of_sub_nonneg (x y : QFrac) (h : QLe qZero (QSub x y)) : QLe y x := by
  have h1 := qadd_le_right y qZero (QSub x y) h
  rw [qadd_zero_left] at h1
  exact qle_congr _ _ _ _ (qeq_refl _) (qsub_add_cancel_qeq x y) h1

theorem qsub_nonneg_of_le (x y : QFrac) (h : QLe y x) : QLe qZero (QSub x y) := by
  have h1 : QLe (QSub y y) (QSub x y) := qadd_le_right (QNeg y) y x h
  exact qle_congr _ _ _ _ (qsub_self_qeq y) (qeq_refl _) h1

theorem qpow_one (n : Nat) : QPow qOne n = qOne := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change QMul (QPow qOne n) qOne = qOne
      rw [ih]
      exact qmul_one qOne

theorem qpow_le_one_nonneg (r : QFrac) (hr0 : QLe qZero r) (hr1 : QLe r qOne) (n : Nat) :
    QLe (QPow r n) qOne := by
  have h := qpow_monotone_nonneg r qOne hr0 hr1 n
  rw [qpow_one n] at h
  exact h

theorem qmul_le_one_right (q d : QFrac) (hd : QLe qZero d) (hq : QLe q qOne) :
    QLe (QMul q d) d := by
  have h := qmul_nonneg_mono_right d q qOne hd hq
  rw [qmul_one_left] at h
  exact h

theorem cauchy_geometric_factor_qeq (r g p d : QFrac) :
    QEq (QAdd (QMul g (QMul (QMul p r) d)) (QMul p d))
      (QMul (QAdd qOne (QMul r g)) (QMul p d)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => g | 2 => p | _ => d
  change QEq
    (evalQX env (qxa (qxm (qxv 1) (qxm (qxm (qxv 2) (qxv 0)) (qxv 3))) (qxm (qxv 2) (qxv 3))))
    (evalQX env (qxm (qxa QXExpr.one (qxm (qxv 0) (qxv 1))) (qxm (qxv 2) (qxv 3))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem qabs_sub_add_triangle (a b c : QFrac) :
    QLe (QAbs (QSub c a)) (QAdd (QAbs (QSub c b)) (QAbs (QSub b a))) := by
  have h := qabs_triangle (QSub c b) (QSub b a)
  have hm := qsub_add_move_qeq a b c
  have habs := qabs_congr _ _ hm
  exact qle_congr _ _ _ _ (qeq_symm _ _ habs) (qeq_refl _) h

theorem cauchy_range_unscaled (c D B : QFrac)
    (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B) :
    ∀ m k : Nat,
      QLe (QAbs (QSub (orbit c D a b (k+m)) (orbit c D a b k)))
        (QMul (geometricSum (rho D B a b) m)
          (QMul (QPow (rho D B a b) k)
            (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))))
  | 0,k => by
      rw [Nat.add_zero]
      have hsub : QEq (QSub (orbit c D a b k) (orbit c D a b k)) qZero :=
        qsub_self_qeq _
      have habs : QEq (QAbs (QSub (orbit c D a b k) (orbit c D a b k))) qZero := by
        exact qeq_trans _ _ _ (qabs_congr _ _ hsub) (by rw [qabs_zero]; exact qeq_refl _)
      rw [geometricSum_zero]
      have hrhs : QEq (QMul qZero (QMul (QPow (rho D B a b) k)
          (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0))))) qZero :=
        qmul_zero_left_qeq _
      exact qle_congr _ _ _ _ (qeq_symm _ _ habs) (qeq_symm _ _ hrhs) (qle_refl _)
  | m+1,k => by
      let r := rho D B a b
      let d := QAbs (QSub (orbit c D a b 1) (orbit c D a b 0))
      have hs : k+(m+1) = (k+1)+m := by
        rw [Nat.add_succ, Nat.succ_add]
      have htri : QLe (QAbs (QSub (orbit c D a b ((k+1)+m)) (orbit c D a b k)))
          (QAdd (QAbs (QSub (orbit c D a b ((k+1)+m)) (orbit c D a b (k+1))))
            (QAbs (QSub (orbit c D a b (k+1)) (orbit c D a b k)))) :=
        qabs_sub_add_triangle (orbit c D a b k) (orbit c D a b (k+1)) (orbit c D a b ((k+1)+m))
      rw [← hs] at htri
      have ih := cauchy_range_unscaled c D B a b hB hc hBmap m (k+1)
      rw [← hs] at ih
      have hstep := cauchy_step_bound c D B a b hB hc hBmap k
      have hsum := qadd_le_add _ _ _ _ ih hstep
      have hfactor : QEq
          (QAdd (QMul (geometricSum r m) (QMul (QPow r (k+1)) d)) (QMul (QPow r k) d))
          (QMul (geometricSum r (m+1)) (QMul (QPow r k) d)) := by
        rw [geometricSum_succ, qpow_succ r k]
        exact cauchy_geometric_factor_qeq r (geometricSum r m) (QPow r k) d
      have htrans := qle_trans _ _ _ htri hsum
      exact qle_congr _ _ _ _ (qeq_refl _) hfactor htrans


theorem qsub_le_self_of_nonneg (x p : QFrac) (hp : QLe qZero p) :
    QLe (QSub x p) x := by
  have h1 : QLe (QSub qZero p) (QSub p p) := qadd_le_right (QNeg p) qZero p hp
  unfold QSub at h1
  rw [qadd_zero_left] at h1
  have hzero : QEq (QAdd p (QNeg p)) qZero := qsub_self_qeq p
  have hneg : QLe (QNeg p) qZero :=
    qle_congr _ _ _ _ (qeq_refl _) hzero h1
  have h2 := qadd_le_left x (QNeg p) qZero hneg
  rw [qadd_zero] at h2
  exact h2

theorem qscaled_geometric_factor_qeq (r g d : QFrac) :
    QEq (QMul (QSub qOne r) (QMul g d))
      (QMul (QMul (QSub qOne r) g) d) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => g | _ => d
  change QEq
    (evalQX env (qxm (qxs QXExpr.one (qxv 0)) (qxm (qxv 1) (qxv 2))))
    (evalQX env (qxm (qxm (qxs QXExpr.one (qxv 0)) (qxv 1)) (qxv 2)))
  exact qexpr_eq_of_norms env _ _ rfl

theorem cauchy_range_bound (c D B : QFrac)
    (a : 0 < D.num.natAbs) (b : 0 < D.num)
    (hB : QLe qZero B) (hc : QLe qZero c) (hBmap : QLe (T c D B a b) B)
    (hr1 : QLe (rho D B a b) qOne) (k m : Nat) :
    QLe (QMul (QSub qOne (rho D B a b))
        (QAbs (QSub (orbit c D a b (k+m)) (orbit c D a b k))))
      (QMul (QPow (rho D B a b) k)
        (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))) := by
  let r := rho D B a b
  let g := geometricSum r m
  let d := QMul (QPow r k) (QAbs (QSub (orbit c D a b 1) (orbit c D a b 0)))
  have hr0 : QLe qZero r := rho_nonneg D B a b hB
  have h1r : QLe qZero (QSub qOne r) := qsub_nonneg_of_le qOne r hr1
  have hunscaled : QLe (QAbs (QSub (orbit c D a b (k+m)) (orbit c D a b k)))
      (QMul g d) := cauchy_range_unscaled c D B a b hB hc hBmap m k
  have hscaled : QLe (QMul (QSub qOne r) (QAbs (QSub (orbit c D a b (k+m)) (orbit c D a b k))))
      (QMul (QSub qOne r) (QMul g d)) :=
    qmul_nonneg_mono _ _ _ h1r hunscaled
  have hfac0 : QEq (QMul (QSub qOne r) (QMul g d)) (QMul (QMul (QSub qOne r) g) d) :=
    qscaled_geometric_factor_qeq r g d
  have hgeom : QEq (QMul (QSub qOne r) g) (QSub qOne (QPow r m)) :=
    geometric_sum_identity r m
  have hfac1 : QEq (QMul (QMul (QSub qOne r) g) d) (QMul (QSub qOne (QPow r m)) d) :=
    qeq_mul_congr _ _ _ _ hgeom (qeq_refl _)
  have hfac := qeq_trans _ _ _ hfac0 hfac1
  have hscaled2 : QLe (QMul (QSub qOne r) (QAbs (QSub (orbit c D a b (k+m)) (orbit c D a b k))))
      (QMul (QSub qOne (QPow r m)) d) :=
    qle_congr _ _ _ _ (qeq_refl _) hfac hscaled
  have hrm0 : QLe qZero (QPow r m) := qpow_nonneg r m hr0
  have hrm1 : QLe (QPow r m) qOne := qpow_le_one_nonneg r hr0 hr1 m
  have hq0 : QLe qZero (QSub qOne (QPow r m)) := qsub_nonneg_of_le qOne (QPow r m) hrm1
  have hq1 : QLe (QSub qOne (QPow r m)) qOne :=
    qsub_le_self_of_nonneg qOne (QPow r m) hrm0
  have hd0 : QLe qZero d :=
    qmul_nonneg _ _ (qpow_nonneg r k hr0) (qabs_nonneg _)
  have hdrop : QLe (QMul (QSub qOne (QPow r m)) d) d :=
    qmul_le_one_right _ d hd0 hq1
  exact qle_trans _ _ _ hscaled2 hdrop


theorem int_lt_imp_le_clean {a b : Int} (h : a < b) : a ≤ b := by
  change (b-a).NonNeg
  change (b-(a+1)).NonNeg at h
  have hm : b-a = (b-(a+1))+1 := by
    exact zlist_eq [a,b] (zs (zv 1) (zv 0))
      (za (zs (zv 1) (za (zv 0) (.const 1))) (.const 1)) rfl
  rw [hm]
  exact int_nonneg_add_aux h (Int.NonNeg.mk 1)

theorem qlt_imp_qle (x y : QFrac) (h : QLt x y) : QLe x y := by
  unfold QLt at h
  unfold QLe
  exact int_lt_imp_le_clean h

theorem qdiv4_mono (s t : QFrac) (hst : QLe s t) :
    QLe (QDivPos s qFour (by decide) (by decide)) (QDivPos t qFour (by decide) (by decide)) :=
  qdivpos_mono s t qFour (by decide) (by decide) hst

theorem tunit_mono_s (x s t : QFrac) (hst : QLe s t) :
    QLe (Tunit s x) (Tunit t x) := by
  unfold Tunit T
  apply qdivpos_mono _ _ qD3_4 (by decide) (by decide)
  exact qadd_le_left (QCube x) _ _ (qdiv4_mono s t hst)

theorem tunit_mono_x (s x y : QFrac) (hx : QLe qZero x) (hxy : QLe x y) :
    QLe (Tunit s x) (Tunit s y) := by
  unfold Tunit
  exact cubicOp_monotone _ qD3_4 x y (by decide) (by decide) hx hxy

theorem tunit_nonneg (s x : QFrac) (hs : QLe qZero s) (hx : QLe qZero x) :
    QLe qZero (Tunit s x) := by
  unfold Tunit T
  apply qdivpos_nonneg _ qD3_4 (by decide) (by decide)
  have hcube : QLe qZero (QCube x) := qpow_nonneg x 3 hx
  have hs4 : QLe qZero (QDivPos s qFour (by decide) (by decide)) :=
    qdivpos_nonneg s qFour (by decide) (by decide) hs
  exact qadd_nonneg _ _ hcube hs4

theorem fixed_point_sandwich_invariant (sl s sh B xstar : QFrac)
    (hsl0 : QLe qZero sl) (hsls : QLe sl s) (hssh : QLe s sh)
    (hxstarI : QLe qZero xstar ∧ QLe xstar B)
    (hfixed : QEq (Tunit s xstar) xstar) :
    ∀ k : Nat,
      QLe qZero (iterateQ (Tunit sl) qZero k) ∧
      QLe (iterateQ (Tunit sl) qZero k) xstar ∧
      QLe xstar (iterateQ (Tunit sh) B k)
  | 0 => by
      exact ⟨qle_refl qZero,hxstarI.1,hxstarI.2⟩
  | k+1 => by
      have ih := fixed_point_sandwich_invariant sl s sh B xstar hsl0 hsls hssh hxstarI hfixed k
      have hlow_nonneg : QLe qZero (iterateQ (Tunit sl) qZero (k+1)) :=
        tunit_nonneg sl _ hsl0 ih.1
      have hls : QLe (Tunit sl (iterateQ (Tunit sl) qZero k))
          (Tunit s (iterateQ (Tunit sl) qZero k)) :=
        tunit_mono_s _ _ _ hsls
      have hlx : QLe (Tunit s (iterateQ (Tunit sl) qZero k)) (Tunit s xstar) :=
        tunit_mono_x _ _ _ ih.1 ih.2.1
      have hlow : QLe (iterateQ (Tunit sl) qZero (k+1)) xstar := by
        have hpre := qle_trans _ _ _ hls hlx
        exact qle_trans _ _ _ hpre (qle_of_qeq _ _ hfixed)
      have hu_nonneg : QLe qZero (iterateQ (Tunit sh) B k) :=
        qle_trans _ _ _ hxstarI.1 ih.2.2
      have hus : QLe (Tunit s (iterateQ (Tunit sh) B k))
          (Tunit sh (iterateQ (Tunit sh) B k)) :=
        tunit_mono_s _ _ _ hssh
      have hux : QLe (Tunit s xstar) (Tunit s (iterateQ (Tunit sh) B k)) :=
        tunit_mono_x _ _ _ hxstarI.1 ih.2.2
      have hup : QLe xstar (iterateQ (Tunit sh) B (k+1)) := by
        have hstart : QLe xstar (Tunit s xstar) :=
          qle_of_qeq _ _ (qeq_symm _ _ hfixed)
        exact qle_trans _ _ _ hstart (qle_trans _ _ _ hux hus)
      exact ⟨hlow_nonneg,hlow,hup⟩

theorem fixed_point_sandwich_iter (sl s sh B xstar : QFrac)
    (hsl0 : QLe qZero sl) (hsls : QLe sl s) (hssh : QLe s sh)
    (hxstarI : QLe qZero xstar ∧ QLe xstar B)
    (hfixed : QEq (Tunit s xstar) xstar) (k : Nat) :
    QLe (iterateQ (Tunit sl) qZero k) xstar ∧
      QLe xstar (iterateQ (Tunit sh) B k) := by
  have h := fixed_point_sandwich_invariant sl s sh B xstar hsl0 hsls hssh hxstarI hfixed k
  exact ⟨h.2.1,h.2.2⟩


theorem fixed_point_sandwich_four (s xstar : QFrac)
    (hslow : QLe sinLowerWitness s) (hshigh : QLe s sinUpperWitness)
    (hxstarI : QLe trajI0.lo xstar ∧ QLe xstar trajI0.hi)
    (hfixed : QEq (Tunit s xstar) xstar) :
    QLe trajI4.lo xstar ∧ QLe xstar trajI4.hi := by
  have hsl0 : QLe qZero sinLowerWitness := by
    unfold QLe sinLowerWitness qZero qScale qOfNats
    decide
  have hxI0 : QLe qZero xstar ∧ QLe xstar qB1_50 := by
    exact ⟨by
      exact qle_trans _ _ _ (by
        unfold QLe trajI0 qZero qOfNats
        decide) hxstarI.1, hxstarI.2⟩
  have hsand := fixed_point_sandwich_iter sinLowerWitness s sinUpperWitness qB1_50 xstar
    hsl0 hslow hshigh hxI0 hfixed 4
  have hl1 : QLe trajI1.lo (iterateQ (Tunit sinLowerWitness) qZero 1) := by
    exact qlt_imp_qle _ _ trajectory_step0_lower
  have hl1nonneg : QLe qZero trajI1.lo := by
    unfold QLe qZero trajI1 qScale qOfNats
    decide
  have hl2raw : QLe trajI2.lo (Tunit sinLowerWitness trajI1.lo) :=
    qlt_imp_qle _ _ trajectory_step1_lower
  have hiter1nonneg : QLe qZero (iterateQ (Tunit sinLowerWitness) qZero 1) :=
    tunit_nonneg _ _ hsl0 (qle_refl qZero)
  have hl2step : QLe (Tunit sinLowerWitness trajI1.lo)
      (iterateQ (Tunit sinLowerWitness) qZero 2) := by
    change QLe (Tunit sinLowerWitness trajI1.lo)
      (Tunit sinLowerWitness (iterateQ (Tunit sinLowerWitness) qZero 1))
    exact tunit_mono_x _ _ _ hl1nonneg hl1
  have hl2 : QLe trajI2.lo (iterateQ (Tunit sinLowerWitness) qZero 2) :=
    qle_trans _ _ _ hl2raw hl2step
  have hl2nonneg : QLe qZero trajI2.lo := by
    unfold QLe qZero trajI2 qScale qOfNats
    decide
  have hiter2nonneg : QLe qZero (iterateQ (Tunit sinLowerWitness) qZero 2) :=
    qle_trans _ _ _ hl2nonneg hl2
  have hl3raw : QLe trajI3.lo (Tunit sinLowerWitness trajI2.lo) :=
    qlt_imp_qle _ _ trajectory_step2_lower
  have hl3step : QLe (Tunit sinLowerWitness trajI2.lo)
      (iterateQ (Tunit sinLowerWitness) qZero 3) := by
    change QLe (Tunit sinLowerWitness trajI2.lo)
      (Tunit sinLowerWitness (iterateQ (Tunit sinLowerWitness) qZero 2))
    exact tunit_mono_x _ _ _ hl2nonneg hl2
  have hl3 : QLe trajI3.lo (iterateQ (Tunit sinLowerWitness) qZero 3) :=
    qle_trans _ _ _ hl3raw hl3step
  have hl3nonneg : QLe qZero trajI3.lo := by
    unfold QLe qZero trajI3 qScale qOfNats
    decide
  have hl4raw : QLe trajI4.lo (Tunit sinLowerWitness trajI3.lo) :=
    qlt_imp_qle _ _ trajectory_step3_lower
  have hl4step : QLe (Tunit sinLowerWitness trajI3.lo)
      (iterateQ (Tunit sinLowerWitness) qZero 4) := by
    change QLe (Tunit sinLowerWitness trajI3.lo)
      (Tunit sinLowerWitness (iterateQ (Tunit sinLowerWitness) qZero 3))
    exact tunit_mono_x _ _ _ hl3nonneg hl3
  have hl4 : QLe trajI4.lo (iterateQ (Tunit sinLowerWitness) qZero 4) :=
    qle_trans _ _ _ hl4raw hl4step
  have hu1 : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 1) trajI1.hi := by
    exact qlt_imp_qle _ _ trajectory_step0_upper
  have hsh0 : QLe qZero sinUpperWitness := by
    unfold QLe sinUpperWitness qZero qScale qOfNats
    decide
  have hBupper0 : QLe qZero qB1_50 := by
    unfold QLe qB1_50 qZero qOfNats
    decide
  have hu1nonneg : QLe qZero (iterateQ (Tunit sinUpperWitness) qB1_50 1) :=
    tunit_nonneg _ _ hsh0 hBupper0
  have hu2raw : QLe (Tunit sinUpperWitness trajI1.hi) trajI2.hi :=
    qlt_imp_qle _ _ trajectory_step1_upper
  have hu2step : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 2)
      (Tunit sinUpperWitness trajI1.hi) := by
    change QLe (Tunit sinUpperWitness (iterateQ (Tunit sinUpperWitness) qB1_50 1))
      (Tunit sinUpperWitness trajI1.hi)
    exact tunit_mono_x _ _ _ hu1nonneg hu1
  have hu2 : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 2) trajI2.hi :=
    qle_trans _ _ _ hu2step hu2raw
  have hu2nonneg : QLe qZero (iterateQ (Tunit sinUpperWitness) qB1_50 2) :=
    tunit_nonneg _ _ hsh0 hu1nonneg
  have hu3raw : QLe (Tunit sinUpperWitness trajI2.hi) trajI3.hi :=
    qlt_imp_qle _ _ trajectory_step2_upper
  have hu3step : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 3)
      (Tunit sinUpperWitness trajI2.hi) := by
    change QLe (Tunit sinUpperWitness (iterateQ (Tunit sinUpperWitness) qB1_50 2))
      (Tunit sinUpperWitness trajI2.hi)
    exact tunit_mono_x _ _ _ hu2nonneg hu2
  have hu3 : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 3) trajI3.hi :=
    qle_trans _ _ _ hu3step hu3raw
  have hu3nonneg : QLe qZero (iterateQ (Tunit sinUpperWitness) qB1_50 3) :=
    tunit_nonneg _ _ hsh0 hu2nonneg
  have hu4raw : QLe (Tunit sinUpperWitness trajI3.hi) trajI4.hi :=
    qlt_imp_qle _ _ trajectory_step3_upper
  have hu4step : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 4)
      (Tunit sinUpperWitness trajI3.hi) := by
    change QLe (Tunit sinUpperWitness (iterateQ (Tunit sinUpperWitness) qB1_50 3))
      (Tunit sinUpperWitness trajI3.hi)
    exact tunit_mono_x _ _ _ hu3nonneg hu3
  have hu4 : QLe (iterateQ (Tunit sinUpperWitness) qB1_50 4) trajI4.hi :=
    qle_trans _ _ _ hu4step hu4raw
  constructor
  · exact qle_trans _ _ _ hl4 hsand.1
  · exact qle_trans _ _ _ hsand.2 hu4


theorem qpow_add_qeq (x : QFrac) (p q : Nat) :
    QEq (QPow x (p+q)) (QMul (QPow x p) (QPow x q)) := by
  induction q with
  | zero =>
      rw [Nat.add_zero, qpow_zero, qmul_one]
      exact qeq_refl _
  | succ q ih =>
      rw [Nat.add_succ, qpow_succ, qpow_succ]
      have h := qeq_mul_congr _ _ _ _ ih (qeq_refl x)
      rw [← qmul_assoc (QPow x p) (QPow x q) x]
      exact h

theorem qpow_mul_qeq (x : QFrac) (m n : Nat) :
    QEq (QPow x (m*n)) (QPow (QPow x m) n) := by
  induction n with
  | zero =>
      rw [Nat.mul_zero, qpow_zero, qpow_zero]
      exact qeq_refl _
  | succ n ih =>
      rw [Nat.mul_succ, qpow_succ]
      have hadd := qpow_add_qeq x (m*n) m
      have hprod := qeq_mul_congr _ _ _ _ ih (qeq_refl (QPow x m))
      exact qeq_trans _ _ _ hadd hprod

theorem sexagesimal_precision_all_k (k : Nat) :
    QLe (QPow qInv625 k) (QPow qInv60 k) ∧
      QLe (QPow qInv625 (2*k)) (QPow qInv60 (3*k)) := by
  have ha0 : QLe qZero qInv625 := by
    unfold QLe qZero qInv625 qOfNats
    decide
  have hb0 : QLe qZero qInv60 := by
    unfold QLe qZero qInv60 qOfNats
    decide
  have hab : QLe qInv625 qInv60 := qlt_imp_qle _ _ inv625_lt_inv60
  constructor
  · exact qpow_monotone_nonneg qInv625 qInv60 ha0 hab k
  · have hbase : QLe (QPow qInv625 2) (QPow qInv60 3) :=
      qlt_imp_qle _ _ inv625_sq_lt_inv60_cube
    have ha20 : QLe qZero (QPow qInv625 2) := qpow_nonneg _ _ ha0
    have hpow := qpow_monotone_nonneg (QPow qInv625 2) (QPow qInv60 3) ha20 hbase k
    have hleft := qpow_mul_qeq qInv625 2 k
    have hright := qpow_mul_qeq qInv60 3 k
    exact qle_congr _ _ _ _ (qeq_symm _ _ hleft) (qeq_symm _ _ hright) hpow

theorem decimal_precision_all_k (k : Nat) :
    QLe (QPow qInv625 k) (QPow qInv100 k) := by
  have ha0 : QLe qZero qInv625 := by
    unfold QLe qZero qInv625 qOfNats
    decide
  have hab : QLe qInv625 qInv100 := by
    unfold QLe qInv625 qInv100 qOfNats
    decide
  exact qpow_monotone_nonneg qInv625 qInv100 ha0 hab k


theorem telescopic_step_factor_qeq (r p e0 w eps : QFrac) :
    QEq (QAdd (QMul r (QAdd (QMul p e0) w)) eps)
      (QAdd (QMul (QMul p r) e0) (QAdd (QMul r w) eps)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => p | 2 => e0 | 3 => w | _ => eps
  change QEq
    (evalQX env (qxa (qxm (qxv 0) (qxa (qxm (qxv 1) (qxv 2)) (qxv 3))) (qxv 4)))
    (evalQX env (qxa (qxm (qxm (qxv 1) (qxv 0)) (qxv 2))
      (qxa (qxm (qxv 0) (qxv 3)) (qxv 4))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem telescopic_error_absorption_stageA
    (F : QFrac → QFrac) (δ eps : Nat → QFrac) (x0 xstar r : QFrac)
    (hr0 : QLe qZero r)
    (hfixed : QEq (F xstar) xstar)
    (hδ : ∀ j : Nat, QLe (QAbs (δ j)) (eps j))
    (hlip : ∀ j : Nat,
      QLe (QAbs (QSub (F (perturbedOrbit F δ x0 j)) (F xstar)))
        (QMul r (QAbs (QSub (perturbedOrbit F δ x0 j) xstar)))) :
    ∀ L : Nat,
      QLe (QAbs (QSub (perturbedOrbit F δ x0 L) xstar))
        (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
          (weightedDefectSum r eps L))
  | 0 => by
      rw [qpow_zero, weightedDefectSum_zero, qmul_one_left, qadd_zero]
      exact qle_refl _
  | L+1 => by
      have ih := telescopic_error_absorption_stageA F δ eps x0 xstar r hr0 hfixed hδ hlip L
      let x := perturbedOrbit F δ x0 L
      have hrearr0 : QEq (QSub (QAdd (F x) (δ L)) xstar)
          (QAdd (QSub (F x) xstar) (δ L)) :=
        qadd_sub_assoc_qeq (F x) (δ L) xstar
      have hfx : QEq (QSub (F x) xstar) (QSub (F x) (F xstar)) :=
        qeq_sub_congr _ _ _ _ (qeq_refl _) (qeq_symm _ _ hfixed)
      have hrearr1 : QEq (QAdd (QSub (F x) xstar) (δ L))
          (QAdd (QSub (F x) (F xstar)) (δ L)) :=
        qeq_add_congr _ _ _ _ hfx (qeq_refl _)
      have hrearr : QEq (QSub (perturbedOrbit F δ x0 (L+1)) xstar)
          (QAdd (QSub (F x) (F xstar)) (δ L)) := by
        change QEq (QSub (QAdd (F x) (δ L)) xstar)
          (QAdd (QSub (F x) (F xstar)) (δ L))
        exact qeq_trans _ _ _ hrearr0 hrearr1
      have htri0 := qabs_triangle (QSub (F x) (F xstar)) (δ L)
      have htri : QLe (QAbs (QSub (perturbedOrbit F δ x0 (L+1)) xstar))
          (QAdd (QAbs (QSub (F x) (F xstar))) (QAbs (δ L))) := by
        have habs := qabs_congr _ _ hrearr
        exact qle_congr _ _ _ _ (qeq_symm _ _ habs) (qeq_refl _) htri0
      have hparts : QLe (QAdd (QAbs (QSub (F x) (F xstar))) (QAbs (δ L)))
          (QAdd (QMul r (QAbs (QSub x xstar))) (eps L)) :=
        qadd_le_add _ _ _ _ (hlip L) (hδ L)
      have hscaled : QLe (QMul r (QAbs (QSub x xstar)))
          (QMul r (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
            (weightedDefectSum r eps L))) :=
        qmul_nonneg_mono _ _ _ hr0 ih
      have hsum : QLe (QAdd (QMul r (QAbs (QSub x xstar))) (eps L))
          (QAdd (QMul r (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
            (weightedDefectSum r eps L))) (eps L)) :=
        qadd_le_right (eps L) _ _ hscaled
      have hmain := qle_trans _ _ _ htri (qle_trans _ _ _ hparts hsum)
      have hfactor : QEq
          (QAdd (QMul r (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
            (weightedDefectSum r eps L))) (eps L))
          (QAdd (QMul (QPow r (L+1)) (QAbs (QSub x0 xstar)))
            (weightedDefectSum r eps (L+1))) := by
        rw [qpow_succ, weightedDefectSum_succ]
        exact telescopic_step_factor_qeq r (QPow r L) (QAbs (QSub x0 xstar))
          (weightedDefectSum r eps L) (eps L)
      exact qle_congr _ _ _ _ (qeq_refl _) hfactor hmain


theorem weighted_const_step_qeq (r g eps : QFrac) :
    QEq (QAdd (QMul r (QMul g eps)) eps)
      (QMul (QAdd qOne (QMul r g)) eps) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => g | _ => eps
  change QEq
    (evalQX env (qxa (qxm (qxv 0) (qxm (qxv 1) (qxv 2))) (qxv 2)))
    (evalQX env (qxm (qxa QXExpr.one (qxm (qxv 0) (qxv 1))) (qxv 2)))
  exact qexpr_eq_of_norms env _ _ rfl

theorem weightedDefectSum_constant_qeq (r eps : QFrac) :
    ∀ L : Nat, QEq (weightedDefectSum r (fun _ => eps) L)
      (QMul (geometricSum r L) eps)
  | 0 => by
      rw [weightedDefectSum_zero, geometricSum_zero]
      exact qeq_symm _ _ (qmul_zero_left_qeq eps)
  | L+1 => by
      have ih := weightedDefectSum_constant_qeq r eps L
      rw [weightedDefectSum_succ, geometricSum_succ]
      have hleft := qeq_add_congr _ _ _ _
        (qeq_mul_congr _ _ _ _ (qeq_refl r) ih) (qeq_refl eps)
      exact qeq_trans _ _ _ hleft (weighted_const_step_qeq r (geometricSum r L) eps)

theorem telescopic_stageB_distrib_qeq (r p e0 w : QFrac) :
    QEq (QMul (QSub qOne r) (QAdd (QMul p e0) w))
      (QAdd (QMul (QMul (QSub qOne r) p) e0)
        (QMul (QSub qOne r) w)) := by
  let env : Nat → QFrac := fun n => match n with | 0 => r | 1 => p | 2 => e0 | _ => w
  change QEq
    (evalQX env (qxm (qxs QXExpr.one (qxv 0)) (qxa (qxm (qxv 1) (qxv 2)) (qxv 3))))
    (evalQX env (qxa (qxm (qxm (qxs QXExpr.one (qxv 0)) (qxv 1)) (qxv 2))
      (qxm (qxs QXExpr.one (qxv 0)) (qxv 3))))
  exact qexpr_eq_of_norms env _ _ rfl

theorem telescopic_uniform_ceiling_stageB
    (F : QFrac → QFrac) (δ : Nat → QFrac) (x0 xstar r eps : QFrac)
    (hr0 : QLe qZero r) (hr1 : QLe r qOne) (heps0 : QLe qZero eps)
    (hfixed : QEq (F xstar) xstar)
    (hδ : ∀ j : Nat, QLe (QAbs (δ j)) eps)
    (hlip : ∀ j : Nat,
      QLe (QAbs (QSub (F (perturbedOrbit F δ x0 j)) (F xstar)))
        (QMul r (QAbs (QSub (perturbedOrbit F δ x0 j) xstar)))) (L : Nat) :
    QEq (QMul (QSub qOne r) (weightedDefectSum r (fun _ => eps) L))
        (QMul (QSub qOne (QPow r L)) eps) ∧
    QLe (QMul (QSub qOne r) (QAbs (QSub (perturbedOrbit F δ x0 L) xstar)))
      (QAdd (QMul (QMul (QSub qOne r) (QPow r L)) (QAbs (QSub x0 xstar))) eps) := by
  have hδfun : ∀ j : Nat, QLe (QAbs (δ j)) ((fun _ => eps) j) := fun j => hδ j
  have hA := telescopic_error_absorption_stageA F δ (fun _ => eps) x0 xstar r hr0 hfixed hδfun hlip L
  have hconst : QEq (weightedDefectSum r (fun _ => eps) L) (QMul (geometricSum r L) eps) :=
    weightedDefectSum_constant_qeq r eps L
  have hgeomscale : QEq (QMul (QSub qOne r) (QMul (geometricSum r L) eps))
      (QMul (QMul (QSub qOne r) (geometricSum r L)) eps) :=
    qscaled_geometric_factor_qeq r (geometricSum r L) eps
  have hgeomid : QEq (QMul (QSub qOne r) (geometricSum r L)) (QSub qOne (QPow r L)) :=
    geometric_sum_identity r L
  have hgeomeq : QEq (QMul (QSub qOne r) (QMul (geometricSum r L) eps))
      (QMul (QSub qOne (QPow r L)) eps) :=
    qeq_trans _ _ _ hgeomscale (qeq_mul_congr _ _ _ _ hgeomid (qeq_refl eps))
  have hweightedeq : QEq (QMul (QSub qOne r) (weightedDefectSum r (fun _ => eps) L))
      (QMul (QSub qOne (QPow r L)) eps) :=
    qeq_trans _ _ _ (qeq_mul_congr _ _ _ _ (qeq_refl _) hconst) hgeomeq
  constructor
  · exact hweightedeq
  · have h1r : QLe qZero (QSub qOne r) := qsub_nonneg_of_le qOne r hr1
    have hscaled : QLe (QMul (QSub qOne r) (QAbs (QSub (perturbedOrbit F δ x0 L) xstar)))
        (QMul (QSub qOne r) (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
          (weightedDefectSum r (fun _ => eps) L))) :=
      qmul_nonneg_mono _ _ _ h1r hA
    have hdistrib : QEq
        (QMul (QSub qOne r) (QAdd (QMul (QPow r L) (QAbs (QSub x0 xstar)))
          (weightedDefectSum r (fun _ => eps) L)))
        (QAdd (QMul (QMul (QSub qOne r) (QPow r L)) (QAbs (QSub x0 xstar)))
          (QMul (QSub qOne r) (weightedDefectSum r (fun _ => eps) L))) :=
      telescopic_stageB_distrib_qeq r (QPow r L) (QAbs (QSub x0 xstar))
        (weightedDefectSum r (fun _ => eps) L)
    have hscaledd : QLe (QMul (QSub qOne r) (QAbs (QSub (perturbedOrbit F δ x0 L) xstar)))
        (QAdd (QMul (QMul (QSub qOne r) (QPow r L)) (QAbs (QSub x0 xstar)))
          (QMul (QSub qOne r) (weightedDefectSum r (fun _ => eps) L))) :=
      qle_congr _ _ _ _ (qeq_refl _) hdistrib hscaled
    have hrm0 : QLe qZero (QPow r L) := qpow_nonneg r L hr0
    have hrm1 : QLe (QPow r L) qOne := qpow_le_one_nonneg r hr0 hr1 L
    have hq1 : QLe (QSub qOne (QPow r L)) qOne := qsub_le_self_of_nonneg qOne (QPow r L) hrm0
    have hdrop : QLe (QMul (QSub qOne (QPow r L)) eps) eps :=
      qmul_le_one_right _ eps heps0 hq1
    have hsecond : QLe (QMul (QSub qOne r) (weightedDefectSum r (fun _ => eps) L)) eps :=
      qle_congr _ _ _ _ (qeq_symm _ _ hweightedeq) (qeq_refl _) hdrop
    have hsum := qadd_le_right
      (QMul (QMul (QSub qOne r) (QPow r L)) (QAbs (QSub x0 xstar))) _ _ hsecond
    rw [qadd_comm, qadd_comm eps] at hsum
    exact qle_trans _ _ _ hscaledd hsum

theorem alkashi_telescopic_uniform_ceiling_625
    (F : QFrac → QFrac) (δ : Nat → QFrac) (x0 xstar eps : QFrac)
    (heps0 : QLe qZero eps)
    (hfixed : QEq (F xstar) xstar)
    (hδ : ∀ j : Nat, QLe (QAbs (δ j)) eps)
    (hlip : ∀ j : Nat,
      QLe (QAbs (QSub (F (perturbedOrbit F δ x0 j)) (F xstar)))
        (QMul (qOfNats 1 625 (Nat.zero_lt_succ 624)) (QAbs (QSub (perturbedOrbit F δ x0 j) xstar)))) (L : Nat) :
    QEq (QMul (QSub qOne (qOfNats 1 625 (Nat.zero_lt_succ 624)))
          (weightedDefectSum (qOfNats 1 625 (Nat.zero_lt_succ 624)) (fun _ => eps) L))
        (QMul (QSub qOne (QPow (qOfNats 1 625 (Nat.zero_lt_succ 624)) L)) eps) ∧
    QLe (QMul (QSub qOne (qOfNats 1 625 (Nat.zero_lt_succ 624))) (QAbs (QSub (perturbedOrbit F δ x0 L) xstar)))
      (QAdd (QMul (QMul (QSub qOne (qOfNats 1 625 (Nat.zero_lt_succ 624)))
        (QPow (qOfNats 1 625 (Nat.zero_lt_succ 624)) L)) (QAbs (QSub x0 xstar))) eps) :=
  telescopic_uniform_ceiling_stageB F δ x0 xstar (qOfNats 1 625 (Nat.zero_lt_succ 624)) eps
    (by unfold QLe qZero qOfNats; exact Int.NonNeg.mk 1)
    (by unfold QLe qOne qOfNats; exact Int.NonNeg.mk 624)
    heps0 hfixed hδ hlip L

