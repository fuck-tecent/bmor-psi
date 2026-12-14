import Mathlib

namespace MS19Poly

open Polynomial

noncomputable def P (a : List ℤ) : ℚ[X] :=
  a.foldr (fun b p => C (b : ℚ) + X * p) 0

def constZ (a : ℤ) : List ℤ := [a]

def add (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun i => a.getD i 0 + b.getD i 0

def neg (a : List ℤ) : List ℤ := a.map fun x => -x

def mul (a b : List ℤ) : List ℤ :=
  a.foldr (fun z r => add (b.map (fun y => z*y)) (0::r)) []

def deg (a : List ℤ) : ℕ :=
  Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length

def zero (a : List ℤ) : Bool := a.getD (deg a) 0 == 0

def lead (a : List ℤ) : ℤ := a.getD (deg a) 0

def shift (d : ℕ) (a : List ℤ) : List ℤ := (List.cons 0)^[d] a

def step (a b : List ℤ) : List ℤ :=
  add (mul (constZ (lead a)) b)
    (neg (mul a (shift (deg b - deg a) (constZ (lead b)))))

def divides (a b : List ℤ) : Bool :=
  if zero a then zero b else zero ((step a)^[deg b+1] b)

section Computability

open Primrec

lemma prIntCast : Primrec (fun n : ℕ => (n : ℤ)) := by
  apply Primrec.encode_iff.mp
  exact nat_double

private lemma prVal : Primrec₂ (fun x y : ℕ => (x : ℤ) - y) := by
  have m : Primrec Int.negSucc := by
    apply Primrec.encode_iff.mp
    exact nat_double_succ
  apply Primrec₂.mk
  refine (Primrec.ite (nat_le.comp (snd : Primrec (@Prod.snd ℕ ℕ)) fst)
    (prIntCast.comp (nat_sub.comp fst snd))
    (m.comp (nat_sub.comp (nat_sub.comp snd fst) (const 1)))).of_eq ?_
  intro a
  split <;> omega

lemma prToNat : Primrec Int.toNat := by
  have e : Primrec fun z : ℤ => Encodable.encode z := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp e (const 2)) (const 0))
    (nat_div.comp e (const 2)) (const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (if (2*n) % 2 = 0 then 2*n / 2 else 0) = n
    split <;> omega
  | negSucc n =>
    change (if (2*n+1) % 2 = 0 then (2*n+1) / 2 else 0) = 0
    split <;> omega

lemma prMinusNat : Primrec fun z : ℤ => (-z).toNat := by
  have e : Primrec fun z : ℤ => Encodable.encode z := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp (nat_mod.comp e (const 2)) (const 0))
    (const 0) (succ.comp (nat_div.comp e (const 2)))).of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    change (if (2*n) % 2 = 0 then 0 else (2*n / 2).succ) = (-(n : ℤ)).toNat
    split <;> omega
  | negSucc n =>
    change (if (2*n+1) % 2 = 0 then 0 else ((2*n+1) / 2).succ) = n+1
    split <;> omega

lemma prIntAdd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  refine (prVal.comp (nat_add.comp (prToNat.comp fst) (prToNat.comp snd))
    (nat_add.comp (prMinusNat.comp fst) (prMinusNat.comp snd))).of_eq ?_
  intro z
  omega

lemma prIntNeg : Primrec ((-·) : ℤ → ℤ) := by
  refine (prVal.comp prMinusNat prToNat).of_eq ?_
  intro z
  omega

lemma prIntMul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.mk
  refine (prVal.comp (nat_add.comp
    (nat_mul.comp (prToNat.comp fst) (prToNat.comp snd))
    (nat_mul.comp (prMinusNat.comp fst) (prMinusNat.comp snd)))
    (nat_add.comp (nat_mul.comp (prToNat.comp fst) (prMinusNat.comp snd))
    (nat_mul.comp (prMinusNat.comp fst) (prToNat.comp snd)))).of_eq ?_
  rintro ⟨x,y⟩
  have hx : (x.toNat : ℤ) - (-x).toNat = x := by omega
  have hy : (y.toNat : ℤ) - (-y).toNat = y := by omega
  simp only [Nat.cast_add, Nat.cast_mul]
  convert congrArg₂ (· * ·) hx hy using 1
  ring

lemma prConstZ : Primrec constZ :=
  list_cons.comp Primrec.id (const [])

lemma prAt : Primrec₂ fun (a : List ℤ) (i : ℕ) => a.getD i 0 :=
  list_getD 0

lemma prAdd : Primrec₂ add := by
  apply Primrec₂.mk
  exact list_map (list_range.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd)))
    (to₂ (prIntAdd.comp (prAt.comp (fst.comp fst) snd) (prAt.comp (snd.comp fst) snd)))

lemma prNeg : Primrec neg := list_map Primrec.id (to₂ (prIntNeg.comp snd))

private lemma prScale : Primrec₂ (fun z : ℤ => fun b : List ℤ => b.map (fun y => z*y)) :=
  to₂ (list_map snd (to₂ (prIntMul.comp (fst.comp fst) snd)))

lemma prMul : Primrec₂ mul :=
  to₂ (list_foldr (h := fun a : List ℤ × List ℤ => fun w : ℤ × List ℤ =>
    add (a.2.map (fun y => w.1*y)) (0::w.2)) fst (const [])
    (to₂ (prAdd.comp (prScale.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const 0) (snd.comp snd)))))

lemma prDeg : Primrec deg := by
  apply nat_findGreatest (p := fun a : List ℤ => fun i => a.getD i 0 ≠ 0) list_length
  exact PrimrecPred.not (Primrec.eq.comp (prAt.comp fst snd) (const 0))

lemma prLead : Primrec lead := prAt.comp Primrec.id prDeg

lemma prZero : Primrec zero := Primrec.beq.comp prLead (const 0)

lemma prShift : Primrec₂ shift :=
  to₂ (nat_iterate fst snd (to₂ (list_cons.comp (const 0) snd)))

lemma prStep : Primrec₂ step :=
  to₂ (prAdd.comp (prMul.comp (prConstZ.comp (prLead.comp fst)) snd)
    (prNeg.comp (prMul.comp fst (prShift.comp
      (nat_sub.comp (prDeg.comp snd) (prDeg.comp fst))
      (prConstZ.comp (prLead.comp snd))))))

lemma prDivides : Primrec₂ divides :=
  to₂ (Primrec.ite (Primrec.eq.comp (prZero.comp fst) (const true))
    (prZero.comp snd) (prZero.comp (nat_iterate (succ.comp (prDeg.comp snd)) snd
      (to₂ (prStep.comp (fst.comp fst) snd)))))

end Computability

lemma P_cons (z : ℤ) (a : List ℤ) : P (z :: a) = C (z : ℚ) + X * P a := rfl

lemma P_constZ (z : ℤ) : P (constZ z) = C (z : ℚ) := by simp [P, constZ]

lemma coeff_at (a : List ℤ) (i : ℕ) : (P a).coeff i = (a.getD i 0 : ℤ) := by
  induction a generalizing i with
  | nil => simp [P, List.getD_eq_getElem?_getD]
  | cons z a ih =>
    cases i with
    | zero => simp [P_cons, List.getD_eq_getElem?_getD]
    | succ i =>
      rw [P_cons, coeff_add, coeff_X_mul, ih, coeff_C]
      simp [List.getD_eq_getElem?_getD]

lemma at_stop (a : List ℤ) (i : ℕ) (h : a.length ≤ i) : a.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
  rfl

lemma deg_le (a : List ℤ) : (P a).natDegree ≤ a.length := by
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro i hi
  rw [coeff_at, at_stop _ _ hi.le, Int.cast_zero]

lemma P_add (a b : List ℤ) : P (add a b) = P a + P b := by
  ext i
  rw [coeff_add, coeff_at, coeff_at, coeff_at]
  by_cases h : i < a.length + b.length
  · have h' : (add a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
      rw [add, List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
      rfl
    rw [h', Int.cast_add]
  · rw [at_stop (add a b) i (by simpa only [add, List.length_map, List.length_range] using le_of_not_gt h),
        at_stop a i (by omega), at_stop b i (by omega)]
    simp

lemma P_neg (a : List ℤ) : P (neg a) = -P a := by
  induction a with
  | nil => simp [P, neg]
  | cons x a ih =>
    change P (-x :: neg a) = _
    rw [P_cons, P_cons, ih, Int.cast_neg, map_neg]
    ring

lemma P_scale (z : ℤ) (b : List ℤ) :
    P (b.map (fun y => z*y)) = C (z : ℚ) * P b := by
  induction b with
  | nil => simp [P]
  | cons x b ih =>
    rw [List.map_cons, P_cons, P_cons, ih, Int.cast_mul, map_mul]
    ring

lemma P_mul (a b : List ℤ) : P (mul a b) = P a * P b := by
  induction a with
  | nil => simp [P,mul]
  | cons x a ih =>
    change P (add (b.map (fun y => x*y)) (0::mul a b)) = _
    rw [P_add, P_scale, P_cons, ih, P_cons, Int.cast_zero, map_zero]
    ring

lemma P_shift (d : ℕ) (a : List ℤ) : P (shift d a) = X^d * P a := by
  induction d with
  | zero => change P a = _; simp
  | succ d ih =>
    rw [shift, Function.iterate_succ_apply', P_cons, Int.cast_zero, map_zero, zero_add]
    change X * P (shift d a) = _
    rw [ih, pow_succ']
    ring

lemma deg_eq (a : List ℤ) : deg a = (P a).natDegree := by
  have eq (i : ℕ) : a.getD i 0 ≠ 0 ↔ (P a).coeff i ≠ 0 := by simp [coeff_at]
  by_cases h : P a = 0
  · rw [h, natDegree_zero]
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro i _ _ hi
    exact (eq i).mp hi (by simp [h])
  have hn : a.getD (P a).natDegree 0 ≠ 0 := (eq _).mpr (leadingCoeff_ne_zero.mpr h)
  unfold deg
  exact le_antisymm (le_natDegree_of_ne_zero ((eq _).mp (Nat.findGreatest_spec (P := fun i => a.getD i 0 ≠ 0) (deg_le a) hn)))
    (Nat.le_findGreatest (P := fun i => a.getD i 0 ≠ 0) (deg_le a) hn)

lemma lead_eq (a : List ℤ) : (lead a : ℚ) = (P a).leadingCoeff := by
  rw [lead, deg_eq, ← coeff_at]
  rfl

lemma zero_eq (a : List ℤ) : zero a = true ↔ P a = 0 := by
  change (lead a == 0) = true ↔ _
  rw [beq_iff_eq, ← leadingCoeff_eq_zero, ← lead_eq]
  simp

lemma P_step (a b : List ℤ) :
    P (step a b) = C (P a).leadingCoeff * P b -
      (C (P b).leadingCoeff * P a) * X^((P b).natDegree - (P a).natDegree) := by
  rw [step, P_add, P_neg, P_mul, P_mul, P_shift, P_constZ, P_constZ,
    lead_eq, lead_eq, deg_eq, deg_eq]
  ring

lemma step_iff (a b : List ℤ) (ha : P a ≠ 0) : P a ∣ P (step a b) ↔ P a ∣ P b := by
  rw [P_step]
  have hu : (P a).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have h : P a ∣ C (P b).leadingCoeff * P a * X^((P b).natDegree - (P a).natDegree) :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  constructor
  · intro hd
    have h' := dvd_add hd h
    rw [sub_add_cancel] at h'
    have h'' := dvd_mul_of_dvd_right h' (C ((P a).leadingCoeff⁻¹))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] at h''
  · intro hd
    exact dvd_sub (dvd_mul_of_dvd_right hd _) h

lemma step_lt (a b : List ℤ) (ha : P a ≠ 0) (hb : P b ≠ 0)
    (h : P a ∣ P b) : (P (step a b)).degree < (P b).degree := by
  have hca := leadingCoeff_ne_zero.mpr ha
  have hcb := leadingCoeff_ne_zero.mpr hb
  have hle := natDegree_le_of_dvd h hb
  have hd : degree (C (P a).leadingCoeff * P b) =
      degree (C (P b).leadingCoeff * P a * X^((P b).natDegree - (P a).natDegree)) := by
    rw [degree_C_mul hca, degree_mul_X_pow, degree_C_mul hcb, degree_eq_natDegree hb,
      degree_eq_natDegree ha, ← Nat.cast_add, Nat.add_sub_of_le hle]
  have hlt := degree_sub_lt_left hd (mul_ne_zero (C_ne_zero.mpr hca) hb)
    (by rw [leadingCoeff_mul_X_pow, leadingCoeff_mul, leadingCoeff_mul,
      leadingCoeff_C, leadingCoeff_C, mul_comm])
  rw [degree_C_mul hca] at hlt
  rw [P_step]
  exact hlt

lemma iterate_dvd (a b : List ℤ) (ha : P a ≠ 0) (k : ℕ)
    (hk : P a ∣ P b → P b ≠ 0 → (P b).natDegree < k) :
    P ((step a)^[k] b) = 0 ↔ P a ∣ P b := by
  induction k generalizing b with
  | zero =>
    change P b = 0 ↔ _
    constructor
    · intro h
      rw [h]
      exact dvd_zero _
    · intro hd
      by_contra h
      exact Nat.not_lt_zero _ (hk hd h)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (step a b) ?_).trans (step_iff a b ha)
    intro hh hn
    have hd := (step_iff a b ha).mp hh
    by_cases hb : P b = 0
    · exact (hn (by simp [P_step, hb])).elim
    exact lt_of_lt_of_le (natDegree_lt_natDegree hn (step_lt a b ha hb hd))
      (Nat.lt_succ_iff.mp (hk hd hb))

lemma divides_eq (a b : List ℤ) : divides a b = true ↔ P a ∣ P b := by
  unfold divides
  split
  next hz => rw [zero_eq, (zero_eq a).mp hz, zero_dvd_iff]
  next hz =>
    have ha : P a ≠ 0 := fun h => hz ((zero_eq a).mpr h)
    rw [zero_eq, iterate_dvd a b ha _ (fun _ _ => by rw [deg_eq]; omega)]

end MS19Poly

namespace MS19Poly

open Polynomial

namespace FactorCheck

def mass (a : List ℤ) := (a.map Encodable.encode).sum

def limit (a : List ℤ) := 2^(deg a)*((deg a+1)*mass a)

def alphabet (b : ℕ) : List ℤ :=
  (List.range (2*b+1)).map fun i => (Encodable.decode (α := ℤ) i).getD 0

def next (b : ℕ) (l : List (List ℤ)) :=
  (alphabet b).flatMap fun z => l.map (List.cons z)

def box (b k : ℕ) : List (List ℤ) := (next b)^[k] [[]]

def proper (a b : List ℤ) : Bool :=
  (decide (0 < deg b) && decide (deg b < deg a)) && divides b a

def search (a : List ℤ) : Bool := (box (limit a) (deg a+1)).any (proper a)

section
open Primrec

lemma prMass : Primrec mass := list_sum (list_map Primrec.id (to₂ (Primrec.encode.comp snd)))

lemma prLimit : Primrec limit := by
  have p : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact nat_mul.comp (p.comp (const 2) prDeg) (nat_mul.comp (nat_add.comp prDeg (const 1)) prMass)

lemma prAlphabet : Primrec alphabet :=
  list_map (list_range.comp nat_double_succ)
    (to₂ (option_getD.comp (Primrec.decode.comp snd) (const 0)))

lemma prNext : Primrec₂ next :=
  to₂ (list_flatMap (prAlphabet.comp fst)
    (to₂ (list_map (snd.comp fst) (to₂ (list_cons.comp (snd.comp fst) snd)))))

lemma prBox : Primrec₂ box :=
  to₂ (nat_iterate snd (const [[]]) (to₂ (prNext.comp (fst.comp fst) snd)))

lemma prProper : Primrec₂ proper :=
  to₂ (Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp (const 0) (prDeg.comp snd))
    (nat_lt.decide.comp (prDeg.comp snd) (prDeg.comp fst))) (prDivides.comp snd fst))

lemma prSearch : Primrec search :=
  list_any (prBox.comp prLimit (nat_add.comp prDeg (const 1))) prProper

end

lemma encode_bounds (z : ℤ) :
    z.natAbs ≤ Encodable.encode z ∧ Encodable.encode z ≤ 2*z.natAbs := by
  cases z with
  | ofNat n => change n ≤ 2*n ∧ 2*n ≤ 2*n; omega
  | negSucc n => change n+1 ≤ 2*n+1 ∧ 2*n+1 ≤ 2*(n+1); omega

lemma box_mem (l : List ℤ) (b : ℕ) (h : ∀ z ∈ l, Int.natAbs z ≤ b) :
    l ∈ box b l.length := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons x l ih =>
    rw [List.length_cons,box,Function.iterate_succ_apply',next,List.mem_flatMap]
    refine ⟨x,?_,List.mem_map.mpr ⟨l,ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),rfl⟩⟩
    have hm := (encode_bounds x).2
    have hx := h x List.mem_cons_self
    exact List.mem_map.mpr ⟨Encodable.encode x,List.mem_range.mpr (by omega),
      by
        rw [Encodable.encodek]
        rfl⟩

lemma at_bound (a : List ℤ) (i : ℕ) : (a.getD i 0).natAbs ≤ mass a := by
  induction a generalizing i with
  | nil => simp [mass,List.getD_eq_getElem?_getD]
  | cons x a ih =>
    change (List.getD (x::a) i 0).natAbs ≤ Encodable.encode x + mass a
    cases i with
    | zero => exact (encode_bounds x).1.trans (Nat.le_add_right _ _)
    | succ j => exact (ih j).trans (Nat.le_add_left _ _)

noncomputable def integral (a : List ℤ) : ℤ[X] :=
  a.foldr (fun z p => C z + X * p) 0

lemma cast_integral (a : List ℤ) :
    (integral a).map (Int.castRingHom ℚ) = P a := by
  induction a with
  | nil => simp [integral,P]
  | cons x a ih =>
    change (C x + X * integral a).map (Int.castRingHom ℚ) = C (x:ℚ) + X * P a
    calc
      _ = C ((Int.castRingHom ℚ) x) + X * P a := by
        rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, ih]
      _ = _ := rfl

lemma integral_deg (a : List ℤ) : (integral a).natDegree = deg a := by
  rw [deg_eq, ← cast_integral, natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]

lemma integral_coeff (a : List ℤ) (i : ℕ) : (integral a).coeff i = a.getD i 0 := by
  apply Int.cast_injective (α := ℚ)
  have h := coeff_at a i
  rw [← cast_integral, coeff_map] at h
  exact h

lemma normInt (x : ℤ) :
    ‖(Int.castRingHom ℂ) x‖ = (x.natAbs : ℝ) := by
  change ‖(x : ℂ)‖ = _
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  norm_cast
  rw [← Int.natCast_natAbs, Int.cast_natCast]

lemma mass_mahler (a : List ℤ) :
    ((integral a).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      (((deg a + 1) * mass a : ℕ) : ℝ) := by
  let p := (integral a).map (Int.castRingHom ℂ)
  have hc : p.support.card ≤ deg a+1 := by
    refine (Finset.card_le_card (supp_subset_range (p := p) ?_)).trans (Finset.card_range (deg a+1)).le
    change ((integral a).map (Int.castRingHom ℂ)).natDegree < _
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)), integral_deg]
    omega
  refine (mahlerMeasure_le_sum_norm_coeff p).trans ?_
  rw [Polynomial.sum_def]
  calc
    _ ≤ ∑ _i ∈ p.support, (mass a : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only [p]
      rw [coeff_map, normInt, integral_coeff]
      exact_mod_cast at_bound a i
    _ = ((p.support.card * mass a : ℕ) : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (mass a) hc

lemma divisor_bound (a : List ℤ) (h : 0 < deg a) (g : ℤ[X]) (hg : g ∣ integral a)
    (i : ℕ) : (g.coeff i).natAbs ≤ limit a := by
  have hp : integral a ≠ 0 := by
    intro he
    rw [← integral_deg, he, natDegree_zero] at h
    omega
  have hg' := natDegree_le_of_dvd hg hp
  rw [integral_deg] at hg'
  obtain ⟨q,hq⟩ := hg
  have hqn : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hp hq
  have H := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (g.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (one_le_mahlerMeasure_of_ne_zero hqn)
  rw [coeff_map, normInt, ← Polynomial.map_mul, ← hq,
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ))] at H
  have hchoose : g.natDegree.choose i ≤ 2^deg a :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hg')
  have H' := H.trans (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hchoose) (mass_mahler a)
    (mahlerMeasure_nonneg _) (Nat.cast_nonneg _))
  unfold limit
  exact_mod_cast H'

lemma in_box (a : List ℤ) (ha : 0 < deg a) (g : ℤ[X]) (hg : g ∣ integral a)
    (hdeg : g.natDegree < deg a) :
    ∃ b ∈ box (limit a) (deg a+1), P b = g.map (Int.castRingHom ℚ) := by
  let l := (List.range (deg a+1)).map g.coeff
  have hl : l.length = deg a+1 := by simp [l]
  refine ⟨l,?_,?_⟩
  · rw [← hl]
    refine box_mem _ _ ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact divisor_bound a ha g hg i
  · ext i
    rw [coeff_at, coeff_map]
    change ((l.getD i 0 : ℤ) : ℚ) = ((g.coeff i : ℤ) : ℚ)
    by_cases hi : i < deg a+1
    · dsimp only [l]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    · rw [at_stop _ _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma positive {p : ℤ[X]} (hp : p.IsPrimitive) (hu : ¬ IsUnit p) :
    0 < p.natDegree := by
  by_contra! h
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hd : C (p.coeff 0) ∣ p := dvd_of_eq he.symm
  have hunit := (isPrimitive_iff_isUnit_of_C_dvd.mp hp) _ hd
  apply hu
  rw [he]
  exact hunit.map C

lemma ir_of_no_search (a : List ℤ) (ha : 0 < deg a) (hn : search a ≠ true) :
    Irreducible (P a) := by
  let f := integral a
  have hf : f.natDegree = deg a := integral_deg a
  have hfn : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hf
    omega
  have hir : Irreducible f.primPart := by
    have hprim := isPrimitive_primPart f
    have hdeg : f.primPart.natDegree = deg a := (natDegree_primPart f).trans hf
    refine ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩
    intro g h he
    by_contra! hne
    have hdg : g ∣ f.primPart := ⟨h, he⟩
    have hdh : h ∣ f.primPart := ⟨g, he.trans (mul_comm _ _)⟩
    have pg := isPrimitive_of_dvd hprim hdg
    have ph := isPrimitive_of_dvd hprim hdh
    have hg := positive pg hne.1
    have hh := positive ph hne.2
    rw [he, natDegree_mul pg.ne_zero ph.ne_zero] at hdeg
    have hgf := hdg.trans (primPart_dvd f)
    obtain ⟨b,hb,hPb⟩ := in_box a ha g hgf (by omega)
    have hdb : deg b = g.natDegree := by
      rw [deg_eq, hPb, natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    have hd : divides b a = true := by
      rw [divides_eq, hPb, ← cast_integral]
      exact Polynomial.map_dvd _ hgf
    apply hn
    exact List.any_eq_true.mpr ⟨b,hb,by
      simp only [proper, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩,hd⟩⟩
  have hc : f.content ≠ 0 := mt content_eq_zero_iff.mp hfn
  have huc : IsUnit (C ((Int.castRingHom ℚ) f.content) : ℚ[X]) := by
    apply isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    change (f.content : ℚ) ≠ 0
    exact_mod_cast hc
  have hm : P a = C ((Int.castRingHom ℚ) f.content) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← cast_integral]
    change f.map (Int.castRingHom ℚ) = _
    conv_lhs => rw [eq_C_content_mul_primPart f, Polynomial.map_mul, Polynomial.map_C]
  rw [hm, irreducible_isUnit_mul huc]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (isPrimitive_primPart f)).mp hir

lemma no_search_of_ir (a : List ℤ) (ha : Irreducible (P a)) : search a ≠ true := by
  intro he
  obtain ⟨b, _, h⟩ := List.any_eq_true.mp he
  simp only [proper, Bool.and_eq_true, decide_eq_true_eq, divides_eq, deg_eq] at h
  obtain ⟨⟨hpos,hlt⟩,q,hq⟩ := h
  rcases ha.isUnit_or_isUnit hq with hu | hu
  · exact (not_isUnit_of_natDegree_pos _ hpos) hu
  · have hn : P b ≠ 0 := by
      intro hz
      rw [hz, natDegree_zero] at hpos
      omega
    rw [hq, natDegree_mul hn hu.ne_zero, natDegree_eq_zero_of_isUnit hu] at hlt
    omega

end FactorCheck

def irred (a : List ℤ) : Bool := decide (0 < deg a) && !FactorCheck.search a

lemma prIrred : Primrec irred :=
  Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.const 0) prDeg)
    (Primrec.not.comp FactorCheck.prSearch)

lemma irred_eq (a : List ℤ) : irred a = true ↔ Irreducible (P a) := by
  have h : irred a = true ↔ 0 < deg a ∧ FactorCheck.search a ≠ true := by
    cases he : FactorCheck.search a <;> simp [irred,he]
  rw [h]
  refine ⟨fun ⟨hd,hn⟩ => FactorCheck.ir_of_no_search a hd hn, fun ha => ⟨?_,FactorCheck.no_search_of_ir a ha⟩⟩
  rw [deg_eq]
  exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)

end MS19Poly

namespace BP19

abbrev Data := ℕ × ℕ × List (List (ℤ × List ℕ))

def ev (N : ℕ) (K : Type) [Field K] (x : Fin (N+1) → K) (p : List (ℤ × List ℕ)) :=
  (p.map fun t => (t.1 : K) * (t.2.map fun i => x ⟨i % (N+1), Nat.mod_lt _ (by omega)⟩).prod).sum

def Homogeneous (d : Data) : Prop :=
  ∀ p ∈ d.2.2, ∃ k : ℕ, ∀ t ∈ p, t.2.length = k

def Good (d : Data) : Prop :=
  let m := d.1
  let n := d.2.1
  Homogeneous d ∧
  ∀ x : Fin (m+n+1) → ℂ, (∀ p ∈ d.2.2, ev (m+n) ℂ x p = 0) →
    (∀ j : Fin (m+1), x ⟨j.val, by omega⟩ = 0) → x = 0

end BP19

namespace BP19Lift

open MvPolynomial

variable {I : Type}
abbrev ZP (I : Type) := MvPolynomial I ℤ
abbrev QP (I : Type) := MvPolynomial I ℚ

noncomputable def incl : ZP I →+* QP I := MvPolynomial.map (algebraMap ℤ ℚ)

def Cleared (A : Ideal (ZP I)) (f : QP I) : Prop :=
  ∃ b : ℤ, b ≠ 0 ∧ ∃ p ∈ A, incl p = (b : QP I)*f

lemma cleared_add (A : Ideal (ZP I)) {f g : QP I} (hf : Cleared A f)
    (hg : Cleared A g) : Cleared A (f+g) := by
  obtain ⟨a, ha,p,hp,ep⟩ := hf
  obtain ⟨b, hb,q,hq,eq⟩ := hg
  refine ⟨a*b, mul_ne_zero ha hb, (b:ZP I)*p+(a:ZP I)*q,
    A.add_mem (A.mul_mem_left _ hp) (A.mul_mem_left _ hq), ?_⟩
  rw [map_add, map_mul, map_mul, ep, eq, map_intCast, map_intCast, Int.cast_mul]
  ring

lemma cleared_all (f : QP I) : Cleared ⊤ f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, by exact_mod_cast c.den_ne_zero, (c.num:ZP I), Submodule.mem_top, ?_⟩
    have h : (c.den:ℚ)*c = c.num := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast c.den_ne_zero)).mp (Rat.num_div_den c).symm
    rw [map_intCast,Int.cast_natCast,← map_natCast (C : ℚ →+* QP I), ← map_mul,h,map_intCast]
  | add _ _ hp hq => exact cleared_add ⊤ hp hq
  | mul_X p i hp =>
    obtain ⟨b,hb,u,_,hu⟩ := hp
    refine ⟨b,hb,u*X i,Submodule.mem_top,?_⟩
    have hi : incl (X i) = (X i : QP I) := MvPolynomial.map_X _ _
    rw [map_mul,hu,hi,mul_assoc]

lemma clear_span {S₀ : Set (ZP I)} (f : QP I) (h : f ∈ Ideal.span (incl '' S₀)) :
    Cleared (Ideal.span S₀) f := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨p,hp,rfl⟩ := hf
    exact ⟨1,one_ne_zero,p,Ideal.subset_span hp,by rw [Int.cast_one,one_mul]⟩
  | zero => exact ⟨1,one_ne_zero,0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h₁ h₂ => exact cleared_add _ h₁ h₂
  | smul r f _ hf =>
    obtain ⟨a,ha,p,_,ep⟩ := cleared_all r
    obtain ⟨b,hb,q,hq,eq⟩ := hf
    refine ⟨a*b, mul_ne_zero ha hb, p*q, (Ideal.span S₀).mul_mem_left _ hq,?_⟩
    rw [smul_eq_mul,map_mul,ep,eq,Int.cast_mul]
    ring

lemma int_power [Fintype I] (S₀ : Set (ZP I))
    (h : ∀ x : I → ℂ, (∀ p ∈ S₀, aeval x (incl p) = 0) → x = 0)
    (i : I) : ∃ (n : ℕ) (b : ℤ), b ≠ 0 ∧ (b:ZP I)*X i^n ∈ Ideal.span S₀ := by
  let J := Ideal.span (incl '' S₀)
  have he : (X i : QP I) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.mpr ?_
    intro x hx
    have hz := h x (fun p hp => (mem_zeroLocus_iff.mp hx) _
      (Ideal.subset_span (Set.mem_image_of_mem incl hp)))
    exact (aeval_X x i).trans (congrFun hz i)
  obtain ⟨n,hn⟩ := he
  obtain ⟨b,hb,p,hp,ep⟩ := clear_span (S₀ := S₀) _ hn
  have hh : p = (b:ZP I)*X i^n := by
    have hi : incl (X i) = (X i : QP I) := MvPolynomial.map_X _ _
    have inj : Function.Injective (incl : ZP I →+* QP I) :=
      MvPolynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    apply inj
    rw [ep,map_mul,map_intCast,map_pow,hi]
  exact ⟨n,b,hb,hh ▸ hp⟩

abbrev Equat := List (ℤ × List ℕ)

def tag (N i : ℕ) : Fin (N+1) := ⟨Nat.mod i (N+1),Nat.mod_lt _ (by omega)⟩

noncomputable def equation (N : ℕ) (p : Equat) : ZP (Fin (N+1)) :=
  (p.map fun t => (t.1 : ZP (Fin (N+1))) * (t.2.map fun k => X (tag N k)).prod).sum

lemma eq_eval (N : ℕ) (p : Equat) (x : Fin (N+1) → ℂ) :
    aeval x (incl (equation N p)) =
      (p.map fun t => (t.1:ℂ) * (t.2.map fun k => x (tag N k)).prod).sum := by
  have h (l : List ℕ) :
      aeval x (incl ((l.map fun k => (X (tag N k) : ZP (Fin (N+1)))).prod)) =
      (l.map fun k => x (tag N k)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : incl (X (tag N i)) = (X (tag N i) : QP (Fin (N+1))) := MvPolynomial.map_X _ _
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,map_mul,ih,hi,aeval_X]
  induction p with
  | nil => simp [equation]
  | cons t p ih =>
    unfold equation at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,map_add,map_add,ih,
      map_mul,map_mul,map_intCast,map_intCast,h]

end BP19Lift

namespace BP19.Positive

open BP19Lift MvPolynomial
abbrev Word := List ℕ
abbrev Term := ℤ × Word
abbrev Row := ℕ × ℤ × List (Term × Equat)
abbrev RN (N : ℕ) := ZP (Fin (N+1))

def depth (N i : ℕ) (l : Word) : ℕ :=
  (l.map fun j => if Nat.mod j (N+1) = i then 1 else 0).sum

def mark (N : ℕ) (l : Word) : List ℕ :=
  (List.range (N+1)).map fun i => depth N i l

def total (N : ℕ) (l : Word) (p : Equat) : ℤ :=
  (p.map fun t => if mark N t.2 = mark N l then t.1 else 0).sum

def clean (N : ℕ) (p : Equat) : Bool :=
  p.all fun t => decide (total N t.2 p = 0)

def shiftList (a : Term) (p : Equat) : Equat :=
  p.map fun t => (a.1*t.1,a.2 ++ t.2)

def combine (s : List (Term × Equat)) : Equat :=
  (s.map fun c => shiftList c.1 c.2).flatten

def copies (i n : ℕ) := (List.range n).map fun _ => i

def gens (d : Data) : List Equat :=
  d.2.2 ++ (List.range (d.1+1)).map fun j => [(1,[j])]

abbrev dim (d : Data) := d.1+d.2.1

def test (d : Data) (i : ℕ) (w : Row) : Bool :=
  decide (w.2.1 ≠ 0) && ((w.2.2.all fun t => (gens d).any fun p => decide (t.2 = p)) &&
    clean (dim d) ((-w.2.1,copies i w.1) :: combine w.2.2))

def check (d : Data) (ws : List Row) : Bool :=
  (List.range (dim d + 1)).all fun i => ws.any (test d i)

section

open Primrec MS19Poly

lemma prDepth : Primrec₂ (fun x : ℕ × ℕ => depth x.1 x.2) := by
  have h : Primrec (fun v : ((ℕ × ℕ) × Word) × ℕ => if Nat.mod v.2 (v.1.1.1+1) = v.1.1.2
      then (1:ℕ) else 0) := Primrec.ite (Primrec.eq.comp
        (nat_mod.comp snd (succ.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp fst)))
        (const 1) (const 0)
  exact to₂ (list_sum (list_map snd (to₂ h)))

lemma prMark : Primrec₂ mark :=
  to₂ (list_map (list_range.comp (succ.comp fst))
    (to₂ (prDepth.comp (Primrec.pair (fst.comp fst) snd) (snd.comp fst))))

lemma prSumZ : Primrec (fun l : List ℤ => l.sum) := by
  refine (list_foldr (h := fun (_ : List ℤ) (z : ℤ × ℤ) => z.1 + z.2) Primrec.id
    (const 0) (to₂ (prIntAdd.comp (fst.comp snd) (snd.comp snd)))).of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons x l h => exact congrArg (x+·) h

lemma prTotal : Primrec₂ (fun x : ℕ × Word => total x.1 x.2) := by
  have hn : Primrec (fun v : ((ℕ × Word) × Equat) × Term => v.1.1.1) :=
    fst.comp (fst.comp fst)
  exact to₂ (prSumZ.comp (list_map snd (to₂ (Primrec.ite
    (Primrec.eq.comp (prMark.comp hn (snd.comp snd))
      (prMark.comp hn (snd.comp (fst.comp fst)))) (fst.comp snd) (const 0)))))

lemma prClean : Primrec₂ clean :=
  to₂ (list_all snd (to₂ (Primrec.eq.decide.comp
    (prTotal.comp (Primrec.pair (fst.comp fst) (snd.comp snd)) (snd.comp fst)) (const 0))))

lemma prShiftList : Primrec₂ shiftList :=
  to₂ (list_map snd (to₂ (Primrec.pair
    (prIntMul.comp (fst.comp (fst.comp fst)) (fst.comp snd))
    (list_append.comp (snd.comp (fst.comp fst)) (snd.comp snd)))))

lemma prCombine : Primrec combine :=
  list_flatten.comp (list_map Primrec.id (to₂ (prShiftList.comp (fst.comp snd) (snd.comp snd))))

lemma prCopies : Primrec₂ copies :=
  to₂ (list_map (list_range.comp snd) (to₂ (fst.comp fst)))

lemma prGens : Primrec gens :=
  list_append.comp (snd.comp snd) (list_map (list_range.comp (succ.comp fst))
    (to₂ (list_cons.comp (Primrec.pair (const 1) (list_cons.comp snd (const []))) (const []))))

lemma prDim : Primrec dim := nat_add.comp fst (fst.comp snd)

set_option maxHeartbeats 2000000 in
lemma prTest : Primrec₂ (fun x : Data × ℕ => test x.1 x.2) := by
  have hd : Primrec (fun x : (Data × ℕ) × Row => x.1.1) := fst.comp fst
  have hi : Primrec (fun x : (Data × ℕ) × Row => x.1.2) := snd.comp fst
  have hn : Primrec (fun x : (Data × ℕ) × Row => x.2.1) := fst.comp snd
  have hb : Primrec (fun x : (Data × ℕ) × Row => x.2.2.1) := fst.comp (snd.comp snd)
  have hs : Primrec (fun x : (Data × ℕ) × Row => x.2.2.2) := snd.comp (snd.comp snd)
  have hv : Primrec (fun x : (Data × ℕ) × Row =>
      x.2.2.2.all fun t => (gens x.1.1).any fun p => decide (t.2 = p)) :=
    list_all hs (to₂ (list_any (prGens.comp (hd.comp fst))
      (to₂ (Primrec.eq.decide.comp (snd.comp (snd.comp fst)) snd))))
  exact to₂ (Primrec.and.comp (PrimrecPred.decide (PrimrecPred.not (Primrec.eq.comp hb (const 0))))
    (Primrec.and.comp hv (prClean.comp (prDim.comp hd)
      (list_cons.comp (Primrec.pair (prIntNeg.comp hb) (prCopies.comp hi hn))
        (prCombine.comp hs)))))

lemma prCheck : Primrec₂ check := to₂ (list_all (list_range.comp (succ.comp (prDim.comp fst)))
  (to₂ (list_any (snd.comp fst)
    (to₂ (prTest.comp (Primrec.pair (fst.comp (fst.comp fst)) (snd.comp fst)) snd)))))

end

noncomputable def prodX (N : ℕ) (l : Word) : RN N :=
  (l.map fun k => X (tag N k)).prod

noncomputable def idx (N : ℕ) (l : Word) : Fin (N+1) →₀ ℕ :=
  (l.map fun k => Finsupp.single (tag N k) 1).sum

lemma idx_apply (N : ℕ) (i : Fin (N+1)) (l : Word) : idx N l i = depth N i.val l := by
  induction l with
  | nil => simp [idx,depth]
  | cons k l ih =>
    have h : tag N k = i ↔ Nat.mod k (N+1) = i.val := Fin.ext_iff
    unfold idx depth at ih ⊢
    simp only [List.map_cons,List.sum_cons,Finsupp.add_apply,Finsupp.single_apply,h,ih]

lemma mark_iff (N : ℕ) (l l' : Word) : mark N l = mark N l' ↔ idx N l = idx N l' := by
  simp only [mark,List.map_inj_left,List.mem_range]
  constructor
  · intro h
    ext i
    rw [idx_apply,idx_apply]
    exact h i.val i.isLt
  · intro h i hi
    exact (idx_apply N ⟨i,hi⟩ l).symm.trans
      ((congrArg (fun z : Fin (N+1) →₀ ℕ => z ⟨i,hi⟩) h).trans (idx_apply N ⟨i,hi⟩ l'))

lemma prodX_mono (N : ℕ) (l : Word) :
    prodX N l = monomial (idx N l) (1:ℤ) := by
  induction l with
  | nil => exact MvPolynomial.one_def
  | cons i l ih =>
    have hx : (X (tag N i) : RN N) = monomial (Finsupp.single (tag N i) 1) 1 := rfl
    unfold prodX idx at ih ⊢
    rw [List.map_cons,List.prod_cons,hx,ih,List.map_cons,List.sum_cons,monomial_mul_monomial,one_mul]

lemma eqn_cons (N : ℕ) (t : Term) (p : Equat) :
    equation N (t::p) = (t.1:RN N)*prodX N t.2 + equation N p := by
  simp only [equation,List.map_cons,List.sum_cons,prodX]

lemma coeff_total (N : ℕ) (p : Equat) (s : Fin (N+1) →₀ ℕ) :
    AddMonoidAlgebra.coeff (equation N p) s = (p.map fun t => if idx N t.2 = s then t.1 else 0).sum := by
  induction p with
  | nil => simp [equation]
  | cons t p ih =>
    have hc : C t.1 = (t.1:RN N) := by
      simpa only [Int.cast_id] using map_intCast (C : ℤ →+* RN N) t.1
    rw [eqn_cons, ← hc,prodX_mono,C_mul_monomial,mul_one, AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      coeff_monomial,ih,List.map_cons,List.sum_cons]

lemma clean_iff (N : ℕ) (p : Equat) : clean N p = true ↔ equation N p = 0 := by
  have eq (l : Word) : total N l p = AddMonoidAlgebra.coeff (equation N p) (idx N l) := by
    rw [coeff_total]
    simp only [total,mark_iff]
  simp only [clean,List.all_eq_true,decide_eq_true_eq,eq]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro s
    by_cases e : ∃ t ∈ p, idx N t.2 = s
    · obtain ⟨t,ht,rfl⟩ := e
      exact h t ht
    · rw [coeff_total]
      have hs : ∀ t ∈ p, idx N t.2 ≠ s := fun t ht he => e ⟨t,ht,he⟩
      have hz : (p.map fun t => if idx N t.2 = s then t.1 else 0) =
          p.map (fun _ => (0:ℤ)) :=
        List.map_congr_left fun t ht => ite_eq_right (hs t ht)
      rw [hz]
      simp
  · intro h t _
    simp [h]

lemma prodX_append (N : ℕ) (a b : Word) : prodX N (a ++ b) = prodX N a * prodX N b := by
  simp only [prodX,List.map_append,List.prod_append]

lemma prodX_copies (N i n : ℕ) : prodX N (copies i n) = X (tag N i)^n := by
  induction n with
  | zero => simp [prodX,copies]
  | succ n h =>
    have eq : copies i (n+1) = copies i n ++ [i] := by
      simp only [copies,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [eq,prodX_append,h,pow_succ]
    simp [prodX]

lemma eqn_append (N : ℕ) (a b : Equat) :
    equation N (a++b) = equation N a + equation N b := by
  simp only [equation,List.map_append,List.sum_append]

lemma eqn_shift (N : ℕ) (a : Term) (p : Equat) :
    equation N (shiftList a p) = (a.1:RN N)*prodX N a.2*equation N p := by
  induction p with
  | nil => simp [shiftList,equation]
  | cons t p h =>
    have e : shiftList a (t::p) = (a.1*t.1,a.2 ++ t.2)::shiftList a p := rfl
    rw [e,eqn_cons,h,eqn_cons]
    simp only [Int.cast_mul,prodX_append]
    ring

lemma combine_mem (N : ℕ) (G : List Equat) (s : List (Term × Equat))
    (hs : ∀ t ∈ s, t.2 ∈ G) :
    equation N (combine s) ∈ Ideal.span (equation N '' {p | p ∈ G}) := by
  induction s with
  | nil => simp [combine,equation]
  | cons t s ih =>
    let J := Ideal.span (equation N '' {p | p ∈ G})
    have he : combine (t::s) = shiftList t.1 t.2 ++ combine s := rfl
    rw [he,eqn_append,eqn_shift]
    exact J.add_mem (J.mul_mem_left _ (Ideal.subset_span (Set.mem_image_of_mem _
      (hs t List.mem_cons_self)))) (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))

def Express (N : ℕ) (G : List Equat) (f : RN N) :=
  ∃ s : List (Term × Equat), (∀ t ∈ s, t.2 ∈ G) ∧ equation N (combine s) = f

lemma Express.add {N : ℕ} {G : List Equat} {f g : RN N} (hf : Express N G f)
    (hg : Express N G g) : Express N G (f+g) := by
  obtain ⟨s,hs,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  refine ⟨s++v,fun t ht => (List.mem_append.mp ht).elim (hs t) (hv t),?_⟩
  have he : combine (s++v) = combine s ++ combine v := by
    simp only [combine,List.map_append,List.flatten_append]
  rw [he,eqn_append]

lemma express_span (N : ℕ) (G : List Equat) (f : RN N)
    (hf : f ∈ Ideal.span (equation N '' {p | p ∈ G})) : Express N G f := by
  suffices h : ∀ g : RN N, Express N G (g*f) by simpa using h 1
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨p,hp,rfl⟩ := hp
    intro g
    suffices h : ∀ l : Word, Express N G (g * prodX N l * equation N p) by
      simpa [prodX] using h []
    induction g using MvPolynomial.induction_on with
    | C a =>
      intro l
      refine ⟨[((a,l),p)],?_,?_⟩
      · simpa using hp
      · have hc : C a = (a:RN N) := by
          simpa only [Int.cast_id] using map_intCast (C : ℤ →+* RN N) a
        have he : combine [((a,l),p)] = shiftList (a,l) p := by simp [combine]
        rw [he,eqn_shift,hc]
    | add f g hf hg =>
      intro l
      rw [add_mul,add_mul]
      exact (hf l).add (hg l)
    | mul_X f i hf =>
      intro l
      have hi : tag N i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have he : prodX N (i.val::l) = X i * prodX N l := by
        simp only [prodX,List.map_cons,List.prod_cons,hi]
      rw [mul_assoc f (X i),← he]
      exact hf _
  | zero =>
    intro g
    exact ⟨[],by simp,by simp [combine,equation]⟩
  | add f g _ _ hf hg =>
    intro x
    rw [mul_add]
    exact (hf x).add (hg x)
  | smul a f _ hf =>
    intro x
    rw [smul_eq_mul,← mul_assoc]
    exact hf _

noncomputable abbrev basisSet (d : Data) : Set (RN (dim d)) :=
  equation (dim d) '' {p | p ∈ gens d}

lemma test_iff (d : Data) (i : ℕ) (w : Row) :
    test d i w = true ↔ w.2.1 ≠ 0 ∧ (∀ t ∈ w.2.2, t.2 ∈ gens d) ∧
    equation (dim d) (combine w.2.2) = (w.2.1:RN (dim d)) * X (tag (dim d) i)^w.1 := by
  have he : (w.2.2.all fun t => (gens d).any fun p => decide (t.2 = p)) = true ↔
      ∀ t ∈ w.2.2, t.2 ∈ gens d := by simp
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,he,clean_iff,eqn_cons,Int.cast_neg,
    prodX_copies,neg_mul,neg_add_eq_zero]
  exact and_congr Iff.rfl (and_congr Iff.rfl eq_comm)

lemma test_span (d : Data) (i : ℕ) :
    (∃ w, test d i w = true) ↔
    (∃ (n : ℕ) (b : ℤ), b ≠ 0 ∧ (b:RN (dim d))*X (tag (dim d) i)^n ∈
      Ideal.span (basisSet d)) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨hb,hs,he⟩ := (test_iff d i w).mp hw
    exact ⟨w.1,w.2.1,hb,he ▸ combine_mem (dim d) (gens d) w.2.2 hs⟩
  · rintro ⟨n,b,hb,he⟩
    obtain ⟨s,hs,hs'⟩ := express_span (dim d) (gens d) _ he
    exact ⟨(n,b,s),(test_iff _ _ _).mpr ⟨hb,hs,hs'⟩⟩

lemma point (d : Data) (hh : Homogeneous d) : Good d ↔
    (∀ x : Fin (dim d+1) → ℂ, (∀ p ∈ basisSet d, aeval x (incl p) = 0) → x = 0) := by
  have hj (j : Fin (d.1+1)) : tag (dim d) j.val =
      (⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right d.1 d.2.1))⟩ : Fin (dim d+1)) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right d.1 d.2.1)))
  have hu (x : Fin (dim d+1) → ℂ) (j : ℕ) :
      aeval x (incl (equation (dim d) [(1,[j])])) = x (tag (dim d) j) := by
    rw [eq_eval]
    simp
  constructor
  · intro hg x hx
    apply hg.2 x
    · intro p hp
      exact (eq_eval (dim d) p x).symm.trans (hx _
        (Set.mem_image_of_mem (equation (dim d)) (List.mem_append.mpr (Or.inl hp))))
    · intro j
      rw [← hj j, ← hu x j.val]
      apply hx
      exact Set.mem_image_of_mem (equation (dim d))
        (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)))
  · intro hp
    refine ⟨hh,?_⟩
    intro x he hy
    apply hp x
    rintro _ ⟨p,hp,rfl⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact (eq_eval (dim d) p x).trans (he p hp)
    · obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hp
      let i : Fin (d.1+1) := ⟨j,List.mem_range.mp hj'⟩
      rw [hu]
      exact (congrArg x (hj i)).trans (hy i)

lemma one_check (d : Data) (hh : Homogeneous d) :
    (∃ ws, check d ws = true) ↔ Good d := by
  rw [point d hh]
  constructor
  · rintro ⟨ws,hws⟩ x hx
    let φ : RN (dim d) →+* ℂ :=
      (MvPolynomial.aeval x : QP (Fin (dim d+1)) →ₐ[ℚ] ℂ).toRingHom.comp incl
    have hz : Ideal.span (basisSet d) ≤ RingHom.ker φ := by
      apply Ideal.span_le.mpr
      intro p hp
      exact hx p hp
    funext i
    obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp hws i.val
      (List.mem_range.mpr i.isLt))
    obtain ⟨n,b,hb,he⟩ := (test_span _ _).mp ⟨w,hw⟩
    have h : φ ((b:RN (dim d))*X (tag (dim d) i.val)^n) = 0 := hz he
    have hi : φ (X (tag (dim d) i.val)) = x i := by
      change aeval x (incl (X (tag (dim d) i.val))) = x i
      rw [incl,MvPolynomial.map_X,aeval_X,show tag (dim d) i.val = i from
        Fin.ext (Nat.mod_eq_of_lt i.isLt)]
    rw [map_mul,map_pow,map_intCast,hi] at h
    change x i = 0
    by_contra hne
    exact mul_ne_zero (by exact_mod_cast hb) (pow_ne_zero n hne) h
  · intro h
    have hh (i : Fin (dim d+1)) : ∃ w, test d i.val w = true :=
      (test_span _ _).mpr (int_power (basisSet d) h _)
    choose w hw using hh
    refine ⟨List.ofFn w,List.all_eq_true.mpr ?_⟩
    intro i hi
    let j : Fin (dim d+1) := ⟨i,List.mem_range.mp hi⟩
    exact List.any_eq_true.mpr ⟨w j,List.mem_ofFn.mpr ⟨j,rfl⟩,hw j⟩

end BP19.Positive

namespace BP19

open BP19.Positive

lemma pos : ∃ p : Data → ℕ → Bool, Computable₂ p ∧ ∀ d : Data, Homogeneous d →
    ((∃ n, p d n = true) ↔ Good d) := by
  let readRows (n : ℕ) := (Encodable.decode (α := List Row) n).getD []
  have hr : Primrec readRows := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have ht : Primrec₂ (fun d n => check d (readRows n)) :=
    Primrec.to₂ (prCheck.comp Primrec.fst (hr.comp Primrec.snd))
  refine ⟨_,ht.to_comp,?_⟩
  intro d hd
  rw [← one_check d hd]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨readRows n,h⟩
  · rintro ⟨ws,h⟩
    exact ⟨Encodable.encode ws, by simpa [readRows,Encodable.encodek] using h⟩

end BP19

namespace MS19Poly
open Polynomial
noncomputable def common (f : ℚ[X]) : ℕ :=
  ∏ i ∈ Finset.range (f.natDegree+1), (f.coeff i).den

lemma common_pos (f : ℚ[X]) : 0 < common f :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

lemma integer_list (f : ℚ[X]) (d : ℕ) (hd : common f ∣ d) :
    ∃ p : List ℤ, P p = C (d:ℚ) * f := by
  let g := fun i => ((d / (f.coeff i).den : ℕ) : ℤ) * (f.coeff i).num
  let p := (List.range (f.natDegree+1)).map g
  refine ⟨p,?_⟩
  ext i
  rw [coeff_at, coeff_C_mul]
  by_cases hi : i < f.natDegree+1
  · have hd' : (f.coeff i).den ∣ d :=
      (Finset.dvd_prod_of_mem (fun j => (f.coeff j).den) (Finset.mem_range.mpr hi)).trans hd
    have hnum (r : ℚ) : (r.den : ℚ) * r = r.num := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast r.den_ne_zero)).mp (Rat.num_div_den r).symm
    have hdq : ((d / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).den : ℚ) = d := by
      exact_mod_cast Nat.div_mul_cancel hd'
    dsimp only [p]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,List.getElem?_range hi]
    change (g i : ℚ) = _
    dsimp only [g]
    rw [Int.cast_mul, Int.cast_natCast, ← hdq, mul_assoc, hnum]
  · rw [at_stop _ _ (by simp [p]; omega),coeff_eq_zero_of_natDegree_lt (by omega),
        Int.cast_zero, mul_zero]

lemma encode_poly (f : Polynomial ℚ) :
    ∃ (p : List ℤ) (k : ℕ), P p = Polynomial.C ((k:ℚ)+1) * f := by
  obtain ⟨p,hp⟩ := integer_list f (common f) (dvd_refl _)
  have h : ((common f-1:ℕ):ℚ)+1 = common f := by
    exact_mod_cast Nat.sub_add_cancel (common_pos f)
  exact ⟨p,common f-1,by rw [h,hp]⟩


end MS19Poly

namespace BP19

open MS19Poly

abbrev Term := ℤ × List ℕ
abbrev Block := List Term
abbrev Code := List ℤ × List (List ℤ)

def homogeneous (d : Data) : Bool :=
  d.2.2.all fun p => p.all fun a => p.all fun b => a.2.length == b.2.length

def word (z : ℕ × List (List ℤ)) (w : List ℕ) : List ℤ :=
  w.foldr (fun i a => mul (z.2.getD (i % (z.1 + 1)) []) a) (constZ 1)

def evaluate (z : ℕ × List (List ℤ)) (p : Block) : List ℤ :=
  p.foldr (fun t a => add (mul (constZ t.1) (word z t.2)) a) (constZ 0)

def vanishes (c : Code) (i : ℕ) := divides c.1 (c.2.getD i [])

def checkBad (d : Data) (c : Code) :=
  (irred c.1 && d.2.2.all (fun p => divides c.1 (evaluate (d.1+d.2.1,c.2) p))) &&
  ((List.range (d.1+1)).all (vanishes c) &&
    (List.range (d.1+d.2.1+1)).any (fun i => !vanishes c i))

section
open Primrec

lemma prHomogeneous : Primrec homogeneous :=
  list_all (snd.comp snd) (to₂ (list_all snd (to₂ (list_all (snd.comp fst)
    (to₂ (Primrec.beq.comp (list_length.comp (snd.comp (snd.comp fst)))
      (list_length.comp (snd.comp snd))))))))

lemma prWord : Primrec₂ word :=
  to₂ (list_foldr (h := fun a : (ℕ × List (List ℤ)) × List ℕ =>
    fun w : ℕ × List ℤ => mul (a.1.2.getD (w.1 % (a.1.1 + 1)) []) w.2)
    snd (const (constZ 1))
    (to₂ (prMul.comp ((list_getD []).comp (snd.comp (fst.comp fst))
      (nat_mod.comp (fst.comp snd) (succ.comp (fst.comp (fst.comp fst))))) (snd.comp snd))))

lemma prEvaluate : Primrec₂ evaluate :=
  to₂ (list_foldr (h := fun a : (ℕ × List (List ℤ)) × Block =>
    fun w : Term × List ℤ => add (mul (constZ w.1.1) (word a.1 w.1.2)) w.2)
    snd (const (constZ 0))
    (to₂ (prAdd.comp (prMul.comp (prConstZ.comp (fst.comp (fst.comp snd)))
      (prWord.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd))))

lemma prVanishes : Primrec₂ vanishes :=
  to₂ (prDivides.comp (fst.comp fst) ((list_getD []).comp (snd.comp fst) snd))

lemma prCheckBad : Primrec₂ checkBad := by
  have n : Primrec (fun d : Data => d.1+d.2.1) := nat_add.comp fst (fst.comp snd)
  exact to₂ (Primrec.and.comp (Primrec.and.comp (prIrred.comp (fst.comp snd))
    (list_all (snd.comp (snd.comp fst))
      (to₂ (prDivides.comp (fst.comp (snd.comp fst))
        (prEvaluate.comp (Primrec.pair (n.comp (fst.comp fst)) (snd.comp (snd.comp fst))) snd)))))
    (Primrec.and.comp (list_all (list_range.comp (succ.comp (fst.comp fst)))
      (to₂ (prVanishes.comp (snd.comp fst) snd)))
      (list_any (list_range.comp (succ.comp (n.comp fst)))
        (to₂ (Primrec.not.comp (prVanishes.comp (snd.comp fst) snd))))))

end

lemma homogeneous_iff (d : Data) : homogeneous d = true ↔ Homogeneous d := by
  simp only [homogeneous, List.all_eq_true, beq_iff_eq, Homogeneous]
  constructor
  · intro h p hp
    by_cases he : ∃ a, a ∈ p
    · obtain ⟨a,ha⟩ := he
      exact ⟨a.2.length, fun t ht => h p hp t ht a ha⟩
    exact ⟨0, fun t ht => (he ⟨t,ht⟩).elim⟩
  · intro h p hp a ha b hb
    obtain ⟨_,hk⟩ := h p hp
    exact (hk a ha).trans (hk b hb).symm

abbrev Axis (d : Data) := Fin (d.1+d.2.1+1)

def Projective (d : Data) {K : Type} [Field K] (x : Axis d → K) : Prop :=
  (∀ p ∈ d.2.2, ev (d.1+d.2.1) K x p = 0) ∧
  (∀ j : Fin (d.1+1), x ⟨j.val, by omega⟩ = 0) ∧ x ≠ 0

section
open Polynomial

variable {K : Type} [Field K] [CharZero K]

noncomputable def point (d : Data) (c : Code) (t : K) : Axis d → K :=
  fun i => aeval t (P (c.2.getD i.val []))

lemma word_eq (d : Data) (c : Code) (t : K) (w : List ℕ) :
    aeval t (P (word (d.1+d.2.1,c.2) w)) =
      (w.map fun i => point d c t ⟨i % (d.1+d.2.1+1), Nat.mod_lt _ (by omega)⟩).prod := by
  induction w with
  | nil => simp [word, P_constZ]
  | cons i w ih =>
    change aeval t (P (mul (c.2.getD (i % (d.1+d.2.1+1)) []) (word (d.1+d.2.1,c.2) w))) = _
    rw [P_mul,map_mul,ih,List.map_cons,List.prod_cons]
    rfl

lemma evaluate_eq (d : Data) (c : Code) (t : K) (p : Block) :
    aeval t (P (evaluate (d.1+d.2.1,c.2) p)) =
      ev (d.1+d.2.1) K (point d c t) p := by
  induction p with
  | nil => simp [evaluate,P_constZ,ev]
  | cons a p ih =>
    change aeval t (P (add (mul (constZ a.1) (word (d.1+d.2.1,c.2) a.2))
      (evaluate (d.1+d.2.1,c.2) p))) = _
    rw [P_add,P_mul,P_constZ,map_add,map_mul,aeval_C,map_intCast,word_eq,ih]
    rfl

lemma checkBad_iff (d : Data) (c : Code) (t : K)
    (hi : Irreducible (P c.1)) (ht : aeval t (P c.1) = 0) :
    checkBad d c = true ↔ Projective d (point d c t) := by
  have hv (i : ℕ) : vanishes c i = true ↔ aeval t (P (c.2.getD i [])) = 0 := by
    rw [vanishes,divides_eq,← hi.dvd_iff_aeval_eq_zero ht]
  have hq (p : Block) : divides c.1 (evaluate (d.1+d.2.1,c.2) p) = true ↔
      ev (d.1+d.2.1) K (point d c t) p = 0 := by
    rw [divides_eq,← hi.dvd_iff_aeval_eq_zero ht,evaluate_eq]
  simp only [checkBad,Bool.and_eq_true,irred_eq,hi,true_and,List.all_eq_true,List.any_eq_true,
    List.mem_range,hq,hv]
  constructor
  · rintro ⟨hp,hj,i,hi',hv'⟩
    refine ⟨hp, fun j => hj _ j.isLt, Function.ne_iff.mpr ⟨⟨i,hi'⟩,?_⟩⟩
    intro hz
    have he := (hv i).mpr hz
    simp [he] at hv'
  · rintro ⟨hp,hj,hx⟩
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp hx
    refine ⟨hp, fun j hj' => hj ⟨j,hj'⟩,i.val,i.isLt,?_⟩
    have he : vanishes c i.val ≠ true := fun h => hi' ((hv _).mp h)
    simp [he]

end

section

open MvPolynomial

noncomputable def relation (d : Data) (p : Block) : MvPolynomial (Axis d) ℚ :=
  (p.map fun t => (t.1 : MvPolynomial (Axis d) ℚ) *
    (t.2.map fun i => X (⟨i % (d.1+d.2.1+1), Nat.mod_lt _ (by omega)⟩ : Axis d)).prod).sum

lemma relation_eq (d : Data) (p : Block) {K : Type} [Field K] [CharZero K]
    (x : Axis d → K) : aeval x (relation d p) = ev (d.1+d.2.1) K x p := by
  simp [relation,ev,map_list_sum,map_list_prod,List.map_map,Function.comp_def]

noncomputable def ideal (d : Data) : Ideal (MvPolynomial (Axis d) ℚ) :=
  Ideal.span ((relation d '' {p | p ∈ d.2.2}) ∪
    Set.range fun j : Fin (d.1+1) => (X (⟨j.val,by omega⟩ : Axis d) : MvPolynomial (Axis d) ℚ))

lemma proj_iff (d : Data) {K : Type} [Field K] [CharZero K] (x : Axis d → K) :
    Projective d x ↔ x ∈ zeroLocus K (ideal d) ∧ x ≠ 0 := by
  rw [ideal,zeroLocus_span]
  constructor
  · rintro ⟨he,hj,hn⟩
    refine ⟨?_, hn⟩
    rintro _ (⟨p,hp,rfl⟩ | ⟨j,rfl⟩)
    · exact (relation_eq d p x).trans (he p hp)
    · exact (aeval_X x _).trans (hj j)
  · rintro ⟨h,hn⟩
    refine ⟨?_,?_,hn⟩
    · intro p hp
      exact (relation_eq d p x).symm.trans
        (h _ (Set.mem_union_left _ (Set.mem_image_of_mem _ hp)))
    · intro j
      exact (aeval_X x _).symm.trans (h _ (Set.mem_union_right _ ⟨j,rfl⟩))

lemma algebraicPoint (d : Data) (hh : Homogeneous d) (h : ¬ Good d) :
    ∃ x : Axis d → AlgebraicClosure ℚ, Projective d x := by
  classical
  by_contra hf
  apply h
  refine ⟨hh,?_⟩
  intro x hp hj
  by_contra hx
  have hxc := ((proj_iff d x).mp ⟨hp,hj,hx⟩).1
  apply hx
  funext i
  have hi : X i ∈ vanishingIdeal ℚ (zeroLocus (AlgebraicClosure ℚ) (ideal d)) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    have hy0 : y = 0 := by
      by_contra hy'
      exact hf ⟨y,(proj_iff d y).mpr ⟨hy,hy'⟩⟩
    rw [aeval_X, hy0, Pi.zero_apply]
  rw [vanishingIdeal_zeroLocus_eq_radical,
    ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff] at hi
  exact (aeval_X x i).symm.trans (hi x hxc)

end

lemma scale_ev {K : Type} [Field K] (n : ℕ) (x : Fin (n+1) → K) (a : K)
    (p : Block) (k : ℕ) (hp : ∀ t ∈ p, t.2.length = k) :
    ev n K (fun i => a * x i) p = a ^ k * ev n K x p := by
  induction p with
  | nil => simp [ev]
  | cons t p ih =>
    have hw (w : List ℕ) :
        (w.map fun i => a * x ⟨i % (n+1),Nat.mod_lt _ (by omega)⟩).prod =
        a ^ w.length * (w.map fun i => x ⟨i % (n+1),Nat.mod_lt _ (by omega)⟩).prod := by
      induction w with
      | nil => simp
      | cons b w h =>
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.length_cons,h,pow_succ]
        ring
    specialize ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    simp only [ev,List.map_cons,List.sum_cons] at ih ⊢
    rw [hw,hp t List.mem_cons_self,ih]
    ring

lemma scale_point (d : Data) {K : Type} [Field K] (hh : Homogeneous d)
    (x : Axis d → K) (hx : Projective d x) (a : K) (ha : a ≠ 0) :
    Projective d (fun i => a*x i) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk⟩ := hh p hp
    rw [scale_ev _ x a p k hk, hx.1 p hp,mul_zero]
  · intro j
    exact mul_eq_zero_of_right a (hx.2.1 j)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.2
    exact Function.ne_iff.mpr ⟨i,mul_ne_zero ha hi⟩

section

open Polynomial IntermediateField

lemma encode_vector (d : Data) (x : Axis d → AlgebraicClosure ℚ) :
    ∃ (t : AlgebraicClosure ℚ) (c : Code) (a : AlgebraicClosure ℚ),
      Irreducible (P c.1) ∧ aeval t (P c.1) = 0 ∧
      a ≠ 0 ∧ point d c t = fun i => a * x i := by
  classical
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨u,hu⟩ := Field.exists_primitive_element ℚ E
  let t : AlgebraicClosure ℚ := u
  have ht : IsIntegral ℚ t := Algebra.IsIntegral.isIntegral _
  have hE : IntermediateField.adjoin ℚ ({t} : Set (AlgebraicClosure ℚ)) = E := by
    simpa only [lift_adjoin_simple,lift_top] using congrArg IntermediateField.lift hu
  have hi (i : Axis d) : ∃ f : ℚ[X], aeval t f = x i := by
    have hxi : x i ∈ (IntermediateField.adjoin ℚ
        ({t} : Set (AlgebraicClosure ℚ))).toSubalgebra := by
      rw [hE]
      exact IntermediateField.mem_adjoin_of_mem _ ⟨i,rfl⟩
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval,AlgHom.mem_range] at hxi
    exact hxi
  choose f hf using hi
  let D := ∏ i, common (f i)
  have hD : 0 < D := Finset.prod_pos fun i _ => common_pos (f i)
  have hl (i : Axis d) : ∃ l : List ℤ, P l = C (D:ℚ) * f i :=
    integer_list _ D (Finset.dvd_prod_of_mem (fun j => common (f j)) (Finset.mem_univ i))
  choose l hL using hl
  obtain ⟨p,k,hp⟩ := encode_poly (minpoly ℚ t)
  have hir : Irreducible (P p) := by
    have hu' : IsUnit (C ((k:ℚ)+1) : ℚ[X]) :=
      IsUnit.map C (isUnit_iff_ne_zero.mpr (by positivity))
    rw [hp,irreducible_isUnit_mul hu']
    exact minpoly.irreducible ht
  have hpt : aeval t (P p) = 0 := by
    rw [hp,map_mul,minpoly.aeval,mul_zero]
  refine ⟨t,(p,List.ofFn l),D,hir,hpt,by exact_mod_cast hD.ne',?_⟩
  funext i
  change aeval t (P ((List.ofFn l).getD i.val [])) = (D : AlgebraicClosure ℚ) * x i
  have hat : (List.ofFn l).getD i.val [] = l i := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn]; rfl
  rw [hat,hL,map_mul,aeval_C,map_natCast,hf]

lemma neg_iff (d : Data) (hh : Homogeneous d) :
    (∃ c, checkBad d c = true) ↔ ¬ Good d := by
  constructor
  · rintro ⟨c,hc⟩ hg
    have hi : Irreducible (P c.1) := by
      have h' := hc
      simp only [checkBad,Bool.and_eq_true,irred_eq] at h'
      exact h'.1.1
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (P c.1)
      (degree_pos_of_irreducible hi).ne'
    have h := (checkBad_iff d c t hi ht).mp hc
    exact h.2.2 (hg.2 _ h.1 h.2.1)
  · intro h
    obtain ⟨x,hx⟩ := algebraicPoint d hh h
    obtain ⟨t,c,a,hi,ht,ha,hp⟩ := encode_vector d x
    refine ⟨c,(checkBad_iff d c t hi ht).mpr ?_⟩
    rw [hp]
    exact scale_point d hh x hx a ha

end

end BP19

namespace BP19

open Computable

lemma combine (p : Data → ℕ → Bool) (hp : Computable₂ p)
    (hs : ∀ d : Data, Homogeneous d → ((∃ n, p d n = true) ↔ Good d)) :
    ∃ f : Data → ℕ, Computable f ∧ ∀ d : Data, (f d = 1 ↔ Good d) := by
  let dec := fun n => (Encodable.decode (α := Code) n).getD ([],[])
  let test (d : Data) (n : ℕ) : Option ℕ :=
    cond (homogeneous d) (cond (p d n) (some 1)
      (cond (checkBad d (dec n)) (some 0) none)) (some 0)
  have hd : Computable dec :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const ([],[]))).to_comp
  have ht : Computable₂ test :=
    to₂ (Computable.cond (prHomogeneous.to_comp.comp fst)
      (Computable.cond (hp.comp fst snd) (const (some 1))
        (Computable.cond (prCheckBad.to_comp.comp fst (hd.comp snd))
          (const (some 0)) (const none))) (const (some 0)))
  have hh : ∀ d : Data, (Nat.rfindOpt (test d)).Dom := by
    intro d
    apply Nat.rfindOpt_dom.mpr
    by_cases h : homogeneous d = true
    · have hom := (homogeneous_iff _).mp h
      by_cases hg : Good d
      · obtain ⟨n,hn⟩ := (hs d hom).mpr hg
        exact ⟨n,1, by simp [test,h,hn]⟩
      · obtain ⟨c,hc⟩ := (neg_iff d hom).mpr hg
        have hn : p d (Encodable.encode c) ≠ true :=
          fun he => hg ((hs d hom).mp ⟨_,he⟩)
        have hdc : dec (Encodable.encode c) = c :=
          congrArg (fun z : Option Code => z.getD ([],[])) (Encodable.encodek c)
        exact ⟨Encodable.encode c,0,by simp [test,h,hn,hdc,hc]⟩
    · exact ⟨0,0,by simp [test,h]⟩
  let f (d : Data) := (Nat.rfindOpt (test d)).get (hh d)
  have hf : ∀ d : Data, f d ∈ Nat.rfindOpt (test d) := fun d => ⟨hh d,rfl⟩
  refine ⟨f,(Partrec.rfindOpt ht).of_eq_tot hf,?_⟩
  intro d
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (hf d)
  change test d n = some (f d) at hn
  by_cases h : homogeneous d = true
  · have hom := (homogeneous_iff _).mp h
    by_cases h' : p d n = true
    · have hg := (hs d hom).mp ⟨n,h'⟩
      simp [test,h,h'] at hn
      exact iff_of_true hn.symm hg
    · by_cases hc : checkBad d (dec n) = true
      · have hg := (neg_iff d hom).mp ⟨_,hc⟩
        simp [test,h,h',hc] at hn
        rw [← hn]
        exact iff_of_false (by decide) hg
      · simp [test,h,h',hc] at hn
  · simp [test,h] at hn
    rw [← hn]
    exact iff_of_false (by decide) (fun hg => h ((homogeneous_iff d).mpr hg.1))

end BP19

theorem Conjectures.Erdos.Ms19BasepointTest : (
by
  classical
  exact
    let Data := ℕ × ℕ × List (List (ℤ × List ℕ))
    let ev := fun (N : ℕ) (K : Type) [Field K] (x : Fin (N+1) → K) (p : List (ℤ × List ℕ)) =>
      (p.map fun t => (t.1 : K) * (t.2.map fun i => x ⟨i % (N+1), Nat.mod_lt _ (by omega)⟩).prod).sum
    let good := fun d : Data =>
      let m := d.1
      let n := d.2.1
      (∀ p ∈ d.2.2, ∃ k : ℕ, ∀ t ∈ p, t.2.length = k) ∧
      ∀ x : Fin (m+n+1) → ℂ, (∀ p ∈ d.2.2, ev (m+n) ℂ x p = 0) →
        (∀ j : Fin (m+1), x ⟨j.val, by omega⟩ = 0) → x = 0
    ∃ f : Data → ℕ, Computable f ∧ ∀ d : Data, (f d = 1 ↔ good d)
) := by
  obtain ⟨p,hp,hs⟩ := BP19.pos
  exact BP19.combine p hp hs
