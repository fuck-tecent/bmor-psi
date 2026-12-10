import Conjectures.Goldbach.FqMonicThreeIrreducibles.CurveAuxiliary
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Tactic.Ring

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

noncomputable def mixedHasse (P : Polynomial (Polynomial k)) (i h : ℕ) : Polynomial (Polynomial k) :=
  rowPolynomial (n := P.natDegree+1) (fun j => hasseDeriv i ((hasseDeriv h P).coeff j.val))

theorem mixedHasseRow (P : Polynomial (Polynomial k)) (i h j : ℕ) :
    (mixedHasse P i h).coeff j = hasseDeriv i ((hasseDeriv h P).coeff j) := by
  unfold mixedHasse
  rw [rowPolynomialCoeff]
  by_cases hj : j < P.natDegree+1
  · rw [dite_eq_left hj]
  · rw [dite_eq_right hj, hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j+h),
      mul_zero, map_zero]

theorem mixedHasseCoeff (P : Polynomial (Polynomial k)) (i h s l : ℕ) :
    ((mixedHasse P i h).coeff s).coeff l =
      ((l+i).choose i : k) * ((s+h).choose h : k) * ((P.coeff (s+h)).coeff (l+i)) := by
  rw [mixedHasseRow, hasseDeriv_coeff, hasseDeriv_coeff, coeff_natCast_mul, mul_assoc]

theorem planeBudgetCoeffIff (P : Polynomial (Polynomial k)) (t : ℕ) :
    planeBudget P t ↔ ∀ j i, (P.coeff j).coeff i ≠ 0 → i+j ≤ t := by
  constructor
  · intro h j i hji
    have hn : P.coeff j ≠ 0 := fun e => hji (by rw [e, coeff_zero])
    exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hji) j).trans (h j hn)
  · intro h j hn
    exact h j (P.coeff j).natDegree (by simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hn)

theorem mixedHasseSupport (P : Polynomial (Polynomial k)) (t i h s l : ℕ)
    (hp : planeBudget P t) (hz : ((mixedHasse P i h).coeff s).coeff l ≠ 0) :
    l+s+i+h ≤ t := by
  rw [mixedHasseCoeff] at hz
  have hb := (planeBudgetCoeffIff P t).mp hp _ _ (right_ne_zero_of_mul hz)
  omega

theorem mixedHasseBudget (P : Polynomial (Polynomial k)) (t i h : ℕ) (hp : planeBudget P t) :
    planeBudget (mixedHasse P i h) (t-i-h) := by
  apply (planeBudgetCoeffIff _ _).mpr
  intro s l hx
  have hb := mixedHasseSupport P t i h s l hp hx
  omega

theorem mixedHasseEval (P : Polynomial (Polynomial k)) (x y : k) (i h : ℕ) :
    planeEval (mixedHasse P i h) x y =
      (hasseDeriv i ((hasseDeriv h P).eval (C y))).eval x := by
  classical
  let G := hasseDeriv h P
  have hg : G.natDegree < P.natDegree+1 := by
    have hn := natDegree_hasseDeriv_le P h
    dsimp [G]
    omega
  have hh (j : ℕ) : hasseDeriv i (G.coeff j * (C y)^j) = (y^j) • (hasseDeriv i (G.coeff j)) := by
    rw [mul_comm, ← C_pow, ← smul_eq_C_mul, map_smul]
  change _ = (hasseDeriv i (G.eval (C y))).eval x
  rw [eval_eq_sum_range' hg, map_sum, eval_finsetSum]
  unfold planeEval mixedHasse rowPolynomial
  rw [Polynomial.map_sum, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_monomial, eval_monomial, hh, eval_smul, smul_eq_mul, mul_comm]
  rfl

theorem mixedHasseTaylorCoefficient (P : Polynomial (Polynomial k)) (x y : k) (i h : ℕ) :
    PowerSeries.coeff i ((taylor (PowerSeries.C y) (P.map (branchTranslate x))).coeff h) =
      planeEval (mixedHasse P i h) x y := by
  have hC : branchTranslate x (C y) = PowerSeries.C y := by
    change ((taylor x (C y) : Polynomial k) : PowerSeries k) = _
    rw [taylor_C, coe_C]
  rw [mixedHasseEval, taylor_coeff, hasseDeriv_map, ←hC, eval_map_apply]
  change PowerSeries.coeff i (((taylor x ((hasseDeriv h P).eval (C y))) : Polynomial k) : PowerSeries k) = _
  rw [coeff_coe, taylor_coeff]

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open scoped BigOperators

variable {R : Type*} [CommRing R]

def jetOperator (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p U : R) : R :=
  ∑ z ∈ S, c z * p^z.1 * U^z.2

theorem jetOperatorCongruent (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p a U V : R)
    (h : a ∣ U-V) : a ∣ jetOperator S c p U - jetOperator S c p V := by
  unfold jetOperator
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro z _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow _ _ _)) _

theorem jetPowerExtra (p U V : R) (r n : ℕ) (hn : 2 ≤ n) (hu : p ∣ U) (hv : p ∣ V)
    (h : p^r ∣ U-V) : p^(r+1) ∣ U^n - V^n := by
  obtain ⟨m, hm⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  rw [hm]
  have h1 := mul_dvd_mul hu (h.trans (sub_dvd_pow_sub_pow U V (m+1)))
  have h2 := mul_dvd_mul (hv.trans (dvd_pow_self V (Nat.succ_ne_zero m))) h
  have hsplit : U^(m+2) - V^(m+2) =
      U * (U^(m+1) - V^(m+1)) + V^(m+1) * (U-V) := by ring
  rw [hsplit, pow_succ']
  exact dvd_add h1 h2

theorem jetOperatorContract (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p U V : R) (r : ℕ)
    (hs : ∀ z ∈ S, 2 ≤ 2*z.1+z.2) (hu : p ∣ U) (hv : p ∣ V) (h : p^r ∣ U-V) :
    p^(r+1) ∣ jetOperator S c p U - jetOperator S c p V := by
  unfold jetOperator
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro z hz
  rw [← mul_sub, mul_assoc]
  apply dvd_mul_of_dvd_right _ _
  by_cases h0 : z.1 = 0
  · simp only [h0, pow_zero, one_mul]
    have he := hs z hz
    exact jetPowerExtra p U V r z.2 (by omega) hu hv h
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_pow_self p h0) (h.trans (sub_dvd_pow_sub_pow _ _ _))

theorem jetOperatorPositive (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p U : R)
    (hs : ∀ z ∈ S, 2 ≤ 2*z.1+z.2) (hu : p ∣ U) : p ∣ jetOperator S c p U := by
  apply Finset.dvd_sum
  intro z hz
  by_cases h0 : z.1 = 0
  · have he := hs z hz
    exact dvd_mul_of_dvd_right (hu.trans (dvd_pow_self U (by omega : z.2 ≠ 0))) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p h0) _) _

def iterateJet (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p : R) : ℕ → R
  | 0 => 0
  | n+1 => -jetOperator S c p (iterateJet S c p n)

theorem iterateJetPositive (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p : R)
    (hs : ∀ z ∈ S, 2 ≤ 2*z.1+z.2) (n : ℕ) : p ∣ iterateJet S c p n := by
  induction n with
  | zero => exact dvd_zero _
  | succ n ih => exact (dvd_neg.mpr (jetOperatorPositive S c p _ hs ih))

theorem iterateJetApprox (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p Y : R)
    (hs : ∀ z ∈ S, 2 ≤ 2*z.1+z.2) (hY : p ∣ Y) (he : Y = -jetOperator S c p Y)
    (n : ℕ) : p^(n+1) ∣ iterateJet S c p n - Y := by
  induction n with
  | zero => simpa [iterateJet] using hY
  | succ n ih =>
    change p^((n+1)+1) ∣ -jetOperator S c p (iterateJet S c p n) - Y
    conv_rhs => rhs; rw [he]
    rw [neg_sub_neg, ← neg_sub, dvd_neg]
    exact jetOperatorContract S c p _ _ _ hs (iterateJetPositive S c p hs n) hY ih

theorem jetOperatorMap {S' : Type*} [CommRing S'] (φ : R →+* S')
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p Y : R) :
    φ (jetOperator S c p Y) = jetOperator S (fun z => φ (c z)) (φ p) (φ Y) := by
  simp only [jetOperator, map_sum, map_mul, map_pow]

theorem iterateJetMap {S' : Type*} [CommRing S'] (φ : R →+* S')
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → R) (p : R) (n : ℕ) :
    φ (iterateJet S c p n) = iterateJet S (fun z => φ (c z)) (φ p) n := by
  induction n with
  | zero => exact map_zero φ
  | succ n ih => rw [iterateJet, iterateJet, map_neg, jetOperatorMap, ih]

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

def jetSquare (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (t+1)).product (Finset.range (t+1))

def jetNonlinear (t : ℕ) : Finset (ℕ × ℕ) :=
  (jetSquare t).filter (fun z => 2 ≤ 2*z.1+z.2)

theorem planeBudgetVertical (P : Polynomial (Polynomial k)) {t : ℕ} (h : planeBudget P t) :
    P.natDegree ≤ t := by
  by_cases hz : P = 0
  · simp [hz]
  · have hh := h P.natDegree (by simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr hz))
    omega

theorem mixedHasseVanishBeyond (P : Polynomial (Polynomial k)) (t i h : ℕ)
    (hp : planeBudget P t) (hbad : t < i+h) : mixedHasse P i h = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro b
  rw [coeff_zero]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro s
  rw [coeff_zero]
  by_contra hn
  have hz := mixedHasseSupport P t i h b s hp hn
  omega

theorem mixedHasseOrigins (P : Polynomial (Polynomial k)) :
    mixedHasse P 0 0 = P ∧ mixedHasse P 0 1 = P.derivative := by
  constructor <;> apply AddMonoidAlgebra.ext <;> apply Finsupp.ext <;> intro s <;>
    simp only [mixedHasseRow, hasseDeriv_zero, hasseDeriv_one, LinearMap.id_apply]

theorem fullMixedTaylor (P : Polynomial (Polynomial k)) (t : ℕ) (hp : planeBudget P t)
    (x y : k) (U : PowerSeries k) :
    branchValueHom x U P =
      jetOperator (jetSquare t) (fun z => PowerSeries.C (planeEval (mixedHasse P z.1 z.2) x y))
        PowerSeries.X (U - PowerSeries.C y) := by
  classical
  let G := taylor (PowerSeries.C y) (P.map (branchTranslate x))
  have hG : G.natDegree < t+1 := by
    dsimp only [G]
    rw [natDegree_taylor]
    exact (natDegree_map_le.trans (planeBudgetVertical P hp)).trans_lt (Nat.lt_succ_self t)
  have hrow (h : ℕ) : G.coeff h = ∑ i ∈ Finset.range (t+1),
      PowerSeries.C (planeEval (mixedHasse P i h) x y) * PowerSeries.X^i := by
    apply PowerSeries.ext
    intro s
    rw [map_sum, mixedHasseTaylorCoefficient]
    simp_rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hs : s ∈ Finset.range (t+1)
    · simp [hs]
    · have hh : t < s+h := by have hb := Finset.mem_range.not.mp hs; omega
      rw [mixedHasseVanishBeyond P t s h hp hh]
      simp [planeEval, hs]
  change (P.map (branchTranslate x)).eval U = _
  rw [← taylor_eval_sub (PowerSeries.C y) (P.map (branchTranslate x)) U]
  change G.eval (U-PowerSeries.C y) = _
  rw [eval_eq_sum_range' hG]
  simp_rw [hrow, Finset.sum_mul]
  rw [jetOperator, jetSquare, Finset.product_eq_sprod, Finset.sum_product_right]

theorem scaledJetOperator {R : Type*} [CommRing R] (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → R) (p U d : R) :
    jetOperator S c (d^2*p) (d*U) =
      jetOperator S (fun z => c z * d^(2*z.1+z.2)) p U := by
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  rw [mul_pow, mul_pow, pow_add, pow_mul]
  ring

theorem rescaleConstant (a c : k) : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn
  · simp [hn]
  · simp

noncomputable def normalizedOrdinate (d y : k) (U : PowerSeries k) : PowerSeries k :=
  PowerSeries.C d⁻¹ * PowerSeries.rescale (d^2) (U-PowerSeries.C y)

theorem normalizedMultiply (d y : k) (hd : d ≠ 0) (U : PowerSeries k) :
    PowerSeries.C d * normalizedOrdinate d y U = PowerSeries.rescale (d^2) (U-PowerSeries.C y) := by
  rw [normalizedOrdinate, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd, map_one, one_mul]

theorem normalizedAtOrigin (d y : k) (U : PowerSeries k) (hy : PowerSeries.constantCoeff U = y) :
    PowerSeries.X ∣ normalizedOrdinate d y U := by
  apply PowerSeries.X_dvd_iff.mpr
  rw [normalizedOrdinate, map_mul, PowerSeries.constantCoeff_C]
  have hz : PowerSeries.constantCoeff (PowerSeries.rescale (d^2) (U-PowerSeries.C y)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hy, PowerSeries.constantCoeff_C, sub_self, mul_zero]
  rw [hz,mul_zero]

theorem scaledMixedTaylor (P : Polynomial (Polynomial k)) (t : ℕ) (hp : planeBudget P t)
    (x y d : k) (hd : d ≠ 0) (U : PowerSeries k) :
    PowerSeries.rescale (d^2) (branchValueHom x U P) =
      jetOperator (jetSquare t) (fun z => PowerSeries.C (planeEval (mixedHasse P z.1 z.2) x y) *
        PowerSeries.C d ^ (2*z.1+z.2)) PowerSeries.X (normalizedOrdinate d y U) := by
  rw [fullMixedTaylor P t hp x y U, jetOperatorMap]
  simp_rw [rescaleConstant]
  rw [PowerSeries.rescale_X, map_pow, ← normalizedMultiply d y hd U, scaledJetOperator]

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem splitNormalizedJet {R : Type*} [CommRing R] (t : ℕ) (ht : 0 < t)
    (D : ℕ × ℕ → R) (d p U : R) (h0 : D (0,0) = 0) (h1 : D (0,1) = d) :
    jetOperator (jetSquare t) (fun z => D z * d^(2*z.1+z.2)) p U =
      d^2 * (U + jetOperator (jetNonlinear t) (fun z => D z * d^(2*z.1+z.2-2)) p U) := by
  classical
  have hmem : (0,1) ∈ jetSquare t := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have term (z : ℕ × ℕ) :
      D z * d^(2*z.1+z.2) * p^z.1 * U^z.2 =
        (if z = (0,1) then d^2*U else 0) +
          (if 2 ≤ 2*z.1+z.2 then d^2*(D z*d^(2*z.1+z.2-2)*p^z.1*U^z.2) else 0) := by
    by_cases hz : 2 ≤ 2*z.1+z.2
    · have hn : z ≠ (0,1) := fun e => by simp [e] at hz
      have hpow : d^(2*z.1+z.2) = d^2 * d^(2*z.1+z.2-2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [ite_eq_right hn, ite_eq_left hz, zero_add, hpow]
      ring
    · obtain ⟨i,j⟩ := z
      change ¬ 2 ≤ 2*i+j at hz
      have hi : i = 0 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      subst i
      rcases hj with rfl | rfl <;> simp [h0,h1,pow_succ]
  unfold jetOperator jetNonlinear
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_filter, mul_add, Finset.mul_sum]
  simp [hmem, mul_ite]

variable {k : Type*} [Field k]

noncomputable def clearedScalar (P δ : Polynomial (Polynomial k)) (e : ℕ) (z : ℕ × ℕ) :
    PowerSeries (Polynomial (Polynomial k)) :=
  PowerSeries.C (mixedHasse P z.1 z.2 * δ^(2*z.1+z.2-e))

noncomputable def pointValueHom (x y : k) : Polynomial (Polynomial k) →+* k :=
  (evalRingHom y).comp (mapRingHom (evalRingHom x))

theorem mappedScalar (P δ : Polynomial (Polynomial k)) (x y : k) (e : ℕ) (z : ℕ × ℕ) :
    PowerSeries.map (pointValueHom x y) (clearedScalar P δ e z) =
      PowerSeries.C (planeEval (mixedHasse P z.1 z.2) x y) *
        PowerSeries.C (planeEval δ x y)^(2*z.1+z.2-e) := by
  unfold clearedScalar
  rw [PowerSeries.map_C, map_mul, map_pow, map_mul, map_pow]
  rfl

theorem normalizedFixesBranch (F : Polynomial (Polynomial k)) (d : ℕ) (hd : 0 < d)
    (hF : planeBudget F d) (x y : k) (hzero : planeEval F x y = 0)
    (hδ : planeEval F.derivative x y ≠ 0) (U : PowerSeries k) (he : branchValueHom x U F = 0) :
    normalizedOrdinate (planeEval F.derivative x y) y U =
      -(jetOperator (jetNonlinear d) (fun z => PowerSeries.map (pointValueHom x y)
        (clearedScalar F F.derivative 2 z)) PowerSeries.X
          (normalizedOrdinate (planeEval F.derivative x y) y U)) := by
  let D (z : ℕ × ℕ) := PowerSeries.C (planeEval (mixedHasse F z.1 z.2) x y)
  let δ := planeEval F.derivative x y
  have h0 : D (0,0) = 0 := by simp [D, (mixedHasseOrigins F).1, hzero]
  have h1 : D (0,1) = PowerSeries.C δ := by simp [D,δ,(mixedHasseOrigins F).2]
  have hn : (PowerSeries.C δ : PowerSeries k) ≠ 0 := fun h =>
    hδ (PowerSeries.C_injective (h.trans (map_zero PowerSeries.C).symm))
  have h := scaledMixedTaylor F d hF x y δ hδ U
  rw [he,map_zero] at h
  change 0 = jetOperator (jetSquare d) (fun z => D z*(PowerSeries.C δ)^(2*z.1+z.2)) _
    (normalizedOrdinate δ y U) at h
  rw [splitNormalizedJet d hd D (PowerSeries.C δ) _ _ h0 h1] at h
  have hh := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hn)
  apply eq_neg_of_add_eq_zero_left
  simp only [mappedScalar]
  exact hh

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

noncomputable def universalBranchIterate (F : Polynomial (Polynomial k)) (d n : ℕ) :
    PowerSeries (Polynomial (Polynomial k)) :=
  iterateJet (jetNonlinear d) (clearedScalar F F.derivative 2) PowerSeries.X n

noncomputable def universalHasseNumerator (F P : Polynomial (Polynomial k)) (d t r : ℕ) :
    Polynomial (Polynomial k) :=
  PowerSeries.coeff r (jetOperator (jetSquare t) (clearedScalar P F.derivative 0) PowerSeries.X
    (universalBranchIterate F d r))

theorem universalNumeratorSpecializes [Fintype k] (F P : Polynomial (Polynomial k)) (d t r : ℕ)
    (hd : 0 < d) (hF : planeBudget F d) (hP : planeBudget P t) :
    representsBranchCoefficient F P (universalHasseNumerator F P d t r) r := by
  classical
  intro x y hy U hyU hroot
  let δ := planeEval F.derivative x y
  let Y := normalizedOrdinate δ y U
  let φ := pointValueHom x y
  let Cj := fun z => PowerSeries.map φ (clearedScalar F F.derivative 2 z)
  let Cd := fun z => PowerSeries.map φ (clearedScalar P F.derivative 0 z)
  let Yit := iterateJet (jetNonlinear d) Cj PowerSeries.X r
  have hn : δ ≠ 0 := (Finset.mem_filter.mp hy).2
  have hzero : planeEval F x y = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have hfix : Y = -(jetOperator (jetNonlinear d) Cj PowerSeries.X Y) :=
    normalizedFixesBranch F d hd hF x y hzero hn U hroot
  have eapprox : (PowerSeries.X : PowerSeries k)^(r+1) ∣ Yit-Y := iterateJetApprox
    (jetNonlinear d) Cj PowerSeries.X Y (fun _ ha => (Finset.mem_filter.mp ha).2)
    (normalizedAtOrigin _ _ U hyU) hfix r
  have hout := jetOperatorCongruent (jetSquare t) Cd PowerSeries.X _ Yit Y eapprox
  have hc := PowerSeries.X_pow_dvd_iff.mp hout r (Nat.lt_succ_self r)
  rw [map_sub, sub_eq_zero] at hc
  have hid : jetOperator (jetSquare t) Cd PowerSeries.X Y = PowerSeries.rescale (δ^2) (branchValueHom x U P) := by
    dsimp only [Cd,φ,Y]
    simp_rw [mappedScalar, Nat.sub_zero]
    exact (scaledMixedTaylor P t hP x y δ hn U).symm
  have hmap : planeEval (universalHasseNumerator F P d t r) x y =
        PowerSeries.coeff r (jetOperator (jetSquare t) Cd PowerSeries.X Yit) := by
    change φ (PowerSeries.coeff r _) = _
    rw [← PowerSeries.coeff_map, jetOperatorMap]
    dsimp only [universalBranchIterate]
    rw [iterateJetMap, PowerSeries.map_X]
  rw [hmap, hc, hid, PowerSeries.coeff_rescale, ←pow_mul]

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

/-- A negative budget forces the entire plane polynomial to vanish. -/
def planeIntBudget (P : Polynomial (Polynomial k)) (c : ℤ) : Prop :=
  ∀ j i : ℕ, (P.coeff j).coeff i ≠ 0 → (i : ℤ) + j ≤ c

theorem planeIntBudgetNat {P : Polynomial (Polynomial k)} {n : ℕ} :
    planeIntBudget P (n : ℤ) ↔ planeBudget P n := by
  rw [planeBudgetCoeffIff]
  constructor
  · intro h j i hz
    exact_mod_cast h j i hz
  · intro h j i hz
    exact_mod_cast h j i hz

theorem planeIntBudgetMono {P : Polynomial (Polynomial k)} {a b : ℤ}
    (hp : planeIntBudget P a) (hab : a ≤ b) : planeIntBudget P b :=
  fun j i hz => (hp j i hz).trans hab

theorem planeIntBudgetZero (c : ℤ) : planeIntBudget (0 : Polynomial (Polynomial k)) c := by
  intro j i hz
  exact (hz (by simp)).elim

theorem planeIntBudgetOne : planeIntBudget (1 : Polynomial (Polynomial k)) 0 := by
  apply (planeIntBudgetNat (n := 0)).2
  simpa using planeBudgetMonomial (1 : Polynomial k) 0

theorem planeIntBudgetNonneg {P : Polynomial (Polynomial k)} {a : ℤ}
    (hp : planeIntBudget P a) (hn : P ≠ 0) : 0 ≤ a := by
  have hk : P.coeff P.natDegree ≠ 0 := by
    simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hn
  have hj : (P.coeff P.natDegree).coeff (P.coeff P.natDegree).natDegree ≠ 0 := by
    simpa only [coeff_natDegree] using leadingCoeff_ne_zero.mpr hk
  have h := hp _ _ hj
  omega

theorem planeIntBudgetAdd {P Q : Polynomial (Polynomial k)} {a : ℤ}
    (hp : planeIntBudget P a) (hq : planeIntBudget Q a) : planeIntBudget (P + Q) a := by
  intro j i hz
  simp only [coeff_add] at hz
  by_cases h : (P.coeff j).coeff i = 0
  · exact hq j i (by simpa only [h, zero_add] using hz)
  · exact hp j i h

theorem planeIntBudgetNeg {P : Polynomial (Polynomial k)} {a : ℤ}
    (hp : planeIntBudget P a) : planeIntBudget (-P) a := by
  intro j i hz
  exact hp j i (by simpa only [coeff_neg, neg_ne_zero] using hz)

theorem planeIntBudgetFinsetSum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial k))
    (a : ℤ) (h : ∀ i ∈ s, planeIntBudget (f i) a) : planeIntBudget (∑ i ∈ s, f i) a := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using planeIntBudgetZero (k := k) a
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact planeIntBudgetAdd (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem planeIntBudgetMul {P Q : Polynomial (Polynomial k)} {a b : ℤ}
    (hp : planeIntBudget P a) (hq : planeIntBudget Q b) : planeIntBudget (P*Q) (a+b) := by
  by_cases hP : P = 0
  · rw [hP, zero_mul]
    exact planeIntBudgetZero _
  by_cases hQ : Q = 0
  · rw [hQ, mul_zero]
    exact planeIntBudgetZero _
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (planeIntBudgetNonneg hp hP)
  obtain ⟨B, rfl⟩ := Int.eq_ofNat_of_zero_le (planeIntBudgetNonneg hq hQ)
  have h := (planeIntBudgetNat).2 (planeBudgetMul (planeIntBudgetNat.mp hp) (planeIntBudgetNat.mp hq))
  simpa only [Nat.cast_add] using h

theorem planeIntBudgetPow {P : Polynomial (Polynomial k)} {a : ℤ}
    (hp : planeIntBudget P a) (n : ℕ) : planeIntBudget (P^n) ((n : ℤ)*a) := by
  induction n with
  | zero => simpa using (planeIntBudgetOne (k := k))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using planeIntBudgetMul ih hp

theorem planeIntBudgetMixed {P : Polynomial (Polynomial k)} {t : ℕ}
    (hp : planeBudget P t) (n b : ℕ) :
    planeIntBudget (mixedHasse P n b) ((t : ℤ)-n-b) := by
  intro j i hz
  have h := mixedHasseSupport P t n b j i hp hz
  omega

/-- Every nonzero plane monomial in coefficient r has total degree at most l*r+c. -/
def planeWBound (S : PowerSeries (Polynomial (Polynomial k))) (l c : ℤ) : Prop :=
  ∀ r : ℕ, planeIntBudget (PowerSeries.coeff r S) (l*r+c)

theorem planeWBoundMono {S : PowerSeries (Polynomial (Polynomial k))} {l a b : ℤ}
    (h : planeWBound S l a) (hab : a ≤ b) : planeWBound S l b :=
  fun r => planeIntBudgetMono (h r) (by omega)

theorem planeWBoundZero (l c : ℤ) : planeWBound (0 : PowerSeries (Polynomial (Polynomial k))) l c := by
  intro r
  rw [map_zero]
  exact planeIntBudgetZero _

theorem planeWBoundOne (l : ℤ) : planeWBound (1 : PowerSeries (Polynomial (Polynomial k))) l 0 := by
  intro r
  rw [PowerSeries.coeff_one]
  by_cases h : r = 0
  · subst r
    simpa using (planeIntBudgetOne (k := k))
  · rw [ite_eq_right h]
    exact planeIntBudgetZero _

theorem planeWBoundAdd {S T : PowerSeries (Polynomial (Polynomial k))} {l a : ℤ}
    (h : planeWBound S l a) (g : planeWBound T l a) : planeWBound (S+T) l a := by
  intro r
  rw [map_add]
  exact planeIntBudgetAdd (h r) (g r)

theorem planeWBoundAddMax {S T : PowerSeries (Polynomial (Polynomial k))} {l a b : ℤ}
    (h : planeWBound S l a) (g : planeWBound T l b) : planeWBound (S+T) l (max a b) :=
  planeWBoundAdd (planeWBoundMono h (le_max_left _ _)) (planeWBoundMono g (le_max_right _ _))

theorem planeWBoundNeg {S : PowerSeries (Polynomial (Polynomial k))} {l a : ℤ}
    (h : planeWBound S l a) : planeWBound (-S) l a := by
  intro r
  rw [map_neg]
  exact planeIntBudgetNeg (h r)

theorem planeWBoundFinsetSum {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries (Polynomial (Polynomial k))) (l a : ℤ)
    (h : ∀ i ∈ s, planeWBound (f i) l a) : planeWBound (∑ i ∈ s, f i) l a := by
  intro r
  rw [map_sum]
  exact planeIntBudgetFinsetSum _ _ _ (fun i hi => h i hi r)

theorem planeWBoundMul {S T : PowerSeries (Polynomial (Polynomial k))} {l a b : ℤ}
    (h : planeWBound S l a) (g : planeWBound T l b) : planeWBound (S*T) l (a+b) := by
  intro r
  rw [PowerSeries.coeff_mul]
  apply planeIntBudgetFinsetSum
  intro p hp
  have e := Finset.mem_antidiagonal.mp hp
  have he : (l*(p.1 : ℤ)+a)+(l*(p.2 : ℤ)+b) = l*(r : ℤ)+(a+b) := by
    rw [← e, Nat.cast_add]
    ring
  exact he ▸ planeIntBudgetMul (h p.1) (g p.2)

theorem planeWBoundPow {S : PowerSeries (Polynomial (Polynomial k))} {l a : ℤ}
    (h : planeWBound S l a) (n : ℕ) : planeWBound (S^n) l ((n : ℤ)*a) := by
  induction n with
  | zero => simpa using planeWBoundOne (k := k) l
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using planeWBoundMul ih h

theorem planeWBoundShift {G : Polynomial (Polynomial k)} (n : ℕ) (l a : ℤ) :
    planeWBound (PowerSeries.C G * PowerSeries.X^n) l a ↔ planeIntBudget G (l*n+a) := by
  constructor
  · intro h
    have H := h n
    rwa [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl] at H
  · intro h r
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases hr : r = n
    · subst r
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right hr]
      exact planeIntBudgetZero _


theorem planeWBoundCoeffNat {S : PowerSeries (Polynomial (Polynomial k))} {l a : ℤ}
    (h : planeWBound S l a) (r t : ℕ) (ht : l*r + a ≤ (t : ℤ)) :
    planeBudget (PowerSeries.coeff r S) t :=
  planeIntBudgetNat.mp (planeIntBudgetMono (h r) ht)

theorem planeBudgetDerivativeOfBudget {F : Polynomial (Polynomial k)} {d : ℕ}
    (hF : planeBudget F d) : planeBudget F.derivative (d-1) := by
  have hf : mixedHasse F 0 1 = F.derivative := by
    apply AddMonoidAlgebra.ext
    apply DFunLike.ext
    intro j
    rw [mixedHasseRow, hasseDeriv_zero', hasseDeriv_one']
  simpa only [hf, Nat.sub_zero] using mixedHasseBudget F d 0 1 hF

private theorem planeIntBudgetDelta {δ : Polynomial (Polynomial k)} {d : ℕ} (hd : 1 ≤ d)
    (hδ : planeBudget δ (d-1)) : planeIntBudget δ ((d : ℤ)-1) := by
  simpa only [Nat.cast_sub hd, Nat.cast_one] using planeIntBudgetNat.mpr hδ

/-- Each term of the normalized implicit Picard polynomial preserves the signed intercept.
    The integer slope can be as small as 2d-3. -/
theorem planeWBoundForceTermSlope {F δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d : ℕ} {l : ℤ}
    (hd : 1 ≤ d) (hF : planeBudget F d) (hδ : planeBudget δ (d-1))
    (hl : 2*(d : ℤ)-3 ≤ l) (hU : planeWBound U l (2-(d : ℤ)))
    (n b : ℕ) (ht : 2 ≤ 2*n+b) :
    planeWBound (PowerSeries.C (mixedHasse F n b * δ^(2*n+b-2)) *
      PowerSeries.X^n * U^b) l (2-(d : ℤ)) := by
  have hz := planeIntBudgetMul (planeIntBudgetMixed hF n b)
    (planeIntBudgetPow (planeIntBudgetDelta hd hδ) (2*n+b-2))
  have hb : ((d : ℤ)-n-b) + ((2*n+b-2 : ℕ) : ℤ)*((d : ℤ)-1) ≤
      l*n + ((2-(d : ℤ))-(b : ℤ)*(2-(d : ℤ))) := by
    rw [Nat.cast_sub ht]
    push_cast
    calc
      _ = (2*(d : ℤ)-3)*n + ((2-(d : ℤ))-(b : ℤ)*(2-(d : ℤ))) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg n)) (le_refl _)
  have hshift := (planeWBoundShift n l _).mpr (planeIntBudgetMono hz hb)
  simpa only [sub_add_cancel] using planeWBoundMul hshift (planeWBoundPow hU b)

/-- Each term of normalized Taylor evaluation has the original input intercept. -/
theorem planeWBoundEvalTermSlope {P δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d t : ℕ} {l : ℤ}
    (hd : 1 ≤ d) (hP : planeBudget P t) (hδ : planeBudget δ (d-1))
    (hl : 2*(d : ℤ)-3 ≤ l) (hU : planeWBound U l (2-(d : ℤ)))
    (n b : ℕ) :
    planeWBound (PowerSeries.C (mixedHasse P n b * δ^(2*n+b)) *
      PowerSeries.X^n * U^b) l (t : ℤ) := by
  have hz := planeIntBudgetMul (planeIntBudgetMixed hP n b)
    (planeIntBudgetPow (planeIntBudgetDelta hd hδ) (2*n+b))
  have hb : ((t : ℤ)-n-b) + ((2*n+b : ℕ) : ℤ)*((d : ℤ)-1) ≤
      l*n + ((t : ℤ)-(b : ℤ)*(2-(d : ℤ))) := by
    push_cast
    calc
      _ = (2*(d : ℤ)-3)*n + ((t : ℤ)-(b : ℤ)*(2-(d : ℤ))) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg n)) (le_refl _)
  have hshift := (planeWBoundShift n l _).mpr (planeIntBudgetMono hz hb)
  simpa only [sub_add_cancel] using planeWBoundMul hshift (planeWBoundPow hU b)

theorem planeWBoundForceTerm {F δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d : ℕ}
    (hd : 1 ≤ d) (hF : planeBudget F d) (hδ : planeBudget δ (d-1))
    (hU : planeWBound U (2*(d : ℤ)) (2-(d : ℤ))) (n b : ℕ) (ht : 2 ≤ 2*n+b) :
    planeWBound (PowerSeries.C (mixedHasse F n b * δ^(2*n+b-2)) *
      PowerSeries.X^n * U^b) (2*(d : ℤ)) (2-(d : ℤ)) :=
  planeWBoundForceTermSlope hd hF hδ (by omega) hU n b ht

theorem planeWBoundEvalTerm {P δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d t : ℕ}
    (hd : 1 ≤ d) (hP : planeBudget P t) (hδ : planeBudget δ (d-1))
    (hU : planeWBound U (2*(d : ℤ)) (2-(d : ℤ))) (n b : ℕ) :
    planeWBound (PowerSeries.C (mixedHasse P n b * δ^(2*n+b)) *
      PowerSeries.X^n * U^b) (2*(d : ℤ)) (t : ℤ) :=
  planeWBoundEvalTermSlope hd hP hδ (by omega) hU n b


theorem planeWBoundForceSum {F δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d : ℕ} {l : ℤ}
    (hd : 1 ≤ d) (hF : planeBudget F d) (hδ : planeBudget δ (d-1))
    (hl : 2*(d : ℤ)-3 ≤ l) (hU : planeWBound U l (2-(d : ℤ)))
    (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, 2 ≤ 2*p.1+p.2) :
    planeWBound (-(∑ p ∈ s, PowerSeries.C (mixedHasse F p.1 p.2 * δ^(2*p.1+p.2-2)) *
      PowerSeries.X^p.1 * U^p.2)) l (2-(d : ℤ)) := by
  apply planeWBoundNeg
  apply planeWBoundFinsetSum
  exact fun p hp => planeWBoundForceTermSlope hd hF hδ hl hU p.1 p.2 (hs p hp)

theorem planeWBoundEvalSum {P δ : Polynomial (Polynomial k)}
    {U : PowerSeries (Polynomial (Polynomial k))} {d t : ℕ} {l : ℤ}
    (hd : 1 ≤ d) (hP : planeBudget P t) (hδ : planeBudget δ (d-1))
    (hl : 2*(d : ℤ)-3 ≤ l) (hU : planeWBound U l (2-(d : ℤ)))
    (s : Finset (ℕ × ℕ)) :
    planeWBound (∑ p ∈ s, PowerSeries.C (mixedHasse P p.1 p.2 * δ^(2*p.1+p.2)) *
      PowerSeries.X^p.1 * U^p.2) l (t : ℤ) := by
  apply planeWBoundFinsetSum
  exact fun p _ => planeWBoundEvalTermSlope hd hP hδ hl hU p.1 p.2

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

theorem universalIterateBudget (F : Polynomial (Polynomial k)) (d : ℕ) (hd : 1 ≤ d)
    (hF : planeBudget F d) (n : ℕ) :
    planeWBound (universalBranchIterate F d n) (2*(d:ℤ)) (2-(d:ℤ)) := by
  unfold universalBranchIterate
  induction n with
  | zero => exact planeWBoundZero _ _
  | succ n ih =>
    apply planeWBoundForceSum hd hF (planeBudgetDerivativeOfBudget hF) (by omega) ih
    exact fun _ hx => (Finset.mem_filter.mp hx).2

theorem universalNumeratorBudget (F P : Polynomial (Polynomial k)) (d t r : ℕ) (hd : 1 ≤ d)
    (hF : planeBudget F d) (hP : planeBudget P t) :
    planeBudget (universalHasseNumerator F P d t r) (t + 2*d*r) := by
  have he := planeWBoundEvalSum hd hP (planeBudgetDerivativeOfBudget hF)
    (l := 2*(d:ℤ)) (by omega) (universalIterateBudget F d hd hF r) (jetSquare t)
  have hb : planeWBound (jetOperator (jetSquare t) (clearedScalar P F.derivative 0)
      PowerSeries.X (universalBranchIterate F d r)) (2*(d:ℤ)) (t:ℤ) := by
    simpa only [jetOperator,clearedScalar,Nat.sub_zero] using he
  apply planeWBoundCoeffNat hb r (t+2*d*r)
  push_cast
  omega

theorem allClearedHasseJets [Fintype k] (F P : Polynomial (Polynomial k)) (d t r : ℕ)
    (hd : 0 < d) (hF : planeBudget F d) (hP : planeBudget P t) :
    ∃ W : Polynomial (Polynomial k), planeBudget W (t+2*d*r) ∧
      representsBranchCoefficient F P W r :=
  ⟨universalHasseNumerator F P d t r, universalNumeratorBudget F P d t r hd hF hP,
    universalNumeratorSpecializes F P d t r hd hF hP⟩

theorem normalizedCurveFiniteBound [Fintype k] (F : Polynomial (Polynomial k))
    (hm : F.Monic) (hi : Irreducible F) (hd : F.derivative ≠ 0) (hp : 0 < F.natDegree)
    (hF : planeBudget F F.natDegree) (A B J : ℕ) (hJ : J ≤ Fintype.card k)
    (hQ : F.natDegree*(A+F.natDegree) < Fintype.card k)
    (hsize : (∑ r : Fin J, F.natDegree * ((A + F.natDegree + 2*F.natDegree*r.val) +
        (B+F.natDegree) + 1)) < (F.natDegree*A) * (F.natDegree*B)) :
    J * (∑ z : k, (planeFibre F z).card) ≤
      F.natDegree * ((A+F.natDegree) + Fintype.card k*(B+F.natDegree)) +
        J * (F.natDegree * (F.natDegree-1) * F.natDegree) := by
  apply stepanovFromClearedJets F hm hi hd hp hF A B J hJ hQ hsize
  exact fun P hP r => allClearedHasseJets F P F.natDegree (A+F.natDegree) r.val hp hF hP

end GoldbachDesk.Hayes
