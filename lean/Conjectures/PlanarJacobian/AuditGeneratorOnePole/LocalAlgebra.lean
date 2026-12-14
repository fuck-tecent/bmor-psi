import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

/-
Copyright 2026 Daniil Kiselev. Licensed under Apache-2.0.
Adapted from Plane Keller maps whose first coordinate is a field generator,
https://doi.org/10.5281/zenodo.24946576, revision 06d7838.
Modified for the 4.36 toolchain. Selected and regrouped auxiliary results, expanded
local symbols and adjusted proofs. Original files are identified below.
-/

-- RationalFibre/Basic.lean
section
open MvPolynomial

namespace PJOnePole

abbrev Poly2 (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

noncomputable def jac (F G : Poly2 K) : Poly2 K :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

def IsKeller (F G : Poly2 K) : Prop := IsUnit (jac F G)

noncomputable def polyMap (F G : Poly2 K) : Poly2 K →ₐ[K] Poly2 K := aeval ![F, G]

def IsAut (F G : Poly2 K) : Prop := Function.Bijective (polyMap F G)

@[simp] lemma polyMap_X0 (F G : Poly2 K) : polyMap F G (X 0) = F := by simp [polyMap]
@[simp] lemma polyMap_X1 (F G : Poly2 K) : polyMap F G (X 1) = G := by simp [polyMap]

theorem isKeller_iff (F G : Poly2 K) : IsKeller F G ↔ ∃ c : K, c ≠ 0 ∧ jac F G = C c := by
  unfold IsKeller
  rw [isUnit_iff_eq_C_of_isReduced]
  simp only [isUnit_iff_ne_zero]

lemma jac_add_right (F G H : Poly2 K) : jac F (G + H) = jac F G + jac F H := by
  simp only [jac, map_add]; ring

lemma jac_sub_right (F G H : Poly2 K) : jac F (G - H) = jac F G - jac F H := by
  simp only [jac, map_sub]; ring

lemma jac_add_left (F G H : Poly2 K) : jac (F + H) G = jac F G + jac H G := by
  simp only [jac, map_add]; ring

lemma jac_C_mul_right (F G : Poly2 K) (c : K) : jac F (C c * G) = C c * jac F G := by
  simp only [jac, pderiv_C_mul]; ring

lemma jac_C_mul_left (F G : Poly2 K) (c : K) : jac (C c * F) G = C c * jac F G := by
  simp only [jac, pderiv_C_mul]; ring

lemma jac_swap (F G : Poly2 K) : jac G F = -jac F G := by
  simp only [jac]; ring

lemma jac_C_left (c : K) (G : Poly2 K) : jac (C c) G = 0 := by
  simp [jac]

lemma jac_C_right (F : Poly2 K) (c : K) : jac F (C c) = 0 := by
  simp [jac]

lemma jac_mul_right (F G H : Poly2 K) : jac F (G * H) = jac F G * H + G * jac F H := by
  simp only [jac, pderiv_mul]; ring

lemma pderiv_aeval_poly (i : Fin 2) (H : Poly2 K) (h : Polynomial K) :
    pderiv i (Polynomial.aeval H h) = Polynomial.aeval H (Polynomial.derivative h) * pderiv i H := by
  rw [Derivation.map_aeval, smul_eq_mul]

theorem jac_aeval_poly_left (H G : Poly2 K) (h : Polynomial K) :
    jac (Polynomial.aeval H h) G = Polynomial.aeval H (Polynomial.derivative h) * jac H G := by
  simp only [jac, pderiv_aeval_poly]; ring

theorem jac_aeval_poly_self (F : Poly2 K) (g : Polynomial K) :
    jac F (Polynomial.aeval F g) = 0 := by
  simp only [jac, pderiv_aeval_poly]; ring

theorem jac_add_aeval_self (F G : Poly2 K) (g : Polynomial K) :
    jac F (G + Polynomial.aeval F g) = jac F G := by
  rw [jac_add_right, jac_aeval_poly_self, add_zero]

theorem pderiv_aeval (f : Fin 2 → Poly2 K) (i : Fin 2) (P : Poly2 K) :
    pderiv i (aeval f P) =
      aeval f (pderiv 0 P) * pderiv i (f 0) + aeval f (pderiv 1 P) * pderiv i (f 1) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add]
    fin_cases j
    · simp; ring
    · simp; ring

theorem jac_polyMap (F G P Q : Poly2 K) :
    jac (polyMap F G P) (polyMap F G Q) = polyMap F G (jac P Q) * jac F G := by
  simp only [jac, polyMap, pderiv_aeval, map_sub, map_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma jac_ne_zero_of_isKeller {F G : Poly2 K} (h : IsKeller F G) : jac F G ≠ 0 :=
  h.ne_zero

lemma totalDegree_pos_left_of_isKeller {F G : Poly2 K} (h : IsKeller F G) : 0 < F.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply jac_ne_zero_of_isKeller h
  rw [h0, jac_C_left]

lemma totalDegree_pos_right_of_isKeller {F G : Poly2 K} (h : IsKeller F G) :
    0 < G.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply jac_ne_zero_of_isKeller h
  rw [h0, jac_C_right]

end PJOnePole
end

-- RationalFibre/Poles.lean
section
open MvPolynomial

namespace PJOnePole

variable {K : Type*} [Field K]

abbrev FunField (K : Type*) [Field K] := FractionRing (Poly2 K)

noncomputable def baseField (F : Poly2 K) : IntermediateField K (FunField K) :=
  IntermediateField.adjoin K {algebraMap (Poly2 K) (FunField K) F}

end PJOnePole
end

-- RationalFibre/Primitive.lean
section
open MvPolynomial

namespace PJOnePole

variable {K : Type*} [Field K]

lemma totalDegree_pderiv_lt (i : Fin 2) {P : Poly2 K} (hP : 0 < P.totalDegree) :
    (pderiv i P).totalDegree < P.totalDegree := by
  rw [totalDegree, Finset.sup_lt_iff hP]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have hm' : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm
  have := le_totalDegree (mem_support_iff.mpr hm')
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  omega

lemma eq_C_of_pderiv_eq_zero [CharZero K] {P : Poly2 K} (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm]
  · have : ∃ i, m i ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hm (Finsupp.ext fun i => by rw [hcon i]; rfl).symm
    obtain ⟨i, hi⟩ := this
    have hm2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; simp
    rw [coeff_pderiv, hm2] at hc
    rcases mul_eq_zero.mp hc with h1 | h1
    · exact h1
    · exfalso
      have h2 : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 : ℕ) : K) = 0 := by
        push_cast; exact h1
      exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h2)

theorem polyMap_injective_of_isKeller [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) :
    Function.Injective (polyMap F G) := by
  rw [injective_iff_map_eq_zero]
  intro P
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    intro hP
    have hder : ∀ j, polyMap F G (pderiv j P) = 0 := by
      have h0 := congrArg (pderiv (0 : Fin 2)) hP
      have h1 := congrArg (pderiv (1 : Fin 2)) hP
      simp only [polyMap, pderiv_aeval, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hA : polyMap F G (pderiv 0 P) * jac F G = 0 := by
        simp only [polyMap, jac]
        linear_combination (pderiv 1 G) * h0 - (pderiv 0 G) * h1
      have hB : polyMap F G (pderiv 1 P) * jac F G = 0 := by
        simp only [polyMap, jac]
        linear_combination (pderiv 0 F) * h1 - (pderiv 1 F) * h0
      intro j
      fin_cases j
      · exact (mul_eq_zero.mp hA).resolve_right (jac_ne_zero_of_isKeller hK)
      · exact (mul_eq_zero.mp hB).resolve_right (jac_ne_zero_of_isKeller hK)
    have hzero : ∀ j, pderiv j P = 0 := by
      intro j
      by_cases hn0 : n = 0
      · subst hn0
        rw [totalDegree_eq_zero_iff_eq_C] at hn
        rw [hn, pderiv_C]
      · have hlt : (pderiv j P).totalDegree < n := by
          rw [← hn]; exact totalDegree_pderiv_lt j (by omega)
        exact ih _ hlt _ rfl (hder j)
    have hC := eq_C_of_pderiv_eq_zero hzero
    rw [hC] at hP ⊢
    simp only [polyMap, aeval_C, MvPolynomial.algebraMap_eq] at hP
    exact hP

theorem algebraicIndependent_of_isKeller [CharZero K] {F G : Poly2 K} (hK : IsKeller F G) :
    AlgebraicIndependent K ![F, G] := by
  rw [algebraicIndependent_iff_injective_aeval]
  exact polyMap_injective_of_isKeller hK

end PJOnePole
end

-- RationalFibre/B/Generator.lean
section
open Polynomial

namespace PJOnePole

variable {k : Type*} [Field k]

theorem mem_baseField_iff {F : Poly2 k} {z : FunField k} :
    z ∈ baseField F ↔ ∃ a b : k[X], z = algebraMap (Poly2 k) (FunField k) (aeval F a) /
      algebraMap (Poly2 k) (FunField k) (aeval F b) := by
  unfold baseField
  rw [IntermediateField.mem_adjoin_simple_iff]
  simp only [Polynomial.aeval_algebraMap_apply]

theorem adjoin_generator_eq_top {F : Poly2 k} {t : FunField k}
    (ht : IntermediateField.adjoin k {algebraMap (Poly2 k) (FunField k) F, t} = ⊤) :
    IntermediateField.adjoin (baseField F) {t} = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := k), baseField,
    IntermediateField.adjoin_adjoin_left, Set.singleton_union]
  exact ht

theorem transcendental_baseField_of_algebraicIndependent {F G : Poly2 k}
    (hind : AlgebraicIndependent k ![F, G]) :
    Transcendental (baseField F) (algebraMap (Poly2 k) (FunField k) G) := by
  have h1 : AlgebraicIndependent k
      ![algebraMap (Poly2 k) (FunField k) F, algebraMap (Poly2 k) (FunField k) G] := by
    have := hind.map' (f := IsScalarTower.toAlgHom k (Poly2 k) (FunField k))
      (IsFractionRing.injective _ _)
    convert this using 1
    funext i; fin_cases i <;> rfl
  have h2 := h1.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at h2
  have e : (![algebraMap (Poly2 k) (FunField k) F, algebraMap (Poly2 k) (FunField k) G] '' {0} :
      Set (FunField k)) = {algebraMap (Poly2 k) (FunField k) F} := by simp
  rw [e] at h2
  exact h2

theorem transcendental_generator {F : Poly2 k} {t z : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤)
    (hz : Transcendental (baseField F) z) : Transcendental (baseField F) t := by
  intro halg
  apply hz
  haveI := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hmem : z ∈ IntermediateField.adjoin (baseField F) {t} := by rw [htop]; trivial
  exact (Algebra.IsAlgebraic.isAlgebraic
    (⟨z, hmem⟩ : IntermediateField.adjoin (baseField F) {t})).algHom (IntermediateField.val _)

theorem exists_coprime_ratio {F : Poly2 k} {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤)
    (htr : Transcendental (baseField F) t) (z : FunField k) :
    ∃ f g : (baseField F)[X], g ≠ 0 ∧ IsCoprime f g ∧ z * aeval t g = aeval t f := by
  classical
  have hmem : z ∈ IntermediateField.adjoin (baseField F) {t} := by rw [htop]; trivial
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hmem
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  by_cases hs : s = 0
  · refine ⟨0, 1, one_ne_zero, isCoprime_zero_left.mpr isUnit_one, ?_⟩
    rw [hrs, hs]; simp
  set d := GCDMonoid.gcd r s
  have hd : d ≠ 0 := fun h => hs ((gcd_eq_zero_iff r s).1 h).2
  refine ⟨r / d, s / d, ?_, isCoprime_div_gcd_div_gcd hs, ?_⟩
  · intro h0
    apply hs
    rw [← EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right r s), h0, mul_zero]
  · have hst : aeval t s ≠ 0 := fun h => hs (hinj (by rw [h, map_zero]))
    have er : r = d * (r / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left r s)).symm
    have es : s = d * (s / d) := (EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right r s)).symm
    have hdt : aeval t d ≠ 0 := fun h => hd (hinj (by rw [h, map_zero]))
    rw [hrs, div_mul_eq_mul_div, div_eq_iff hst]
    conv_lhs => rw [er]
    conv_rhs => rw [es]
    rw [map_mul, map_mul]
    ring

end PJOnePole
end

-- RationalFibre/B/Fibres.lean
section
open MvPolynomial

namespace PJOnePole

variable {K : Type*} [Field K]

lemma jac_mul_mul_eq (C a b : Poly2 K) :
    jac (C * a) (C * b) =
      C * (pderiv 0 C * a * pderiv 1 b + pderiv 0 a * pderiv 1 C * b + C * pderiv 0 a * pderiv 1 b
        - pderiv 1 C * a * pderiv 0 b - pderiv 1 a * pderiv 0 C * b - C * pderiv 1 a * pderiv 0 b) := by
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

lemma jac_sub_C (F G : Poly2 K) (a b : K) : jac (F - C a) (G - C b) = jac F G := by
  simp [jac]

theorem dvd_jac_of_dvd_sub {F G C : Poly2 K} {a b : K} (hF : C ∣ F - MvPolynomial.C a)
    (hG : C ∣ G - MvPolynomial.C b) : C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  obtain ⟨q, hq⟩ := hG
  rw [← jac_sub_C F G a b, hp, hq, jac_mul_mul_eq]
  exact dvd_mul_right _ _

theorem dvd_jac_of_sq_dvd_sub {F G C : Poly2 K} {a : K} (hF : C * C ∣ F - MvPolynomial.C a) :
    C ∣ jac F G := by
  obtain ⟨p, hp⟩ := hF
  have : jac F G = jac (F - MvPolynomial.C a) G := by simp [jac]
  rw [this, hp]
  refine ⟨pderiv 0 C * p * pderiv 1 G + pderiv 0 C * p * pderiv 1 G + C * pderiv 0 p * pderiv 1 G
    - pderiv 1 C * p * pderiv 0 G - pderiv 1 C * p * pderiv 0 G - C * pderiv 1 p * pderiv 0 G, ?_⟩
  simp only [jac, Derivation.leibniz, smul_eq_mul]
  ring

theorem isUnit_of_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a b : K}
    (hF : C ∣ F - MvPolynomial.C a) (hG : C ∣ G - MvPolynomial.C b) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_dvd_sub hF hG) hK

theorem isUnit_of_sq_dvd_sub_of_isKeller {F G C : Poly2 K} (hK : IsKeller F G) {a : K}
    (hF : C * C ∣ F - MvPolynomial.C a) : IsUnit C :=
  isUnit_of_dvd_unit (dvd_jac_of_sq_dvd_sub hF) hK

end PJOnePole
end

-- RationalFibre/B/Local.lean
section
open Polynomial

namespace PJOnePole

variable {k : Type*} [Field k]

lemma aeval_X_sub_C (H : Poly2 k) (c : k) :
    aeval H (X - C c) = H - MvPolynomial.C c := by
  rw [map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq]

theorem exists_dvd_sub_of_dvd_aeval [IsAlgClosed k] {q H : Poly2 k} (hq : Prime q) :
    ∀ (n : ℕ) (s : k[X]), s.natDegree = n → s ≠ 0 → q ∣ aeval H s →
      ∃ c : k, q ∣ H - MvPolynomial.C c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hdvd
    by_cases h0 : s.natDegree = 0
    · exfalso
      rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hdvd
      have hc : s.coeff 0 ≠ 0 := by
        intro h; apply hs; rw [eq_C_of_natDegree_eq_zero h0, h, C_0]
      exact hq.not_unit (isUnit_of_dvd_unit hdvd ((isUnit_iff_ne_zero.mpr hc).map _))
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root s (by
        rw [degree_eq_natDegree hs]; exact_mod_cast h0)
      have hsplit : s = (X - C c) * (s /ₘ (X - C c)) := (mul_divByMonic_eq_iff_isRoot.mpr hc).symm
      have hs1 : s /ₘ (X - C c) ≠ 0 := by
        intro h; rw [h, mul_zero] at hsplit; exact hs hsplit
      have hdeg : (s /ₘ (X - C c)).natDegree < n := by
        rw [← hn, natDegree_divByMonic _ (monic_X_sub_C c), natDegree_X_sub_C]; omega
      rw [hsplit, map_mul, aeval_X_sub_C] at hdvd
      rcases hq.dvd_or_dvd hdvd with h | h
      · exact ⟨c, h⟩
      · exact ih _ hdeg _ rfl hs1 h

theorem exists_dvd_sub_of_dvd_aeval' [IsAlgClosed k] {q H : Poly2 k} (hq : Prime q) {s : k[X]}
    (hs : s ≠ 0) (hdvd : q ∣ aeval H s) : ∃ c : k, q ∣ H - MvPolynomial.C c :=
  exists_dvd_sub_of_dvd_aeval hq _ s rfl hs hdvd

theorem dvd_aeval_of_vertical (F : Poly2 k) {b : Poly2 k} (hb : b ≠ 0)
    (h : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c) :
    ∃ s : k[X], s ≠ 0 ∧ b ∣ aeval F s := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ x hx => exact ⟨1, one_ne_zero, by rw [map_one]; exact hx.dvd⟩
  | h₃ a p ha hp ih =>
    obtain ⟨c, hc⟩ := h p hp (dvd_mul_right p a)
    obtain ⟨s, hs, hsd⟩ := ih ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p))
    refine ⟨(X - C c) * s, mul_ne_zero (X_sub_C_ne_zero c) hs, ?_⟩
    rw [map_mul, aeval_X_sub_C]
    exact mul_dvd_mul hc hsd

theorem associated_aeval_of_vertical {F : Poly2 k}
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) {b : Poly2 k} (hb : b ≠ 0)
    (h : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c) :
    ∃ s : k[X], Associated b (aeval F s) := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ x hx => exact ⟨1, by rw [map_one]; exact associated_one_iff_isUnit.mpr hx⟩
  | h₃ a p ha hp ih =>
    obtain ⟨c, hc⟩ := h p hp (dvd_mul_right p a)
    obtain ⟨s, hs⟩ := ih ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p))
    refine ⟨(X - C c) * s, ?_⟩
    rw [map_mul, aeval_X_sub_C]
    exact (hp.irreducible.associated_of_dvd (hirr c) hc).mul_mul hs

def Mq (q : Poly2 k) (z : FunField k) : Prop := ∃ a b : Poly2 k, ¬ q ∣ b ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a

def mq (q : Poly2 k) (z : FunField k) : Prop :=
  ∃ a b : Poly2 k, q ∣ a ∧ ¬ q ∣ b ∧ z * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a

section Local

variable {q : Poly2 k} (hq : Prime q)
include hq

lemma Mq_poly (a : Poly2 k) : Mq q ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, hq.not_dvd_one, by simp⟩

lemma mq_poly {a : Poly2 k} (ha : q ∣ a) : mq q ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, ha, hq.not_dvd_one, by simp⟩

lemma Mq_of_mq {z : FunField k} (hz : mq q z) : Mq q z := by
  obtain ⟨a, b, -, hb, h⟩ := hz; exact ⟨a, b, hb, h⟩

lemma Mq_add {z w : FunField k} (hz : Mq q z) (hw : Mq q w) : Mq q (z + w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', hb', h'⟩ := hw
  refine ⟨a * b' + a' * b, b * b', fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma Mq_mul {z w : FunField k} (hz : Mq q z) (hw : Mq q w) : Mq q (z * w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', hb', h'⟩ := hw
  refine ⟨a * a', b * b', fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring

lemma mq_add {z w : FunField k} (hz : mq q z) (hw : mq q w) : mq q (z + w) := by
  obtain ⟨a, b, ha, hb, h⟩ := hz
  obtain ⟨a', b', ha', hb', h'⟩ := hw
  refine ⟨a * b' + a' * b, b * b', dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left ha' _),
    fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma mq_neg {z : FunField k} (hz : mq q z) : mq q (-z) := by
  obtain ⟨a, b, ha, hb, h⟩ := hz
  exact ⟨-a, b, (dvd_neg).2 ha, hb, by rw [map_neg, ← h]; ring⟩

lemma mq_mul_left {z w : FunField k} (hz : Mq q z) (hw : mq q w) : mq q (z * w) := by
  obtain ⟨a, b, hb, h⟩ := hz
  obtain ⟨a', b', ha', hb', h'⟩ := hw
  refine ⟨a * a', b * b', dvd_mul_of_dvd_right ha' _, fun hd => (hq.dvd_or_dvd hd).elim hb hb', ?_⟩
  rw [map_mul, map_mul, ← h, ← h']; ring

lemma mq_zero : mq q 0 := ⟨0, 1, dvd_zero _, hq.not_dvd_one, by simp⟩

lemma Mq_one : Mq q 1 := ⟨1, 1, hq.not_dvd_one, by simp⟩

lemma not_mq_one : ¬ mq q 1 := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [one_mul] at h
  exact hb (IsFractionRing.injective (Poly2 k) (FunField k) h ▸ ha)

lemma Mq_pow {z : FunField k} (hz : Mq q z) (n : ℕ) : Mq q (z ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Mq_one hq
  | succ n ih => rw [pow_succ]; exact Mq_mul hq ih hz

lemma mq_pow {z : FunField k} (hz : mq q z) {n : ℕ} (hn : 1 ≤ n) : mq q (z ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  exact mq_mul_left hq (Mq_pow hq (Mq_of_mq hq hz) m) hz

lemma mq_sum {ι' : Type*} (s : Finset ι') (f : ι' → FunField k) (hf : ∀ i ∈ s, mq q (f i)) :
    mq q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact mq_zero hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact mq_add hq (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Local

def Horizontal (F q : Poly2 k) : Prop := ∀ c : k, ¬ q ∣ F - MvPolynomial.C c

lemma not_dvd_aeval_of_horizontal [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q)
    (hh : Horizontal F q) {s : k[X]} (hs : s ≠ 0) : ¬ q ∣ aeval F s := fun h => by
  obtain ⟨c, hc⟩ := exists_dvd_sub_of_dvd_aeval' hq hs h
  exact hh c hc

lemma Mq_of_mem_baseField [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q) (hh : Horizontal F q)
    {z : FunField k} (hz : z ∈ baseField F) : Mq q z := by
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  by_cases hb : aeval F b = 0
  · rw [hb, map_zero, div_zero]; exact ⟨0, 1, hq.not_dvd_one, by simp⟩
  · have hb' : b ≠ 0 := fun h => hb (by rw [h, map_zero])
    refine ⟨aeval F a, aeval F b, not_dvd_aeval_of_horizontal hq hh hb', ?_⟩
    rw [div_mul_cancel₀]
    exact fun h => hb (IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero]))

lemma not_mq_of_mem_baseField [IsAlgClosed k] {F q : Poly2 k} (hq : Prime q) (hh : Horizontal F q)
    {z : FunField k} (hz : z ∈ baseField F) (hz0 : z ≠ 0) : ¬ mq q z := by
  rintro ⟨c, d, hc, hd, h⟩
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  have hb : aeval F b ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, div_zero])
  have ha : aeval F a ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, zero_div])
  have ha' : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
  have hbι : (algebraMap (Poly2 k) (FunField k)) (aeval F b) ≠ 0 :=
    fun h0 => hb (IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h0, map_zero]))

  have key : aeval F a * d = c * aeval F b := by
    apply IsFractionRing.injective (Poly2 k) (FunField k)
    rw [map_mul, map_mul, ← h]
    field_simp
  have : q ∣ aeval F a * d := key ▸ dvd_mul_of_dvd_left hc _
  rcases hq.dvd_or_dvd this with h1 | h1
  · exact not_dvd_aeval_of_horizontal hq hh ha' h1
  · exact hd h1

def AS (F : Poly2 k) (z : FunField k) : Prop :=
  ∃ (a : Poly2 k) (s : k[X]), s ≠ 0 ∧ z * (algebraMap (Poly2 k) (FunField k)) (aeval F s) = (algebraMap (Poly2 k) (FunField k)) a

section AS

variable [CharZero k] {F : Poly2 k} (hF : Transcendental k F)
include hF

lemma aeval_ne_zero_of_transcendental {s : k[X]} (hs : s ≠ 0) : (algebraMap (Poly2 k) (FunField k)) (aeval F s) ≠ 0 := by
  intro h
  apply hF
  refine ⟨s, hs, IsFractionRing.injective (Poly2 k) (FunField k) (by rw [h, map_zero])⟩

lemma AS_poly (a : Poly2 k) : AS F ((algebraMap (Poly2 k) (FunField k)) a) := ⟨a, 1, one_ne_zero, by simp⟩

lemma AS_add {z w : FunField k} (hz : AS F z) (hw : AS F w) : AS F (z + w) := by
  obtain ⟨a, s, hs, h⟩ := hz
  obtain ⟨a', s', hs', h'⟩ := hw
  refine ⟨a * aeval F s' + a' * aeval F s, s * s', mul_ne_zero hs hs', ?_⟩
  rw [map_mul, map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring

lemma AS_mul {z w : FunField k} (hz : AS F z) (hw : AS F w) : AS F (z * w) := by
  obtain ⟨a, s, hs, h⟩ := hz
  obtain ⟨a', s', hs', h'⟩ := hw
  refine ⟨a * a', s * s', mul_ne_zero hs hs', ?_⟩
  rw [map_mul, map_mul, map_mul, ← h, ← h']; ring

lemma AS_of_mem_baseField {z : FunField k} (hz : z ∈ baseField F) : AS F z := by
  obtain ⟨a, b, rfl⟩ := mem_baseField_iff.1 hz
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero, div_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
  · exact ⟨aeval F a, b, hb, div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental hF hb)⟩

lemma Mq_of_AS [IsAlgClosed k] {q : Poly2 k} (hq : Prime q) (hh : Horizontal F q) {z : FunField k}
    (hz : AS F z) : Mq q z := by
  obtain ⟨a, s, hs, h⟩ := hz
  exact ⟨a, aeval F s, not_dvd_aeval_of_horizontal hq hh hs, h⟩

lemma AS_aeval {t : FunField k} (ht : AS F t) (f : (baseField F)[X]) : AS F (aeval t f) := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact AS_of_mem_baseField hF a.2
  | add p r hp hr => rw [map_add]; exact AS_add hF hp hr
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact AS_mul hF ih ht

end AS

end PJOnePole
end

-- RationalFibre/B/PoleExists.lean
section
open Polynomial

namespace PJOnePole

variable {k : Type*} [Field k]

section Val

variable {F : Poly2 k} (V : ValuationSubring (FunField k)) (hKV : ∀ z ∈ baseField F, z ∈ V)
lemma valuation_eq_one_of_mul_eq_one {x y : FunField k} (hx : V.valuation x ≤ 1)
    (hy : V.valuation y ≤ 1) (h : x * y = 1) : V.valuation x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push Not at hlt
  have : V.valuation (x * y) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hlt
  rw [h, map_one] at this
  exact lt_irrefl _ this

end Val
end PJOnePole
end

-- RationalFibre/B/Razar1.lean
section
open Polynomial

namespace PJOnePole

variable {k : Type*} [Field k]

lemma aeval_mul_pow_eq_sum {F : Poly2 k} (P : (baseField F)[X]) {t : FunField k} {a b : Poly2 k}
    (h : t * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a) :
    aeval t P * (algebraMap (Poly2 k) (FunField k)) b ^ P.natDegree = ∑ i ∈ Finset.range (P.natDegree + 1),
      algebraMap (baseField F) (FunField k) (P.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (P.natDegree - i) := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_lhs => rw [← pow_mul_pow_sub ((algebraMap (Poly2 k) (FunField k)) b) hi']
  rw [Algebra.smul_def, ← h]
  ring

variable [IsAlgClosed k] [CharZero k]

theorem AS_generator {F G : Poly2 k} {t : FunField k} (ht0 : t ≠ 0)
    {P : (baseField F)[X]} (hP : (algebraMap (Poly2 k) (FunField k)) G = aeval t P) (hPdeg : 1 ≤ P.natDegree) : AS F t := by
  classical
  obtain ⟨a, ⟨b, hb⟩, hab, hmk⟩ := IsFractionRing.exists_reduced_fraction (Poly2 k) t
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have htab : t * (algebraMap (Poly2 k) (FunField k)) b = (algebraMap (Poly2 k) (FunField k)) a := by
    have := IsLocalization.mk'_spec (FunField k) a ⟨b, hb⟩
    rw [hmk] at this
    exact this
  have hιb : (algebraMap (Poly2 k) (FunField k)) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hιa : (algebraMap (Poly2 k) (FunField k)) a ≠ 0 := by rw [← htab]; exact mul_ne_zero ht0 hιb
  have hP0 : P ≠ 0 := by rintro rfl; simp at hPdeg
  have hvert : ∀ q, Prime q → q ∣ b → ∃ c : k, q ∣ F - MvPolynomial.C c := by
    intro q hq hqb
    by_contra hh
    push Not at hh
    have hhor : Horizontal F q := hh
    have hqa : ¬ q ∣ a := fun hqa => hq.not_unit (hab hqa hqb)
    have hsum := aeval_mul_pow_eq_sum P htab
    rw [← hP, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
    have hlead : mq q (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) *
        (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree) := by
      have e : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) * (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree =
          (algebraMap (Poly2 k) (FunField k)) G * (algebraMap (Poly2 k) (FunField k)) b ^ P.natDegree + -(∑ i ∈ Finset.range P.natDegree,
            algebraMap (baseField F) (FunField k) (P.coeff i) * (algebraMap (Poly2 k) (FunField k)) a ^ i * (algebraMap (Poly2 k) (FunField k)) b ^ (P.natDegree - i)) := by
        rw [hsum]; ring
      rw [e]
      refine mq_add hq (mq_mul_left hq (Mq_poly hq G) (mq_pow hq (mq_poly hq hqb) hPdeg))
        (mq_neg hq (mq_sum hq _ _ fun i hi => ?_))
      have hin : 1 ≤ P.natDegree - i := by have := Finset.mem_range.mp hi; omega
      exact mq_mul_left hq (Mq_mul hq (Mq_of_mem_baseField hq hhor (P.coeff i).2)
        (Mq_pow hq (Mq_poly hq a) i)) (mq_pow hq (mq_poly hq hqb) hin)
    have hinv : Mq q ((algebraMap (Poly2 k) (FunField k)) a)⁻¹ := ⟨1, a, hqa, by rw [map_one, inv_mul_cancel₀ hιa]⟩
    have hpn : mq q (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree)) := by
      have e : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) =
          (((algebraMap (Poly2 k) (FunField k)) a)⁻¹) ^ P.natDegree *
            (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) * (algebraMap (Poly2 k) (FunField k)) a ^ P.natDegree) := by
        rw [inv_pow, mul_comm (algebraMap (baseField F) (FunField k) (P.coeff P.natDegree)),
          inv_mul_cancel_left₀ (pow_ne_zero _ hιa)]
      rw [e]
      exact mq_mul_left hq (Mq_pow hq hinv _) hlead
    have hlc : algebraMap (baseField F) (FunField k) (P.coeff P.natDegree) ≠ 0 :=
      (map_ne_zero (algebraMap (baseField F) (FunField k))).2 (show P.leadingCoeff ≠ 0 from leadingCoeff_ne_zero.2 hP0)
    exact not_mq_of_mem_baseField hq hhor (P.coeff P.natDegree).2 hlc hpn
  obtain ⟨s, hs, c, hc⟩ := dvd_aeval_of_vertical F hb0 hvert
  refine ⟨a * c, s, hs, ?_⟩
  rw [hc, map_mul, map_mul, ← mul_assoc, htab]

theorem mem_polys_of_AS {F : Poly2 k} (hF : Transcendental k F)
    (hirr : ∀ c : k, Irreducible (F - MvPolynomial.C c)) {t : FunField k}
    (htop : IntermediateField.adjoin (baseField F) {t} = ⊤) (htr : Transcendental (baseField F) t)
    (ht : AS F t) {z : FunField k} (hz : AS F z) : ∃ f : (baseField F)[X], z = aeval t f := by
  classical
  obtain ⟨f, g, hg0, hcop, hfg⟩ := exists_coprime_ratio htop htr z
  have hinj : Function.Injective (aeval t : (baseField F)[X] →ₐ[baseField F] FunField k) :=
    (transcendental_iff_injective).1 htr
  by_cases hgu : IsUnit g
  · obtain ⟨u, hu⟩ := hgu
    refine ⟨f * ↑u⁻¹, ?_⟩
    have hu1 : aeval t (↑u : (baseField F)[X]) * aeval t (↑u⁻¹ : (baseField F)[X]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [map_mul, ← hfg, ← hu, mul_assoc, hu1, mul_one]
  exfalso
  obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
  have hcopπ : IsCoprime f π := hcop.of_isCoprime_of_dvd_right hπg
  obtain ⟨r, s, hs, hrs⟩ := AS_aeval hF ht π
  have hπ0 : aeval t π ≠ 0 := fun h => hπ.ne_zero (hinj (by rw [h, map_zero]))
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero] at hrs
    exact hπ0 ((mul_eq_zero.1 hrs).resolve_right (aeval_ne_zero_of_transcendental hF hs))
  have hhor : ∃ q, Prime q ∧ q ∣ r ∧ Horizontal F q := by
    by_contra hno
    push Not at hno
    obtain ⟨s', u, hu⟩ := associated_aeval_of_vertical hirr hr0 (fun q hq hqr => by
      have := hno q hq hqr
      unfold Horizontal at this
      push Not at this
      exact this)
    obtain ⟨c, hc, hcu⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 u.isUnit
    have hmem : aeval t π ∈ baseField F := by
      rw [mem_baseField_iff]
      refine ⟨s', s * Polynomial.C c, ?_⟩
      have hden : (algebraMap (Poly2 k) (FunField k)) (aeval F (s * Polynomial.C c)) ≠ 0 :=
        aeval_ne_zero_of_transcendental hF (mul_ne_zero hs (Polynomial.C_ne_zero.2 hc.ne_zero))
      rw [eq_div_iff hden, ← hu]
      simp only [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
      rw [← hrs, hcu]; ring
    apply hπ.not_isUnit
    have h0 : aeval t (π - Polynomial.C (⟨_, hmem⟩ : baseField F)) = 0 := by
      rw [map_sub, aeval_C]; exact sub_eq_zero.2 rfl
    have hπC := hinj (h0.trans (map_zero _).symm)
    rw [sub_eq_zero] at hπC
    have hw : (⟨_, hmem⟩ : baseField F) ≠ 0 := fun h => hπ.ne_zero (by rw [hπC, h, C_0])
    rw [hπC]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 hw)
  obtain ⟨q, hq, hqr, hh⟩ := hhor
  have hπm : mq q (aeval t π) := ⟨r, aeval F s, hqr, not_dvd_aeval_of_horizontal hq hh hs, hrs⟩
  obtain ⟨α, β, hαβ⟩ := hcopπ
  obtain ⟨g', rfl⟩ := hπg
  have hfm : mq q (aeval t f) := by
    rw [← hfg, map_mul,
      show z * (aeval t π * aeval t g') = (z * aeval t g') * aeval t π by ring]
    exact mq_mul_left hq (Mq_mul hq (Mq_of_AS hF hq hh hz) (Mq_of_AS hF hq hh (AS_aeval hF ht g'))) hπm
  apply not_mq_one hq
  have h1 : (1 : FunField k) = aeval t α * aeval t f + aeval t β * aeval t π := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ, map_one]
  rw [h1]
  exact mq_add hq (mq_mul_left hq (Mq_of_AS hF hq hh (AS_aeval hF ht α)) hfm)
    (mq_mul_left hq (Mq_of_AS hF hq hh (AS_aeval hF ht β)) hπm)

end PJOnePole
end

-- RationalFibre/B/Razar2.lean
section
open Polynomial

namespace PJOnePole

variable {k : Type*} [Field k]

def RepJ (F : Poly2 k) (t h : FunField k) (Q : (baseField F)[X]) : Prop :=
  ∃ (c : Poly2 k) (m : k[X]), m ≠ 0 ∧ aeval t Q * (algebraMap (Poly2 k) (FunField k)) (aeval F m) = (algebraMap (Poly2 k) (FunField k)) c ∧
    (algebraMap (Poly2 k) (FunField k)) (jac F c) = aeval t (derivative Q) * h * (algebraMap (Poly2 k) (FunField k)) (aeval F m)

variable [CharZero k]

lemma RepJ_mul_X {F : Poly2 k} {t h : FunField k} {a : Poly2 k} {N : k[X]} (hN : N ≠ 0)
    (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a) (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a))
    {Q : (baseField F)[X]} (hQ : RepJ F t h Q) : RepJ F t h (Q * X) := by
  obtain ⟨c, m, hm, hc, hj⟩ := hQ
  refine ⟨c * a, m * N, mul_ne_zero hm hN, ?_, ?_⟩
  · simp only [map_mul, aeval_X]
    rw [← hc, ← htN]; ring
  · rw [jac_mul_right]
    simp only [map_add, map_mul, derivative_mul, derivative_X, mul_one, aeval_X]
    rw [hj, ← hh, ← htN, ← hc]; ring

lemma exists_repJ {F : Poly2 k} (hF : Transcendental k F) {t h : FunField k} {a : Poly2 k}
    {N : k[X]} (hN : N ≠ 0) (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a)
    (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a)) (Q : (baseField F)[X]) : RepJ F t h Q := by
  induction Q using Polynomial.induction_on with
  | C κ =>
    obtain ⟨u, v, hκ⟩ := mem_baseField_iff.1 κ.2
    have hκ' : algebraMap (baseField F) (FunField k) κ = (algebraMap (Poly2 k) (FunField k)) (aeval F u) / (algebraMap (Poly2 k) (FunField k)) (aeval F v) := hκ
    by_cases hv : v = 0
    · refine ⟨0, 1, one_ne_zero, ?_, ?_⟩
      · rw [aeval_C, hκ', hv]; simp
      · simp [jac]
    · refine ⟨aeval F u, v, hv, ?_, ?_⟩
      · rw [aeval_C, hκ', div_mul_cancel₀ _ (aeval_ne_zero_of_transcendental hF hv)]
      · rw [jac_aeval_poly_self, derivative_C]; simp
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨c₁, m₁, hm₁, hc₁, hj₁⟩ := h₁
    obtain ⟨c₂, m₂, hm₂, hc₂, hj₂⟩ := h₂
    refine ⟨c₁ * aeval F m₂ + c₂ * aeval F m₁, m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_, ?_⟩
    · simp only [map_add, map_mul]
      rw [← hc₁, ← hc₂]; ring
    · rw [jac_add_right, jac_mul_right, jac_mul_right, jac_aeval_poly_self, jac_aeval_poly_self]
      simp only [mul_zero, add_zero, map_add, map_mul, derivative_add]
      rw [hj₁, hj₂]; ring
  | monomial n κ ih =>
    rw [pow_succ, ← mul_assoc]
    exact RepJ_mul_X hN htN hh ih

theorem jac_eq_derivative_mul {F G : Poly2 k} (hF : Transcendental k F) {t h : FunField k}
    {a : Poly2 k} {N : k[X]} (hN : N ≠ 0) (htN : t * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) a)
    (hh : h * (algebraMap (Poly2 k) (FunField k)) (aeval F N) = (algebraMap (Poly2 k) (FunField k)) (jac F a)) {P : (baseField F)[X]} (hP : (algebraMap (Poly2 k) (FunField k)) G = aeval t P) :
    (algebraMap (Poly2 k) (FunField k)) (jac F G) = aeval t (derivative P) * h := by
  obtain ⟨c, m, hm, hc, hj⟩ := exists_repJ hF hN htN hh P
  have hc' : c = G * aeval F m :=
    IsFractionRing.injective (Poly2 k) (FunField k) (by rw [map_mul, ← hc, hP])
  rw [hc', jac_mul_right, jac_aeval_poly_self, mul_zero, add_zero, map_mul] at hj
  exact mul_right_cancel₀ (aeval_ne_zero_of_transcendental hF hm) hj

end PJOnePole
end
