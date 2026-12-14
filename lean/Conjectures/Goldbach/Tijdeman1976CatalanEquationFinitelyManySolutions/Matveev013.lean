import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev001
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev002
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev006
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev007
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev009
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev011
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Ring

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Baker.Extraction -/
section
open Polynomial

namespace Matveev.Baker

theorem norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (n : ℕ) :
    ‖((s.map fun a ↦ X - C a).prod).coeff n‖ ≤ (s.map fun a ↦ 1 + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hprod : 0 ≤ (s.map fun a ↦ 1 + ‖a‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx; positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      nlinarith [ih 0, norm_nonneg a, norm_nonneg ((s.map fun a ↦ X - C a).prod.coeff 0)]
    | succ n =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih n, ih (n + 1), norm_nonneg a]

theorem eval_iterate_derivative_prod_X_sub_C_eq_zero (s : Multiset ℂ) {a : ℂ} {m : ℕ}
    (hm : m < s.count a) : (derivative^[m] ((s.map fun b ↦ X - C b).prod)).eval a = 0 := by
  classical
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity ?_
  rwa [← count_roots, roots_multiset_prod_X_sub_C]

theorem eval_iterate_derivative_X_sub_C_pow_mul (a : ℂ) (m : ℕ) :
    ∀ g : ℂ[X], (derivative^[m] ((X - C a) ^ m * g)).eval a = m.factorial * g.eval a := by
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    have hd : derivative ((X - C a) ^ (m + 1) * g) =
        (X - C a) ^ m * (C ((m + 1 : ℕ) : ℂ) * g + (X - C a) * derivative g) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel]
      ring
    rw [Function.iterate_succ_apply, hd, ih]
    simp [Nat.factorial_succ]
    ring

theorem eval_Q_zero (c : ℂ) (k n : ℕ) :
    (Q c k n).eval 0 = (derivative^[k] (X ^ n : ℂ[X])).eval c := by
  rw [eval_Q, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  rcases le_or_gt k n with hkn | hkn
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro μ _ hμ
      rcases lt_or_gt_of_ne hμ with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ' : μ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [zero_pow (by omega), mul_zero]

theorem iteratedDeriv_sum_pow_mul_exp {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) : ∀ n, iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) =
      fun z ↦ ∑ i ∈ S, p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)) := by
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    simp [Q]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : ∀ i ∈ S, HasDerivAt (fun z ↦ p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)))
        (p i * ((Q (c i) (k i) (n + 1)).eval z * Complex.exp (z * c i))) z := fun i _ ↦ by
      have h1 := (Q (c i) (k i) n).hasDerivAt z
      have h2 : HasDerivAt (fun z ↦ Complex.exp (z * c i))
          (Complex.exp (z * c i) * (1 * c i)) z := ((hasDerivAt_id z).mul_const (c i)).cexp
      refine ((h1.mul h2).const_mul (p i)).congr_deriv ?_
      simp only [Q, eval_add, eval_mul, eval_C]
      ring
    exact (HasDerivAt.fun_sum h).deriv

theorem sum_coeff_iteratedDeriv {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) (W : ℂ[X]) :
    ∑ n ∈ Finset.range (W.natDegree + 1), W.coeff n *
        iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      ∑ i ∈ S, p i * (derivative^[k i] W).eval (c i) := by
  simp only [iteratedDeriv_sum_pow_mul_exp, zero_mul, Complex.exp_zero, mul_one, eval_Q_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring

def extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : Multiset ℂ :=
  Multiset.replicate k₀ c₀ + (k₀ + 1) • Ψ.val

noncomputable def extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : ℂ[X] :=
  ((extractRoots c₀ k₀ Ψ).map fun a ↦ X - C a).prod

lemma card_extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    Multiset.card (extractRoots c₀ k₀ Ψ) = k₀ + (k₀ + 1) * Ψ.card := by
  simp [extractRoots]

lemma natDegree_extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    (extractPoly c₀ k₀ Ψ).natDegree = k₀ + (k₀ + 1) * Ψ.card := by
  rw [extractPoly, natDegree_multiset_prod_X_sub_C_eq_card, card_extractRoots]

lemma count_extractRoots_of_mem {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {ψ : ℂ} (hψ : ψ ∈ Ψ)
    (hne : ψ ≠ c₀) : (extractRoots c₀ k₀ Ψ).count ψ = k₀ + 1 := by
  classical
  simp [extractRoots, Multiset.count_replicate, Ne.symm hne, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Ψ.nodup hψ]

lemma count_extractRoots_self (c₀ : ℂ) (k₀ : ℕ) {Ψ : Finset ℂ} (hc₀ : c₀ ∉ Ψ) :
    (extractRoots c₀ k₀ Ψ).count c₀ = k₀ := by
  classical
  rw [extractRoots, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_nsmul,
    Multiset.count_eq_zero_of_notMem (by simpa using hc₀), mul_zero, add_zero]

lemma extractPoly_eq (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    extractPoly c₀ k₀ Ψ = (X - C c₀) ^ k₀ * ((Ψ.val.map fun a ↦ X - C a).prod) ^ (k₀ + 1) := by
  simp [extractPoly, extractRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem extraction {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ) (c : ι → ℂ) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hk : ∀ i ∈ S, p i ≠ 0 → k i ≤ k i₀)
    (hinj : ∀ i ∈ S, c i = c i₀ → k i = k i₀ → i = i₀) :
    let Ψ := (S.image c).erase (c i₀)
    ∑ n ∈ Finset.range ((extractPoly (c i₀) (k i₀) Ψ).natDegree + 1),
        (extractPoly (c i₀) (k i₀) Ψ).coeff n *
          iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      p i₀ * (k i₀).factorial * (∏ ψ ∈ Ψ, (c i₀ - ψ)) ^ (k i₀ + 1) := by
  classical
  intro Ψ
  have hc₀ : c i₀ ∉ Ψ := Finset.notMem_erase _ _
  rw [sum_coeff_iteratedDeriv, ← Finset.add_sum_erase S _ hi₀]
  have hrest : ∑ i ∈ S.erase i₀, p i * (derivative^[k i] (extractPoly (c i₀) (k i₀) Ψ)).eval (c i) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hp : p i = 0
    · rw [hp, zero_mul]
    have hki := hk i hiS hp
    rw [extractPoly, eval_iterate_derivative_prod_X_sub_C_eq_zero, mul_zero]
    by_cases hc : c i = c i₀
    · rw [hc, count_extractRoots_self _ _ hc₀]
      rcases lt_or_eq_of_le hki with h | h
      · exact h
      · exact absurd (hinj i hiS hc h) hne
    · rw [count_extractRoots_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem c hiS⟩) hc]
      omega
  rw [hrest, add_zero, extractPoly_eq, eval_iterate_derivative_X_sub_C_pow_mul, eval_pow,
    eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_multiset_prod]
  ring

theorem norm_coeff_extractPoly_le {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {A : ℝ} (hc₀ : ‖c₀‖ ≤ A)
    (hΨ : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ A) (n : ℕ) :
    ‖(extractPoly c₀ k₀ Ψ).coeff n‖ ≤ (1 + A) ^ (k₀ + (k₀ + 1) * Ψ.card) := by
  refine (norm_coeff_prod_X_sub_C_le _ n).trans ?_
  rw [← card_extractRoots c₀ k₀ Ψ]
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ A) →
      (s.map fun a ↦ 1 + ‖a‖).prod ≤ (1 + A) ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      have hA : 0 ≤ A := (norm_nonneg a).trans ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
      exact mul_le_mul hs (by linarith) (by positivity) (pow_nonneg (by linarith) _)
  refine key _ fun a ha ↦ ?_
  rw [extractRoots, Multiset.mem_add, Multiset.mem_nsmul] at ha
  rcases ha with ha | ⟨-, ha⟩
  · rw [Multiset.eq_of_mem_replicate ha]; exact hc₀
  · exact hΨ a ha

theorem Data.f_zero_zero {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ) :
    D.f S p 0 0 = fun z ↦ ∑ j ∈ S, p j * (z ^ j.1 * Complex.exp (z * D.W j)) := by
  funext z
  simp [Data.f, Data.term, Data.P, Q]

end Matveev.Baker
end

/- Matveev.BlichfeldtProof -/
section
open MeasureTheory Module Submodule ZSpan

namespace Matveev

namespace BlichfeldtProof

variable {ι : Type*} [Fintype ι]

lemma exists_count_basis (b : Basis ι ℝ (ι → ℝ)) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧
      (∀ p ∈ P, p - v₀ ∈ span ℤ (Set.range b)) ∧
      volume S ≤ P.card * volume (fundamentalDomain b) := by
  classical
  set L := span ℤ (Set.range b) with hLdef
  set F := fundamentalDomain b with hFdef
  have hF := ZSpan.isAddFundamentalDomain b (volume : Measure (ι → ℝ))
  have : MeasurableVAdd L (ι → ℝ) := (inferInstance : MeasurableVAdd L.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure L (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (ι → ℝ) volume)
  set c : (ι → ℝ) → ENNReal := fun x ↦ ∑' g : L, S.indicator 1 ((-g) +ᵥ x) with hc
  have hmeas : ∀ g : L, Measurable fun x : ι → ℝ ↦ S.indicator (1 : (ι → ℝ) → ENNReal) ((-g) +ᵥ x) :=
    fun g ↦ (measurable_one.indicator hS).comp (measurable_const_add _)
  have hint : ∫⁻ x in F, c x = volume S := by
    rw [← lintegral_indicator_one hS, hF.lintegral_eq_tsum', lintegral_tsum
      fun g ↦ (hmeas g).aemeasurable]
  have hF0 : volume F ≠ 0 := measure_fundamentalDomain_ne_zero b
  have hFtop : volume F ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hStop : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  obtain ⟨v, hv⟩ := exists_laverage_le (μ := volume.restrict F) (f := c)
    (by rwa [Ne, Measure.restrict_eq_zero]) (by rw [hint]; exact hStop)
  rw [laverage_eq, hint, Measure.restrict_apply_univ] at hv
  
  set A : Set (ι → ℝ) := (fun y ↦ -y + v) ⁻¹' S ∩ L with hA
  obtain ⟨R, hR⟩ := hSb.subset_closedBall 0
  have hAb : Bornology.IsBounded ((fun y : ι → ℝ ↦ -y + v) ⁻¹' S) := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := R + ‖v‖)).subset fun y hy ↦ ?_
    have h1 := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    calc ‖y‖ = ‖-(-y + v) + v‖ := by congr 1; abel
      _ ≤ ‖-(-y + v)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ R + ‖v‖ := by rw [norm_neg]; gcongr
  have hAfin : A.Finite := setFinite_inter b hAb
  set Af := hAfin.toFinset with hAf
  refine ⟨v, Af.image fun y ↦ -y + v, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact ((Set.Finite.mem_toFinset _).mp hy).1
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    have : y ∈ L := ((Set.Finite.mem_toFinset _).mp hy).2
    rw [show -y + v - v = -y by abel]
    exact L.neg_mem this
  · have hcard : (Af.image fun y ↦ -y + v).card = Af.card :=
      Finset.card_image_of_injective _ fun y z h ↦ neg_injective (add_right_cancel h)
    have hcv : c v = Af.card := by
      have e1 : c v = ∑' x : ι → ℝ, A.indicator 1 x := by
        rw [hc]
        simp only
        rw [show (fun g : L ↦ S.indicator (1 : (ι → ℝ) → ENNReal) ((-g) +ᵥ v)) =
            fun g : L ↦ (fun x : ι → ℝ ↦ S.indicator 1 (-x + v)) g by
          funext g; simp [Submodule.vadd_def]]
        refine (tsum_subtype (L : Set (ι → ℝ)) (fun x : ι → ℝ ↦ S.indicator 1 (-x + v))).trans ?_
        congr 1; funext x
        by_cases hx : x ∈ L <;> by_cases hs : -x + v ∈ S <;>
          simp [hA, hx, hs, Set.indicator]
      rw [e1, tsum_eq_sum (s := Af) fun x hx ↦ Set.indicator_of_notMem (by simpa [hAf] using hx) _]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx)]
      simp
    rw [hcard, ← hcv]
    exact (ENNReal.div_le_iff hF0 hFtop).mp hv

lemma span_basisFun_eq_intLattice :
    (span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup = intLattice ι := by
  ext x
  rw [Submodule.mem_toAddSubgroup, Basis.mem_span_iff_repr_mem]
  constructor
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by simpa using hk.symm⟩
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by simpa using hk.symm⟩

theorem blichfeldt_count' (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  set L₁ := span ℤ (Set.range (Pi.basisFun ℝ ι)) with hL₁
  set L : Submodule ℤ (ι → ℝ) := AddSubgroup.toIntSubmodule Λ with hLdef
  have hL₁L : L₁ ≤ L := fun x hx ↦ hΛ (by rw [← span_basisFun_eq_intLattice]; exact hx)
  have hmem : ∀ x : L, N • (x : ι → ℝ) ∈ L₁ := fun x ↦ by
    have : N • (x : ι → ℝ) ∈ intLattice ι :=
      AddSubgroup.nsmul_relIndex_mem (intLattice ι) (x.2 : (x : ι → ℝ) ∈ Λ)
    rw [← span_basisFun_eq_intLattice] at this
    exact this
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : L ↦ (⟨N • (x : ι → ℝ), hmem x⟩ : L₁)) ?_ ?_
    · exact (continuous_subtype_val.const_smul N).subtype_mk _
    · intro x y h
      have h' := congrArg Subtype.val h
      simp only at h'
      ext1
      exact smul_right_injective _ hN h'
  have : IsZLattice ℝ L :=
    ⟨eq_top_iff.mpr ((IsZLattice.span_top (L := L₁)).symm.le.trans (span_mono hL₁L))⟩
  set b := (IsZLattice.basis L).ofZLatticeBasis ℝ L with hb
  have hbL : span ℤ (Set.range b) = L := (IsZLattice.basis L).ofZLatticeBasis_span ℝ
  obtain ⟨v₀, P, hPS, hPv, hvol⟩ := exists_count_basis b hS hSb
  refine ⟨v₀, P, hPS, fun p hp ↦ ?_, ?_⟩
  · have := hPv p hp
    rw [hbL] at this
    exact this
  
  have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ (span ℤ (Set.range b))
    (hbL ▸ hL₁L)
  have e1 : (span ℤ (Set.range b)).toAddSubgroup = Λ := by rw [hbL]; rfl
  rw [e1, hL₁, span_basisFun_eq_intLattice, ← hNdef] at hcov
  have hc1 : ZLattice.covolume L₁ = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L₁ volume
      (ZSpan.isAddFundamentalDomain _ volume), measureReal_def, fundamentalDomain_pi_basisFun,
      volume_pi, Measure.pi_pi]
    simp
  rw [← hL₁, hc1, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)] at hcov
  have hFtop : volume (fundamentalDomain b) ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hFr : volume.real (fundamentalDomain b) = (N : ℝ)⁻¹ := by
    rw [← hcov, one_div, inv_inv]
  have hF : volume (fundamentalDomain b) = (N : ENNReal)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hFtop, ← measureReal_def, hFr, ENNReal.ofReal_inv_of_pos
      (by positivity), ENNReal.ofReal_natCast]
  rw [hF] at hvol
  calc (N : ENNReal) * volume S ≤ N * (P.card * (N : ENNReal)⁻¹) := by gcongr
    _ = P.card := by
      rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hN)
        (ENNReal.natCast_ne_top N), mul_one]

end BlichfeldtProof

end Matveev
end

/- Matveev.Cited.HeightBaseChange -/
section
open Height

namespace Matveev

theorem logHeight₁_ringHom {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    (Module.finrank ℚ K : ℝ) * logHeight₁ (f x) = Module.finrank ℚ L * logHeight₁ x := by
  exact HeightBaseChange.logHeight₁_ringHom' f x

theorem wLen_ringHom {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) {U : Type*} [Fintype U] (w : U → ℝ) (p : U → K) :
    wLen w (fun u ↦ f (p u)) ^ Module.finrank ℚ K = wLen w p ^ Module.finrank ℚ L := by
  exact HeightBaseChange.wLen_ringHom' f w p

end Matveev
end

/- Matveev.Coeffs9 -/
section
open Finset

namespace Matveev

def Mset (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (M + 1)).filter fun m ↦ ∑ j, m j ≤ M

lemma mem_Mset {n M : ℕ} {m : Fin n → ℕ} : m ∈ Mset n M ↔ ∑ j, m j ≤ M := by
  simp only [Mset, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le ((single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (mem_univ j)).trans h)

lemma card_Mset_le_choose (n M : ℕ) : (Mset n M).card ≤ (M + n).choose n := by
  classical
  let f : (Fin n → ℕ) → (Fin (n + 1) →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm (Fin.snoc m (M - ∑ j, m j))
  have hsum : ∀ m ∈ Mset n M, ∑ i, (Fin.snoc m (M - ∑ j, m j) : Fin (n + 1) → ℕ) i = M := by
    intro m hm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have := mem_Mset.mp hm
    omega
  have hmaps : ∀ m ∈ Mset n M, f m ∈ (univ : Finset (Fin (n + 1))).finsuppAntidiag M := by
    intro m hm
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    simpa [f] using hsum m hm
  have hinj : Set.InjOn f (Mset n M) := by
    intro m _ m' _ h
    funext j
    have := congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g (Fin.castSucc j)) h
    simpa [f] using this
  have h := card_le_card_of_injOn f hmaps hinj
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin] at h
  calc (Mset n M).card ≤ (n + 1 + M - 1).choose M := h
    _ = (M + n).choose n := by
        rw [show n + 1 + M - 1 = M + n by omega, Nat.choose_symm_add]

lemma card_Mset_le (n M : ℕ) : ((Mset n M).card : ℝ) ≤ ((M : ℝ) + n) ^ n / n.factorial := by
  have h := card_Mset_le_choose n M
  calc ((Mset n M).card : ℝ) ≤ ((M + n).choose n : ℝ) := by exact_mod_cast h
    _ ≤ (((M + n : ℕ) : ℝ) ^ n) / n.factorial := Nat.choose_le_pow_div n (M + n)
    _ = ((M : ℝ) + n) ^ n / n.factorial := by push_cast; ring

lemma nsmul_mem_intLattice {ι : Type*} {Λ : AddSubgroup (ι → ℝ)} {l : ι → ℝ} (hl : l ∈ Λ) :
    (intLattice ι).relIndex Λ • l ∈ intLattice ι :=
  AddSubgroup.nsmul_relIndex_mem (intLattice ι) hl

noncomputable def shift {ι : Type*} (N : ℕ) (v₀ : ι → ℝ) : ι → ℝ :=
  fun j ↦ v₀ j - round ((N : ℝ) * v₀ j) / N

lemma abs_shift_le {ι : Type*} {N : ℕ} (hN : 0 < N) (v₀ : ι → ℝ) (j : ι) :
    |shift N v₀ j| ≤ 1 / (2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_sub_round ((N : ℝ) * v₀ j)
  have e : shift N v₀ j = ((N : ℝ) * v₀ j - round ((N : ℝ) * v₀ j)) / N := by
    unfold shift; field_simp
  rw [e, abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 (by positivity)]
  nlinarith

lemma nsmul_sub_shift_mem {ι : Type*} {Λ : AddSubgroup (ι → ℝ)} {l v₀ : ι → ℝ}
    (hl : l - v₀ ∈ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (j : ι) :
    ∃ k : ℤ, ((intLattice ι).relIndex Λ : ℝ) *
      (l j - shift ((intLattice ι).relIndex Λ) v₀ j) = k := by
  set N := (intLattice ι).relIndex Λ
  obtain ⟨k, hk⟩ := nsmul_mem_intLattice hl j
  refine ⟨k + round ((N : ℝ) * v₀ j), ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at hk
  unfold shift
  push_cast
  rw [← hk]
  field_simp
  ring

end Matveev
end
