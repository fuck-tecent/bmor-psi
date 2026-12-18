import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedQuadraticCorrelation
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PolynomialGiantRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OneSidedCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem weighted_family_energy_le_atom {A B : Type*} [Fintype A] [Fintype B]
    (η : A → ℝ) (ν : B → ℝ) (V : B → ℂ) (F : B → A → ℂ)
    (α D ε : ℝ) (hα : 0 ≤ α) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hν : ∀ q, 0 ≤ ν q) (hmass : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hV : ∀ q, ‖V q‖ ≤ 1)
    (hcorr : ∀ q r, ‖∑ p, (η p : ℂ) * (F q p * conj (F r p))‖ ≤
      if q = r then D else ε) :
    (∑ p, η p * ‖∑ q, (ν q : ℂ) * V q * F q p‖ ^ 2) ≤ α * D + ε := by
  have hc (q : B) : ‖(ν q : ℂ) * V q‖ ≤ ν q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hν q)]
    exact mul_le_of_le_one_right (hν q) (hV q)
  have hs := weighted_sum_energy_le_correlations Finset.univ Finset.univ η
    (fun q => (ν q : ℂ) * V q) F
  have hpair (q r : B) :
      (‖(ν q : ℂ) * V q‖ * ‖(ν r : ℂ) * V r‖) *
          ‖∑ p, (η p : ℂ) * (F q p * conj (F r p))‖ ≤
        D * (if q = r then ν q ^ 2 else 0) + ε * (ν q * ν r) := by
    calc
      _ ≤ (ν q * ν r) * (if q = r then D else ε) :=
        mul_le_mul (mul_le_mul (hc q) (hc r) (norm_nonneg _) (hν q)) (hcorr q r)
          (norm_nonneg _) (mul_nonneg (hν q) (hν r))
      _ ≤ _ := by
        split_ifs with h
        · subst r
          nlinarith [mul_nonneg hε (sq_nonneg (ν q))]
        · ring_nf
          exact le_refl _
  have hsum : (∑ p, η p * ‖∑ q, (ν q : ℂ) * V q * F q p‖ ^ 2) ≤
      D * (∑ q, ν q ^ 2) + ε * (∑ q, ν q) ^ 2 := by
    apply hs.trans
    calc
      _ ≤ (∑ q, ∑ r, (D * (if q = r then ν q ^ 2 else 0) + ε * (ν q * ν r))) :=
        Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun r _ => hpair q r))
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        have hd : (∑ q, ∑ r : B, D * (if q = r then ν q ^ 2 else 0)) = D * ∑ q, ν q ^ 2 := by
          simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have he : (∑ q, ∑ r, ε * (ν q * ν r)) = ε * (∑ q, ν q) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
          ring
        rw [hd, he]
  have hsquare : (∑ q, ν q ^ 2) ≤ α := by
    calc
      _ ≤ ∑ q, α * ν q := Finset.sum_le_sum (fun q _ => by
        nlinarith [mul_le_mul_of_nonneg_right (hatom q) (hν q)])
      _ = α * ∑ q, ν q := (Finset.mul_sum _ _ _).symm
      _ ≤ α := mul_le_of_le_one_right hα hmass
  have hmass0 : 0 ≤ ∑ q, ν q := Finset.sum_nonneg (fun q _ => hν q)
  have hmass2 : (∑ q, ν q) ^ 2 ≤ 1 := by nlinarith
  apply hsum.trans
  have hd := mul_le_mul_of_nonneg_left hsquare hD
  have he := mul_le_mul_of_nonneg_left hmass2 hε
  nlinarith


theorem one_sided_cauchy_bound {A B : Type*} [Fintype A] [Fintype B]
    (μ η : A → ℝ) (ν : B → ℝ) (U : A → ℂ) (V : B → ℂ) (F : B → A → ℂ)
    (C α D ε : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hμ : ∀ p, 0 ≤ μ p) (hmassμ : ∑ p, μ p ≤ 1)
    (hdom : ∀ p, μ p ≤ C * η p)
    (hν : ∀ q, 0 ≤ ν q) (hmassν : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1)
    (hcorr : ∀ q r, ‖∑ p, (η p : ℂ) * (F q p * conj (F r p))‖ ≤
      if q = r then D else ε) :
    ‖∑ p, (μ p : ℂ) * (U p * ∑ q, (ν q : ℂ) * V q * F q p)‖ ^ 2 ≤
      C * (α * D + ε) := by
  apply (subprobability_weighted_norm_sq_le μ hμ hmassμ _).trans
  calc
    _ ≤ ∑ p, μ p * ‖∑ q, (ν q : ℂ) * V q * F q p‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (hμ p)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hU p)
    _ ≤ C * ∑ p, η p * ‖∑ q, (ν q : ℂ) * V q * F q p‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (hdom p) (sq_nonneg ‖∑ q, (ν q : ℂ) * V q * F q p‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weighted_family_energy_le_atom η ν V F α D ε hα hD hε hν hmassν hatom hV hcorr) hC

theorem diagonal_correlation_envelope {A : Type*} [Fintype A]
    (η : A → ℝ) (F : A → ℂ) (H B : ℝ)
    (hη : ∀ p, 0 ≤ η p) (hmass : ∑ p, η p ≤ H) (hF : ∀ p, ‖F p‖ ≤ B) :
    ‖∑ p, (η p : ℂ) * (F p * conj (F p))‖ ≤ H * B ^ 2 := by
  calc
    _ ≤ ∑ p, ‖(η p : ℂ) * (F p * conj (F p))‖ := norm_sum_le _ _
    _ = ∑ p, η p * ‖F p‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hη p), pow_two]
    _ ≤ ∑ p, η p * B ^ 2 := Finset.sum_le_sum (fun p _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF p) 2) (hη p))
    _ ≤ H * B ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (sq_nonneg B)


theorem one_sided_cauchy_of_offdiagonal {A B : Type*} [Fintype A] [Fintype B]
    (μ η : A → ℝ) (ν : B → ℝ) (U : A → ℂ) (V : B → ℂ) (F : B → A → ℂ)
    (C α H B₀ ε : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hμ : ∀ p, 0 ≤ μ p) (hmassμ : ∑ p, μ p ≤ 1)
    (hdom : ∀ p, μ p ≤ C * η p) (hη : ∀ p, 0 ≤ η p) (hmassη : ∑ p, η p ≤ H)
    (hν : ∀ q, 0 ≤ ν q) (hmassν : ∑ q, ν q ≤ 1) (hatom : ∀ q, ν q ≤ α)
    (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) (hF : ∀ q p, ‖F q p‖ ≤ B₀)
    (hoff : ∀ q r, q ≠ r →
      ‖∑ p, (η p : ℂ) * (F q p * conj (F r p))‖ ≤ ε) :
    ‖∑ p, (μ p : ℂ) * (U p * ∑ q, (ν q : ℂ) * V q * F q p)‖ ^ 2 ≤
      C * (α * (H * B₀ ^ 2) + ε) := by
  apply one_sided_cauchy_bound μ η ν U V F C α (H * B₀ ^ 2) ε
    hC hα (mul_nonneg hH (sq_nonneg B₀)) hε hμ hmassμ hdom hν hmassν hatom hU hV
  intro q r
  by_cases hqr : q = r
  · subst r
    rw [ite_eq_left rfl]
    exact diagonal_correlation_envelope η (F q) H B₀ hη hmassη (hF q)
  · rw [ite_eq_right hqr]
    exact hoff q r hqr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryPolynomialSpecialization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def specializeHistoryVariable {σ : Type*}
    (a : σ → ℝ) (i : σ) : MvPolynomial σ ℤ →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom ℝ))
    (fun j => if j = i then Polynomial.X else Polynomial.C (a j))

theorem specializeHistoryVariable_eval {σ : Type*}
    (P : MvPolynomial σ ℤ) (a : σ → ℝ) (i : σ) (x : ℝ) :
    (specializeHistoryVariable a i P).eval x =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P := by
  unfold specializeHistoryVariable
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.polynomial_eval_eval₂]
  have hc : (Polynomial.evalRingHom x).comp (Polynomial.C.comp (Int.castRingHom ℝ)) =
      Int.castRingHom ℝ := by ext z; simp
  rw [hc]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj, Function.update]


theorem specializeHistoryVariable_natDegree {σ : Type*}
    (P : MvPolynomial σ ℤ) (a : σ → ℝ) (i : σ) :
    (specializeHistoryVariable a i P).natDegree ≤ P.totalDegree := by
  let v : σ → Polynomial ℝ := fun j => if j = i then Polynomial.X else Polynomial.C (a j)
  have hv (j : σ) : (v j).natDegree ≤ 1 := by
    dsimp only [v]
    split_ifs <;> simp
  have hs : specializeHistoryVariable a i P =
      ∑ d ∈ P.support, specializeHistoryVariable a i (MvPolynomial.monomial d (P.coeff d)) := by
    rw [← map_sum]
    exact congrArg (specializeHistoryVariable a i) P.as_sum
  rw [hs]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hp : (d.prod fun j k => v j ^ k).natDegree ≤ d.sum (fun _ k => k) := by
    change (∏ j ∈ d.support, v j ^ d j).natDegree ≤ ∑ j ∈ d.support, d j
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (d j) (hv j))).trans_eq (Nat.mul_one _)
  simp only [specializeHistoryVariable, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_monomial, RingHom.comp_apply]
  change ((Polynomial.C (P.coeff d : ℝ)) * d.prod (fun j k => v j ^ k)).natDegree ≤ _
  calc
    _ ≤ (Polynomial.C (P.coeff d : ℝ)).natDegree + (d.prod fun j k => v j ^ k).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ 0 + d.sum (fun _ k => k) := by simpa only [Polynomial.natDegree_C, zero_add] using hp
    _ ≤ P.totalDegree := by simpa only [zero_add] using MvPolynomial.le_totalDegree hd

noncomputable def normalizedHistoryPolynomial {σ : Type*}
    (P : MvPolynomial σ ℤ) (a : σ → ℝ) (i : σ) (d : ℝ) : Polynomial ℝ :=
  Polynomial.C d⁻¹ * specializeHistoryVariable a i P

theorem normalizedHistoryPolynomial_eval {σ : Type*}
    (P : MvPolynomial σ ℤ) (a : σ → ℝ) (i : σ) (d x : ℝ) :
    (normalizedHistoryPolynomial P a i d).eval x =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a i x) P / d := by
  simp only [normalizedHistoryPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    specializeHistoryVariable_eval, div_eq_mul_inv]
  ring

theorem normalizedHistoryPolynomial_natDegree {σ : Type*}
    (P : MvPolynomial σ ℤ) (a : σ → ℝ) (i : σ) (d : ℝ) :
    (normalizedHistoryPolynomial P a i d).natDegree ≤ P.totalDegree := by
  exact (Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C, zero_add] using specializeHistoryVariable_natDegree P a i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/HistoryResidueGate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

def smallDivisionTest (N d : ℤ) (s : ℕ) : Prop :=
  d ∣ N ∧ IsUnit ((N / d : ℤ) : ZMod s)

theorem smallDivisionTest_modEq (N N' d : ℤ) (s : ℕ) (hd : d ≠ 0)
    (h : N ≡ N' [ZMOD d * s]) : smallDivisionTest N d s ↔ smallDivisionTest N' d s := by
  have hint : d ∣ N ↔ d ∣ N' := (h.of_dvd (dvd_mul_right d (s : ℤ))).dvd_iff
  have hquot (hN : d ∣ N) (hN' : d ∣ N') :
      (N / d : ℤ) ≡ N' / d [ZMOD s] := by
    apply Int.modEq_iff_dvd.mpr
    apply Int.dvd_of_mul_dvd_mul_left hd
    have he : d * (N' / d - N / d) = N' - N := by
      nlinarith only [Int.ediv_mul_cancel hN, Int.ediv_mul_cancel hN']
    rw [he]
    exact h.dvd
  constructor
  · rintro ⟨hN, hu⟩
    refine ⟨hint.mp hN, ?_⟩
    rwa [← (ZMod.intCast_eq_intCast_iff _ _ s).mpr (hquot hN (hint.mp hN))]
  · rintro ⟨hN', hu⟩
    refine ⟨hint.mpr hN', ?_⟩
    rwa [(ZMod.intCast_eq_intCast_iff _ _ s).mpr (hquot (hint.mpr hN') hN')]

theorem integerPolynomial_eval_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (a b : σ → ℤ) (M : ℤ) (h : ∀ i, a i ≡ b i [ZMOD M]) :
    MvPolynomial.eval₂ (RingHom.id ℤ) a P ≡ MvPolynomial.eval₂ (RingHom.id ℤ) b P [ZMOD M] := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C, RingHom.id_apply]; exact .refl _
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (h i)

theorem cleared_history_test_residue_invariant {σ : Type*} (P : MvPolynomial σ ℤ)
    (a b : σ → ℤ) (M : ℕ) (d : ℤ) (s : ℕ) (hd : d ≠ 0)
    (hdiv : d * s ∣ (M : ℤ)) (h : ∀ i, a i ≡ b i [ZMOD M]) :
    smallDivisionTest (MvPolynomial.eval₂ (RingHom.id ℤ) a P) d s ↔
      smallDivisionTest (MvPolynomial.eval₂ (RingHom.id ℤ) b P) d s :=
  smallDivisionTest_modEq _ _ d s hd ((integerPolynomial_eval_modEq P a b M h).of_dvd hdiv)

noncomputable def clearedHistoryResidueGate {σ I : Type*} [Fintype I]
    (P : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ)
    (a : σ → ℤ) (i : σ) (M : ℕ) [NeZero M] (z : ZMod M) : ℂ :=
  if ∀ j, smallDivisionTest
    (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i (z.val : ℤ)) (P j)) (d j) (s j)
    then 1 else 0

theorem clearedHistoryResidueGate_norm {σ I : Type*} [Fintype I]
    (P : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ)
    (a : σ → ℤ) (i : σ) (M : ℕ) [NeZero M] (z : ZMod M) :
    ‖clearedHistoryResidueGate P d s a i M z‖ ≤ 1 := by
  unfold clearedHistoryResidueGate
  split_ifs <;> norm_num


theorem clearedHistoryResidueGate_exact {σ I : Type*} [Fintype I]
    (P : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ)
    (a : σ → ℤ) (i : σ) (M : ℕ) [NeZero M]
    (hd : ∀ j, d j ≠ 0) (hdiv : ∀ j, d j * s j ∣ (M : ℤ)) (x : ℤ) :
    clearedHistoryResidueGate P d s a i M (x : ZMod M) =
      if ∀ j, smallDivisionTest
        (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i x) (P j)) (d j) (s j)
        then 1 else 0 := by
  have hx : x ≡ ((x : ZMod M).val : ℤ) [ZMOD M] := by
    apply (ZMod.intCast_eq_intCast_iff x (((x : ZMod M).val : ℕ) : ℤ) M).mp
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val (x : ZMod M)).symm
  have hcoord (k : σ) : Function.update a i x k ≡
      Function.update a i (((x : ZMod M).val : ℤ)) k [ZMOD M] := by
    by_cases hki : k = i
    · subst k; simpa [Function.update] using hx
    · simp [Function.update, hki]
  have ht : (∀ j, smallDivisionTest
      (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i x) (P j)) (d j) (s j)) ↔
      (∀ j, smallDivisionTest
      (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i ((x : ZMod M).val : ℤ)) (P j)) (d j) (s j)) := by
    apply forall_congr'
    intro j
    exact cleared_history_test_residue_invariant (P j) _ _ M (d j) (s j) (hd j) (hdiv j) hcoord
  simp only [clearedHistoryResidueGate, ht]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatRemovalPointwise.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem recurrence_power_error (f c : ℕ → ℝ) (s b : ℝ) (k : ℕ)
    (hb : 0 ≤ b) (hzero : f 0 = 1) (hone : f 1 = s)
    (hrec : ∀ n, n + 2 ≤ k → f (n + 2) = s * f (n + 1) - c n * f n)
    (hc : ∀ n, n + 2 ≤ k → |c n| ≤ b ^ 2) :
    |f k - s ^ k| ≤ (|s| + b) ^ k - |s| ^ k := by
  have hq : 0 ≤ |s| + b := add_nonneg (abs_nonneg s) hb
  have hbound (n : ℕ) (h : |f n - s ^ n| ≤ (|s| + b) ^ n - |s| ^ n) :
      |f n| ≤ (|s| + b) ^ n := by
    calc
      |f n| = |(f n - s ^ n) + s ^ n| := by rw [sub_add_cancel]
      _ ≤ |f n - s ^ n| + |s ^ n| := abs_add_le _ _
      _ ≤ (|s| + b) ^ n := by rw [abs_pow]; linarith
  have hall : ∀ n, n ≤ k → |f n - s ^ n| ≤ (|s| + b) ^ n - |s| ^ n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => intro _; simp [hzero]
    | one => intro _; simp only [hone, pow_one, sub_self, abs_zero]; linarith
    | more n ihn ihn1 =>
      intro hn
      have he0 := ihn (by omega)
      have he1 := ihn1 (by omega)
      have hf0 := hbound n he0
      have hid : f (n + 2) - s ^ (n + 2) =
          s * (f (n + 1) - s ^ (n + 1)) - c n * f n := by
        rw [hrec n hn, pow_succ]
        ring
      have hmul : b ^ 2 * (|s| + b) ^ n ≤ b * (|s| + b) ^ (n + 1) := by
        rw [pow_succ (|s| + b) n]
        have hh := mul_nonneg (abs_nonneg s) hb
        have hp := mul_nonneg hh (pow_nonneg hq n)
        nlinarith only [hp]
      calc
        |f (n + 2) - s ^ (n + 2)| =
            |s * (f (n + 1) - s ^ (n + 1)) - c n * f n| := congrArg abs hid
        _ ≤ |s| * |f (n + 1) - s ^ (n + 1)| + |c n| * |f n| := by
          simpa only [abs_mul] using abs_sub (s * (f (n + 1) - s ^ (n + 1))) (c n * f n)
        _ ≤ |s| * ((|s| + b) ^ (n + 1) - |s| ^ (n + 1)) +
            b ^ 2 * (|s| + b) ^ n := add_le_add
          (mul_le_mul_of_nonneg_left he1 (abs_nonneg s))
          (mul_le_mul (hc n hn) hf0 (abs_nonneg _) (sq_nonneg b))
        _ ≤ |s| * ((|s| + b) ^ (n + 1) - |s| ^ (n + 1)) +
            b * (|s| + b) ^ (n + 1) := add_le_add_right hmul _
        _ = (|s| + b) ^ (n + 2) - |s| ^ (n + 2) := by rw [pow_succ, pow_succ]; ring
  exact hall k le_rfl

theorem ternary_distinct_product_error {A : Type*} [Fintype A] [DecidableEq A]
    (y : A → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1)
    (k : ℕ) (hk : k ≤ Fintype.card A) :
    |(∑ e : Fin k ↪ A, ∏ i, y (e i)) - (∑ i, y i) ^ k| ≤
      (|(∑ i, y i)| + Real.sqrt ((k : ℝ) * Fintype.card A)) ^ k - |(∑ i, y i)| ^ k := by
  have hycube (i : A) : (y i) ^ 3 = y i := by
    rcases hy i with h | h | h <;> rw [h] <;> norm_num
  have hysq (i : A) : (y i) ^ 2 ≤ 1 := by
    rcases hy i with h | h | h <;> rw [h] <;> norm_num
  have hJ : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmass : (∑ i, (y i) ^ 2) ≤ (Fintype.card A : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hysq i)
  have hmass0 : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [distinct_tuple_product_coeff]
  apply recurrence_power_error (fun n => ternaryDistinct Finset.univ y n)
    (fun n => (n + 1) * ((∑ i, (y i) ^ 2) - n)) (∑ i, y i)
    (Real.sqrt ((k : ℝ) * Fintype.card A)) k (Real.sqrt_nonneg _)
    (ternaryDistinct_zero _ _) (ternaryDistinct_one _ _)
  · intro n _
    exact ternaryDistinct_recurrence _ _ (fun i _ => hycube i) n
  · intro n hn
    have hnJ : (n : ℝ) ≤ Fintype.card A := by exact_mod_cast (show n ≤ Fintype.card A by omega)
    have hnK : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show n + 1 ≤ k by omega)
    have hd : |(∑ i, (y i) ^ 2) - n| ≤ Fintype.card A := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
      Real.sq_sqrt (mul_nonneg hK hJ)]
    exact mul_le_mul hnK hd (abs_nonneg _) hK

theorem normalized_ternary_distinct_product_error {A : Type*} [Fintype A] [DecidableEq A]
    (y : A → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1)
    (k : ℕ) (hk : k ≤ Fintype.card A) (hA : 0 < Fintype.card A) :
    |(∑ e : Fin k ↪ A, ∏ i, y (e i)) / (Fintype.card A : ℝ) ^ k -
        ((∑ i, y i) / (Fintype.card A : ℝ)) ^ k| ≤
      (|((∑ i, y i) / (Fintype.card A : ℝ))| +
        Real.sqrt ((k : ℝ) * Fintype.card A) / Fintype.card A) ^ k -
      |((∑ i, y i) / (Fintype.card A : ℝ))| ^ k := by
  have hJ : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have h := div_le_div_of_nonneg_right (ternary_distinct_product_error y hy k hk)
    (pow_pos hJ k).le
  rw [div_pow, ← sub_div, abs_div, abs_of_pos (pow_pos hJ k)]
  apply h.trans_eq
  rw [sub_div, ← div_pow, ← div_pow, add_div, abs_div, abs_of_pos hJ]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WeightedRepeatRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem weighted_power_approximation {ι : Type*} (w f D : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (b : ℝ) (hb : 0 ≤ b)
    (k : ℕ) (hk : 0 < k) (hws : Summable w)
    (hfs : Summable (fun i => w i * f i ^ k))
    (hD : ∀ i, |D i - f i ^ k| ≤ (f i + b) ^ k - f i ^ k) :
    Summable (fun i => w i * D i) ∧
      |(∑' i, w i * D i) - (∑' i, w i * f i ^ k)| ≤
        ((∑' i, w i * f i ^ k) ^ (1 / (k : ℝ)) +
          b * (∑' i, w i) ^ (1 / (k : ℝ))) ^ k - (∑' i, w i * f i ^ k) := by
  obtain ⟨hs, hbnd⟩ := weighted_moment_shift w f hw hf b hb k hk hws hfs
  have hp (i : ι) : ‖w i * (D i - f i ^ k)‖ ≤
      w i * (f i + b) ^ k - w i * f i ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hD i) (hw i)
  have hen : Summable (fun i => ‖w i * (D i - f i ^ k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp (hs.sub hfs)
  have he : Summable (fun i => w i * (D i - f i ^ k)) :=
    Summable.of_norm_bounded (hs.sub hfs) hp
  have hd : Summable (fun i => w i * D i) := by
    simpa only [mul_sub, sub_add_cancel] using he.add hfs
  refine ⟨hd, ?_⟩
  calc
    |(∑' i, w i * D i) - (∑' i, w i * f i ^ k)| =
        ‖∑' i, w i * (D i - f i ^ k)‖ := by rw [← hd.tsum_sub hfs]; simp only [mul_sub, Real.norm_eq_abs]
    _ ≤ ∑' i, ‖w i * (D i - f i ^ k)‖ := norm_tsum_le_tsum_norm hen
    _ ≤ ∑' i, (w i * (f i + b) ^ k - w i * f i ^ k) :=
      hen.tsum_le_tsum hp (hs.sub hfs)
    _ = (∑' i, w i * (f i + b) ^ k) - (∑' i, w i * f i ^ k) := hs.tsum_sub hfs
    _ ≤ _ := sub_le_sub_right hbnd _

noncomputable def ternaryMean {A : Type*} [Fintype A] (y : A → ℝ) : ℝ :=
  (∑ i, y i) / Fintype.card A

noncomputable def ternaryDistinctMean {A : Type*} [Fintype A] (y : A → ℝ) (k : ℕ) : ℝ :=
  (∑ e : Fin k ↪ A, ∏ i, y (e i)) / (Fintype.card A : ℝ) ^ k

theorem ternaryMean_abs_le_one {A : Type*} [Fintype A]
    (y : A → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1 ∨ y i = -1) :
    |ternaryMean y| ≤ 1 := by
  by_cases hA : Fintype.card A = 0
  · simp [ternaryMean, hA]
  have hJ : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)
  rw [ternaryMean, abs_div, abs_of_pos hJ, div_le_one hJ]
  calc
    |∑ i, y i| ≤ ∑ i, |y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : A, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rcases hy i with h | h | h <;> simp [h]
    _ = _ := by simp

theorem weighted_ternary_distinct_moment {ι A : Type*} [Fintype A] [DecidableEq A]
    (w : ι → ℝ) (y : ι → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i a, y i a = 0 ∨ y i a = 1 ∨ y i a = -1)
    (k : ℕ) (hk : 0 < k) (heven : Even k) (hkA : k ≤ Fintype.card A)
    (hws : Summable w) :
    Summable (fun i => w i * ternaryDistinctMean (y i) k) ∧
      |(∑' i, w i * ternaryDistinctMean (y i) k) -
          (∑' i, w i * ternaryMean (y i) ^ k)| ≤
        ((∑' i, w i * ternaryMean (y i) ^ k) ^ (1 / (k : ℝ)) +
          (Real.sqrt ((k : ℝ) * Fintype.card A) / Fintype.card A) *
            (∑' i, w i) ^ (1 / (k : ℝ))) ^ k -
          (∑' i, w i * ternaryMean (y i) ^ k) := by
  have hA : 0 < Fintype.card A := lt_of_lt_of_le hk hkA
  have hf (i : ι) : |ternaryMean (y i)| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (ternaryMean_abs_le_one (y i) (hy i))
  have hfs : Summable (fun i => w i * |ternaryMean (y i)| ^ k) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (pow_nonneg (abs_nonneg _) _))
      (fun i => ?_) hws
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf i) (hw i)
  have hh := weighted_power_approximation w (fun i => |ternaryMean (y i)|)
    (fun i => ternaryDistinctMean (y i) k) hw (fun _ => abs_nonneg _)
    (Real.sqrt ((k : ℝ) * Fintype.card A) / Fintype.card A) (by positivity)
    k hk hws hfs (fun i => by
      simpa only [ternaryDistinctMean, ternaryMean, heven.pow_abs] using
        normalized_ternary_distinct_product_error (y i) (hy i) k hkA hA)
  simpa only [heven.pow_abs] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PhysicalMomentLower.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem ternaryMean_sum_lower {ι A : Type*} [Fintype A]
    (S : Finset ι) (y : ι → A → ℝ) (c : ℝ) (hA : 0 < Fintype.card A)
    (hy : ∀ a, (S.card : ℝ) * c ≤ ∑ i ∈ S, y i a) :
    (S.card : ℝ) * c ≤ ∑ i ∈ S, ternaryMean (y i) := by
  have hJ : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hy a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at hs
  simp only [ternaryMean, ← Finset.sum_div]
  apply (le_div_iff₀ hJ).mpr
  nlinarith only [hs]

theorem finite_even_moment_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (heven : Even k)
    (hbias : (S.card : ℝ) * c ≤ ∑ i ∈ S, f i) :
    (S.card : ℝ) * c ^ k ≤ ∑ i ∈ S, f i ^ k := by
  by_cases hS : S.Nonempty
  · have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    have hw : (∑ _i ∈ S, (S.card : ℝ)⁻¹) = 1 := by simp [hcard.ne']
    have hmean : c ≤ (S.card : ℝ)⁻¹ * ∑ i ∈ S, f i := by
      rw [← div_eq_inv_mul, le_div_iff₀ hcard]
      nlinarith only [hbias]
    have hj := Real.pow_arith_mean_le_arith_mean_pow_of_even S
      (fun _ => (S.card : ℝ)⁻¹) f (fun _ _ => inv_nonneg.mpr hcard.le) hw heven
    simp only [← Finset.mul_sum] at hj
    have hp := (pow_le_pow_left₀ hc hmean k).trans hj
    rw [← div_eq_inv_mul, le_div_iff₀ hcard] at hp
    nlinarith only [hp]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]


theorem weighted_finite_bias_moment {ι A : Type*} [Fintype A]
    (S : Finset ι) (w : ι → ℝ) (y : ι → A → ℝ) (c w₀ : ℝ)
    (k : ℕ) (heven : Even k) (hA : 0 < Fintype.card A)
    (hc : 0 ≤ c) (hw₀ : 0 ≤ w₀) (hw : ∀ i, 0 ≤ w i)
    (hwS : ∀ i ∈ S, w₀ ≤ w i) (hws : Summable w)
    (hy : ∀ i a, y i a = 0 ∨ y i a = 1 ∨ y i a = -1)
    (hbias : ∀ a, (S.card : ℝ) * c ≤ ∑ i ∈ S, y i a) :
    w₀ * S.card * c ^ k ≤ ∑' i, w i * ternaryMean (y i) ^ k := by
  have he (i : ι) : 0 ≤ ternaryMean (y i) ^ k := heven.pow_nonneg _
  have hfs : Summable (fun i => w i * ternaryMean (y i) ^ k) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (he i)) _ hws
    intro i
    have hpow : ternaryMean (y i) ^ k ≤ 1 := by
      rw [← heven.pow_abs]
      exact pow_le_one₀ (abs_nonneg _) (ternaryMean_abs_le_one (y i) (hy i))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (hw i)
  have hm := finite_even_moment_lower S (fun i => ternaryMean (y i)) c hc k heven
    (ternaryMean_sum_lower S y c hA hbias)
  calc
    w₀ * S.card * c ^ k = w₀ * ((S.card : ℝ) * c ^ k) := by ring
    _ ≤ w₀ * ∑ i ∈ S, ternaryMean (y i) ^ k := mul_le_mul_of_nonneg_left hm hw₀
    _ = ∑ i ∈ S, w₀ * ternaryMean (y i) ^ k := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ S, w i * ternaryMean (y i) ^ k :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hwS i hi) (he i))
    _ ≤ _ := hfs.sum_le_tsum S (fun i _ => mul_nonneg (hw i) (he i))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalParityPaths.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem copyPathParity_congr_prefix (t u : ℕ → Bool) (n : ℕ)
    (h : ∀ j < n, t j = u j) : copyPathParity t n = copyPathParity u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPathParity, h n (Nat.lt_succ_self _), ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem finalCopyParity_snoc {n : ℕ} (t : Fin n → Bool) (b : Bool) :
    finalCopyParity (Fin.snoc t b) = transferCopySign b * finalCopyParity t := by
  have hbefore : copyPathParity (finiteCopyPath (Fin.snoc t b)) n =
      copyPathParity (finiteCopyPath t) n := by
    apply copyPathParity_congr_prefix
    intro j hj
    simp only [finiteCopyPath, hj, Nat.lt_succ_of_lt hj, dite_true]
    exact @Fin.snoc_castSucc n (fun _ => Bool) b t ⟨j, hj⟩
  have hlast : finiteCopyPath (Fin.snoc t b) n = b := by
    simp only [finiteCopyPath, Nat.lt_succ_self, dite_true]
    exact @Fin.snoc_last n (fun _ => Bool) b t
  change transferCopySign (finiteCopyPath (Fin.snoc t b) n) *
      copyPathParity (finiteCopyPath (Fin.snoc t b)) n = _
  rw [hlast, hbefore]
  rfl

abbrev ParityPaths (n : ℕ) (ε : ℤ) := {t : Fin (n + 1) → Bool // finalCopyParity t = ε}

noncomputable def parityPathsEquiv (n : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ParityPaths n ε ≃ (Fin n → Bool) := by
  let f : ParityPaths n ε → (Fin n → Bool) := fun t => Fin.init t.val
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have ha := finalCopyParity_snoc (Fin.init a.val) (a.val (Fin.last n))
    have hb := finalCopyParity_snoc (Fin.init b.val) (b.val (Fin.last n))
    rw [Fin.snoc_init_self, a.property] at ha
    rw [Fin.snoc_init_self, b.property] at hb
    change Fin.init a.val = Fin.init b.val at hab
    have hn : finalCopyParity (Fin.init a.val) ≠ 0 := by
      change copyPathParity (finiteCopyPath (Fin.init a.val)) n ≠ 0
      rcases copyPathParity_sign (finiteCopyPath (Fin.init a.val)) n with h | h <;> omega
    have hl : a.val (Fin.last n) = b.val (Fin.last n) := by
      apply transferCopySign_injective
      apply mul_right_cancel₀ hn
      rw [hab]
      simpa only [hab] using ha.symm.trans hb
    apply Subtype.ext
    calc
      a.val = Fin.snoc (Fin.init a.val) (a.val (Fin.last n)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init b.val) (b.val (Fin.last n)) := by rw [hab, hl]
      _ = b.val := Fin.snoc_init_self _
  · intro t
    let b : Bool := decide (ε * finalCopyParity t = 1)
    have hp := copyPathParity_sign (finiteCopyPath t) n
    change finalCopyParity t = 1 ∨ finalCopyParity t = -1 at hp
    have he : finalCopyParity (Fin.snoc t b) = ε := by
      rw [finalCopyParity_snoc]
      rcases hε with hε | hε <;> rcases hp with hp | hp <;>
        simp only [b, hε, hp, mul_one, mul_neg_one, neg_neg, decide_true, decide_false,
          show ¬(-1 : ℤ) = 1 by omega, transferCopySign] <;> norm_num
    exact ⟨⟨Fin.snoc t b, he⟩, @Fin.init_snoc n (fun _ => Bool) b t⟩

theorem card_parityPaths (n : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Fintype.card (ParityPaths n ε) = 2 ^ n := by
  classical
  rw [Fintype.card_congr (parityPathsEquiv n ε hε)]
  simp

noncomputable abbrev FinalParityReassignments (n m : ℕ) :=
  Fin m → (Equiv.Perm (ParityPaths n 1) × Equiv.Perm (ParityPaths n (-1)))

noncomputable instance finalParityReassignmentsFintype (n m : ℕ) :
    Fintype (FinalParityReassignments n m) := by
  classical
  unfold FinalParityReassignments
  exact @Pi.instFintype (Fin m)
    (fun _ => Equiv.Perm (ParityPaths n 1) × Equiv.Perm (ParityPaths n (-1)))
    inferInstance inferInstance (fun _ => inferInstance)

theorem card_finalParityReassignments (n m : ℕ) :
    Fintype.card (FinalParityReassignments n m) = ((Nat.factorial (2 ^ n)) ^ 2) ^ m := by
  classical
  simp only [FinalParityReassignments, Fintype.card_fun, Fintype.card_prod, Fintype.card_perm,
    card_parityPaths n 1 (Or.inl rfl), card_parityPaths n (-1) (Or.inr rfl), Fintype.card_fin]
  rw [pow_two]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalReassignments.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

abbrev ParityPathSum (n : ℕ) := ParityPaths n 1 ⊕ ParityPaths n (-1)

def parityPathValue {n : ℕ} : ParityPathSum n → (Fin (n + 1) → Bool)
  | .inl t => t.val
  | .inr t => t.val

theorem parityPathValue_injective (n : ℕ) : Function.Injective (@parityPathValue n) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext hab)
    | inr b => have := a.property.symm.trans ((congrArg finalCopyParity hab).trans b.property); omega
  | inr a =>
    cases b with
    | inl b => have := a.property.symm.trans ((congrArg finalCopyParity hab).trans b.property); omega
    | inr b => exact congrArg Sum.inr (Subtype.ext hab)

noncomputable def parityPathSumEquiv (n : ℕ) : ParityPathSum n ≃ (Fin (n + 1) → Bool) :=
  Equiv.ofBijective parityPathValue ⟨parityPathValue_injective n, by
    intro t
    rcases copyPathParity_sign (finiteCopyPath t) (n + 1) with h | h
    · exact ⟨.inl ⟨t, h⟩, rfl⟩
    · exact ⟨.inr ⟨t, h⟩, rfl⟩⟩

def paritySlotPerm {n m : ℕ} (e : FinalParityReassignments n m) :
    Equiv.Perm (ParityPathSum n × Fin m) where
  toFun x := ((Equiv.sumCongr (e x.2).1 (e x.2).2) x.1, x.2)
  invFun x := ((Equiv.sumCongr (e x.2).1 (e x.2).2).symm x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem paritySlotPerm_preserves_parity {n m : ℕ} (e : FinalParityReassignments n m)
    (x : ParityPathSum n × Fin m) :
    finalCopyParity (parityPathValue (paritySlotPerm e x).1) = finalCopyParity (parityPathValue x.1) := by
  rcases x with ⟨t, i⟩
  cases t with
  | inl t => exact ((e i).1 t).property.trans t.property.symm
  | inr t => exact ((e i).2 t).property.trans t.property.symm

theorem paritySlotPerm_preserves_position {n m : ℕ} (e : FinalParityReassignments n m)
    (x : ParityPathSum n × Fin m) : (paritySlotPerm e x).2 = x.2 := rfl

theorem paritySlotPerm_injective {n m : ℕ} :
    Function.Injective (@paritySlotPerm n m) := by
  intro e f hef
  funext i
  apply Prod.ext
  · apply Equiv.ext
    intro t
    have h := congrArg (fun g => (g (.inl t, i)).1) hef
    exact Sum.inl.inj h
  · apply Equiv.ext
    intro t
    have h := congrArg (fun g => (g (.inr t, i)).1) hef
    exact Sum.inr.inj h


theorem distinct_reassignments_change_code {n m : ℕ}
    (α : Fin (n + 1) → ℤ) (hα : ∀ j, α j = 1 ∨ α j = -1)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ x : ParityPathSum n × Fin m,
      finiteAnchorCode α (parityPathValue (paritySlotPerm e x).1) ≠
        finiteAnchorCode α (parityPathValue (paritySlotPerm f x).1) := by
  by_contra h
  push Not at h
  apply hef
  apply paritySlotPerm_injective
  apply Equiv.ext
  intro x
  apply Prod.ext
  · apply parityPathValue_injective n
    apply finiteAnchorCode_final_injective α hα
    apply Prod.ext
    · exact h x
    · exact (paritySlotPerm_preserves_parity e x).trans (paritySlotPerm_preserves_parity f x).symm
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OneSidedDecayBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_polynomial_log_budget (C z α ε : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ z * L →
      C * (1 + m) ^ d ≤ ε * Real.exp (α * L) := by
  have hb := ((isLittleO_pow_exp_pos_mul_atTop d hα).const_mul_left
    (C * (z + 1) ^ d)).bound hε
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with L hlarge hL m hm hmL
  have hx : 1 + m ≤ (z + 1) * L := by nlinarith
  have hp : (1 + m) ^ d ≤ ((z + 1) * L) ^ d := pow_le_pow_left₀ (by linarith) hx d
  have hlarge' : C * (z + 1) ^ d * L ^ d ≤ ε * Real.exp (α * L) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ C * (z + 1) ^ d * L ^ d),
      abs_of_pos (Real.exp_pos _)] using hlarge
  calc
    _ ≤ C * (((z + 1) * L) ^ d) := mul_le_mul_of_nonneg_left hp hC
    _ = C * (z + 1) ^ d * L ^ d := by rw [mul_pow]; ring
    _ ≤ _ := hlarge'


theorem eventual_separated_character_error (C z α β γ c : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ z * L →
      Real.exp (C * (1 + m) ^ d + 2 * Real.exp (γ * L) - Real.exp (β * L)) ≤
        Real.exp (-c * Real.exp (α * L)) := by
  have hpoly := eventual_polynomial_log_budget C z β (1 / 4) d hC hz (hα.trans hαβ) (by norm_num)
  have hshort := ((isLittleO_exp_mul_rpow_of_lt 0 hγβ).const_mul_left (2 : ℝ)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  have herr := ((isLittleO_exp_mul_rpow_of_lt 0 hαβ).const_mul_left c).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hpoly, hshort, herr] with L hpoly hshort herr m hm hmL
  have hs : 2 * Real.exp (γ * L) ≤ Real.exp (β * L) / 4 := by
    simpa only [Real.rpow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp (γ * L)),
      abs_of_pos (Real.exp_pos _), one_div_mul_eq_div] using hshort
  have he : c * Real.exp (α * L) ≤ Real.exp (β * L) / 4 := by
    simpa only [Real.rpow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ c * Real.exp (α * L)),
      abs_of_pos (Real.exp_pos _), one_div_mul_eq_div] using herr
  have hp := hpoly m hm hmL
  apply Real.exp_le_exp.mpr
  nlinarith [Real.exp_pos (β * L)]


theorem eventual_diagonal_atom_error (C z α c : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ z * L →
      2 * Real.exp (C * (1 + m) ^ d - c * Real.exp (α * L)) ≤
        Real.exp (-(c / 2) * Real.exp (α * L)) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb := eventual_polynomial_log_budget (C + Real.log 2) z α (c / 2) d
    (by positivity) hz hα (by positivity)
  filter_upwards [hb] with L hb m hm hmL
  have hpow : 1 ≤ (1 + m) ^ d := one_le_pow₀ (by linarith)
  have hlog : Real.log 2 ≤ Real.log 2 * (1 + m) ^ d := by nlinarith
  have hh := hb m hm hmL
  calc
    _ = Real.exp (Real.log 2 + C * (1 + m) ^ d - c * Real.exp (α * L)) := by
      rw [show Real.log 2 + C * (1 + m) ^ d - c * Real.exp (α * L) =
        Real.log 2 + (C * (1 + m) ^ d - c * Real.exp (α * L)) by ring,
        Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem norm_le_exp_half_of_sq_le (w : ℂ) (E : ℝ) (h : ‖w‖ ^ 2 ≤ Real.exp E) :
    ‖w‖ ≤ Real.exp (E / 2) := by
  have he : (Real.exp (E / 2)) ^ 2 = Real.exp E := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  nlinarith [Real.exp_pos (E / 2), norm_nonneg w]


theorem eventual_one_sided_squared_budget (C z α β γ c : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℝ, 0 ≤ m → m ≤ z * L →
      Real.exp (C * (1 + m) ^ d) *
        (Real.exp (-c * Real.exp (α * L)) +
          Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L))) ≤
        Real.exp (-(c / 2) * Real.exp (α * L)) := by
  have hdiag := eventual_diagonal_atom_error C z α c d hC hz hα hc
  have hoff := eventual_separated_character_error 0 z α β γ c d (by norm_num) hz hα hαβ hγβ hc
  filter_upwards [hdiag, hoff] with L hdiag hoff m hm hmL
  have ho := hoff m hm hmL
  simp only [zero_mul, zero_add] at ho
  calc
    _ ≤ Real.exp (C * (1 + m) ^ d) *
        (Real.exp (-c * Real.exp (α * L)) + Real.exp (-c * Real.exp (α * L))) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ho) (Real.exp_pos _).le
    _ = 2 * Real.exp (C * (1 + m) ^ d - c * Real.exp (α * L)) := by
      rw [show C * (1 + m) ^ d - c * Real.exp (α * L) =
        C * (1 + m) ^ d + (-c * Real.exp (α * L)) by ring, Real.exp_add]
      ring
    _ ≤ _ := hdiag m hm hmL

theorem eventual_one_sided_amplitude_budget (C z α β γ c : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hα : 0 < α) (hαβ : α < β)
    (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℝ) (w : ℂ), 0 ≤ m → m ≤ z * L →
      ‖w‖ ^ 2 ≤ Real.exp (C * (1 + m) ^ d) *
        (Real.exp (-c * Real.exp (α * L)) +
          Real.exp (2 * Real.exp (γ * L) - Real.exp (β * L))) →
      ‖w‖ ≤ Real.exp (-(c / 4) * Real.exp (α * L)) := by
  filter_upwards [eventual_one_sided_squared_budget C z α β γ c d hC hz hα hαβ hγβ hc]
    with L hL m w hm hmL hw
  have h := norm_le_exp_half_of_sq_le w _ (hw.trans (hL m hm hmL))
  convert h using 1
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatedTupleEntropy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_repeated_tuple_entropy (r : ℕ) (z : ℝ) (hz : 0 < z) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℝ, 0 < L → (m : ℝ) ≤ z * L →
      ((2 * (m + r) : ℕ) : ℝ) ^ (2 * (m + r)) / L ^ (2 * m) ≤
        Real.exp ((2 * Real.log (4 * z) + 1) * m) := by
  have hpoly := eventual_polynomial_log_budget ((4 : ℝ) ^ (2 * r)) 1 1 1 (2 * r)
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpoly,
    eventually_ge_atTop (max r 1)] with m hpoly hm L hL hmL
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hmr : (r : ℝ) ≤ m := by exact_mod_cast (le_max_left r 1).trans hm
  have hn : ((2 * (m + r) : ℕ) : ℝ) ≤ 4 * m := by push_cast; linarith
  have hpow : (4 * (m : ℝ)) ^ (2 * r) ≤ Real.exp (m : ℝ) := by
    have hp := hpoly m hm0 (by simp)
    simp only [one_mul] at hp
    calc
      _ = (4 : ℝ) ^ (2 * r) * (m : ℝ) ^ (2 * r) := by rw [mul_pow]
      _ ≤ (4 : ℝ) ^ (2 * r) * (1 + (m : ℝ)) ^ (2 * r) := by gcongr; linarith
      _ ≤ _ := hp
  have hratio : 4 * (m : ℝ) / L ≤ 4 * z := by
    rw [div_le_iff₀ hL]
    nlinarith only [hmL]
  have hlog : 0 < 4 * z := by positivity
  calc
    _ ≤ (4 * (m : ℝ)) ^ (2 * (m + r)) / L ^ (2 * m) := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
    _ = (4 * (m : ℝ) / L) ^ (2 * m) * (4 * (m : ℝ)) ^ (2 * r) := by
      rw [show 2 * (m + r) = 2 * m + 2 * r by omega, pow_add, div_pow]
      ring
    _ ≤ (4 * z) ^ (2 * m) * Real.exp (m : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hratio _) hpow (by positivity) (by positivity)
    _ = Real.exp ((2 * Real.log (4 * z) + 1) * m) := by
      have he : (4 * z) ^ (2 * m) = Real.exp (((2 * m : ℕ) : ℝ) * Real.log (4 * z)) := by
        rw [Real.exp_nat_mul, Real.exp_log hlog]
      rw [he, ← Real.exp_add]
      congr 1
      push_cast
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialRepeatedErrorRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter


theorem eventual_initial_repeated_error (r : ℕ) (z K A B Bs B₀ : ℝ)
    (hz : 1 ≤ z) (hBs : 2 * (A + B + 2 * Real.log 4 + B₀ + 3) ≤ Bs) :
    ∀ᶠ m : ℕ in atTop, ∀ L C H Δ : ℝ,
      0 < L → (m : ℝ) ≤ z * L → 0 ≤ C →
      C * L ^ (2 * m) ≤ Real.exp (A * m) → H ≤ B * m →
      (Bs + 8 * Real.log z) * m ≤ Δ →
      K * C * ((2 * (m + r) : ℕ) : ℝ) ^ (2 * (m + r)) * Real.exp (H - Δ / 2) ≤
        Real.exp (-(B₀ + 1) * m) := by
  have hz0 : 0 < z := by linarith
  have hK := ((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop K))
  filter_upwards [eventual_repeated_tuple_entropy r z hz0, hK] with m hent hK L C H Δ
    hL hmL hC hnorm hH hΔ
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hden : L ^ (2 * m) ≠ 0 := pow_ne_zero _ hL.ne'
  have hmass : C * ((2 * (m + r) : ℕ) : ℝ) ^ (2 * (m + r)) ≤
      Real.exp (A * m) * Real.exp ((2 * Real.log (4 * z) + 1) * m) := by
    calc
      _ = (C * L ^ (2 * m)) *
          (((2 * (m + r) : ℕ) : ℝ) ^ (2 * (m + r)) / L ^ (2 * m)) := by
        field_simp
      _ ≤ _ := mul_le_mul hnorm (hent L hL hmL) (by positivity) (Real.exp_nonneg _)
  have hgap : H - Δ / 2 ≤ (B - Bs / 2 - 4 * Real.log z) * m := by nlinarith
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hlog4z : Real.log (4 * z) = Real.log 4 + Real.log z :=
    Real.log_mul (by norm_num) hz0.ne'
  calc
    _ = K * (C * ((2 * (m + r) : ℕ) : ℝ) ^ (2 * (m + r))) * Real.exp (H - Δ / 2) := by ring
    _ ≤ Real.exp (m : ℝ) * (Real.exp (A * m) *
          Real.exp ((2 * Real.log (4 * z) + 1) * m)) *
          Real.exp ((B - Bs / 2 - 4 * Real.log z) * m) := by
      apply mul_le_mul
      · exact mul_le_mul hK hmass (by positivity) (Real.exp_nonneg _)
      · exact Real.exp_le_exp.mpr hgap
      · exact Real.exp_nonneg _
      · positivity
    _ = Real.exp (((m : ℝ) + (A * m + (2 * Real.log (4 * z) + 1) * m)) +
        (B - Bs / 2 - 4 * Real.log z) * m) := by simp only [← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [hlog4z]
      have hh := mul_le_mul_of_nonneg_right hBs hm0
      have hl := mul_nonneg hlogz hm0
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FillerTargetScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def fillerTarget (k : ℕ) (τ Δ₀ J A T : ℝ) : ℝ :=
  (1000 * (4 : ℝ) ^ k * τ + Δ₀) / 2 - J - (T + A)

theorem fillerTarget_bounds (k : ℕ) (τ Δ₀ J A T : ℝ) (hτ : 0 < τ)
    (hΔ₀ : 0 ≤ Δ₀ ∧ Δ₀ ≤ τ / 4) (hJ : 0 ≤ J ∧ J ≤ 4 * τ)
    (hA : 0 ≤ A ∧ A ≤ 4 * k * τ) (hT : 0 ≤ T ∧ T ≤ 8 * (4 : ℝ) ^ k * τ) :
    (2 : ℝ) ^ k * τ ≤ fillerTarget k τ Δ₀ J A T ∧
      fillerTarget k τ Δ₀ J A T ≤ 501 * (4 : ℝ) ^ k * τ := by
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h24 : (2 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hk4 := hk2.trans h24
  have h41 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hτ4 := mul_le_mul_of_nonneg_right h41 hτ.le
  have hA4 := mul_le_mul_of_nonneg_right hk4 hτ.le
  have h24τ := mul_le_mul_of_nonneg_right h24 hτ.le
  dsimp [fillerTarget]
  constructor <;> nlinarith [hΔ₀.1, hΔ₀.2, hJ.1, hJ.2, hA.1, hA.2, hT.1, hT.2]

theorem fillerTarget_balance (k : ℕ) (τ Δ₀ J A T : ℝ) :
    2 * (J + T + A + fillerTarget k τ Δ₀ J A T) = 1000 * (4 : ℝ) ^ k * τ + Δ₀ := by
  unfold fillerTarget
  ring

theorem constructed_fillerTarget_bounds (k : ℕ) (hk : 0 < k) (J τ Δ₀ : ℝ)
    (a Δ : Fin k → ℝ) (hτ : 0 < τ) (hJlo : τ / 2 ≤ J) (hJhi : J ≤ 4 * τ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 4 * τ)
    (hΔ : ∀ i, 0 ≤ Δ i ∧ Δ i ≤ (2 : ℝ) ^ i.val * τ / 4)
    (hΔ₀ : 0 ≤ Δ₀ ∧ Δ₀ ≤ τ / 4) :
    let F := fillerTarget k τ Δ₀ J (∑ i, a i) (pivotTargets k J a Δ).sum
    (2 : ℝ) ^ k * τ ≤ F ∧ F ≤ 501 * (4 : ℝ) ^ k * τ := by
  have htargets := pivotTargets_bounds k hk J τ a Δ hτ hJlo hJhi ha hΔ
  have hA : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => (ha i).1)
  have hAup : (∑ i, a i) ≤ 4 * k * τ := by
    calc
      _ ≤ ∑ _i : Fin k, 4 * τ := Finset.sum_le_sum (fun i _ => (ha i).2)
      _ = _ := by simp; ring
  have hT : 0 ≤ (pivotTargets k J a Δ).sum := by
    apply List.sum_nonneg
    intro T hT
    exact (by positivity : 0 ≤ (2 : ℝ) ^ (k - 1) * τ / 4).trans (htargets.2.2 T hT).1
  exact fillerTarget_bounds k τ Δ₀ J _ _ hτ hΔ₀ ⟨by linarith, hJhi⟩ ⟨hA, hAup⟩ ⟨hT, htargets.2.1⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TargetShellLocation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem target_window_in_late_block (k : ℕ) (hk : 20000 ≤ k) (U τ T : ℝ)
    (hτ : 0 < τ) (hτlo : U ≤ Real.log τ)
    (hτhi : Real.log τ ≤ U + 2 * (k : ℝ) / 10000)
    (hTlo : (2 : ℝ) ^ (k - 1) * τ / 4 ≤ T)
    (hThi : T ≤ 600 * (4 : ℝ) ^ k * τ) :
    U ≤ Real.log T - 2 * (k : ℝ) / 10000 ∧
      Real.log T - (k : ℝ) / 10000 ≤ U + 5 * k := by
  have hkr : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlower : 0 < (2 : ℝ) ^ (k - 1) * τ / 4 := by positivity
  have hT : 0 < T := hlower.trans_le hTlo
  have hlo := Real.log_le_log hlower hTlo
  have hhi := Real.log_le_log hT hThi
  rw [Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) hτ.ne', Real.log_pow, hk1] at hlo
  rw [Real.log_mul (by positivity) hτ.ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hhi
  have hlog2lo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog4hi : Real.log 4 ≤ 2 := by rw [Real.log_four_eq]; linarith
  have hlog600 : Real.log 600 ≤ 600 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 600 by norm_num)
    linarith
  have hlowprod := mul_le_mul_of_nonneg_left hlog2lo (show 0 ≤ (k : ℝ) - 1 by linarith)
  have hhighprod := mul_le_mul_of_nonneg_left hlog4hi (Nat.cast_nonneg k)
  constructor <;> nlinarith

theorem target_window_below_cutoff (k : ℕ) (hk : 20000 ≤ k) (τ T : ℝ)
    (hτ : 0 < τ) (hThi : T ≤ 600 * (4 : ℝ) ^ k * τ) :
    T * Real.exp (-(k : ℝ) / 10000) < (1000 * (4 : ℝ) ^ k * τ) / 4 := by
  have hkr : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : 3 ≤ Real.exp ((k : ℝ) / 10000) := by
    have := Real.add_one_le_exp ((k : ℝ) / 10000)
    linarith
  have hsmall : Real.exp (-(k : ℝ) / 10000) ≤ 1 / 3 := by
    rw [show -(k : ℝ) / 10000 = -((k : ℝ) / 10000) by ring, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hexp
  have h1 := mul_le_mul_of_nonneg_right hThi (Real.exp_pos (-(k : ℝ) / 10000)).le
  have h2 := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ 600 * (4 : ℝ) ^ k * τ by positivity)
  have hpos : 0 < (4 : ℝ) ^ k * τ := by positivity
  nlinarith

theorem target_shell_scale (ε k T u : ℝ) (hT : 0 < T)
    (hlo : Real.log T - 2 * ε * k ≤ u)
    (hhi : u + 1 ≤ Real.log T - ε * k) :
    Real.exp (ε * k) * Real.exp u ≤ T ∧
      T ≤ Real.exp (2 * ε * k) * Real.exp u := by
  constructor
  · rw [← Real.exp_add, ← Real.exp_log hT]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_add, ← Real.exp_log hT]
    exact Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CellRoleBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

noncomputable def cellRoleEpsilon : ℝ := 1 / 10000

noncomputable def cellRoleCountBound (C : ℝ) (k : ℕ) : ℝ :=
  C * ((k : ℝ) + 1) * Real.exp (2 * cellRoleEpsilon * k)

noncomputable def cellRoleScale (k : ℕ) : ℝ :=
  Real.exp (3 * cellRoleEpsilon * k)

theorem cellRoleScale_pos (k : ℕ) : 0 < cellRoleScale k := Real.exp_pos _

theorem cellRoleCountBound_nonneg {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ cellRoleCountBound C k := by
  unfold cellRoleCountBound
  positivity

theorem cellRoleCountBound_div_scale (C : ℝ) (k : ℕ) :
    cellRoleCountBound C k / cellRoleScale k =
      C * (((k : ℝ) + 1) / Real.exp (cellRoleEpsilon * k)) := by
  unfold cellRoleCountBound cellRoleScale
  rw [show 3 * cellRoleEpsilon * (k : ℝ) =
    2 * cellRoleEpsilon * k + cellRoleEpsilon * k by ring, Real.exp_add]
  field_simp

theorem tendsto_cellRoleCountBound_div_scale (C : ℝ) :
    Tendsto (fun k : ℕ => cellRoleCountBound C k / cellRoleScale k)
      atTop (𝓝 0) := by
  have hε : 0 < cellRoleEpsilon := by norm_num [cellRoleEpsilon]
  have h1 := (isLittleO_pow_exp_pos_mul_atTop 1 hε).tendsto_div_nhds_zero
  have h0 := (isLittleO_pow_exp_pos_mul_atTop 0 hε).tendsto_div_nhds_zero
  have hreal : Tendsto (fun x : ℝ => C * ((x + 1) / Real.exp (cellRoleEpsilon * x)))
      atTop (𝓝 0) := by
    simpa only [pow_one, pow_zero, ← add_div, add_zero, mul_zero]
      using (h1.add h0).const_mul C
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, cellRoleCountBound_div_scale] using hnat

theorem eventually_cellRoleCountBound_le (C b : ℝ) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, cellRoleCountBound C k ≤ b * cellRoleScale k := by
  filter_upwards [(tendsto_cellRoleCountBound_div_scale C).eventually_lt_const hb]
    with k hk
  exact ((div_lt_iff₀ (cellRoleScale_pos k)).mp hk).le


theorem exists_cellRoleCount_cutoff (C b : ℝ) (hb : 0 < b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
      (n : ℝ) ≤ cellRoleCountBound C k → (n : ℝ) ≤ b * cellRoleScale k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_cellRoleCountBound_le C b hb)
  exact ⟨K, fun k hk n hn => hn.trans (hK k hk)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatRemovalBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics


theorem moment_small_shift (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (k : ℕ) (hk : 0 < k) (hsmall : 4 * k * B ≤ A) :
    (A + B) ^ k ≤ (3 / 2 : ℝ) * A ^ k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by nlinarith
    simp [hA0, hB0, hk.ne']
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hkx : (k : ℝ) * (B / A) ≤ 1 / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [show ((k : ℝ) * (B / A)) * 4 = (4 * k * B) / A by ring]
    exact (div_le_one hApos).mpr hsmall
  have he : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
    have hh := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    norm_num at hh ⊢
    linarith
  calc
    (A + B) ^ k = A ^ k * (1 + B / A) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ A ^ k * (Real.exp (B / A)) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hA k)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using Real.add_one_le_exp (B / A)
    _ = A ^ k * Real.exp (k * (B / A)) := by rw [Real.exp_nat_mul]
    _ ≤ A ^ k * Real.exp (1 / 4) := by gcongr
    _ ≤ _ := by nlinarith [pow_nonneg hA k]


theorem repeat_shift_of_squared_budget (I I₀ : ℝ) (hI : 0 ≤ I) (hI₀ : 0 ≤ I₀)
    (J k : ℕ) (hJ : 0 < J) (hk : 0 < k)
    (hbudget : ((16 * (k : ℝ) ^ 3 / J) ^ k) * I₀ ^ 2 ≤ I ^ 2) :
    4 * k * ((Real.sqrt ((k : ℝ) * J) / J) * I₀ ^ (1 / (k : ℝ))) ≤
      I ^ (1 / (k : ℝ)) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hKR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hroot₀ : (I₀ ^ (1 / (k : ℝ))) ^ k = I₀ := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow hI₀ hk.ne'
  have hroot : (I ^ (1 / (k : ℝ))) ^ k = I := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow hI hk.ne'
  have hb : (4 * k * (Real.sqrt ((k : ℝ) * J) / J)) ^ 2 = 16 * (k : ℝ) ^ 3 / J := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hKR hJR.le)]
    field_simp
    ring
  have hh : ((4 * k * (Real.sqrt ((k : ℝ) * J) / J)) ^ k * I₀) ^ 2 ≤ I ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hb]
    exact hbudget
  have hh' : (4 * k * (Real.sqrt ((k : ℝ) * J) / J)) ^ k * I₀ ≤ I := by
    nlinarith [show 0 ≤ (4 * k * (Real.sqrt ((k : ℝ) * J) / J)) ^ k * I₀ by positivity]
  apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hI _) hk.ne').mp
  rw [show 4 * (k : ℝ) * ((Real.sqrt ((k : ℝ) * J) / J) * I₀ ^ (1 / (k : ℝ))) =
    (4 * k * (Real.sqrt ((k : ℝ) * J) / J)) * I₀ ^ (1 / (k : ℝ)) by ring,
    mul_pow, hroot₀, hroot]
  exact hh'

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatRemovalAsymptotics.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem eventual_repeat_power_budget (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ (k : ℕ) (K : ℝ),
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K →
      (16 * C * T * (k : ℝ) ^ 3) ^ k * C ^ 2 ≤ Real.exp (ε * K) := by
  let B := 128 * C
  let D := 2 * B + 8 + 2 * C
  have hC0 : 0 ≤ C := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hl := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound zero_lt_one
  have hp := (tendsto_rpow_atTop
    (show (0 : ℝ) < 9999999 / 10000000 - 7 / 10 by norm_num)).eventually_ge_atTop
    (1000 * D / ε)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with T hlog hpow hT k K hk hK
  have hTpos : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlog' : Real.log T ≤ T ^ (1 / 10 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogT,
      abs_of_nonneg (Real.rpow_nonneg hTpos.le _), one_mul] using hlog
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hρ : T ^ (3 / 5 : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hkT : (k : ℝ) ≤ 2 * T := hk.trans (by gcongr)
  have hbase : 16 * C * T * (k : ℝ) ^ 3 ≤ Real.exp (B + 4 * Real.log T) := by
    calc
      _ ≤ 16 * C * T * (2 * T) ^ 3 := by gcongr
      _ = B * T ^ 4 := by dsimp [B]; ring
      _ ≤ Real.exp B * T ^ 4 := by gcongr; linarith [Real.add_one_le_exp B]
      _ = Real.exp (B + 4 * Real.log T) := by
        rw [Real.exp_add]
        congr 1
        simpa only [Nat.cast_ofNat, Real.exp_log hTpos] using
          (Real.exp_nat_mul (Real.log T) 4).symm
  have hklog : (k : ℝ) * Real.log T ≤ 2 * T ^ (7 / 10 : ℝ) := by
    calc
      _ ≤ (2 * T ^ (3 / 5 : ℝ)) * T ^ (1 / 10 : ℝ) :=
        mul_le_mul hk hlog' hlogT (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hTpos]; norm_num
  have hρ' : T ^ (3 / 5 : ℝ) ≤ T ^ (7 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h1 : (1 : ℝ) ≤ T ^ (7 / 10 : ℝ) := Real.one_le_rpow hT (by norm_num)
  have hexp : (k : ℝ) * (B + 4 * Real.log T) + 2 * C ≤ D * T ^ (7 / 10 : ℝ) := by
    have hk7 : (k : ℝ) ≤ 2 * T ^ (7 / 10 : ℝ) :=
      hk.trans (mul_le_mul_of_nonneg_left hρ' (by norm_num))
    have hkb := mul_le_mul_of_nonneg_left hk7 hB
    have hc := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * C by positivity)
    dsimp [D]
    nlinarith only [hkb, hc, hklog]
  have hbudget : D * T ^ (7 / 10 : ℝ) ≤ ε * K := by
    have hp' := (div_le_iff₀ hε).mp hpow
    have hh := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hTpos.le (7 / 10 : ℝ))
    have heq : T ^ (9999999 / 10000000 - 7 / 10 : ℝ) * T ^ (7 / 10 : ℝ) =
        T ^ (9999999 / 10000000 : ℝ) := by
      rw [← Real.rpow_add hTpos]
      norm_num
    have heq' : (T ^ (9999999 / 10000000 - 7 / 10 : ℝ) * ε) * T ^ (7 / 10 : ℝ) =
        ε * T ^ (9999999 / 10000000 : ℝ) := by rw [mul_right_comm, heq, mul_comm]
    rw [heq'] at hh
    have hK' := mul_le_mul_of_nonneg_left hK hε.le
    nlinarith only [hh, hK']
  calc
    _ ≤ (Real.exp (B + 4 * Real.log T)) ^ k * (Real.exp C) ^ 2 := by
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hbase k) _ (sq_nonneg C) (by positivity)
      exact pow_le_pow_left₀ hC0 (by linarith [Real.add_one_le_exp C]) 2
    _ = Real.exp ((k : ℝ) * (B + 4 * Real.log T) + 2 * C) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (hexp.trans hbudget)

end Ostmann

end OAI

end
