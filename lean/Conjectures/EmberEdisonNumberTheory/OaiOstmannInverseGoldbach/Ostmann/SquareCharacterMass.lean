import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Mathlib.Analysis.Complex.Norm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSplitRoot
import Mathlib.Algebra.Field.ZMod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AffineFibers
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Mathlib.Analysis.Complex.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquarePullback
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.NumberTheory.GaussSum

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquarePullbackNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem square_pullback_energy_le (q : ℕ) [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0) (a : ZMod q) :
    (∑ x : ZMod q, ‖g (a * x ^ 2)‖ ^ 2) ≤
      (2 : ℝ) ^ (q.primeFactors.card + 1) * ∑ y : ZMod q, ‖g y‖ ^ 2 := by
  classical
  by_cases hau : IsUnit a
  · let A := hau.unit
    have hfiber (y : ZMod q) (hy : IsUnit y) :
        ((Finset.univ : Finset (ZMod q)).filter (fun x => a * x ^ 2 = y)).card ≤
          2 ^ (q.primeFactors.card + 1) := by
      let Y := hy.unit
      have hsub : ((Finset.univ : Finset (ZMod q)).filter (fun x => a * x ^ 2 = y)) ⊆
          Finset.univ.filter (fun x => IsUnit x ∧ x ^ 2 = ((A⁻¹ * Y : (ZMod q)ˣ) : ZMod q)) := by
        intro x hx
        have he := (Finset.mem_filter.mp hx).2
        have hux : IsUnit (x * x) := by
          have hh : IsUnit (a * x ^ 2) := he ▸ hy
          simpa only [pow_two] using isUnit_of_mul_isUnit_right hh
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isUnit_of_mul_isUnit_left hux, ?_⟩
        calc
          x ^ 2 = (A⁻¹ : (ZMod q)ˣ) * (a * x ^ 2) := by
            rw [← mul_assoc]
            have hA : (A⁻¹ : (ZMod q)ˣ) * a = (1 : ZMod q) := by
              rw [← hau.unit_spec]
              exact A.inv_mul
            rw [hA, one_mul]
          _ = ((A⁻¹ * Y : (ZMod q)ˣ) : ZMod q) := by rw [he]; simp [Y]
      exact (Finset.card_le_card hsub).trans (unit_square_residue_card_le q (A⁻¹ * Y))
    have hmaps (x : ZMod q) (_ : x ∈ (Finset.univ : Finset (ZMod q))) :
        a * x ^ 2 ∈ (Finset.univ : Finset (ZMod q)) := Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    have he : (∑ x ∈ Finset.univ.filter (fun x : ZMod q => a * x ^ 2 = y),
        ‖g (a * x ^ 2)‖ ^ 2) =
        ((Finset.univ.filter (fun x : ZMod q => a * x ^ 2 = y)).card : ℝ) * ‖g y‖ ^ 2 := by
      calc
        _ = ∑ _x ∈ Finset.univ.filter (fun x : ZMod q => a * x ^ 2 = y), ‖g y‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by simp
    rw [he]
    by_cases hyu : IsUnit y
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber y hyu) (sq_nonneg _)
    · simp [hg y hyu]
  · have hz (x : ZMod q) : g (a * x ^ 2) = 0 := by
      apply hg
      intro hh
      exact hau (isUnit_of_mul_isUnit_left hh)
    simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    positivity

theorem square_pullback_norm_le (q : ℕ) [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ y : ZMod q, ‖g y‖ ^ 2) ≤ q) (a : ZMod q) :
    (∑ x : ZMod q, ‖g (a * x ^ 2)‖) ≤
      Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
    (fun _ => (1 : ℝ)) (fun x => ‖g (a * x ^ 2)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsq
  have hbound := (square_pullback_energy_le q g hg a).trans
    (mul_le_mul_of_nonneg_left henergy (by positivity))
  have hroot := Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ (q.primeFactors.card + 1) by positivity)
  have hsum : 0 ≤ ∑ x : ZMod q, ‖g (a * x ^ 2)‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have htotal := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ q by positivity)
  have hsquare : (∑ x : ZMod q, ‖g (a * x ^ 2)‖) ^ 2 ≤
      (Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q) ^ 2 := by
    rw [mul_pow, hroot]
    nlinarith
  exact (sq_le_sq₀ hsum (by positivity)).mp hsquare

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem norm_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  simpa using complex_weighted_sum_sq s (fun _ => 1) f

theorem affineParameters_eq_identity_iff {p : ℕ} [Fact p.Prime]
    (r s : (ZMod p)ˣ) : affineParameters r s = (1, 0) ↔ r = s := by
  constructor
  · intro h
    have hsquare : (s / r) ^ 2 = 1 := congrArg Prod.fst h
    have htrans := congrArg Prod.snd h
    change (r : ZMod p) * (((s / r : (ZMod p)ˣ) : ZMod p) -
      ((s / r : (ZMod p)ˣ) : ZMod p) ^ 2) = 0 at htrans
    rw [← Units.val_pow_eq_pow_val, hsquare, Units.val_one] at htrans
    have hz : (s / r : (ZMod p)ˣ) = 1 :=
      Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp htrans).resolve_left (Units.ne_zero r)))
    exact (div_eq_one.mp hz).symm
  · rintro rfl
    simp [affineParameters]

noncomputable def affineCoefficientSum {p : ℕ} [Fact p.Prime] (G : (ZMod p)ˣ → ℂ)
    (ab : (ZMod p)ˣ × ZMod p) : ℂ :=
  ∑ rs ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun rs => affineParameters rs.1 rs.2 = ab), conj (G rs.1) * G rs.2

theorem affineCoefficientSum_identity {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) :
    affineCoefficientSum G (1, 0) = ∑ r : (ZMod p)ˣ, conj (G r) * G r := by
  classical
  simp only [affineCoefficientSum, Finset.sum_filter, affineParameters_eq_identity_iff]
  rw [Fintype.sum_prod_type]
  simp

theorem affineCoefficientSum_nonidentity_bound {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) (ab : (ZMod p)ˣ × ZMod p) (hab : ab ≠ (1, 0)) :
    ‖affineCoefficientSum G ab‖ ^ 2 ≤
      2 * ∑ rs ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
        (fun rs => affineParameters rs.1 rs.2 = ab),
        ‖G rs.1‖ ^ 2 * ‖G rs.2‖ ^ 2 := by
  classical
  have hc : (((Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun rs => affineParameters rs.1 rs.2 = ab)).card : ℝ) ≤ 2 := by
    exact_mod_cast affineParameters_fiber_card_le_two ab.1 ab.2 hab
  have hn := norm_sum_sq_le_card_mul
    ((Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun rs => affineParameters rs.1 rs.2 = ab))
    (fun rs => conj (G rs.1) * G rs.2)
  simp only [norm_mul, Complex.norm_conj, mul_pow] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem affineCoefficientSum_sq_sum {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) :
    (∑ ab : (ZMod p)ˣ × ZMod p, ‖affineCoefficientSum G ab‖ ^ 2) ≤
      3 * (∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2) ^ 2 := by
  classical
  let S : ℝ := ∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2
  let w : (ZMod p)ˣ × (ZMod p)ˣ → ℝ := fun rs => ‖G rs.1‖ ^ 2 * ‖G rs.2‖ ^ 2
  let F : (ZMod p)ˣ × ZMod p → ℝ := fun ab =>
    ∑ rs ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun rs => affineParameters rs.1 rs.2 = ab), w rs
  have hF : ∀ ab, 0 ≤ F ab := fun ab =>
    Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have htotal : ∑ ab, F ab = S ^ 2 := by
    simp only [F, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type]
    simp only [w]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    exact (pow_two S).symm
  have hid : ‖affineCoefficientSum G (1, 0)‖ ^ 2 = S ^ 2 := by
    rw [affineCoefficientSum_identity]
    have heq : (∑ r : (ZMod p)ˣ, conj (G r) * G r) = (S : ℂ) := by
      simp only [S, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1, 0)), hid]
  have hrest : (∑ ab ∈ (Finset.univ : Finset ((ZMod p)ˣ × ZMod p)).erase (1, 0),
      ‖affineCoefficientSum G ab‖ ^ 2) ≤ 2 * S ^ 2 := by
    calc
      _ ≤ ∑ ab ∈ (Finset.univ : Finset ((ZMod p)ˣ × ZMod p)).erase (1, 0),
          2 * F ab := by
        apply Finset.sum_le_sum
        intro ab hab
        exact affineCoefficientSum_nonidentity_bound G ab (Finset.mem_erase.mp hab).1
      _ ≤ ∑ ab, 2 * F ab := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun ab _ _ => mul_nonneg (by norm_num) (hF ab))
      _ = 2 * S ^ 2 := by rw [← Finset.mul_sum, htotal]
  change _ ≤ 3 * S ^ 2
  linarith

noncomputable def affineCoefficient {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) (ab : (ZMod p)ˣ × ZMod p) : ℂ :=
  affineCoefficientSum G ab / (((p : ℝ) ^ 2 : ℝ) : ℂ)

theorem affineCoefficient_sq_sum_le {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) (hG : (∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2) ≤ (p : ℝ)) :
    (∑ ab : (ZMod p)ˣ × ZMod p, ‖affineCoefficient G ab‖ ^ 2) ≤
      3 / (p : ℝ) ^ 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hG₀ : 0 ≤ ∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ = (∑ ab : (ZMod p)ˣ × ZMod p, ‖affineCoefficientSum G ab‖ ^ 2) /
        ((p : ℝ) ^ 2) ^ 2 := by
      simp only [affineCoefficient, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p : ℝ)), div_pow,
        Finset.sum_div]
    _ ≤ (3 * (∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2) ^ 2) / ((p : ℝ) ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right (affineCoefficientSum_sq_sum G) (sq_nonneg _)
    _ ≤ (3 * (p : ℝ) ^ 2) / ((p : ℝ) ^ 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hG₀ hp.le).mpr hG) (by norm_num)
    _ = 3 / (p : ℝ) ^ 2 := by field_simp [ne_of_gt hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable def additiveCharacterSum {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ∑ b : ZMod p, f b * ZMod.stdAddChar (ξ * b)

theorem additiveCharacterSum_eq {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (ξ : ZMod p) :
    additiveCharacterSum f ξ = (p : ℂ) * additiveFourier f (-ξ) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  simp only [additiveCharacterSum, mul_neg, neg_neg, mul_comm ξ]

theorem additiveCharacterSum_energy {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ ξ : ZMod p, ‖additiveCharacterSum f ξ‖ ^ 2) =
      (p : ℝ) * ∑ b : ZMod p, ‖f b‖ ^ 2 := by
  simp_rw [additiveCharacterSum_eq, norm_mul, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum]
  have hreindex : (∑ ξ : ZMod p, ‖additiveFourier f (-ξ)‖ ^ 2) =
      ∑ ξ : ZMod p, ‖additiveFourier f ξ‖ ^ 2 :=
    (Equiv.neg (ZMod p)).bijective.sum_comp (fun ξ => ‖additiveFourier f ξ‖ ^ 2)
  rw [hreindex, additiveFourier_parseval]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp [hp]

theorem additiveCharacterSum_unit_energy_le {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) :
    (∑ ξ : (ZMod p)ˣ, ‖additiveCharacterSum f ξ‖ ^ 2) ≤
      (p : ℝ) * ∑ b : ZMod p, ‖f b‖ ^ 2 := by
  classical
  rw [← additiveCharacterSum_energy]
  exact Finset.sum_le_sum_of_injOn (fun ξ : (ZMod p)ˣ => (ξ : ZMod p))
    Units.val_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)

noncomputable def affineFourierMatrix {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (η ξ : (ZMod p)ˣ) : ℂ :=
  additiveCharacterSum (fun b => c (η / ξ, b)) ξ

theorem affineFourierMatrix_energy_le {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) :
    (∑ η : (ZMod p)ˣ, ∑ ξ : (ZMod p)ˣ, ‖affineFourierMatrix c η ξ‖ ^ 2) ≤
      (p : ℝ) * ∑ ab : (ZMod p)ˣ × ZMod p, ‖c ab‖ ^ 2 := by
  classical
  have hreindex (ξ : (ZMod p)ˣ) :
      (∑ η : (ZMod p)ˣ, ‖affineFourierMatrix c η ξ‖ ^ 2) =
        ∑ a : (ZMod p)ˣ, ‖additiveCharacterSum (fun b => c (a, b)) ξ‖ ^ 2 := by
    calc
      _ = ∑ a : (ZMod p)ˣ, ‖affineFourierMatrix c (a * ξ) ξ‖ ^ 2 :=
        ((Equiv.mulRight ξ).bijective.sum_comp
          (fun η => ‖affineFourierMatrix c η ξ‖ ^ 2)).symm
      _ = _ := by simp only [affineFourierMatrix, mul_div_cancel_right]
  rw [Finset.sum_comm]
  simp_rw [hreindex]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => additiveCharacterSum_unit_energy_le (fun b => c (a, b)))

theorem complex_sum_mul_sq {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ j ∈ s, f j * g j‖ ^ 2 ≤
      (∑ j ∈ s, ‖f j‖ ^ 2) * ∑ j ∈ s, ‖g j‖ ^ 2 := by
  have hnorm : ‖∑ j ∈ s, f j * g j‖ ≤ ∑ j ∈ s, ‖f j‖ * ‖g j‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun j => f j * g j)
  have hn : 0 ≤ ∑ j ∈ s, ‖f j‖ * ‖g j‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖f j‖) (fun j => ‖g j‖)
  nlinarith [norm_nonneg (∑ j ∈ s, f j * g j)]

theorem finite_matrix_energy_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℂ) (v : κ → ℂ) :
    (∑ i : ι, ‖∑ j : κ, A i j * v j‖ ^ 2) ≤
      (∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2) * ∑ j : κ, ‖v j‖ ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => complex_sum_mul_sq Finset.univ (A i) v)

theorem affineFourier_action_energy_bound {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (v : (ZMod p)ˣ → ℂ) :
    (∑ η : (ZMod p)ˣ, ‖∑ ξ : (ZMod p)ˣ, affineFourierMatrix c η ξ * v ξ‖ ^ 2) ≤
      ((p : ℝ) * ∑ ab : (ZMod p)ˣ × ZMod p, ‖c ab‖ ^ 2) *
        ∑ ξ : (ZMod p)ˣ, ‖v ξ‖ ^ 2 := by
  exact (finite_matrix_energy_bound (affineFourierMatrix c) v).trans
    (mul_le_mul_of_nonneg_right (affineFourierMatrix_energy_le c)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem affineFourier_collected_energy_bound {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) (hG : (∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2) ≤ (p : ℝ))
    (v : (ZMod p)ˣ → ℂ) :
    (∑ η : (ZMod p)ˣ,
      ‖∑ ξ : (ZMod p)ˣ, affineFourierMatrix (affineCoefficient G) η ξ * v ξ‖ ^ 2) ≤
      (3 / (p : ℝ)) * ∑ ξ : (ZMod p)ˣ, ‖v ξ‖ ^ 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (affineFourier_action_energy_bound (affineCoefficient G) v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ (p : ℝ) * (3 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (affineCoefficient_sq_sum_le G hG) hp.le
    _ = 3 / (p : ℝ) := by field_simp [ne_of_gt hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineAction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem additiveFourier_sum {p : ℕ} [NeZero p] {ι : Type*}
    (s : Finset ι) (F : ι → ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => ∑ i ∈ s, F i x) a =
      ∑ i ∈ s, additiveFourier (F i) a := by
  simp only [additiveFourier_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem additiveFourier_const_mul {p : ℕ} [NeZero p]
    (c : ℂ) (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => c * f x) a = c * additiveFourier f a := by
  simp only [additiveFourier_apply, mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem additiveFourier_add_right {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (b a : ZMod p) :
    additiveFourier (fun x => f (x + b)) a =
      ZMod.stdAddChar (b * a) * additiveFourier f a := by
  have h := additiveFourier_translation_sum f a (-b)
  simp only [sub_neg_eq_add, neg_mul, neg_neg] at h
  simp only [additiveFourier_apply]
  rw [h]
  ring

theorem additiveFourier_unit_mul {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (u : (ZMod p)ˣ) (a : ZMod p) :
    additiveFourier (fun x => f ((u : ZMod p) * x)) a =
      additiveFourier f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * a) := by
  exact congrArg (fun z : ℂ => (p : ℂ)⁻¹ * z) (ZMod.dft_comp_unitMul f u a)

theorem additiveFourier_affine_shift {p : ℕ} [NeZero p]
    (f : ZMod p → ℂ) (u : (ZMod p)ˣ) (b a : ZMod p) :
    additiveFourier (fun x => f ((u : ZMod p) * x + b)) a =
      ZMod.stdAddChar (b * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * a)) *
        additiveFourier f (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * a) := by
  rw [additiveFourier_unit_mul (fun x => f (x + b)), additiveFourier_add_right]

noncomputable def affineAction {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (f : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  ∑ a : (ZMod p)ˣ, ∑ b : ZMod p, c (a, b) * f ((a : ZMod p) * t + b)

theorem additiveFourier_affineAction {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (f : ZMod p → ℂ) (η : (ZMod p)ˣ) :
    additiveFourier (affineAction c f) η =
      ∑ ξ : (ZMod p)ˣ, affineFourierMatrix c η ξ * additiveFourier f ξ := by
  classical
  have hfreq (ξ : (ZMod p)ˣ) :
      (((η / ξ)⁻¹ : (ZMod p)ˣ) : ZMod p) * (η : ZMod p) = (ξ : ZMod p) := by
    rw [← Units.val_mul]
    congr 1
    simp [div_eq_mul_inv, mul_assoc]
  unfold affineAction
  simp only [additiveFourier_sum, additiveFourier_const_mul,
    additiveFourier_affine_shift]
  calc
    _ = ∑ ξ : (ZMod p)ˣ, ∑ b : ZMod p, c (η / ξ, b) *
        (ZMod.stdAddChar (b * ((((η / ξ)⁻¹ : (ZMod p)ˣ) : ZMod p) * (η : ZMod p))) *
          additiveFourier f ((((η / ξ)⁻¹ : (ZMod p)ˣ) : ZMod p) * (η : ZMod p))) := by
      exact (((Equiv.inv (ZMod p)ˣ).trans (Equiv.mulLeft η)).bijective.sum_comp
        (fun a : (ZMod p)ˣ => ∑ b : ZMod p, c (a, b) *
          (ZMod.stdAddChar (b * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (η : ZMod p))) *
            additiveFourier f (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (η : ZMod p))))).symm
    _ = _ := by
      simp_rw [hfreq]
      apply Finset.sum_congr rfl
      intro ξ _
      simp only [affineFourierMatrix, additiveCharacterSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm b (ξ : ZMod p)]
      ring

theorem additiveFourier_affineAction_zero {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (f : ZMod p → ℂ)
    (hf : additiveFourier f 0 = 0) :
    additiveFourier (affineAction c f) 0 = 0 := by
  unfold affineAction
  simp only [additiveFourier_sum, additiveFourier_const_mul,
    additiveFourier_affine_shift, mul_zero, AddChar.map_zero_eq_one, hf,
    Finset.sum_const_zero]

theorem sum_units_eq_sum_of_zero {p : ℕ} [Fact p.Prime]
    {R : Type*} [AddCommMonoid R] (F : ZMod p → R) (hF : F 0 = 0) :
    (∑ u : (ZMod p)ˣ, F u) = ∑ x : ZMod p, F x := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x := by
      apply Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
      · intro u _
        exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
      · intro u _ v _ huv
        exact Units.val_injective huv
      · intro x hx
        refine ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    _ = ∑ x : ZMod p, F x := by
      simpa only [hF, add_zero] using
        Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) F (Finset.mem_univ 0)

theorem affineAction_energy_bound {p : ℕ} [Fact p.Prime]
    (c : (ZMod p)ˣ × ZMod p → ℂ) (f : ZMod p → ℂ)
    (hf : additiveFourier f 0 = 0) :
    (∑ t : ZMod p, ‖affineAction c f t‖ ^ 2) ≤
      ((p : ℝ) * ∑ ab : (ZMod p)ˣ × ZMod p, ‖c ab‖ ^ 2) *
        ∑ t : ZMod p, ‖f t‖ ^ 2 := by
  have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hout := sum_units_eq_sum_of_zero
    (fun a : ZMod p => ‖additiveFourier (affineAction c f) a‖ ^ 2)
    (by rw [additiveFourier_affineAction_zero c f hf, norm_zero, zero_pow (by decide)])
  have hin := sum_units_eq_sum_of_zero (fun a : ZMod p => ‖additiveFourier f a‖ ^ 2)
    (by rw [hf, norm_zero, zero_pow (by decide)])
  calc
    _ = (p : ℝ) * ∑ η : (ZMod p)ˣ,
        ‖∑ ξ : (ZMod p)ˣ, affineFourierMatrix c η ξ * additiveFourier f ξ‖ ^ 2 := by
      rw [additiveFourier_energy, ← hout]
      simp_rw [additiveFourier_affineAction]
    _ ≤ (p : ℝ) * (((p : ℝ) * ∑ ab : (ZMod p)ˣ × ZMod p, ‖c ab‖ ^ 2) *
        ∑ ξ : (ZMod p)ˣ, ‖additiveFourier f ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (affineFourier_action_energy_bound c (fun ξ => additiveFourier f ξ)) hp
    _ = _ := by rw [hin, additiveFourier_energy f]; ring

theorem affineAction_collected_energy_bound {p : ℕ} [Fact p.Prime]
    (G : (ZMod p)ˣ → ℂ) (hG : (∑ r : (ZMod p)ˣ, ‖G r‖ ^ 2) ≤ (p : ℝ))
    (f : ZMod p → ℂ) (hf : additiveFourier f 0 = 0) :
    (∑ t : ZMod p, ‖affineAction (affineCoefficient G) f t‖ ^ 2) ≤
      (3 / (p : ℝ)) * ∑ t : ZMod p, ‖f t‖ ^ 2 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (affineAction_energy_bound (affineCoefficient G) f hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ (p : ℝ) * (3 / (p : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (affineCoefficient_sq_sum_le G hG) hp.le
    _ = 3 / (p : ℝ) := by field_simp [ne_of_gt hp]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineOperator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

def affineGenerator {p : ℕ} (r : (ZMod p)ˣ) (t : ZMod p) : ZMod p :=
  (r : ZMod p) - (r : ZMod p) ^ 2 * t

def affineGeneratorInv {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (t : ZMod p) : ZMod p :=
  ((r : ZMod p) - t) / (r : ZMod p) ^ 2

noncomputable def affineGeneratorEquiv {p : ℕ} [Fact p.Prime]
    (r : (ZMod p)ˣ) : ZMod p ≃ ZMod p where
  toFun := affineGenerator r
  invFun := affineGeneratorInv r
  left_inv t := by
    dsimp [affineGenerator, affineGeneratorInv]
    field_simp
    ring
  right_inv t := by
    dsimp [affineGenerator, affineGeneratorInv]
    field_simp
    ring

theorem affineGenerator_comp_inv {p : ℕ} [Fact p.Prime]
    (r s : (ZMod p)ˣ) (t : ZMod p) :
    affineGenerator s (affineGeneratorInv r t) =
      ((affineParameters r s).1 : ZMod p) * t + (affineParameters r s).2 := by
  rw [affineParameters_translation]
  simp only [affineGenerator, affineGeneratorInv, affineParameters,
    Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
  field_simp
  ring

noncomputable def affineAverage {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ r : (ZMod p)ˣ, W r * F (affineGenerator r t)

noncomputable def affineAverageAdjoint {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ r : (ZMod p)ˣ, conj (W r) * F (affineGeneratorInv r t)

theorem affineGenerator_inner_reindex {p : ℕ} [Fact p.Prime]
    (r : (ZMod p)ˣ) (F H : ZMod p → ℂ) :
    (∑ t : ZMod p, conj (F (affineGenerator r t)) * H t) =
      ∑ t : ZMod p, conj (F t) * H (affineGeneratorInv r t) := by
  have h := ((affineGeneratorEquiv r).symm.bijective.sum_comp
    (fun t : ZMod p => conj (F (affineGenerator r t)) * H t)).symm
  have hinv (t : ZMod p) : affineGenerator r (affineGeneratorInv r t) = t :=
    (affineGeneratorEquiv r).apply_symm_apply t
  change (∑ t : ZMod p, conj (F (affineGenerator r t)) * H t) =
    ∑ t : ZMod p, conj (F (affineGenerator r (affineGeneratorInv r t))) *
      H (affineGeneratorInv r t) at h
  simpa only [hinv] using h

theorem affineAverage_adjoint_identity {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F H : ZMod p → ℂ) :
    (∑ t : ZMod p, conj (affineAverage W F t) * H t) =
      ∑ t : ZMod p, conj (F t) * affineAverageAdjoint W H t := by
  simp only [affineAverage, affineAverageAdjoint, map_mul, map_inv₀, map_natCast,
    map_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ r : (ZMod p)ˣ, (p : ℂ)⁻¹ * conj (W r) *
        ∑ t : ZMod p, conj (F (affineGenerator r t)) * H t := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ r : (ZMod p)ˣ, (p : ℂ)⁻¹ * conj (W r) *
        ∑ t : ZMod p, conj (F t) * H (affineGeneratorInv r t) := by
      simp_rw [affineGenerator_inner_reindex]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem affineCoefficientSum_action {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) (t : ZMod p) :
    (∑ ab : (ZMod p)ˣ × ZMod p,
      affineCoefficientSum W ab * F ((ab.1 : ZMod p) * t + ab.2)) =
      ∑ r : (ZMod p)ˣ, ∑ s : (ZMod p)ˣ,
        conj (W r) * W s * F (affineGenerator s (affineGeneratorInv r t)) := by
  classical
  simp only [affineCoefficientSum, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp_rw [← affineGenerator_comp_inv]

theorem affineAverage_adjoint_square {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) :
    affineAverageAdjoint W (affineAverage W F) = affineAction (affineCoefficient W) F := by
  classical
  funext t
  calc
    _ = (p : ℂ)⁻¹ ^ 2 * ∑ r : (ZMod p)ˣ, ∑ s : (ZMod p)ˣ,
        conj (W r) * W s * F (affineGenerator s (affineGeneratorInv r t)) := by
      simp only [affineAverageAdjoint, affineAverage, Finset.mul_sum, pow_two]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = (p : ℂ)⁻¹ ^ 2 * ∑ ab : (ZMod p)ˣ × ZMod p,
        affineCoefficientSum W ab * F ((ab.1 : ZMod p) * t + ab.2) := by
      rw [affineCoefficientSum_action]
    _ = _ := by
      simp only [affineAction, affineCoefficient,
        Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_mul_inv, inv_pow,
        Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem affineAverage_energy_sq_bound {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (hW : (∑ r : (ZMod p)ˣ, ‖W r‖ ^ 2) ≤ (p : ℝ))
    (F : ZMod p → ℂ) (hF : additiveFourier F 0 = 0) :
    (∑ t : ZMod p, ‖affineAverage W F t‖ ^ 2) ^ 2 ≤
      (3 / (p : ℝ)) * (∑ t : ZMod p, ‖F t‖ ^ 2) ^ 2 := by
  have hid : (∑ t : ZMod p, conj (affineAverage W F t) * affineAverage W F t) =
      ∑ t : ZMod p, conj (F t) * affineAction (affineCoefficient W) F t := by
    simpa only [affineAverage_adjoint_square] using
      affineAverage_adjoint_identity W F (affineAverage W F)
  have hcs := complex_sum_mul_sq Finset.univ (fun t : ZMod p => conj (F t))
    (affineAction (affineCoefficient W) F)
  rw [← hid] at hcs
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_conj] at hcs
  have hnonneg : 0 ≤ ∑ t : ZMod p, ‖F t‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ t : ZMod p, ‖F t‖ ^ 2) *
        ∑ t : ZMod p, ‖affineAction (affineCoefficient W) F t‖ ^ 2 := hcs
    _ ≤ (∑ t : ZMod p, ‖F t‖ ^ 2) *
        ((3 / (p : ℝ)) * ∑ t : ZMod p, ‖F t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (affineAction_collected_energy_bound W hW F hF) hnonneg
    _ = _ := by ring

theorem affineAverage_energy_bound {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (hW : (∑ r : (ZMod p)ˣ, ‖W r‖ ^ 2) ≤ (p : ℝ))
    (F : ZMod p → ℂ) (hF : additiveFourier F 0 = 0) :
    (∑ t : ZMod p, ‖affineAverage W F t‖ ^ 2) ≤
      Real.sqrt (3 / (p : ℝ)) * ∑ t : ZMod p, ‖F t‖ ^ 2 := by
  have hR : 0 ≤ 3 / (p : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg p)
  have hE : 0 ≤ ∑ t : ZMod p, ‖F t‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) hE)).mp
  rw [mul_pow, Real.sq_sqrt hR]
  exact affineAverage_energy_sq_bound W hW F hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/AffineMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem fieldMean_eq_sum {p : ℕ} [NeZero p] (F : ZMod p → ℂ) :
    fieldMean F = (p : ℂ)⁻¹ * ∑ t : ZMod p, F t := by
  rw [fieldMean, additiveFourier, ZMod.dft_apply_zero]

noncomputable def unitMean {p : ℕ} [Fact p.Prime] (W : (ZMod p)ˣ → ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ r : (ZMod p)ˣ, W r

theorem affineAverage_mean {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) :
    fieldMean (affineAverage W F) = unitMean W * fieldMean F := by
  have hreindex (r : (ZMod p)ˣ) : (∑ t : ZMod p, F (affineGenerator r t)) =
      ∑ t : ZMod p, F t := (affineGeneratorEquiv r).bijective.sum_comp F
  rw [fieldMean_eq_sum, fieldMean_eq_sum]
  calc
    _ = (p : ℂ)⁻¹ ^ 2 * ∑ r : (ZMod p)ˣ,
        W r * ∑ t : ZMod p, F (affineGenerator r t) := by
      simp only [affineAverage, Finset.mul_sum, pow_two, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [hreindex]
      rw [← Finset.sum_mul]
      unfold unitMean
      ring

theorem affineAverage_centered {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) (t : ZMod p) :
    affineAverage W (fieldCentered F) t =
      affineAverage W F t - unitMean W * fieldMean F := by
  simp only [affineAverage, fieldCentered, unitMean, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

theorem affineAverage_centered_function {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (F : ZMod p → ℂ) :
    affineAverage W (fieldCentered F) = fieldCentered (affineAverage W F) := by
  funext t
  rw [affineAverage_centered, fieldCentered, affineAverage_mean]

theorem affineAverage_full_energy_bound {p : ℕ} [Fact p.Prime]
    (W : (ZMod p)ˣ → ℂ) (hW : (∑ r : (ZMod p)ˣ, ‖W r‖ ^ 2) ≤ (p : ℝ))
    (F : ZMod p → ℂ) :
    (∑ t : ZMod p, ‖affineAverage W F t‖ ^ 2) ≤
      Real.sqrt (3 / (p : ℝ)) * (∑ t : ZMod p, ‖F t‖ ^ 2) +
        (p : ℝ) * ‖unitMean W‖ ^ 2 * ‖fieldMean F‖ ^ 2 := by
  rw [fieldCentered_energy_identity (affineAverage W F), affineAverage_mean,
    ← affineAverage_centered_function, norm_mul, mul_pow]
  have hcenter := (affineAverage_energy_bound W hW (fieldCentered F)
    (fieldCentered_fourier_zero F)).trans
      (mul_le_mul_of_nonneg_left (fieldCentered_energy_le F) (Real.sqrt_nonneg _))
  nlinarith

theorem unitMean_conj_of_zero {p : ℕ} [Fact p.Prime]
    (G : ZMod p → ℂ) (hG : G 0 = 0) :
    unitMean (fun r : (ZMod p)ˣ => conj (G r)) = conj (fieldMean G) := by
  unfold unitMean
  rw [sum_units_eq_sum_of_zero (fun x : ZMod p => conj (G x)) (by simp only [hG, map_zero]),
    fieldMean_eq_sum]
  simp only [map_mul, map_inv₀, map_natCast, map_sum]

theorem affineAverage_self_correlation_bound {p : ℕ} [Fact p.Prime]
    (G : ZMod p → ℂ) (hG0 : G 0 = 0)
    (hG : (∑ t : ZMod p, ‖G t‖ ^ 2) ≤ (p : ℝ)) :
    (∑ t : ZMod p, ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2) /
      (p : ℝ) ≤ ‖fieldMean G‖ ^ 4 + Real.sqrt (3 / (p : ℝ)) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hW : (∑ r : (ZMod p)ˣ, ‖conj (G r)‖ ^ 2) ≤ (p : ℝ) := by
    simp_rw [Complex.norm_conj]
    rw [sum_units_eq_sum_of_zero (fun t : ZMod p => ‖G t‖ ^ 2) (by simp [hG0])]
    exact hG
  have h := affineAverage_full_energy_bound (fun r : (ZMod p)ˣ => conj (G r)) hW G
  rw [unitMean_conj_of_zero G hG0, Complex.norm_conj] at h
  apply (div_le_iff₀ hp).mpr
  have hs := mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg (3 / (p : ℝ)))
  nlinarith

theorem affineAverage_self_correlation_unit_bound {p : ℕ} [Fact p.Prime]
    (G : ZMod p → ℂ) (hG0 : G 0 = 0)
    (hG : (∑ t : ZMod p, ‖G t‖ ^ 2) ≤ (p : ℝ)) :
    (∑ t : (ZMod p)ˣ, ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2) /
      ((p : ℝ) - 1) ≤ ((p : ℝ) / ((p : ℝ) - 1)) *
        (‖fieldMean G‖ ^ 4 + Real.sqrt (3 / (p : ℝ))) := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 0 < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith
  have hsub : (∑ t : (ZMod p)ˣ,
      ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2) ≤
      ∑ t : ZMod p, ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2 :=
    Finset.sum_le_sum_of_injOn (fun t : (ZMod p)ˣ => (t : ZMod p))
      Units.val_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ t : ZMod p, ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2) /
        ((p : ℝ) - 1) := div_le_div_of_nonneg_right hsub hp1.le
    _ = ((p : ℝ) / ((p : ℝ) - 1)) *
        ((∑ t : ZMod p, ‖affineAverage (fun r : (ZMod p)ˣ => conj (G r)) G t‖ ^ 2) /
          (p : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (affineAverage_self_correlation_bound G hG0 hG) (div_nonneg hp.le hp1.le)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/ReciprocalTwist.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def reciprocalTwist {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (η : MulChar (ZMod p) ℂ) (a x : ZMod p) : ℂ :=
  g x⁻¹ * η x⁻¹ * ZMod.stdAddChar (-(a * x⁻¹))

theorem reciprocalTwist_zero {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    reciprocalTwist g η a 0 = 0 := by
  simp only [reciprocalTwist, inv_zero, hg, zero_mul]

theorem norm_reciprocalTwist {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (η : MulChar (ZMod p) ℂ) (a x : ZMod p) :
    ‖reciprocalTwist g η a x‖ = ‖g x⁻¹‖ := by
  by_cases hx : x = 0
  · simp only [hx, reciprocalTwist_zero g hg, inv_zero, hg, norm_zero]
  · have hη : ‖η x⁻¹‖ = 1 :=
      norm_mulChar_unit η (Units.mk0 x⁻¹ (inv_ne_zero hx))
    simp only [reciprocalTwist, norm_mul, hη, mul_one]
    simp [ZMod.stdAddChar_apply]

theorem reciprocalTwist_energy {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ x : ZMod p, ‖reciprocalTwist g η a x‖ ^ 2) = ∑ x : ZMod p, ‖g x‖ ^ 2 := by
  simp_rw [norm_reciprocalTwist g hg]
  exact (Equiv.inv (ZMod p)).bijective.sum_comp (fun x : ZMod p => ‖g x‖ ^ 2)

theorem reciprocalTwist_mean {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    fieldMean (reciprocalTwist g η a) = additiveFourier (fun x => g x * η x) a := by
  rw [fieldMean_eq_sum, additiveFourier_apply]
  apply congrArg (fun z : ℂ => (p : ℂ)⁻¹ * z)
  have h := (Equiv.inv (ZMod p)).bijective.sum_comp
    (fun x : ZMod p => g x * η x * ZMod.stdAddChar (-(a * x)))
  change (∑ x : ZMod p, g x⁻¹ * η x⁻¹ * ZMod.stdAddChar (-(a * x⁻¹))) =
    ∑ x : ZMod p, g x * η x * ZMod.stdAddChar (-(a * x)) at h
  simpa only [reciprocalTwist, mul_comm a] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/Mellin.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

noncomputable local instance {p : ℕ} : DecidableEq (MulChar (ZMod p) ℂ) := Classical.decEq _

theorem sum_mulChar_units_eq_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    (∑ z : (ZMod p)ˣ, χ z) = 0 := by
  obtain ⟨b, hb⟩ := MulChar.ne_one_iff.mp hχ
  apply eq_zero_of_mul_eq_self_left hb
  calc
    χ b * ∑ z : (ZMod p)ˣ, χ z = ∑ z : (ZMod p)ˣ, χ (b * z) := by
      simp only [Finset.mul_sum, map_mul]
    _ = ∑ z : (ZMod p)ˣ, χ z :=
      (Equiv.mulLeft b).bijective.sum_comp (fun z : (ZMod p)ˣ => χ z)

theorem sum_mulChar_units_eq_ite {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) :
    (∑ z : (ZMod p)ˣ, χ z) =
      if χ = 1 then (Fintype.card (ZMod p)ˣ : ℂ) else 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ite_true]
  · simp only [hχ, ite_false, sum_mulChar_units_eq_zero χ hχ]

theorem mellin_orthogonality {p : ℕ} [Fact p.Prime]
    (χ ρ : MulChar (ZMod p) ℂ) :
    (∑ z : (ZMod p)ˣ, χ z * conj (ρ z)) =
      if χ = ρ then (Fintype.card (ZMod p)ˣ : ℂ) else 0 := by
  have hterm : ∀ z : (ZMod p)ˣ, χ z * conj (ρ z) = (χ * ρ⁻¹) z := by
    intro z
    rw [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.inv_apply_eq_inv',
      Complex.inv_eq_conj (norm_mulChar_unit ρ z)]
  simp_rw [hterm]
  rw [sum_mulChar_units_eq_ite]
  simp only [mul_inv_eq_one]

noncomputable def mellinCoefficient {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)ˣ → ℂ) (ρ : MulChar (ZMod p) ℂ) : ℂ :=
  (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * ∑ z, f z * conj (ρ z)

theorem mellinCoefficient_square_pullback {p : ℕ} [Fact p.Prime]
    (s : Finset (MulChar (ZMod p) ℂ)) (c : MulChar (ZMod p) ℂ → ℂ)
    (f : (ZMod p)ˣ → ℂ) (hf : ∀ z, f z = ∑ χ ∈ s, c χ * χ z)
    (K : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    mellinCoefficient (fun z => f (K * z ^ 2)) ρ =
      ∑ χ ∈ s.filter (fun χ => χ ^ 2 = ρ), c χ * χ K := by
  classical
  have hcard : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold mellinCoefficient
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ χ ∈ s, (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ *
        (c χ * χ K * ∑ z : (ZMod p)ˣ, (χ ^ 2) z * conj (ρ z)) := by
      apply Finset.sum_congr rfl
      intro χ _
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
        MulChar.pow_apply_coe]
      ring
    _ = _ := by
      simp_rw [mellin_orthogonality]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro χ _
      by_cases hχ : χ ^ 2 = ρ
      · simp only [hχ, ite_true]
        field_simp
      · simp only [hχ, ite_false, mul_zero]

theorem mellinCoefficient_square_pullback_bound {p : ℕ} [Fact p.Prime]
    (s : Finset (MulChar (ZMod p) ℂ)) (c : MulChar (ZMod p) ℂ → ℂ)
    (f : (ZMod p)ˣ → ℂ) (hf : ∀ z, f z = ∑ χ ∈ s, c χ * χ z)
    (K : (ZMod p)ˣ) (ρ : MulChar (ZMod p) ℂ) :
    ‖mellinCoefficient (fun z => f (K * z ^ 2)) ρ‖ ^ 2 ≤
      2 * ∑ χ ∈ s.filter (fun χ => χ ^ 2 = ρ), ‖c χ‖ ^ 2 := by
  rw [mellinCoefficient_square_pullback s c f hf K ρ]
  exact square_pullback_coefficients s c K ρ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MellinParseval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

noncomputable local instance {p : ℕ} : DecidableEq (MulChar (ZMod p) ℂ) :=
  Classical.decEq _

theorem card_mulChar_eq_card_units {p : ℕ} [Fact p.Prime] :
    Fintype.card (MulChar (ZMod p) ℂ) = Fintype.card (ZMod p)ˣ := by
  simpa only [Nat.card_eq_fintype_card] using
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (ZMod p) ℂ

theorem sum_mulChar_apply_eq_ite {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    (∑ χ : MulChar (ZMod p) ℂ, χ u) =
      if u = 1 then (Fintype.card (ZMod p)ˣ : ℂ) else 0 := by
  classical
  by_cases hu : u = 1
  · subst u
    simp only [Units.val_one, map_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ite_true, card_mulChar_eq_card_units]
  · simp only [hu, ite_false]
    have huval : (u : ZMod p) ≠ 1 := by
      intro h
      exact hu (Units.ext h)
    obtain ⟨χ₀, hχ₀⟩ :=
      MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod p) ℂ huval
    apply eq_zero_of_mul_eq_self_left hχ₀
    calc
      χ₀ u * ∑ χ : MulChar (ZMod p) ℂ, χ u =
          ∑ χ : MulChar (ZMod p) ℂ, (χ₀ * χ) u := by
        simp only [Finset.mul_sum, MulChar.coeToFun_mul, Pi.mul_apply]
      _ = ∑ χ : MulChar (ZMod p) ℂ, χ u :=
        (Equiv.mulLeft χ₀).bijective.sum_comp (fun χ : MulChar (ZMod p) ℂ => χ u)

theorem mellin_dual_orthogonality {p : ℕ} [Fact p.Prime] (x z : (ZMod p)ˣ) :
    (∑ χ : MulChar (ZMod p) ℂ, χ x * conj (χ z)) =
      if x = z then (Fintype.card (ZMod p)ˣ : ℂ) else 0 := by
  have hterm : ∀ χ : MulChar (ZMod p) ℂ,
      χ x * conj (χ z) = χ ((x / z : (ZMod p)ˣ) : ZMod p) := by
    intro χ
    rw [Units.val_div_eq_div_val, div_eq_mul_inv, map_mul,
      ← MulChar.inv_apply', MulChar.inv_apply_eq_inv',
      Complex.inv_eq_conj (norm_mulChar_unit χ z)]
  simp_rw [hterm]
  rw [sum_mulChar_apply_eq_ite]
  simp only [div_eq_one]

theorem mellin_inversion {p : ℕ} [Fact p.Prime]
    (f : (ZMod p)ˣ → ℂ) (x : (ZMod p)ˣ) :
    (∑ χ : MulChar (ZMod p) ℂ, mellinCoefficient f χ * χ x) = f x := by
  classical
  have hc : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold mellinCoefficient
  calc
    (∑ χ : MulChar (ZMod p) ℂ,
        ((Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * ∑ z, f z * conj (χ z)) * χ x) =
        (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ *
          ∑ z : (ZMod p)ˣ, f z * ∑ χ : MulChar (ZMod p) ℂ, χ x * conj (χ z) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = f x := by
      simp_rw [mellin_dual_orthogonality]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp

theorem mellin_parseval {p : ℕ} [Fact p.Prime] (f : (ZMod p)ˣ → ℂ) :
    (∑ χ : MulChar (ZMod p) ℂ, ‖mellinCoefficient f χ‖ ^ 2) =
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ * ∑ z : (ZMod p)ˣ, ‖f z‖ ^ 2 := by
  have hcomplex :
      (∑ χ : MulChar (ZMod p) ℂ, conj (mellinCoefficient f χ) * mellinCoefficient f χ) =
        (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ *
          ∑ z : (ZMod p)ˣ, conj (f z) * f z := by
    calc
      _ = ∑ χ : MulChar (ZMod p) ℂ, conj (mellinCoefficient f χ) *
          ((Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * ∑ z : (ZMod p)ˣ, f z * conj (χ z)) := rfl
      _ = (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ * ∑ z : (ZMod p)ˣ,
          (∑ χ : MulChar (ZMod p) ℂ, conj (mellinCoefficient f χ) * conj (χ z)) * f z := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro χ _
        ring
      _ = _ := by
        have hsum : ∀ z : (ZMod p)ˣ,
            (∑ χ : MulChar (ZMod p) ℂ, conj (mellinCoefficient f χ) * conj (χ z)) =
              conj (f z) := by
          intro z
          calc
            _ = ∑ χ : MulChar (ZMod p) ℂ,
                conj (mellinCoefficient f χ * χ z) := by simp only [map_mul]
            _ = conj (∑ χ : MulChar (ZMod p) ℂ,
                mellinCoefficient f χ * χ z) := (map_sum (starRingEnd ℂ) _ _).symm
            _ = conj (f z) := congrArg conj (mellin_inversion f z)
        simp_rw [hsum]
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at hcomplex
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using hcomplex

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/MellinDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem mellinCoefficient_of_expansion {p : ℕ} [Fact p.Prime]
    (c : MulChar (ZMod p) ℂ → ℂ) (f : (ZMod p)ˣ → ℂ)
    (hf : ∀ z, f z = ∑ χ : MulChar (ZMod p) ℂ, c χ * χ z)
    (ρ : MulChar (ZMod p) ℂ) : mellinCoefficient f ρ = c ρ := by
  classical
  have hcard : (Fintype.card (ZMod p)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold mellinCoefficient
  simp_rw [hf, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ χ : MulChar (ZMod p) ℂ, (Fintype.card (ZMod p)ˣ : ℂ)⁻¹ *
        (c χ * ∑ z : (ZMod p)ˣ, χ z * conj (ρ z)) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = c ρ := by
      simp_rw [mellin_orthogonality]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp

noncomputable def mellinDiagonal {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)ˣ → (ZMod p)ˣ → ℂ) (v : (ZMod p)ˣ → ℂ)
    (lam : (ZMod p)ˣ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : (ZMod p)ˣ, H d (lam * d) * v d

noncomputable def mellinDiagonalCoefficient {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)ˣ → (ZMod p)ˣ → ℂ) (v : (ZMod p)ˣ → ℂ)
    (χ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ d : (ZMod p)ˣ, mellinCoefficient (H d) χ * χ d * v d

theorem mellinDiagonal_expansion {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)ˣ → (ZMod p)ˣ → ℂ) (v : (ZMod p)ˣ → ℂ) (lam : (ZMod p)ˣ) :
    mellinDiagonal H v lam = ∑ χ : MulChar (ZMod p) ℂ,
      mellinDiagonalCoefficient H v χ * χ lam := by
  have hH (d t : (ZMod p)ˣ) : H d t =
      ∑ χ : MulChar (ZMod p) ℂ, mellinCoefficient (H d) χ * χ t :=
    (mellin_inversion (H d) t).symm
  unfold mellinDiagonal mellinDiagonalCoefficient
  simp_rw [hH, Units.val_mul, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem mellinDiagonal_coefficient {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)ˣ → (ZMod p)ˣ → ℂ) (v : (ZMod p)ˣ → ℂ)
    (χ : MulChar (ZMod p) ℂ) :
    mellinCoefficient (mellinDiagonal H v) χ = mellinDiagonalCoefficient H v χ :=
  mellinCoefficient_of_expansion _ _ (mellinDiagonal_expansion H v) χ

theorem mellinDiagonal_parseval {p : ℕ} [Fact p.Prime]
    (H : (ZMod p)ˣ → (ZMod p)ˣ → ℂ) (v : (ZMod p)ˣ → ℂ) :
    (∑ χ : MulChar (ZMod p) ℂ, ‖mellinDiagonalCoefficient H v χ‖ ^ 2) =
      (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
        ∑ lam : (ZMod p)ˣ, ‖mellinDiagonal H v lam‖ ^ 2 := by
  simpa only [mellinDiagonal_coefficient] using mellin_parseval (mellinDiagonal H v)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/PivotResidueEquation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem pivot_residue_eq_iff (M L R : ℕ) (hLM : L.Coprime M) (hRM : R.Coprime M)
    (v w : ℤ) :
    (v : ZMod M) * (L : ZMod M)⁻¹ = (w : ZMod M) * (R : ZMod M)⁻¹ ↔
      (M : ℤ) ∣ v * R - w * L := by
  have hL := (ZMod.isUnit_iff_coprime L M).mpr hLM
  have hR := (ZMod.isUnit_iff_coprime R M).mpr hRM
  have hprod := hL.mul hR
  have he : ((v : ZMod M) * (L : ZMod M)⁻¹ - (w : ZMod M) * (R : ZMod M)⁻¹) *
      ((L : ZMod M) * R) = ((v * R - w * L : ℤ) : ZMod M) := by
    push_cast
    calc
      _ = (v : ZMod M) * ((L : ZMod M)⁻¹ * L) * R -
          (w : ZMod M) * ((R : ZMod M)⁻¹ * R) * L := by ring
      _ = _ := by rw [ZMod.inv_mul_of_unit _ hL, ZMod.inv_mul_of_unit _ hR]; ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    rw [h, sub_self, zero_mul] at he
    exact he.symm
  · intro h
    rw [h] at he
    have hz := congrArg (fun a : ZMod M => a * ((L : ZMod M) * R)⁻¹) he
    rw [mul_assoc, ZMod.mul_inv_of_unit _ hprod, mul_one, zero_mul] at hz
    exact sub_eq_zero.mp hz

theorem pivot_residue_offdiagonal (M L R : ℕ) (hM : M ≠ 0)
    (hLM : L.Coprime M) (hRM : R.Coprime M) (v w : ℤ)
    (hkey : (v : ZMod M) * (L : ZMod M)⁻¹ = (w : ZMod M) * (R : ZMod M)⁻¹)
    (hoff : v * R - w * L ≠ 0) :
    ∃! s : ℤ, s ≠ 0 ∧ v * R - w * L = s * M := by
  exact unique_transferred_frequency _ M hoff (by exact_mod_cast hM)
    ((pivot_residue_eq_iff M L R hLM hRM v w).mp hkey)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/GaussFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem gaussSum_norm_sq {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ‖gaussSum χ (ZMod.stdAddChar (N := p))‖ ^ 2 = (p : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p)
  rw [← star_gaussSum_eq] at h
  change gaussSum χ ZMod.stdAddChar * conj (gaussSum χ ZMod.stdAddChar) = _ at h
  rw [Complex.mul_conj', ZMod.card] at h
  exact_mod_cast h

theorem additiveFourier_mulChar_unit {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (a : (ZMod p)ˣ) :
    additiveFourier χ (a : ZMod p) =
      (p : ℂ)⁻¹ * χ⁻¹ (-(a : ZMod p)) * gaussSum χ (ZMod.stdAddChar (N := p)) := by
  rw [additiveFourier_apply]
  have hsum : (∑ x : ZMod p, χ x * ZMod.stdAddChar (-(x * (a : ZMod p)))) =
      gaussSum χ ((ZMod.stdAddChar (N := p)).mulShift (-a)) := by
    simp only [gaussSum, AddChar.mulShift_apply]
    congr 1
    funext x
    rw [neg_mul, mul_comm (a : ZMod p) x]
  have hshift := gaussSum_mulShift_eq χ (ZMod.stdAddChar (N := p)) (-a)
  simp only [Units.val_neg] at hshift
  rw [hsum, hshift]
  ring

theorem additiveFourier_mulChar_norm_sq_unit {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : (ZMod p)ˣ) :
    ‖additiveFourier χ (a : ZMod p)‖ ^ 2 = (p : ℝ)⁻¹ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [additiveFourier_mulChar_unit, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast, show ‖χ⁻¹ (-(a : ZMod p))‖ = 1 from norm_mulChar_unit χ⁻¹ (-a),
    mul_one, mul_pow, gaussSum_norm_sq χ hχ]
  field_simp

theorem additiveFourier_mulChar_zero {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) : additiveFourier χ 0 = 0 := by
  simp [additiveFourier_apply, χ.sum_eq_zero_of_ne_one hχ]

theorem additiveFourier_mulChar {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    additiveFourier χ a =
      (p : ℂ)⁻¹ * χ⁻¹ (-a) * gaussSum χ (ZMod.stdAddChar (N := p)) := by
  by_cases ha : a = 0
  · subst a
    simp only [additiveFourier_mulChar_zero χ hχ, neg_zero, MulChar.map_zero, mul_zero,
      zero_mul]
  · exact additiveFourier_mulChar_unit χ (Units.mk0 a ha)

theorem additiveFourier_pointwise_mul {p : ℕ} [NeZero p]
    (f g : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => f x * g x) a =
      ∑ b : ZMod p, additiveFourier f b * additiveFourier g (a - b) := by
  rw [additiveFourier_apply]
  conv_lhs =>
    enter [2, 2, x]
    rw [additiveFourier_inversion f x]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [additiveFourier_apply g (a - b)]
  simp only [Finset.mul_sum]
  have hphase (x : ZMod p) :
      ZMod.stdAddChar (b * x) * ZMod.stdAddChar (-(x * a)) =
        ZMod.stdAddChar (-(x * (a - b))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (p : ℂ)⁻¹ * additiveFourier f b * g x *
        (ZMod.stdAddChar (b * x) * ZMod.stdAddChar (-(x * a))) := by ring
    _ = _ := by rw [hphase]; ring

theorem additiveFourier_mul_character {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (a : ZMod p) :
    additiveFourier (fun x => f x * χ x) a =
      ((p : ℂ)⁻¹ * gaussSum χ (ZMod.stdAddChar (N := p))) *
        ∑ b : ZMod p, additiveFourier f b * χ⁻¹ (-(a - b)) := by
  rw [additiveFourier_pointwise_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [additiveFourier_mulChar χ hχ]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem norm_mulChar_le_one {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ) (x : ZMod p) : ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  · exact (norm_mulChar_unit χ (Units.mk0 x hx)).le

theorem additiveFourier_character_energy_le {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) :
    (∑ a : ZMod p, ‖additiveFourier (fun x => f x * χ x) a‖ ^ 2) ≤
      ∑ a : ZMod p, ‖additiveFourier f a‖ ^ 2 := by
  rw [additiveFourier_parseval, additiveFourier_parseval]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg p))
  apply Finset.sum_le_sum
  intro x _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_mulChar_le_one χ x)

theorem additiveFourier_principal_twist {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (a : ZMod p) :
    additiveFourier (fun x => f x * (1 : MulChar (ZMod p) ℂ) x) a =
      additiveFourier f a - (p : ℂ)⁻¹ * f 0 := by
  classical
  have hpoint : (fun x => f x * (1 : MulChar (ZMod p) ℂ) x) =
      (fun x => f x - if x = 0 then f 0 else 0) := by
    funext x
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    · simp only [hx, ite_false, sub_zero]
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), mul_one]
  rw [hpoint, additiveFourier_sub]
  congr 1
  simp [additiveFourier_apply]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/DifferenceMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def differenceMoment {p : ℕ} [NeZero p]
    (f g : ZMod p → ℝ) (y : ZMod p) : ℝ := ∑ x : ZMod p, f x * g (x - y)

theorem differenceMoment_nonneg {p : ℕ} [NeZero p]
    (f g : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (y : ZMod p) :
    0 ≤ differenceMoment f g y :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (hf _) (hg _))

theorem sum_differenceMoment {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    (∑ y : ZMod p, differenceMoment f g y) =
      (∑ x : ZMod p, f x) * ∑ z : ZMod p, g z := by
  have hshift (x : ZMod p) : (∑ y : ZMod p, g (x - y)) = ∑ z : ZMod p, g z := by
    simpa [sub_eq_add_neg] using
      ((Equiv.neg (ZMod p)).trans (Equiv.addLeft x)).bijective.sum_comp g
  unfold differenceMoment
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hshift]
  rw [Finset.sum_mul]

theorem sum_units_differenceMoment_le {p : ℕ} [Fact p.Prime]
    (f g : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    (∑ y : (ZMod p)ˣ, differenceMoment f g y) ≤
      (∑ x : ZMod p, f x) * ∑ z : ZMod p, g z := by
  classical
  rw [← sum_differenceMoment]
  exact Finset.sum_le_sum_of_injOn (fun y : (ZMod p)ˣ => (y : ZMod p))
    Units.val_injective.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun y _ _ => differenceMoment_nonneg f g hf hg y)

theorem mean_units_differenceMoment_le {p : ℕ} [Fact p.Prime]
    (f g : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    ((∑ y : (ZMod p)ˣ, differenceMoment f g y) / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ≤
      ((∑ x : ZMod p, f x) / ((p : ℝ) - 1)) *
        ((∑ z : ZMod p, g z) / ((p : ℝ) - 1)) := by
  have hden : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    linarith
  have h := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (sum_units_differenceMoment_le f g hf hg) hden) hden
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquareAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_square_coset_le_twice {p : ℕ} [Fact p.Prime]
    (K : (ZMod p)ˣ) (f : (ZMod p)ˣ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ z : (ZMod p)ˣ, f (K * z ^ 2)) ≤ 2 * ∑ u : (ZMod p)ˣ, f u := by
  classical
  have hmaps : ∀ z ∈ (Finset.univ : Finset (ZMod p)ˣ),
      K * z ^ 2 ∈ (Finset.univ : Finset (ZMod p)ˣ) := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun z => f (K * z ^ 2)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  have heq : (Finset.univ.filter (fun z : (ZMod p)ˣ => K * z ^ 2 = u)) =
      Finset.univ.filter (fun z : (ZMod p)ˣ => z ^ 2 = K⁻¹ * u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel, one_mul]
  have hsum : (∑ z ∈ Finset.univ.filter (fun z : (ZMod p)ˣ => K * z ^ 2 = u),
      f (K * z ^ 2)) =
      ((Finset.univ.filter (fun z : (ZMod p)ˣ => z ^ 2 = K⁻¹ * u)).card : ℝ) * f u := by
    calc
      _ = ∑ _z ∈ Finset.univ.filter (fun z : (ZMod p)ˣ => K * z ^ 2 = u), f u := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = _ := by simp only [heq, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  apply mul_le_mul_of_nonneg_right _ (hf u)
  exact_mod_cast unit_square_fiber_card_le_two Finset.univ (K⁻¹ * u)

theorem sum_inverse_square_coset_le_twice {p : ℕ} [Fact p.Prime]
    (K : (ZMod p)ˣ) (f : (ZMod p)ˣ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ z : (ZMod p)ˣ, f (K * (z⁻¹) ^ 2)) ≤ 2 * ∑ u : (ZMod p)ˣ, f u := by
  have h := (Equiv.inv (ZMod p)ˣ).bijective.sum_comp
    (fun z => f (K * z ^ 2))
  change (∑ z : (ZMod p)ˣ, f (K * (z⁻¹) ^ 2)) = _ at h
  rw [h]
  exact sum_square_coset_le_twice K f hf

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/SquareCharacterMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

noncomputable def squareCharacterMass {p : ℕ} [Fact p.Prime]
    (a : MulChar (ZMod p) ℂ → ℝ) (ρ : MulChar (ZMod p) ℂ) : ℝ :=
  ∑ χ ∈ Finset.univ.filter (fun χ => χ ^ 2 = ρ), a χ

theorem squareCharacterMass_nonneg {p : ℕ} [Fact p.Prime]
    (a : MulChar (ZMod p) ℂ → ℝ) (ha : ∀ χ, 0 ≤ a χ) (ρ : MulChar (ZMod p) ℂ) :
    0 ≤ squareCharacterMass a ρ := Finset.sum_nonneg fun χ _ => ha χ

theorem squareCharacterMass_le_twice {p : ℕ} [Fact p.Prime]
    (a : MulChar (ZMod p) ℂ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ χ, a χ ≤ M) (ρ : MulChar (ZMod p) ℂ) :
    squareCharacterMass a ρ ≤ 2 * M := by
  unfold squareCharacterMass
  calc
    _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ => χ ^ 2 = ρ), M :=
      Finset.sum_le_sum fun χ _ => ha χ
    _ = ((Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ => χ ^ 2 = ρ)).card : ℝ) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast mulChar_square_fiber_card_le_two Finset.univ ρ) hM

theorem sum_squareCharacterMass {p : ℕ} [Fact p.Prime]
    (a : MulChar (ZMod p) ℂ → ℝ) :
    (∑ ρ : MulChar (ZMod p) ℂ, squareCharacterMass a ρ) =
      ∑ χ : MulChar (ZMod p) ℂ, a χ := by
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) a

end Ostmann

end OAI

end
