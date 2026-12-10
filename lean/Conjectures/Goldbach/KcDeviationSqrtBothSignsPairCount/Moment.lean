import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.Duality

/-!
Even moments of power exponential sums count solutions of the corresponding diagonal
equation; in particular they are monotone in the summation set.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators ComplexConjugate

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- Number of solutions of `x_1^d + ... + x_j^d = y_1^d + ... + y_j^d` with all variables in `B`. -/
def solCount (B : Finset ℕ) (d j : ℕ) : ℕ :=
  (((Fintype.piFinset fun _ : Fin j => B) ×ˢ (Fintype.piFinset fun _ : Fin j => B)).filter
    (fun fg => ∑ i, (fg.1 i) ^ d = ∑ i, (fg.2 i) ^ d)).card

lemma solCount_mono {B B' : Finset ℕ} (h : B ⊆ B') (d j : ℕ) :
    solCount B d j ≤ solCount B' d j := by
  unfold solCount
  apply Finset.card_le_card
  intro fg hfg
  rw [Finset.mem_filter] at hfg ⊢
  refine ⟨?_, hfg.2⟩
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hfg.1
  exact Finset.mem_product.mpr
    ⟨Fintype.piFinset_subset _ _ (fun _ => h) h1, Fintype.piFinset_subset _ _ (fun _ => h) h2⟩

lemma phase_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, phase (x i)) = phase (∑ i ∈ s, x i) := by
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Expansion of the `j`-th power of a power exponential sum. -/
lemma pow_sum_expand (B : Finset ℕ) (c : ℤ) (d j : ℕ) (α : ℝ) :
    (∑ r ∈ B, phase (((c * (r : ℤ) ^ d : ℤ) : ℝ) * α)) ^ j =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
        phase (((c * ∑ i, ((f i : ℕ) : ℤ) ^ d : ℤ) : ℝ) * α) := by
  rw [← Fin.prod_const j, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [phase_prod]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Even moments count solutions. -/
theorem moment_eq_count (B : Finset ℕ) (c : ℤ) (hc : c ≠ 0) (d j : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖∑ r ∈ B, phase (((c * (r : ℤ) ^ d : ℤ) : ℝ) * α)‖ ^ (2 * j)) =
      (solCount B d j : ℝ) := by
  classical
  set P := Fintype.piFinset (fun _ : Fin j => B) with hP
  set σ : (Fin j → ℕ) → ℤ := fun f => ∑ i, ((f i : ℕ) : ℤ) ^ d with hσ
  have hpt : ∀ α : ℝ,
      ((‖∑ r ∈ B, phase (((c * (r : ℤ) ^ d : ℤ) : ℝ) * α)‖ ^ (2 * j) : ℝ) : ℂ) =
      ∑ fg ∈ P ×ˢ P, phase (((c * (σ fg.1 - σ fg.2) : ℤ) : ℝ) * α) := by
    intro α
    set S : ℂ := ∑ r ∈ B, phase (((c * (r : ℤ) ^ d : ℤ) : ℝ) * α) with hS
    have h1 : ((‖S‖ ^ (2 * j) : ℝ) : ℂ) = S ^ j * conj (S ^ j) := by
      rw [map_pow, ← mul_pow, Complex.mul_conj, pow_mul]
      push_cast
      rw [Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h1, hS, pow_sum_expand, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun fg _ => ?_
    rw [conj_phase, ← KcNPS.coef_phase_add]
    congr 1
    simp only [hσ]
    push_cast
    ring
  have hint : ∀ fg ∈ P ×ˢ P, IntervalIntegrable
      (fun α : ℝ => phase (((c * (σ fg.1 - σ fg.2) : ℤ) : ℝ) * α)) volume 0 1 :=
    fun fg _ => (KcNPS.coef_phase_cont _).intervalIntegrable 0 1
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [KcNPS.coef_int]
  have hiff : ∀ fg : (Fin j → ℕ) × (Fin j → ℕ),
      (c * (σ fg.1 - σ fg.2) = 0) ↔ ∑ i, (fg.1 i) ^ d = ∑ i, (fg.2 i) ^ d := by
    intro fg
    rw [mul_eq_zero, or_iff_right hc, sub_eq_zero]
    simp only [hσ]
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  rw [Finset.sum_congr rfl fun fg _ => by rw [if_congr (hiff fg) rfl rfl], ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold solCount
  push_cast
  rfl

/-- The norm of the dual sum is the norm of a power sum with coefficient `∓ 2`. -/
lemma norm_Kdual_eq (M d : ℕ) (B : Finset ℕ) (plus : Bool)
    (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) (α : ℝ) :
    ‖Kdual M d B plus α‖ =
      ‖∑ r ∈ B, phase ((((if plus then -2 else 2) * (r : ℤ) ^ d : ℤ) : ℝ) * α)‖ := by
  have h1 : Kdual M d B plus α = phase (-((M : ℝ) * α)) *
      ∑ r ∈ B, phase ((((if plus then -2 else 2) * (r : ℤ) ^ d : ℤ) : ℝ) * α) := by
    unfold Kdual
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← KcNPS.coef_phase_add]
    congr 1
    unfold target
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.cast_sub (hB r hr)]
      push_cast
      ring
    · simp only [↓reduceIte]
      push_cast
      ring
  rw [h1, norm_mul, KcWPM.norm_phase, one_mul]

/-- Even moments of the dual sum count solutions. -/
theorem moment_Kdual (M d : ℕ) (B : Finset ℕ) (plus : Bool) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M)
    (j : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖Kdual M d B plus α‖ ^ (2 * j)) = (solCount B d j : ℝ) := by
  have hc : ((if plus then -2 else 2 : ℤ)) ≠ 0 := by cases plus <;> simp
  rw [← moment_eq_count B _ hc d j]
  refine intervalIntegral.integral_congr fun α _ => ?_
  rw [norm_Kdual_eq M d B plus hB α]

/-- The lossy moment of `PrimePowerShift` is a solution count. -/
theorem vm_moment_eq_count (A : Finset ℕ) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    PrimePowerShift.moment A k (2 * j) = (solCount A k j : ℝ) := by
  rw [← moment_eq_count A (-1) (by norm_num) k j]
  unfold PrimePowerShift.moment PrimePowerShift.shifts
  refine intervalIntegral.integral_congr fun α _ => ?_
  congr 2
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun l _ => ?_
    unfold Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
    congr 1
    push_cast
    ring
  · intro x _ y _ h
    exact Nat.pow_left_injective hk.ne' (Int.ofNat_inj.mp (neg_inj.mp h))

end KcSqrtPair
