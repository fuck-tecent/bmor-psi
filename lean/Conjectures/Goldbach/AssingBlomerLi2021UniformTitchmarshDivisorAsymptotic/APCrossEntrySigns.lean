import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntry

/-! Transfer to a one-sided family of frequencies with an arbitrary nonzero
integral multiplier. Injectivity preserves its exact Parseval cost. -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace TDAP.Geo

theorem cross_bound_of {R s H : ℕ} (hR : 2 ≤ R)
    (A : ZMod H → Prop) {T Y C : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (l σ : ℤ) (hσ : σ ≠ 0) (S : Finset ℕ) (b : ℕ → ℂ)
    {B : ℝ}
    (hcs : ∀ φ : ℝ → ℂ, Measurable φ →
      (∃ K : ℝ, ∀ x, ‖expo (-(l:ℝ)*x)‖ ≤ K ∧ ‖φ x‖ ≤ K) →
      (∫ x in Set.Ico (0:ℝ) 1, ‖φ x‖^2) ≤ (∑ n ∈ S, ‖b n‖^2) →
      let f := fun t : Triple R => if selected s H A t then
        corr (seed T (fun x => expo (-(l:ℝ)*x)) β₁) (seed Y φ β₂) (W hR t) else 0
      Summable f ∧ ‖∑' t, f t‖ ≤
        (H:ℝ)^2 * Real.sqrt B * Real.sqrt (128000*Y*(∑ n ∈ S, ‖b n‖^2))) :
    ‖∑ c ∈ crossSet R s H A C, ((C / |(c:ℝ)|:ℝ):ℂ) *
       ∑ n ∈ S, b n * K R l (σ*n) c * profile β₁ β₂ T Y l (σ*n) ((c:ℝ)/C)‖ ≤
      (H:ℝ)^2 * Real.sqrt B * Real.sqrt (128000*Y*(∑ n ∈ S, ‖b n‖^2)) := by
  let freq := fun n : ℕ => σ * (n:ℤ)
  let coeff := fun j : ℤ => conj (b (j/σ).toNat)
  have hf : Function.Injective freq := by
    intro n n' h
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hσ h)
  have hec (n : ℕ) : coeff (freq n) = conj (b n) := by
    simp only [coeff, freq, Int.mul_ediv_cancel_left _ hσ, Int.toNat_natCast]
  have hmass : (∫ x in Set.Ico (0:ℝ) 1, ‖trig (S.image freq) coeff x‖^2) =
      ∑ n ∈ S, ‖b n‖ ^ 2 := by
    rw [trig_parseval, sum_image hf.injOn]
    simp only [hec, RCLike.norm_conj]
  obtain ⟨hs, h⟩ := hcs _ (trig_continuous _ _).measurable
    (mode_trig_bound l _ _) hmass.le
  rw [cross_entry hR s H A hT hY hC he hb₁ hb₂ l (S.image freq) coeff hs] at h
  simp_rw [sum_image hf.injOn, hec, starRingEnd_self_apply] at h
  exact h

end TDAP.Geo
