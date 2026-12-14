import Conjectures.Goldbach.Anon07Local.Bound333
import Conjectures.Goldbach.Anon07Local.Control333
import Conjectures.Goldbach.Anon07Local.Model333
import Conjectures.Goldbach.Anon07Local.Prefix333

noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

theorem exp_tr (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, exp (-c * v X) ≤ 1 / (U X)^(4/3:ℝ) := by
  have vt : Tendsto v atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)< 1 / 64)).comp Utop
  have ht := ((tendsto_exp_mul_div_rpow_atTop (256 / 3 : ℝ) c hc).comp vt).eventually_ge_atTop 1
  filter_upwards [ht,Utop.eventually_gt_atTop 0] with X h hU
  change 1 ≤ exp (c * v X) / v X ^ (256 / 3 : ℝ) at h
  have hr : v X ^ (256/3:ℝ) = U X ^ (4/3:ℝ) := by
    rw [v,← rpow_mul hU.le]; norm_num
  rw [hr, le_div_iff₀ (by positivity),one_mul] at h
  rw [neg_mul,exp_neg,one_div]
  exact inv_anti₀ (by positivity) h

def Smooth (η : 𝓢(ℝ,ℂ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ X → ∀ a b : ℤ,
    ‖(∑ n ∈ Icc 1 X, kernel η (R X) a b (val n, val (n+h))) -
        (X:ℂ) * gaussian2D (U X) a b‖ ≤ C * X / (U X) ^ (4/3:ℝ)

set_option maxHeartbeats 800000 in
theorem smooth (ht : Tail)
    (η : 𝓢(ℝ, ℂ)) (heven : Function.Even (η : ℝ → ℂ))
    (hone : ∀ y : ℝ, |y| ≤ 1 → η y = 1) (hoff : ∀ y : ℝ, 2 < |y| → η y = 0) :
    Smooth η := by
  obtain ⟨D,hD,hker⟩ := control η
  obtain ⟨K,hK,hTail⟩ := ht
  obtain ⟨J,c,hJ,hc,hTransfer⟩ := transfer
  obtain ⟨B,hB,hModel⟩ := model333 η heven hone hoff
  refine ⟨2*D*K+D*J+B, by positivity, ?_⟩
  filter_upwards [Utop.eventually_ge_atTop 1,hTail,hTransfer,hModel,exp_tr c hc]
    with X hu htX heX hmX hcX
  intro h h1 hh a b
  have hU : 0 < U X := by linarith
  have hr : 1 ≤ R X := Real.one_le_rpow hu (by norm_num)
  have ps (p : ℕ) (hp : p ∈ band X h) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  let S := band X h
  let M := primeModel2D .total .total S
  have : IsProbabilityMeasure M := by
    let probs (p : S) : IsProbabilityMeasure (jumpLaw .total ((p : ℕ) : ℝ)⁻¹) :=
      jumpLaw_isProbability _ (by positivity) (by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (ps p p.2).two_le))
    unfold M primeModel2D independentJumpLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  obtain ⟨hm₁,hm₂,htn⟩ := htX h h1 hh
  obtain ⟨hb,hpert⟩ := hker (R X) hr a b
  have t1 := tail_kernel hh a b hD hpert htn hu hK
  have t2 := heX h h1 hh (kernel η (R X) a b) hD.le hb
  have sm : (∫ x, kernel η (R X) a b x ∂M) = smoothed2D M η (R X) a b :=
    integral_smoothingKernel2D_eq M η hr a b
  change ‖_ - (X:ℂ) * (∫ x, kernel η (R X) a b x ∂M)‖ ≤ _ at t2
  rw [sm] at t2
  have t2' := t2.trans (mul_le_mul_of_nonneg_left hcX (by positivity))
  have t3 : ‖(X:ℂ) * smoothed2D M η (R X) a b - (X:ℂ) * gaussian2D (U X) a b‖ ≤
      (X:ℝ) * (B / U X^(4/3:ℝ)) := by
    rw [← mul_sub,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hmX S ps hm₁ hm₂ a b) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ n ∈ Icc 1 X, kernel η (R X) a b (subval X h n, subval X h (n+h))) _).trans ?_
  refine (add_le_add t1 ((norm_sub_le_norm_sub_add_norm_sub _
    ((X:ℂ) * smoothed2D M η (R X) a b) _).trans (add_le_add t2' t3))).trans_eq ?_
  ring

theorem smooth_rect {η : 𝓢(ℝ,ℂ)} (h : Smooth η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ a b : ℤ,
      ‖(∑ z ∈ rect X, kernel η (R X) a b (val z.1, val (z.1 + z.2^2))) -
        ((rect X).card:ℂ) * gaussian2D (U X) a b‖ ≤
        C * (rect X).card / U X ^ (4/3:ℝ) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with X hX
  intro a b
  have card : (rect X).card = X * X.sqrt := by simp [rect, card_product,Nat.card_Icc]
  have hc : ((rect X).card:ℂ) * gaussian2D (U X) a b =
      ∑ _y ∈ Icc 1 X.sqrt, (X:ℂ) * gaussian2D (U X) a b := by
    simp [card,Nat.card_Icc];ring
  rw [hc, rect, sum_product, sum_comm, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _y ∈ Icc 1 X.sqrt, C*X/U X^(4/3:ℝ) := by
      apply sum_le_sum
      intro y hy
      rw [mem_Icc] at hy
      exact hX (y^2) (Nat.one_le_pow _ _ hy.1)
        ((Nat.pow_le_pow_left hy.2 2).trans (Nat.sqrt_le' X)) a b
    _ = _ := by simp [Nat.card_Icc,card_product];ring

end Sq333
end
