import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitTest

/-! The uniform folded estimate survives integration in the short variable. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter Fold MeasureTheory

variable {H S₀ R s : ℕ} {r S C : ℝ}

theorem modulus_cont (A : ZMod H → Prop) (k l : ℤ) (a b z : ℝ) (η : ℂ) :
    Continuous (fun ξ => modulusSum R s A C k l (sample S r a b z η ξ)) := by
  unfold modulusSum
  exact continuous_finsetSum _ fun t _ =>
    (continuous_const.mul (sample_cont _ _ _ _ _ _ _)).div_const _

theorem modulus_hat (hs : 0 < S) (hr : r ≤ 2)
    (A : ZMod H → Prop) (k l : ℤ) (a b z : ℝ) (η : ℂ) :
    (∫ ξ in Set.Icc (1/2:ℝ) 3, modulusSum R s A C k l (sample S r a b z η ξ)) =
      modulusSum R s A C k l (hat S r a b z η) := by
  unfold modulusSum
  rw [integral_finsetSum]
  · refine sum_congr rfl fun t _ => ?_
    rw [integral_div,integral_const_mul,sample_hat hs hr]
  · intro t _
    exact ((continuous_const.mul (sample_cont _ _ _ _ _ _ _)).div_const _).integrableOn_Icc

theorem hat_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {M N Q R s H l X : ℕ} {C T K J S r : ℝ},
    Data x M N Q R s H l X C T → ⌊K⌋₊ ≤ X → ⌊J⌋₊ ≤ X →
    1 ≤ S → S ≤ W x ^ 50 → r ≤ 2 →
    ∀ {d : ℤ}, d.natAbs = l → ∀ (A : ZMod H → Prop) (a b z : ℤ → ℝ) (η : ℤ → ℤ → ℂ),
    (∀ h ∈ live J, 2*|a h| ≤ W x ^ 50 ∧ 2*|b h| ≤ W x ^ 50) →
    (∀ k ∈ modes K, 3*|z k| ≤ W x ^ 50) →
    (∀ k h, ‖η k h‖ ≤ 1) →
    ‖∑ h ∈ live J, ∑ k ∈ modes K,
       modulusSum R s A C k (d*h) (hat S r (a h) (b h) (z k) (η k h))‖ ≤
      13 * Q * (1 / W x ^ 20000) := by
  filter_upwards [complete_bound,sample_test,tall.eventually_ge_atTop 1] with x hf ht hw
  intro M N Q R s H l X C T K J S r p hk hj hs hp hr d hd A a b z η hab hz hη
  let F (h k : ℤ) (ξ : ℝ) :=
    modulusSum R s A C k (d*h) (sample S r (a h) (b h) (z k) (η k h) ξ)
  have hc (h k : ℤ) : Continuous (F h k) := modulus_cont _ _ _ _ _ _ _
  have he : (∫ ξ in Set.Icc (1/2:ℝ) 3, ∑ h ∈ live J, ∑ k ∈ modes K, F h k ξ) =
      ∑ h ∈ live J, ∑ k ∈ modes K,
        modulusSum R s A C k (d*h) (hat S r (a h) (b h) (z k) (η k h)) := by
    rw [integral_finsetSum]
    · refine sum_congr rfl fun h _ => ?_
      rw [integral_finsetSum]
      · exact sum_congr rfl fun k _ => modulus_hat (zero_lt_one.trans_le hs) hr _ _ _ _ _ _ _
      · exact fun k _ => (hc h k).integrableOn_Icc
    · exact fun h _ => (continuous_finsetSum _ fun k _ => hc h k).integrableOn_Icc
  rw [← he]
  have hi (ξ : ℝ) (hξ : ξ ∈ Set.Icc (1/2:ℝ) 3) :
      ‖∑ h ∈ live J, ∑ k ∈ modes K, F h k ξ‖ ≤ 5 * Q * (1 / W x ^ 20000) :=
    hf p hk hj hd A (fun k h => sample S r (a h) (b h) (z k) (η k h) ξ)
      (fun k h₁ h h₂ => ht hs hp hr (hab _ h₂).1 (hab _ h₂).2 (hz _ h₁) (hη k h) _ hξ)
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top (μ:=volume)) hi).trans ?_
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  linarith only [show 0 ≤ (Q:ℝ) * (1 / W x ^ 20000) by positivity]

end TDAP.Complete
end
