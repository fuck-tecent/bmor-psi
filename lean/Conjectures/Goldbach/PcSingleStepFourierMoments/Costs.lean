import Conjectures.Goldbach.PcSingleStepFourierMoments.PeakSum

noncomputable section
open Finset Real
namespace PCMom

variable {b m M a A J q b₀ B r : ℕ}

theorem main_cost (h : Radix b m M a A J) (ha : 0 < a) (hq : 0 < q) :
    C (val q)*((b:ℝ)/m) ≤ val (du (slopeU q) a) := by
  have hbp := h.bp
  have hmp := h.mp
  have hr := h.ratio.1
  have hc : (b:ℝ)/m ≤ 1/val a := by
    rw [div_le_div_iff₀ (by positivity) (vp ha),one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr
  refine (mul_le_mul (slope_ok hq).2 hc (by positivity) (nn _)).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact (div_le_iff₀ (vp ha)).mpr (duh _ ha)

theorem w_cost (h : Radix b m M a A J) (ha : 0 < a) (hb : 0 < b₀) (hb' : b₀ ≤ b) :
    (b:ℝ)*P ((m:ℝ)⁻¹)/5 ≤ val (b₀*powU (du D (b₀*a))/5+1) := by
  have hp : (0:ℝ) < b₀ := by positivity
  have hp' : (0:ℝ) < b := by exact_mod_cast hb.trans_le hb'
  have hm := h.mp
  have h1 : (b₀:ℝ)*val a ≤ (b₀:ℝ)*m/b := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h.ratio.1 hp.le
  have hu : (b:ℝ)/b₀ ≥ 1 := (one_le_div hp).mpr (by exact_mod_cast hb')
  have h2 : ((b:ℝ)/b₀)* (m:ℝ)⁻¹ ≤ val (du D (b₀*a)) := by
    have hn : 0 < b₀*a := by positivity
    apply le_of_mul_le_mul_right _ (vp hn)
    refine le_trans ?_ (duh D hn)
    rw [vd,vm]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have h3 : (b:ℝ)/b₀ ≤ P ((b:ℝ)/b₀) :=
    Real.self_le_rpow_of_one_le hu (by norm_num)
  have h4 := mul_le_mul_of_nonneg_right h3 (pn (by positivity : 0 ≤ (m:ℝ)⁻¹))
  rw [← pmul (by positivity) (by positivity)] at h4
  refine le_trans ?_ (ce _ (by decide : 0 < 5))
  rw [vm]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have ht := mul_le_mul_of_nonneg_left (h4.trans (powHi (by positivity) h2)) hp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at ht

theorem rem_cost {L n : ℕ} (q : ℕ) (hn : n ≤ b) (hb : b ≤ L) :
    ((b:ℝ) - n)*cap (val q) ≤ val ((L-n)*capU q) := by
  rw [vm,Nat.cast_sub (hn.trans hb)]
  exact mul_le_mul (sub_le_sub (by exact_mod_cast hb) le_rfl) (capU_ok q)
    (capNN (nn _)) (sub_nonneg.mpr (by exact_mod_cast hn.trans hb))

theorem scalarCost (h : Radix b m M a A J) (ha : 0 < a) (hq : 0 < q)
    (hb : 0 < b₀) (hb' : b₀ ≤ b) (hB : r = 0 → b ≤ B) :
    C (val q)*((b:ℝ)/m) + (b:ℝ)*P ((m:ℝ)⁻¹)/5 + remainderN b q J r 431 ≤
      val (sCost b₀ B a q J r) := by
  rw [sCost,va,va]
  refine add_le_add (add_le_add (main_cost h ha hq) (w_cost h ha hb hb')) ?_
  by_cases he : r = 0
  · rw [remainderN,ite_eq_left he,ite_eq_left he]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      rem_cost q h.width (hB he)
  · rw [remainderN,ite_eq_right he,ite_eq_right he]

theorem vectorCost (h : Radix b m M a A J) (ha : 0 < a) (hq : 0 < q)
    (hb : 2*(2*J+1) ≤ b) (hB : r = 0 → b ≤ B) :
    C (val q)*((b:ℝ)/m) + 2*remainderN b q J r 1320 ≤ val (vCost B a q J r) +
      (if r = 0 then (b:ℝ)*cap (val q) else 0) := by
  rw [vCost,va,add_assoc]
  refine add_le_add (main_cost h ha hq) ?_
  by_cases he : r = 0
  · simp only [remainderN,he,ite_true]
    have hh := rem_cost q hb (hB he)
    push_cast at hh
    linarith only [hh]
  · simp only [remainderN,ite_eq_right he,vm,Nat.cast_ofNat,add_zero,le_refl]

end PCMom
