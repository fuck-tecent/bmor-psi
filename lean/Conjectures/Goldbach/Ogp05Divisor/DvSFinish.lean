import Conjectures.Goldbach.Ogp05Divisor.DvBase

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05.RealBounds

def T (X : ℝ) : Set G :=
    {z : G | N z ≤ X ∧ z ≠ 0 ∧ z+1 ≠ 0}

lemma mem_sample {X : ℝ} (hX : 0 ≤ X) (z : ℤ × ℤ) :
    z ∈ As05.S ⌊X⌋₊ ↔ As05.Z z ∈ T X := by
  rw [As05.in_S,mem_disk,N_nat,Nat.cast_le,Nat.le_floor_iff hX,← N_nat]
  rfl

lemma size {X : ℝ} (hX : 0 ≤ X) :
    (T X).ncard = (As05.S ⌊X⌋₊).card := by
  have he : T X = (((As05.S ⌊X⌋₊).image As05.Z) : Set G) := by
    ext z
    rw [mem_coe,mem_image]
    constructor
    · intro h
      exact ⟨(z.re,z.im),(mem_sample hX _).mpr h,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact (mem_sample hX _).mp hw
  rw [he,Set.ncard_coe_finset,card_image_of_injective _ As05.Z_inj]

lemma size_eq {X : ℝ} (hX : 0 ≤ X) :
    {z ∈ T X | tau z = tau (z+1)}.ncard =
      ((As05.S ⌊X⌋₊).filter (fun w => tau (As05.Z w) = tau (As05.Z w + 1))).card := by
  let s := (As05.S ⌊X⌋₊).filter (fun w => tau (As05.Z w) = tau (As05.Z w + 1))
  have he : {z ∈ T X | tau z = tau (z+1)} = ((s.image As05.Z) : Set G) := by
    ext z
    rw [mem_coe,mem_image]
    constructor
    · rintro ⟨h,he⟩
      exact ⟨(z.re,z.im),mem_filter.mpr ⟨(mem_sample hX _).mpr h,he⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(mem_sample hX _).mp (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  rw [he,Set.ncard_coe_finset,card_image_of_injective _ As05.Z_inj]

lemma log_compare {X : ℝ} (hX : 0 ≤ X) (hn : 1 ≤ (⌊X⌋₊:ℝ)) (hl : 1 ≤ log (⌊X⌋₊:ℝ)) :
    V ⌊X⌋₊ ≤ log (log X) ∧ log (log X) ≤ V ⌊X⌋₊ + 1 := by
  have h0 : 0 < (⌊X⌋₊:ℝ) := by linarith
  have hu := Real.log_le_log h0 (Nat.floor_le hX)
  have hub : log X ≤ log (⌊X⌋₊:ℝ)+1 := by
    have hx := h0.trans_le (Nat.floor_le hX)
    have he := Real.log_le_log hx (by linarith [Nat.lt_floor_add_one X] : X≤2*⌊X⌋₊)
    rw [Real.log_mul (by norm_num) h0.ne'] at he
    linarith only [he,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hl0 : 0 < log (⌊X⌋₊:ℝ) := by linarith
  have hx0 := hl0.trans_le hu
  refine ⟨Real.log_le_log hl0 hu,?_⟩
  have hh := Real.log_le_sub_one_of_pos (div_pos hx0 hl0)
  rw [Real.log_div hx0.ne' hl0.ne'] at hh
  have hr : log X / log (⌊X⌋₊:ℝ) ≤ 2 := (div_le_iff₀ hl0).mpr (by linarith)
  unfold V
  linarith

lemma main_change {v u c : ℝ} (hv : 1≤v) (hu : v≤u) (h : u≤v+1) (hc : 0<c) (hc' : c<1) :
    |c/(2*√(π*v)) - c/(2*√(π*u))| ≤ 1/u := by
  let a := √(π*v)
  let b := √(π*u)
  have hv0 : 0<v := by linarith
  have hu0 := hv0.trans_le hu
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a ≤ b := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
  have ha' : a^2 = π*v := Real.sq_sqrt (by positivity)
  have hb' : b^2 = π*u := Real.sq_sqrt (by positivity)
  have hd : b-a ≤ 2 := by
    have hdiff : b^2 - a^2 ≤ 4 := by
      rw [ha',hb']
      nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_lt_four]
    nlinarith only [hdiff,mul_le_mul_of_nonneg_left hab ha.le,sq_nonneg (b-a-2)]
  have hc2 : c*(b-a) ≤ 2 := (mul_le_of_le_one_left (sub_nonneg.mpr hab) hc'.le).trans hd
  have hmul : u ≤ a*b := by
    nlinarith only [hv,h,ha',mul_le_mul_of_nonneg_left hab ha.le,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le hv0.le]
  change |c/(2*a) - c/(2*b)| ≤ 1/u
  rw [abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)))]
  field_simp
  nlinarith only [hmul,mul_le_mul_of_nonneg_right hc2 hu0.le]

lemma bound_change {v u c K A : ℝ} (hv : 1≤v) (hu : v≤u) (h : u≤v+1) (hc : 0<c)
    (hc' : c<1) (hK : 0<K) (hA : |A - c/(2*√(π*v))| ≤ K/v^(5/8:ℝ)) :
    |A - c/(2*√(π*u))| ≤ (2*K+1)/u^(5/8:ℝ) := by
  have hv0 : 0<v := by linarith
  have hu0 := hv0.trans_le hu
  have hp : u^(5/8:ℝ) ≤ 2*v^(5/8:ℝ) := by
    have ht := Real.rpow_le_rpow hu0.le (by linarith : u≤2*v) (by norm_num : (0:ℝ)≤5/8)
    rw [Real.mul_rpow (by norm_num) hv0.le] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity))
  rw [add_div]
  apply (abs_sub_le A (c/(2*√(π*v))) _).trans
  refine add_le_add (hA.trans ?_) ((main_change hv hu h hc hc').trans ?_)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp hK.le]
  · exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_self_of_one_le (hv.trans hu) (by norm_num))

end Dv05.RealBounds

namespace Dv05

theorem finish (h : ∃ c K : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    |((((As05.S X).filter fun w => tau (As05.Z w) = tau (As05.Z w + 1)).card : ℝ) /
     (As05.S X).card) - c / (2 * Real.sqrt (Real.pi * V X))| ≤ K / V X^(5/8:ℝ)) :
    (by
  classical
  exact
    let τ := fun z : GaussianInt => Set.ncard {a : GaussianInt | a ∣ z}
    ∃ c K X₀ : ℝ, 0 < c ∧ c < 1 ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    let U := Real.log (Real.log X)
    let S := {z : GaussianInt | (Zsqrtd.norm z : ℝ) ≤ X ∧ z ≠ 0 ∧ z+1 ≠ 0}
    |((Set.ncard {z ∈ S | τ z = τ (z+1)} : ℝ)/S.ncard) - c/(2*Real.sqrt (Real.pi*U))| ≤ K/U^(5/8 : ℝ)) := by
  classical
  obtain ⟨c,K,hc,hc',hK,hX⟩ := h
  have hn : Tendsto (fun X : ℝ => (⌊X⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hl := Real.tendsto_log_atTop.comp hn
  have hv := Real.tendsto_log_atTop.comp hl
  have ha : ∀ᶠ X : ℝ in atTop,
      |(({z ∈ RealBounds.T X | tau z = tau (z+1)}.ncard : ℝ) / (RealBounds.T X).ncard) -
      c / (2 * √(π * log (log X)))| ≤ (2*K+1)/(log (log X))^(5/8:ℝ) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),hn.eventually (eventually_ge_atTop 1),
      hl.eventually (eventually_ge_atTop 1),hv.eventually (eventually_ge_atTop 1),
      tendsto_nat_floor_atTop.eventually hX] with X h0 h1 h2 h3 hb
    rw [RealBounds.size_eq h0,RealBounds.size h0]
    obtain ⟨h4,h5⟩ := RealBounds.log_compare h0 h1 h2
    exact RealBounds.bound_change h3 h4 h5 hc hc' hK hb
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp ha
  exact ⟨c,2*K+1,X₀,hc,hc',by positivity,h₀⟩

end Dv05
