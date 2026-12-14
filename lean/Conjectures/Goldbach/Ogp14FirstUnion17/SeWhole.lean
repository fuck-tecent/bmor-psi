import Mathlib
import Conjectures.Goldbach.Ogp14FirstUnion13

-- Adapted from Conjectures.Goldbach.Ogp14FirstUnion13, in particular
-- the moment interpolation and the selection of one failed layer per prime.
open Finset Filter Real
open scoped Classical

namespace FirstUnion.Seventeen

lemma sharp_B {r m : ℝ} (hr : 0 ≤ r) (hr' : r < 2.74) (hm : 15.016910 < m) :
    π^3 * r^((1:ℝ)/6)/(8*m) + 0.00001 ≤ 0.30535 := by
  have hs : r ^ ((1:ℝ)/6) ≤ 1.183 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1.183)
      (by decide : (6:ℕ) ≠ 0)).mp ?_
    rw [← rpow_mul_natCast hr]
    norm_num
    linarith
  have hp := mul_le_mul (pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 3) hs
    (by positivity) (by positivity)
  rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith : 0 < 8*m)]
  linarith only [hp,hm]

set_option maxRecDepth 4000 in
lemma sharp_positive_constant (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) :
    SixEnergy.boundB (W := W) P + 0.00001 ≤ 0.30535 := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨L,hd,hz,e,he,_⟩ := SixEnergy.Positive.realize (W := W) P hi
  have hnn : 0 ≤ SixEnergy.reg (W := W) P := he ▸ sq_nonneg _
  have hr := regulator_bound P hP
  have eq : regulator P = SixEnergy.reg (W := W) P := by
    rw [regulator_eq]
    rfl
  unfold SixEnergy.boundB
  rw [← eq] at hnn ⊢
  refine sharp_B (r := regulator P) (m := SixEnergy.Radial.m) hnn hr ?_
  obtain ⟨c,hc,hc'⟩ := Conjectures.Goldbach.Anon14Lower
  refine lt_of_lt_of_le hc (le_csInf ?_ ?_)
  · exact ⟨SixEnergy.Radial.total 1,1,by simp,rfl⟩
  · rintro t ⟨B,hB,rfl⟩
    exact hc' B hB

lemma sharp_negative_constant : SixShift.sharp + 0.00001 ≤ 0.14435 := by
  have h : (1.73205:ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [SixShift.sharp, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < 4*√3)]
  linarith

-- Tangency at 29/25 nearly minimizes the bound from the two moments.
lemma sharp_tangent (u : ℝ) (hu : 0 < u) :
    1 ≤ 0.6243584 * (1/u^3) + (375/841) * u^2 := by
  have h : 0 ≤ (u - 29/25)^2 * (3*u^3 + 6*(29/25)*u^2 + 4*(29/25)^2*u + 2*(29/25)^3) := by
    positivity
  field_simp
  linarith only [h]

lemma sharp_combine (H : ℝ) (hH : 0 < H) (B : Finset ℕ) (s : ℕ → ℝ)
    (hp : ∀ p ∈ B, p.Prime) (hs : ∀ p ∈ B, 0 < s p)
    (hn : (∑ p ∈ B, w p * s p ^ (-2:ℝ)) ≤ 0.14435 * H)
    (hu : (∑ p ∈ B, w p * s p ^ ((4:ℝ)/3)) ≤ 0.30535 * H) :
    (∑ p ∈ B, w p) ≤ 0.2263 * H := by
  have h : (∑ p ∈ B, w p) ≤ 0.6243584 * (∑ p ∈ B, w p * s p ^ (-2:ℝ)) +
      (375/841) * ∑ p ∈ B, w p * s p ^ ((4:ℝ)/3) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p h => ?_
    have ht := hs p h
    have hv := mul_le_mul_of_nonneg_left (sharp_tangent (s p ^ ((2:ℝ)/3)) (by positivity))
      (SixEnergy.w_nonneg (hp p h))
    rw [← rpow_mul_natCast ht.le, ← rpow_mul_natCast ht.le,
      show (2:ℝ)/3 * (3:ℕ) = 2 by norm_num, show (2:ℝ)/3 * (2:ℕ) = 4/3 by norm_num,
      one_div, ← rpow_neg ht.le] at hv
    change w p * _ ≤ w p * _ at hv
    linarith only [hv]
  linarith only [h,hn,hu,hH]

-- Pick a single failed layer per prime, then clip the scale on the right.
set_option maxHeartbeats 1200000 in
theorem whole_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ X : ℕ in atTop, mass H X (whole P X) ≤ 0.22650 * H := by
  let : (Artin.Rational W).IsElliptic := elliptic
  obtain ⟨m,A₀,hs⟩ := SixEnergy.small (W := W) P (orbit_input P) hi (by norm_num : (0:ℝ) < 0.0001)
  have hn := SixEnergy.negative (W := W) P (orbit_input P) hi (by norm_num : (0:ℝ) < 0.00001)
  obtain ⟨A,hnA,hA,hA₀⟩ := (hn.and ((eventually_ge_atTop 0).and (eventually_ge_atTop A₀))).exists
  have hu := SixEnergy.positive (W := W) P hi hA (by norm_num : (0:ℝ) < 0.00001)
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs m le_rfl A hA₀,hnA,hu,eventually_gt_atTop 0] with H hsH hnH huH hH
  filter_upwards [hlog.eventually hsH,hlog.eventually hnH,hlog.eventually huH,
    cutoff_grows.eventually (eventually_ge_atTop m)] with X hsX hnX huX hX
  let S := (window H X).filter (whole P X)
  have h : ∀ p ∈ S, ∃ l : ℕ, l.Prime ∧ cutoff X < l ∧ fails P p l :=
    fun _ hp => (mem_filter.mp hp).2
  choose! f hf using h
  have hw (p) (hp : p ∈ S) := window_logs (mem_filter.mp hp).1
  let B := S.filter fun p => exp (-A) ≤ SixEnergy.scale f p
  have hb : B ⊆ S := filter_subset _ _
  let s (p : ℕ) := min (SixEnergy.scale f p) (exp A)
  have hB (p) (hp : p ∈ B) : exp (-A) ≤ s p :=
    le_min (mem_filter.mp hp).2 (exp_le_exp.mpr (by linarith))
  have hrest : (∑ p ∈ S \ B, w p) ≤ 0.0001 * H := by
    apply hsX _ f
    intro p hp
    obtain ⟨hs',hnb⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,h1,h2⟩ := hw p hs'
    obtain ⟨hl,hm,hf'⟩ := hf p hs'
    exact ⟨hpr,h1,h2,hl,hX.trans_lt hm,not_ok hf',
      lt_of_not_ge (fun he => hnb (mem_filter.mpr ⟨hs',he⟩))⟩
  have hmain : (∑ p ∈ B, w p) ≤ 0.2263 * H := by
    apply sharp_combine H hH B s (fun p hp => (hw p (hb hp)).1)
      (fun p hp => (exp_pos _).trans_le (hB p hp))
    · refine le_trans (hnX B f ?_) (mul_le_mul_of_nonneg_right sharp_negative_constant hH.le)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hw p (hb hp)
      obtain ⟨hl,_,hf'⟩ := hf p (hb hp)
      exact ⟨hpr,h1,h2,hl,not_ok hf',(mem_filter.mp hp).2⟩
    · refine le_trans (huX B f s ?_)
        (mul_le_mul_of_nonneg_right (sharp_positive_constant P hP hi) hH.le)
      intro p hp
      obtain ⟨hpr,h1,h2⟩ := hw p (hb hp)
      obtain ⟨hl,_,hf'⟩ := hf p (hb hp)
      exact ⟨hpr,h1,h2,hl,not_ok hf',hB p hp,min_le_right _ _,min_le_left _ _⟩
  change (∑ p ∈ S, w p) ≤ _
  rw [← sum_sdiff hb]
  linarith only [hrest,hmain,hH]

end FirstUnion.Seventeen
