import Conjectures.Goldbach.Ogp01Maass.EdgeTest

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction.Edge
open Harcos

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

def factor (X : ℝ) (l u : ℕ) (h : ℤ) (uv : ℕ × ℕ) : ℂ :=
  (( ((uv.1:ℝ)+h)/X * taper l u (width X) uv.1 * taper l u (width X) uv.2 : ℝ) : ℂ)

def EdgeBound (a : ℕ → ℂ) : Prop :=
    ∀ᶠ X : ℝ in atTop, ∀ p r : ℕ, p ∈ pool X → r ∈ pool X → p ≠ r →
      ∀ b : ℤ, b ≠ 0 → ∀ l u : ℕ, 1 ≤ l → l ≤ u → (u:ℝ) ≤ X → ∀ t : ℤ, |(t:ℝ)| ≤ X →
      ‖∑ uv ∈ fullLine X p r b, factor X l u t uv * (a uv.1 * conj (a uv.2))‖ ≤
        X / (4 * ceilingZ X ^ 4)

lemma transfer_conj (h : EdgeBound (fun n => conj (a n))) : EdgeBound a := by
  unfold EdgeBound at *
  filter_upwards [h] with X hh p r hp hr hne b hb l u hl hlu hu t ht
  specialize hh p r hp hr hne b hb l u hl hlu hu t ht
  rw [← Complex.norm_conj] at hh
  simpa only [map_sum,map_mul,factor,Complex.conj_ofReal,starRingEnd_self_apply] using hh

set_option maxHeartbeats 800000 in
lemma from_normalized (hs : Positive) (H : Form χ f a) (hn : Normalized f a) :
    EdgeBound a := by
  obtain ⟨D,hD⟩ := tests
  have ha := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  obtain ⟨C,hC,k,h⟩ := hs H hn ha D
  have hu : Tendsto (fun X => 2*ceilingZ X*X) atTop atTop :=
    tendsto_atTop_mono' _ ((scale_large k).mono fun _ hh => hh.1) tendsto_id
  unfold EdgeBound
  filter_upwards [uniform_price C hC,scales,eventually_gt_atTop 1,hu.eventually h,
      admissible N H.level,scale_large k]
    with X hcost hsc hx hh hDilation hk p r hp hr hne b hb l u _ _ hu t ht
  obtain ⟨hd,hz⟩ := hsc
  have hx0 := zero_lt_one.trans hx
  have hz1 : 1 ≤ ceilingZ X := by linarith
  have hd' : (0:ℝ) < width X := by positivity
  have pp := (pool_mem hp).1
  have pr := (pool_mem hr).1
  have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hcop := (Nat.coprime_primes pp pr).mpr hne
  let M := 2 * ceilingZ X ^ 12
  let U := 2 * ceilingZ X * X
  let W := firstWeight r l u X t
  let G := left p l u (width X)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hz1)
  have dp := hDilation p hp
  have dr := hDilation r hr
  by_cases hline : (fullLine X p r b).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hline,sum_empty,norm_zero]
    positivity
  have hbU := shift_range dp.2.2.2.2 dr.2.2.2.2 hline
  specialize hh M hM hk.2 ⌊2*X⌋₊
  obtain ⟨hw,hg⟩ := hD X hx0 hd hz1 p r hp hr l u hu t ht

  have hw0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : W (r*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    unfold W firstWeight
    rw [Pi.mul_apply,left_vanish hr' hu hd' (mul_lt_mul_of_pos_left (by linarith) hr'),mul_zero]
  have hg0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : G (p*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    exact left_vanish hp' hu hd' (mul_lt_mul_of_pos_left (by linarith) hp')
  have he : (∑ uv ∈ fullLine X p r b,
       factor X l u t uv * (a uv.1 * conj (a uv.2))) = weighted X p r b W G a := by
    refine sum_congr rfl fun uv _ => ?_
    unfold W G firstWeight
    rw [Pi.mul_apply,left_eval hr' _ _ _ _ hd',left_eval hp' _ _ _ _ hd',affine,
      show 1 / ((r:ℝ)*X) * (r*uv.1) + (t:ℝ)/X = (uv.1+t)/X by field_simp]
    rfl
  rw [he]
  rcases lt_or_gt_of_ne hb with hn | hn
  · rw [← Complex.norm_conj,← swap]
    have hneg : ((-b:ℤ):ℝ) ≤ U := by
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans hbU
    exact (hh r p dr dp hcop.symm (-b) (neg_pos.mpr hn)
      hneg G W hg hw hg0 hw0).trans (hcost r p hr hp)
  · exact (hh p r dp dr hcop b hn (abs_le.mp hbU).2 W G hw hg hw0 hg0).trans
      (hcost p r hp hr)

open MaassMode in
theorem reduction (hs : Positive) (H : Form χ f a) : EdgeBound a := by
  by_cases h : ∃ z, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0
  · exact from_normalized hs H (coefficients H h)
  apply transfer_conj
  apply from_normalized hs (dual H)
  apply coefficients (dual H)
  push Not at h
  by_contra! hw
  exact first H.level H.modular H.nonzero H.smooth.continuousOn H.eigen h hw


end MaassReduction.Edge
end
