import Conjectures.Goldbach.Ogp01Maass.EdgeOff
import Conjectures.Goldbach.Ogp01Maass.Part10Assembly

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace MaassReduction.Edge

lemma offdiag_estimate {a : ℕ → ℂ} (hs : EdgeBound a) :
    ∀ᶠ X : ℝ in atTop, ∀ (h : ℤ) (l u : ℕ), 0 < |h| → |(h:ℝ)| ≤ X →
    1 ≤ l → l ≤ u → (u:ℝ) ≤ X → 0 < (l:ℤ)+h →
    offdiag (pool X) ⌊2*X⌋₊ (row (support (Icc l u) h) (shifted (tapered X l u a) h)) ≤
      2 * X^2 / ceilingZ X^2 := by
  unfold EdgeBound at hs
  filter_upwards [hs,eventually_gt_atTop (0:ℝ)] with X hb hx h l u hh hhX hl hlu hu hpos
  let z := ceilingZ X
  have hz : 0 < z := Real.exp_pos _
  have hc : ((pool X).card:ℝ) ≤ z := by
    have hsub : pool X ⊆ Icc 1 ⌊z⌋₊ :=
      fun p hp => mem_Icc.mpr ⟨(pool_mem hp).1.pos,Nat.le_floor (pool_mem hp).2.2⟩
    have hd := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hd
    exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hz.le)
  let V := X * (X / (4*z^4))
  have hv : 0 ≤ V := by unfold V; positivity
  unfold offdiag
  calc
    _ ≤ ∑ _p ∈ pool X, ∑ _r ∈ pool X, V := by
      refine sum_le_sum fun p hp => ?_
      refine le_trans (b := ∑ _r ∈ (pool X).erase p, V) (sum_le_sum ?_)
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hv))
      intro r hr
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      have pp := (pool_mem hp).1
      have pr := (pool_mem hr).1
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast pp.one_le
      have hne' : ((p:ℤ)-r)*h ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (abs_pos.mp hh)
      rw [corr_eq hx hl hu hhX pp pr hne.symm hpos,norm_mul,norm_div,Complex.norm_natCast,
        Complex.norm_real,Real.norm_of_nonneg hx.le]
      exact mul_le_mul (div_le_self hx.le hp1) (hb p r hp hr hne.symm _ hne' l u hl hlu hu h hhX)
        (norm_nonneg _) hx.le
    _ = ((pool X).card:ℝ)^2 * V := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ z^2 * V := by gcongr
    _ = X^2 / (4*z^2) := by unfold V; field_simp
    _ ≤ _ := by
      change X^2 / (4*z^2) ≤ 2 * X^2 / z^2
      field_simp
      nlinarith

lemma large_z : ∀ᶠ X : ℝ in atTop, floorW X ≤ ceilingZ X := by
  have hy := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1,hy.eventually_ge_atTop 1,
    hy.eventually ((Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop 1)] with X hx h h'
  let y := Real.log (Real.log X)
  change 1 ≤ y at h
  have hy' : 0 < y := by linarith
  change 1 ≤ Real.exp y / y^4 at h'
  rw [le_div_iff₀ (by positivity), one_mul, Real.exp_log (Real.log_pos hx)] at h'
  refine Real.exp_le_exp.mpr ?_
  change y^2 ≤ Real.log X / y^2
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact h'

lemma small_card {X C R : ℝ} {q : ℕ} {S : Finset ℕ}
    (hx : 1 < X) (hr : 0 < R) (hz : 1 ≤ ceilingZ X)
    (hw : (threshold q ⌊2*X⌋₊ C X R:ℝ) ≤ ceilingZ X)
    (hc : S.card ≤ 2 * width X) :
    (S.card:ℝ) * MaassMode.loss C X ≤ X*R^4 := by
  have hx0 := zero_lt_one.trans hx
  have hz0 := zero_lt_one.trans_le hz
  have hl : 0 ≤ MaassMode.loss C X := by
    unfold MaassMode.loss
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    positivity
  have hh : 0 ≤ harmonic ⌊2*X⌋₊ C := sum_nonneg fun _ _ => by positivity
  have he : 2 * MaassMode.loss C X / R^4 ≤ ceilingZ X := by
    refine le_trans ?_ hw
    unfold threshold
    refine le_trans ?_ (Nat.cast_le.mpr (Nat.le_add_left _ _))
    refine le_trans ?_ (Nat.le_ceil _)
    exact le_add_of_nonneg_right (by positivity)
  have he' := (div_le_iff₀ (by positivity : 0 < R^4)).mp he
  have hc' : (S.card:ℝ) ≤ 2 * (X / ceilingZ X ^ 12) := by
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  calc
    _ ≤ 2 * (X / ceilingZ X ^ 12) * MaassMode.loss C X := mul_le_mul_of_nonneg_right hc' hl
    _ = (X / ceilingZ X ^ 12) * (2 * MaassMode.loss C X) := by ring
    _ ≤ (X / ceilingZ X ^ 12) * (ceilingZ X ^ 12 * R^4) := by
      have hle : ceilingZ X ≤ ceilingZ X ^ 12 := le_self_pow₀ hz (by decide)
      exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
        (by positivity)
    _ = _ := by field_simp

end MaassReduction.Edge
end
