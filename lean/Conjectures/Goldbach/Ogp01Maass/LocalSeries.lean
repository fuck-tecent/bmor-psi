import Conjectures.Goldbach.Ogp01Maass.ShortMass
import Conjectures.Goldbach.Ogp01Maass.Part3Hecke

namespace MaassReduction.Rankin
open Finset
variable {a : ℕ → ℂ}

lemma point_saving (hs : MaassMode.LinearSecond a) (h : ShortMass a) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → ‖a n‖^2 / n ≤ K / (n:ℝ)^δ := by
  obtain ⟨A,hA,hlin⟩ := hs
  obtain ⟨K,hK,k,hk⟩ := h
  let δ : ℝ := (1/4) / (↑(k+3:ℕ):ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨K+2*A,δ,by positivity,hd,hd1,fun n hn => ?_⟩
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := zero_lt_one.trans_le h1
  let M := (n:ℝ)^δ
  have hm : 0 < M := by unfold M; positivity
  have hs' : ∀ i ∈ ({n} : Finset ℕ), 1 ≤ i ∧ (i:ℝ) ≤ n := by simpa using hn
  rw [div_le_div_iff₀ h0 hm]
  by_cases h2 : 2 ≤ M
  · have hp : M^(k+3) ≤ (n:ℝ)^(1/4:ℝ) := by
      rw [show M = _ from rfl,← Real.rpow_mul_natCast h0.le]
      unfold δ
      rw [div_mul_cancel₀ _ (by positivity)]
    have hh := hk n M h1 h2 hp {n} hs' (by simp [div_nonneg h0.le hm.le])
    rw [sum_singleton,← mul_div_assoc,le_div_iff₀ hm] at hh
    exact hh.trans (by nlinarith)
  · have hh := hlin n h0.le {n} hs'
    rw [sum_singleton] at hh
    exact (mul_le_mul hh (le_of_not_ge h2) hm.le (by positivity)).trans (by nlinarith)

set_option maxHeartbeats 500000 in
theorem series_bounds {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ}
    (H : Form χ f a) (h : ShortMass a) : SeriesBounds a := by
  obtain ⟨h1,hm,_⟩ := Maass.localData N χ f a H.level H.nonzero H.smooth H.laplace H.modular H.eigen
  obtain ⟨K,δ,hK,hd,hd1,hp⟩ := point_saving
    (MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen) h
  let r := ((2:ℝ)^δ)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hd)
  let b := fun j : ℕ => K*r^j
  have hb : Summable b := (summable_geometric_of_lt_one hr.le hr1).mul_left K
  refine ⟨hm,∑' j, b j,δ,tsum_nonneg (fun _ => by unfold b; positivity),hd,hd1,fun p hpr => ?_⟩
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hp0 : (0:ℝ) < p := by linarith
  let t := fun j : ℕ => ‖a (p^j)‖^2 / (p:ℝ)^j
  have ht (j : ℕ) : t (j+1) ≤ b j / (p:ℝ)^δ := by
    have hu := hp (p^(j+1)) (pow_pos hpr.pos _)
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hp0.le, mul_comm (↑(j+1:ℕ):ℝ),
      Real.rpow_mul_natCast hp0.le] at hu
    refine hu.trans ?_
    rw [pow_succ _ j,div_mul_eq_div_div,show b j = K * r^j from rfl]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hd.le)
        |> fun he => by simpa only [one_div,r] using he) j) hK.le
  have hn (j : ℕ) : 0 ≤ t j := by unfold t; positivity
  have hs := hb.div_const ((p:ℝ)^δ)
  have ht' := Summable.of_nonneg_of_le (fun j => hn (j+1)) ht hs
  have hall : Summable t := (summable_nat_add_iff (f := t) 1).mp ht'
  change 1 ≤ ∑' j, t j ∧ ∑' j, t j ≤ _
  rw [hall.tsum_eq_zero_add,show t 0 = 1 by simp [t,h1]]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun j => hn (j+1)), add_le_add_right ((ht'.tsum_le_tsum ht hs).trans_eq (by rw [tsum_div_const])) _⟩

end MaassReduction.Rankin
