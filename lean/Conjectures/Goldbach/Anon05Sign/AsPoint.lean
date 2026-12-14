import Conjectures.Goldbach.Anon05Sign.AsScale
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


lemma step_size {r : ℝ} (hr : 40 ≤ r) {a : ℕ} (ha : (a:ℝ) ≤ r^18) {k : G}
    (hk : ‖ι k‖ ≤ 2*r^1998) : ‖ι k‖*(a:ℝ)^2 ≤ r^2035 := by
  have hr0 : 0 ≤ r := by linarith
  calc
    _ ≤ (2*r^1998)*(r^18)^2 :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
    _ = 2*r^2034 := by ring
    _ ≤ r*r^2034 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

set_option maxRecDepth 20000 in
lemma Regime.point {r : ℝ} {m : ℤ} {t : ℝ} (h : Regime r (freq m t))
    {q : G} {χ : Fn} (hχ : Twist q χ m)
    {a : ℕ} (ha : r^17 ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ r^18)
    {k : G} (hq : q ∣ k) (hk : r^1998 ≤ ‖ι k‖) (hk' : ‖ι k‖ ≤ 2*r^1998)
    {z : G} (hz : r^2047 ≤ ‖ι z‖) (hz' : ‖ι z‖ ≤ r^2048) :
    ‖∑ p ∈ axes a ×ˢ axes a, wave χ m t (doubleAxis k p + z)‖ ≤
      ((axes a ×ˢ axes a).card : ℝ) * exp (-√(log r)) := by
  refine double_bound k z a (wave χ m t) _ ?_
  intro u v huv hg p hp
  have he : ‖ι u‖ = ‖ι k‖ ∧ ‖ι v‖ = ‖ι k‖ ∧ q ∣ u := by
    rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,perp_norm _,hq⟩
    · exact ⟨perp_norm _,rfl,dvd_mul_of_dvd_left hq _⟩
  have hu := step_size h.big ha' hk'
  have hd : ‖ι (offset v p)‖ ≤ r^2035 :=
    (offset_norm v hp).trans (he.2.1.symm ▸ hu)
  have hk₁ : r^1998 ≤ ‖ι u‖ := hk.trans_eq he.1.symm
  have hk₂ : ‖ι u‖ ≤ 2*r^1998 := he.1.le.trans hk'
  obtain ⟨h1,h2,h3,h4⟩ := scaled_near h.big hz hz' hd hk₁ hk₂
  have hr : 0 < r := by linarith [h.big]
  have hn : u ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at hk₁
    exact (pow_pos hr _).not_ge hk₁
  have hn' : offset v p + z ≠ 0 := by
    intro he
    rw [he,map_zero,norm_zero] at h2
    exact (pow_pos hr _).not_gt h2
  exact single_shift hχ t hn' hn he.2.2 ((step_size h.big ha' hk₂).trans_lt h2)
    (h.local_bound ha ha' h3 h4 (perturbed hg h1))

lemma choose_axis {q : G} (hq : q ≠ 0) {R : ℝ} (hr : 1 ≤ R) (he : ‖ι q‖ ≤ R) :
    ∃ k : G, q ∣ k ∧ R ≤ ‖ι k‖ ∧ ‖ι k‖ ≤ 2*R := by
  have hn := norm_pos_iff.mpr (map_nz hq)
  let b := ⌈R / ‖ι q‖⌉₊
  refine ⟨(b:G)*q, dvd_mul_left _ _, ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  refine ⟨(div_le_iff₀ hn).mp (Nat.le_ceil _),?_⟩
  have hm : (b:ℝ) < R/‖ι q‖ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh := (lt_div_iff₀ hn).mp (sub_lt_iff_lt_add.mpr hm)
  linarith

end As05
