import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.LatticeDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Geometry

open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

/-- A nonzero smoothed weight forces the input of the affine map
into a cube on the scale of the degree root of the norm cutoff. -/
theorem smWeight_support (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a t y : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
      (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
      ∀ {ψ : Arch K → ℂ} {N : ℕ}, 1 ≤ N →
      smWeight ψ (nrm a * N) (a*y + t) ≠ 0 →
      ht y ≤ C * H * (N:ℝ)^(1/(deg K:ℝ)) := by
  obtain ⟨D,hD,hs⟩ := shape_support K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨geoConst K ^ 2 * (geoConst K * D + 1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro a t y r H hr hH ha ht0 ψ N hN hw
  let R := (N:ℝ)^(1/(deg K:ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hRpow : R ^ deg K = (N:ℝ) := by
    unfold R
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hH0 := zero_lt_one.trans_le hH
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let x := a*y + t
  have hx : shape (emb x) ≠ 0 := by
    intro h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, h]; simp)
  have hn : nrm x ≤ nrm a * N := by
    by_contra! h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, tri_of_lt (Nat.mul_pos han hN) h]; simp)
  have he : ‖emb x‖ ≤ D * (H*r*R) := by
    rw [mul_comm D, ← div_le_iff₀ hD0]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    calc
      _ ≤ (nrm x:ℝ) := nrm_lower_of_le_emb (by positivity) fun v =>
        (div_le_iff₀ hD0).mpr (by rw [mul_comm]; exact hs _ hx v)
      _ ≤ (nrm a:ℝ) * N := by exact_mod_cast hn
      _ ≤ (H*r)^deg K * N := mul_le_mul_of_nonneg_right
        (nrm_upper_of_emb_le (by positivity) (fun v => (ha v).2)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow (H*r), hRpow]
  have hxy : ht (a*y) ≤ ht x + ht t := by
    simpa only [x,add_sub_cancel_right] using ht_sub_le x t
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ geoConst K^2 * ht (a*y) := ht_mul_inverse hr.le (fun v => (ha v).1)
    _ ≤ geoConst K^2 * (ht x + ht t) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
    _ ≤ geoConst K^2 * (geoConst K * (D * (H*r*R)) + H*r*R) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
      · exact (ht_le_norm_emb x).trans (mul_le_mul_of_nonneg_left he hg0.le)
      · exact ht0.trans (le_mul_of_one_le_right (by positivity) hR)
    _ = _ := by unfold R; ring

end CMGoldNine
end
