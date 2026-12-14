import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SingularBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

theorem parity_frequency (f : 𝓞 K →+* ZMod 2) (z : 𝓞 K) (hz : f z = 1) :
    ∃ t : Fr K, t ≠ 0 ∧ 0 < addOrderOf t ∧ ram t = -1 ∧ wave t (-z) = -1 := by
  let t : Fr K := ZMod.toAddCircle.comp f.toAddMonoidHom
  have htwo : (2 : ℕ) • t = 0 := by
    ext x
    change (2 : ℕ) • ZMod.toAddCircle (f x) = 0
    rw [← map_nsmul, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      zero_mul, map_zero]
  have hw (x : 𝓞 K) (hx : f x = 1) : wave t x = -1 := by
    have hn : wave t x ≠ 1 := by
      rw [Ne, wave_eq_one_iff]
      change ZMod.toAddCircle (f x) ≠ 0
      simp [hx]
    have he : wave t x ^ 2 = 1 := by
      rw [sq, ← wave_add_left, ← two_nsmul, htwo, wave_zero_left]
    exact (sq_eq_one_iff.mp he).resolve_left hn
  have htn : t ≠ 0 := by
    intro ht
    have h := hw z hz
    rw [ht, wave_zero_left] at h
    norm_num at h
  have ho : addOrderOf t = 2 := addOrderOf_eq_prime htwo htn
  refine ⟨t, htn, by rw [ho]; decide, ?_, hw (-z) (by rw [map_neg,hz]; decide)⟩
  let _ := fintypeQMod (show ((2:ℕ) : 𝓞 K) ≠ 0 by norm_num)
  have hu (u : (QMod ((2:ℕ) : 𝓞 K))ˣ) : liftWave t 2 u = -1 := by
    obtain ⟨x,hx⟩ := qModMk_surjective _ u.val
    rw [← hx, liftWave_mk htwo]
    apply hw
    have hu' : IsUnit (qModMk ((2:ℕ) : 𝓞 K) x) := hx.symm ▸ u.isUnit
    obtain ⟨a,b,h⟩ := isUnit_qModMk_iff.mp hu'
    have hv := congrArg f h
    rw [map_add, map_mul, map_mul, map_natCast, map_one,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, mul_zero, add_zero] at hv
    exact (show ∀ i j : ZMod 2, i * j = 1 → j = 1 by decide) _ _ hv
  rw [ram_eq t ho]
  simp only [hu, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_neg, mul_one, neg_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end CMGold
end
