import Conjectures.Tfc.Route256.LimitRestoration
namespace GroundTilt
open Filter
open scoped Topology
theorem scalar_variation {g A B I : ℝ} (hg : 0 < g)
    (C D : ℝ → ℝ) (hC : C 1 = 4*g) (hD : D 1 = 9*g)
    (dc : HasDerivAt C (2*A+2*B) 1) (dd : HasDerivAt D (6*I) 1)
    (h : ∀ᶠ t in 𝓝 1, g ≤ C t / 4 * (9*C t / (4*D t))^3) : A+B=I := by
  have hdpos : ∀ᶠ t in 𝓝 1, 0 < D t := dd.continuousAt.eventually (lt_mem_nhds (by rw [hD]; positivity))
  let F (t : ℝ) := 729*(C t)^4 - 256*g*(D t)^3
  have hFmin : IsLocalMin F 1 := by
    filter_upwards [h,hdpos] with t ht hd
    have hz : F 1 = 0 := by dsimp [F]; rw [hC,hD]; ring
    change F 1 ≤ F t
    rw [hz]
    dsimp [F]
    rw [div_pow] at ht
    field_simp at ht
    nlinarith
  have dF := ((dc.pow 4).const_mul 729).sub ((dd.pow 3).const_mul (256*g))
  have z := hFmin.hasDerivAt_eq_zero dF
  rw [hC,hD] at z
  have hz : 373248*g^3*(A+B-I)=0 := by norm_num at z; linarith only [z]
  have hfac : 373248*g^3 ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp hz).resolve_left hfac]
end GroundTilt
