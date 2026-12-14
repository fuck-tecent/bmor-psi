import Conjectures.Tfc.Tf022Part01.MomentBalance
namespace HardCap
theorem bound_mass_energy {n a p q A B D e : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hB : 0 ≤ B)
    (hP : n*(A/2+B/q)=(n+a)*D/(2*p))
    (hE : A/2+B/q-D/(2*p) ≤ e) :
    A ≤ 2*(n+a)/a*e := by
  have hcost : a*(A/2+B/q) ≤ (n+a)*e := by
    have h := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n+a)
    rw [mul_sub,mul_div_assoc',← hP] at h
    linarith
  have : 0 ≤ a*(B/q) := mul_nonneg ha.le (div_nonneg hB hq.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith
end HardCap
