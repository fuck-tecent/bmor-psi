import Mathlib
open Filter
open scoped Topology
namespace HardCap
theorem finite_balance {n a p q A B D : ℝ} (hq : 0 < q) (hp : 0 < p)
    (hgap : 2*n*p < (n+a)*q)
    (hE : D = A+B) (hP : n*(A/2+B/q)=(n+a)*D/(2*p)) :
    B = (n*(p-1)-a)/(n+a-2*n*p/q)*A := by
  have hn : n+a-2*n*p/q ≠ 0 := by
    have hh := (div_lt_iff₀ hq).2 hgap
    linarith
  field_simp [hq.ne',hp.ne'] at hP
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  field_simp [hq.ne']
  rw [hE] at hP
  linear_combination -hP
theorem balance_limit {n a p : ℝ} (hna : 0 < n+a) {q A B : ℕ → ℝ} {v : ℝ}
    (hq : Tendsto q atTop atTop) (hA : Tendsto A atTop (𝓝 v))
    (h : ∀ j, B j = (n*(p-1)-a)/(n+a-2*n*p/q j)*A j) :
    Tendsto B atTop (𝓝 ((n*(p-1)-a)/(n+a)*v)) := by
  have hz : Tendsto (fun j => 2*n*p/q j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq
  simp_rw [funext h]
  convert ((tendsto_const_nhds (x := n*(p-1)-a)).div
    ((tendsto_const_nhds (x := n+a)).sub hz) (by simpa using hna.ne')).mul hA using 1 <;> simp
end HardCap
