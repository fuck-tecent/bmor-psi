import Mathlib
namespace HardCap
theorem fixed_kernel_exponents {n a p : ℝ} (hn : 0<n) (ha : 0<a) (han : a<n)
    (hpa : 1+a/n<p) (hp2 : p<2) :
    ∃ r s t v : ℝ, 1<r ∧ 1<s ∧ 1<t ∧ 1<v ∧
      1/t+1/r=1 ∧ 1/v+1/s=1 ∧ (n-a)*t<n ∧ n<(n-a)*v ∧ 2≤p*r ∧ 2≤p*s := by
  have hp1 : 1 < p := by linarith [div_pos ha hn]
  have hp : 0<p := by linarith
  have hanp : 2*a<n*p := by
    have hh : a < (p-1)*n := (div_lt_iff₀ hn).1 (by linarith)
    nlinarith
  let r := 2+n/a
  have hr : 2<r := by dsimp [r]; linarith [div_pos hn ha]
  have hr1 : 0<r-1 := by linarith
  have hr0 : 0<r := by linarith
  have har : n<a*r := by dsimp [r]; field_simp [ha.ne']; nlinarith
  have h2p : 0<2-p := by linarith
  refine ⟨r,2/p,r/(r-1),2/(2-p),by linarith,(lt_div_iff₀ hp).2 (by linarith),
    (lt_div_iff₀ hr1).2 (by linarith),(lt_div_iff₀ h2p).2 (by linarith),?_,?_,?_,?_,?_,?_⟩
  · field_simp [hr1.ne',hr0.ne']; ring
  · field_simp [hp.ne',h2p.ne']; ring
  · rw [← mul_div_assoc,div_lt_iff₀ hr1]; nlinarith
  · rw [← mul_div_assoc,lt_div_iff₀ h2p]; nlinarith
  · nlinarith [mul_pos (sub_pos.mpr hp1) hr0]
  · rw [mul_div_cancel₀ _ hp.ne']
end HardCap
