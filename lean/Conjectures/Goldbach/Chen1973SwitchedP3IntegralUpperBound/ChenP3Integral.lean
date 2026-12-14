import Mathlib

open Finset Set MeasureTheory
namespace ChenP3

noncomputable def g (u:ℝ) : ℝ := Real.log (2-3*u)/(u*(1-u))
noncomputable def I3 : ℝ := ∫ u in (1/10:ℝ)..(1/3), g u

theorem continuous_g : ContinuousOn g (Icc (1/10:ℝ) (1/3)) := by
  intro x hx
  have hxl := hx.1
  have hxr := hx.2
  have hp : 0 < 2-3*x := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < 1-x := by linarith
  unfold g
  fun_prop (disch := positivity)

theorem antitone_g : AntitoneOn g (Icc (1/10:ℝ) (1/3)) := by
  intro x hx y hy hxy
  have xl := hx.1
  have yr := hy.2
  have px : 0 < x := by linarith
  have qx : 0 < 1-x := by linarith
  have py : 0 < y := by linarith
  have qy : 0 < 1-y := by linarith
  have logle : Real.log (2-3*y) ≤ Real.log (2-3*x) :=
    Real.log_le_log (by linarith) (by linarith)
  have denom : x*(1-x) ≤ y*(1-y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0≤1-y-x)]
  unfold g
  exact (div_le_div_iff₀ (mul_pos py qy) (mul_pos px qx)).mpr
    (mul_le_mul logle denom (mul_pos px qx).le (Real.log_nonneg (by linarith)))

theorem I3_pos : 0 < I3 := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_g.intervalIntegrable_of_Icc (by norm_num))
  · intro x hx
    have hxl := hx.1; have hxr := hx.2
    exact div_pos (Real.log_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  · norm_num

private theorem shift_sum (F:ℕ→ℝ) (M:ℕ) :
    ∑ j∈Finset.Icc 1 M,F j = ∑ j∈range M,F (j+1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega : 1≤M+1),sum_range_succ,ih]

theorem I3_bounds (M:ℕ) (hM:1≤M) :
    let h : ℝ := ((1:ℝ)/3-1/10)/(M:ℝ)
    h*∑ j∈Finset.Icc 1 M,g (1/10+(j:ℝ)*h) ≤ I3 ∧
      I3 ≤ h*∑ j∈range M,g (1/10+(j:ℝ)*h) := by
  intro h
  let t (j:ℕ) := (1/10:ℝ)+j*h
  have mp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have hp : 0<h := div_pos (by norm_num) mp
  have mono : Monotone t := by intro i j hij; dsimp [t]; gcongr
  have first : t 0=1/10 := by simp [t]
  have last : t M=1/3 := by dsimp [t,h]; field_simp; ring
  have delta (k:ℕ) : t (k+1)-t k=h := by dsimp [t]; push_cast; ring
  have mem (k:ℕ) (hk:k≤M) : t k∈Set.Icc (1/10:ℝ) (1/3) :=
    ⟨first ▸ mono (Nat.zero_le k),last ▸ mono hk⟩
  have subset (k:ℕ) (hk:k<M) : Set.Icc (t k) (t (k+1)) ⊆ Set.Icc (1/10:ℝ) (1/3) :=
    Set.Icc_subset_Icc (mem k hk.le).1 (mem (k+1) hk).2
  have integr (k:ℕ) (hk:k<M) : IntervalIntegrable g volume (t k) (t (k+1)) :=
    (continuous_g.mono (subset k hk)).intervalIntegrable_of_Icc (mono (Nat.le_succ k))
  have partition :
      (∑ k∈range M, ∫ x in t k..t (k+1), g x) = I3 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals integr,first,last,I3]
  have bounds (k:ℕ) (hk:k<M) :
      h*g (t (k+1)) ≤ (∫ x in t k..t (k+1),g x) ∧
      (∫ x in t k..t (k+1),g x) ≤ h*g (t k) := by
    have le := mono (Nat.le_succ k)
    constructor
    · calc
        _ = ∫ _x in t k..t (k+1),g (t (k+1)) := by rw [intervalIntegral.integral_const,delta,smul_eq_mul]
        _ ≤ _ := intervalIntegral.integral_mono_on le intervalIntegrable_const (integr k hk)
          fun x hx => antitone_g (subset k hk hx) (mem (k+1) hk) hx.2
    · calc
        _ ≤ ∫ _x in t k..t (k+1),g (t k) := intervalIntegral.integral_mono_on le
          (integr k hk) intervalIntegrable_const fun x hx => antitone_g (mem k hk.le) (subset k hk hx) hx.1
        _ = _ := by rw [intervalIntegral.integral_const,delta,smul_eq_mul]
  change h*∑ j∈Finset.Icc 1 M,g (t j) ≤ I3 ∧ I3 ≤ h*∑ j∈range M,g (t j)
  rw [shift_sum,←partition,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i hi => (bounds i (mem_range.mp hi)).1,
    sum_le_sum fun i hi => (bounds i (mem_range.mp hi)).2⟩

end ChenP3
