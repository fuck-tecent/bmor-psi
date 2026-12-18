import Conjectures.Goldbach.GmxRoughFifthMass.BoxCore

/-! The compactly supported ramp. Smoothing radii are selected simultaneously
for the finite set of samples by continuity. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Ramp
open Real Filter Topology

def body (L u : ℝ) := (33/25:ℝ) * (exp (1/5*(u-L)) - exp (61/5*(u-L)))
def cut (u : ℝ) := min (6*u-2) 1
def raw (L u : ℝ) := if u ∈ Set.Icc (1/3:ℝ) L then cut u * body L u else 0

lemma body_eq (L u : ℝ) : body L u = W (exp (u-L)) := by
  rw [W_sub _ (exp_pos _).le,rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp]
  unfold body
  rw [mul_comm (1/5:ℝ),mul_comm (61/5:ℝ)]

theorem good (L : ℝ) : Box.Good (1/3) L (raw L) where
  meas := by
    have h : Continuous (fun x => cut x * body L x) := by unfold cut body; fun_prop
    exact Measurable.ite measurableSet_Icc h.measurable measurable_const
  nn := by
    intro x
    rw [raw]
    split
    · rename_i hx
      rw [body_eq]
      exact mul_nonneg (le_min (by linarith [hx.1]) zero_le_one)
        (W_nonneg ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr hx.2)⟩)
    · exact le_rfl
  bd := by
    intro x
    rw [raw]
    split
    · rename_i hx
      rw [body_eq]
      have ht : exp (x-L) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨(exp_pos _).le,exp_le_one_iff.mpr (sub_nonpos.mpr hx.2)⟩
      exact (mul_le_of_le_one_left (W_nonneg ht) (min_le_right _ _)).trans (W_le ht)
    · norm_num
  low := by
    intro x h
    exact ite_eq_right (fun hx => h.not_ge hx.1)
  high := by
    intro x h
    rw [raw]
    split
    · rename_i hx
      rw [h.antisymm hx.2]
      simp [body]
    · rfl

theorem radius {n : ℕ} (hn : 442414 < n) :
    ∃ δ : ℝ, 0 < δ ∧ 3*δ ≤ 1/12 ∧ (n:ℝ)*(3*δ) ≤ 1 ∧
      ∀ b : ℕ, 2 ≤ b → b < n → ∀ v : ℝ, 0 ≤ v → v ≤ 3*δ →
        |raw (log n) (log b+v) - W ((b:ℝ)/n)| ≤ 1/(n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : ∀ᶠ v : ℝ in 𝓝 0, ∀ b ∈ Finset.Ico 2 n,
      |raw (log n) (log b+v) - W ((b:ℝ)/n)| ≤ 1/(n:ℝ)^2 := by
    rw [eventually_all_finset]
    intro b hb
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hb
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hl
    have hb0 : (0:ℝ) < b := by linarith
    have hl' : 1/2 < log b := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2) hb']
    have hu' : log b < log n := Real.log_lt_log hb0 (by exact_mod_cast hu)
    have hcont : Continuous (fun v : ℝ => body (log n) (log b+v)) := by unfold body; fun_prop
    have hval : body (log n) (log b + 0) = W ((b:ℝ)/n) := by
      rw [add_zero,body_eq,exp_sub,exp_log hb0,exp_log hn']
    have hnear := hcont.continuousAt.eventually
      (Metric.ball_mem_nhds (body (log n) (log b+0)) (by positivity : (0:ℝ) < 1/(n:ℝ)^2))
    filter_upwards [hnear,lt_mem_nhds (by linarith : 1/2-log b < 0),
      gt_mem_nhds (by linarith : 0 < log n-log b)] with v hv h1 h2
    change 1/2-log b < v at h1
    change v < log n-log b at h2
    have hmem : log b + v ∈ Set.Icc (1/3:ℝ) (log n) := ⟨by linarith,by linarith⟩
    rw [raw,ite_eq_left hmem,cut,min_eq_right (by linarith),one_mul]
    rw [Real.dist_eq,hval] at hv
    exact hv.le
  obtain ⟨ε,hε,hsub⟩ := Metric.eventually_nhds_iff.mp he
  let δ : ℝ := min (ε/6) (min (1/36) (1/(3*n)))
  have h1 : δ ≤ ε/6 := min_le_left _ _
  have h2 : δ ≤ 1/36 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : δ ≤ 1/(3*n) := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3
  refine ⟨δ,by unfold δ; positivity,by linarith,by linarith,?_⟩
  intro b hb hu v hv hw
  refine hsub ?_ b (Finset.mem_Ico.mpr ⟨hb,hu⟩)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hv]
  linarith

end Conjectures.Goldbach.GmxRoughFifthMass.Ramp
