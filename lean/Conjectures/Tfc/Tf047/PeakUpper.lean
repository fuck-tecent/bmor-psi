import Conjectures.Tfc.Tf047.BallPoint
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem State.peakUpper (a : State s C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ x : Space N,
      C i*g (2/p) (s.n i) (s.θ i) (a.ρ i x) ≤
       (∫ y, cutoffKernel N (s.α i) 1 y)*a.ρ i 0 + rieszConstant N (s.α i)*B := by
  have hN : 1 ≤ N := by have := s.hN; omega
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let d := (N:ℝ)/4
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < (N:ℝ) := by unfold d; linarith
  let k := rawFarKernel N d
  have hmem : MemLp k 2 volume := by
    have h := rawFarKernel_memLp hN hd hd' two_pos (by unfold d; linarith)
    norm_num at h
    exact h
  have hk : Integrable (fun z => k z ^ 2) volume := hmem.integrable_sq
  refine ⟨(∫ z, k z^2)+1,add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ => sq_nonneg _) zero_lt_one,?_⟩
  filter_upwards [s.ta.eventually (eventually_lt_nhds hd)] with i hi x
  have ha := s.ha i
  have han := hi.trans hd'
  have hc := rieszConstant_pos ha han
  have hq : 2*p ≤ s.q i := s.hq.le.trans (s.hq' i)
  obtain ⟨hρ,_,hm⟩ := ground_normalized_density_data (a.ground i) hq
  have hiρ : MemLp (a.ρ i) 2 volume := by rw [a.norm]; exact hρ
  have hsq := hiρ.integrable_sq
  have hm' : (∫ y, a.ρ i y ^ 2) ≤ 1 := by
    rw [a.norm]
    simp only [massL2,sq_abs] at hm
    exact hm
  have hcut : Integrable (cutoffKernel N (s.α i) 1) volume := cutoffKernel_integrable hN ha han
  have hcut' := hcut.comp_sub_left x
  have hk' := hk.comp_sub_left x
  rw [← a.eq]
  refine le_trans (integral_mono (a.row i x)
    ((hcut'.mul_const (a.ρ i 0)).add ((show Integrable (fun y => k (x-y)^2 + a.ρ i y^2) volume from hk'.add hsq).const_mul (rieszConstant N (s.α i)))) ?_) ?_
  · intro y
    simp only [Pi.add_apply]
    have hy := a.pos i y
    by_cases h : x-y ∈ Metric.ball (0:Space N) 1
    · rw [cutoffKernel,indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_left (a.anti i 0 y (by simp))
        (rieszKernel_nonneg ha han _)).trans (le_add_of_nonneg_right (by positivity))
    have hj := farKernel_le_fixed_raw hd hd' ha hi.le (x-y)
    rw [rieszFarKernel,indicator_of_mem (mem_compl h),
      abs_of_nonneg (rieszKernel_nonneg ha han _)] at hj
    refine le_add_of_nonneg_of_le (mul_nonneg (cutoffKernel_nonneg ha han _) (a.pos i 0).le) ?_
    refine (mul_le_mul_of_nonneg_right hj hy.le).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    change |k (x-y)| * a.ρ i y ≤ k (x-y)^2 + a.ρ i y^2
    nlinarith [sq_nonneg (|k (x-y)| - a.ρ i y),sq_abs (k (x-y))]
  · simp only [Pi.add_apply]
    rw [integral_add (hcut'.mul_const (a.ρ i 0))
      ((show Integrable (fun y => k (x-y)^2 + a.ρ i y^2) volume from hk'.add hsq).const_mul (rieszConstant N (s.α i))),integral_const_mul,integral_mul_const,
      integral_add hk' hsq]
    rw [integral_sub_left_eq_self (cutoffKernel N (s.α i) 1) volume x,
      integral_sub_left_eq_self (fun z => k z^2) volume x]
    gcongr
end TF47
