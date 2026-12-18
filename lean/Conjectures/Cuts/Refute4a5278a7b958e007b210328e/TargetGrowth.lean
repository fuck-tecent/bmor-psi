import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit

open MeasureTheory Set Filter
noncomputable section
namespace Shift18

private theorem projection_le (S : Finset ℕ) (u : ℕ → ℝ → ℂ) (D : ℝ)
    (hi : ∀ j ∈ S, IntegrableOn (u j) seg)
    (hl : ∀ j ∈ S, D ≤ ‖∫ σ in seg, e (4*σ) * u j σ‖) :
    (S.card:ℝ)*D ≤ ∫ σ in seg, ∑ j ∈ S, ‖u j σ‖ := by
  rw [integral_finsetSum S (f := fun j σ => ‖u j σ‖)
    (fun j hj => (hi j hj).norm), ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  refine (hl j hj).trans ?_
  have he := norm_integral_le_integral_norm (μ := volume.restrict seg)
    (fun σ => e (4*σ) * u j σ)
  simpa only [norm_mul,e_norm,one_mul] using he

theorem projection_cap (S : Finset ℕ) (u : ℕ → ℝ → ℂ) (D B : ℝ)
    (hd : 0 < D) (hb : 0 ≤ B) (hi : ∀ j ∈ S, IntegrableOn (u j) seg)
    (hl : ∀ j ∈ S, D ≤ ‖∫ σ in seg, e (4*σ) * u j σ‖)
    (hc : ∀ σ ∈ seg, (∑ j ∈ S, ‖u j σ‖^2) ≤ 10*B) :
    (S.card:ℝ)*D^2 ≤ 600*B := by
  let W := 40*B+(S.card:ℝ)*(D^2/16)
  have hw : 0 ≤ W := by unfold W; positivity
  have hW : IntegrableOn (fun _ : ℝ => W) seg :=
    integrableOn_const (μ := volume) (s := seg) (by unfold seg; exact isCompact_Icc.measure_lt_top.ne)
  have hv : IntegrableOn (fun σ => ∑ j ∈ S, ‖u j σ‖) seg :=
    integrable_finsetSum S (fun j hj => (hi j hj).norm)
  have hf : (S.card:ℝ)*D^2 ≤ 7*W := by
    calc
      _ = D*((S.card:ℝ)*D) := by ring
      _ ≤ D*(∫ σ in seg, ∑ j ∈ S, ‖u j σ‖) :=
        mul_le_mul_of_nonneg_left (projection_le S u D hi hl) hd.le
      _ = ∫ σ in seg, D*(∑ j ∈ S, ‖u j σ‖) := (integral_const_mul D _).symm
      _ ≤ ∫ _ in seg, W := by
        refine integral_mono_ae (hv.const_mul D) hW ?_
        filter_upwards [ae_restrict_mem (show MeasurableSet seg from measurableSet_Icc)] with σ hσ
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ j ∈ S, (4*‖u j σ‖^2 + D^2/16) := by
            apply Finset.sum_le_sum
            intro j _
            nlinarith [sq_nonneg (2*‖u j σ‖-D/4)]
          _ ≤ W := by
            rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
            unfold W
            linarith [hc σ hσ]
      _ ≤ 7*W := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, ← Measure.real,
          seg,Real.volume_real_Icc,smul_eq_mul,sub_zero,max_eq_left (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hw
  unfold W at hf
  linarith

theorem unbounded_cost {C d : ℝ} (_hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ K : ℕ in atTop, 0 < Real.log K ∧ ∀ s : ℝ, (K:ℝ) ≤ s*(q K)^96 →
      600*(C*K*Real.log K) < s*(d*Real.log K)^2 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto q atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hlog
  have h4 := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hq
  filter_upwards [hlog.eventually (eventually_gt_atTop 0),
    h4.eventually (eventually_gt_atTop (600*C/d^2)),eventually_gt_atTop 0] with K hk h4k hk'
  change 0 < Real.log K at hk
  change 600*C/d^2 < (q K)^4 at h4k
  refine ⟨hk,?_⟩
  intro s hs
  have hq100 : q K^96*q K^4 = Real.log K := by
    rw [← pow_add, q, ← Real.rpow_mul_natCast hk.le]
    norm_num
  calc
    _ = (600*C)*((K:ℝ)*Real.log K) := by ring
    _ < ((q K)^4*d^2)*((K:ℝ)*Real.log K) := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (by positivity : 0 < d^2)).mp h4k) (by positivity)
    _ ≤ ((q K)^4*d^2)*((s*(q K)^96)*Real.log K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hk.le) (by positivity)
    _ = s*d^2*Real.log K*(q K^96*q K^4) := by ring
    _ = s*(d*Real.log K)^2 := by rw [hq100]; ring

end Shift18
