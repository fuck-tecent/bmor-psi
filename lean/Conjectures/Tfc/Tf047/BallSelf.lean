import Conjectures.Tfc.Tf047.Data
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf000.RestorationConsumer
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47

theorem ball_self {N : ℕ} (hN : 2 ≤ N) {α r : ℕ → ℝ} (ha : ∀ i, 0<α i)
    (ta : Tendsto α atTop (𝓝 0)) (hr : ∀ i,0<r i) {A : ℝ}
    (hA : Tendsto (fun i => r i^α i) atTop (𝓝 A)) (x : ℕ → Space N) :
    Tendsto (fun i => (∫ z : Space N × Space N, rieszKernel N (α i) (z.1-z.2) *
      (Metric.ball (x i) (r i)).indicator (fun _ => (1:ℝ)) z.1 *
      (Metric.ball (x i) (r i)).indicator (fun _ => (1:ℝ)) z.2 ∂volume.prod volume) /
      volume.real (Metric.ball (x i) (r i))) atTop (𝓝 A) := by
  have h1 : 1 ≤ N := by omega
  have hn : 0 < (N:ℝ) := by exact_mod_cast h1
  have ht := (ballTrial_interaction_tendsto h1 (p:=2) (q:=4) (by norm_num)
    (by norm_num)).comp (tendsto_nhdsWithin_iff.mpr ⟨ta,Eventually.of_forall ha⟩)
  have hu := unitRadius_pos N
  have hl := (hA.div ((tendsto_const_nhds (x := unitRadius N)).rpow ta (Or.inl hu.ne'))
    (by simp)).mul ht
  simp only [Real.rpow_zero,div_one,mul_one,Function.comp_def] at hl
  apply hl.congr'
  filter_upwards [ta.eventually (gt_mem_nhds hn)] with i hi
  let t := r i / unitRadius N
  have hp := div_pos (hr i) hu
  let P : Parameters := ⟨N,α i,2,4⟩
  have hP : P.IsAdmissible := by
    refine ⟨h1,ha i,hi,?_,?_⟩
    · change ((N:ℝ)+α i)/N < 2
      exact (div_lt_iff₀ hn).mpr (by linarith)
    · change 2*(N:ℝ)*2/(N+α i) < 4
      exact (div_lt_iff₀ (add_pos hn (ha i))).mpr (by linarith [ha i])
  let B := Metric.ball (x i) (r i)
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : f = TfcTf000.translate (x i) (dilate t (ballTrial N)) := by
    funext z
    have he : t⁻¹ • (z-x i) ∈ Metric.ball 0 (unitRadius N) ↔ z ∈ B := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr hp),inv_mul_lt_iff₀ hp,div_mul_cancel₀ _ hu.ne']
      simp [B,Metric.mem_ball,dist_eq_norm]
    by_cases h : z ∈ B
    · exact (indicator_of_mem h _).trans (indicator_of_mem (he.mpr h) (fun _ => (1:ℝ))).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt he.mp h) (fun _ => (1:ℝ))).symm
  have hm : volume.real B = t^N := by
    have e : massL2 (N:=N) f = volume.real B := by
      have eq : (fun z => |f z|^2) = f := by
        funext z
        by_cases h : z ∈ B <;> simp [f,h]
      rw [massL2,eq]
      exact integral_indicator_one (measurableSet_ball)
    rw [← e,hf,massL2_translate,massL2_dilate _ hp,ballTrial_massL2 h1,mul_one]
  have had : AdmissibleFunction P f := by
    rw [hf]
    exact (admissibleFunction_translate_iff _ _).mpr ((ballTrial_admissible P).dilate hp)
  have he : absPow (N:=N) 2 f = f := by
    funext z
    by_cases h : z ∈ B <;> simp [absPow,f,h]
  have heq := had.interaction_eq_coulomb hP
  change interaction P f = ∫ z : Space N × Space N, absPow 2 f z.1 *
    (rieszKernel N (α i) (z.1-z.2)*absPow 2 f z.2) ∂volume.prod volume at heq
  rw [he] at heq
  rw [hf,interaction_translate P (x i) (dilate t (ballTrial N)),interaction_dilate P (ballTrial N) hp,← hf] at heq
  change _ = (∫ z : Space N × Space N, rieszKernel N (α i) (z.1-z.2)*f z.1*f z.2
    ∂volume.prod volume) / volume.real B
  simp_rw [mul_comm (rieszKernel N (α i) _),mul_assoc]
  rw [← heq,hm,Pi.div_apply,← Real.div_rpow (hr i).le hu.le]
  change t^(α i) * interaction P (ballTrial N) = t^((N:ℝ)+α i)*interaction P (ballTrial N)/t^N
  rw [Real.rpow_add hp,Real.rpow_natCast]
  have ht0 : 0 < t := hp
  field_simp
  ring
end TF47
