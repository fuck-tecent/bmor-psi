import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileGram

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

abbrev RealL2 := Lp ℝ 2 (volume : Measure ℝ)

theorem memLp_translate {f : ℝ → ℝ} (hf : MemLp f 2) (t : ℝ) :
    MemLp (fun x ↦ f (x+t)) 2 := hf.comp_measurePreserving (measurePreserving_add_right volume t)

theorem integrable_pair_translate {f : ℝ → ℝ} (hf : MemLp f 2) (a b : ℝ) :
    Integrable (fun x ↦ f (x+a)*f (x+b)) :=
  (memLp_translate hf a).integrable_mul (memLp_translate hf b)

theorem integral_translate_pair (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x, f (x+a)*f (x+b)) = corrReal f (b-a) := by
  rw [corrReal,← integral_add_right_eq_self (fun x ↦ f x*f (x+(b-a))) a]
  congr 1
  funext x
  congr 2
  ring

theorem corr_neg (f : ℝ → ℝ) (t : ℝ) : corrReal f (-t) = corrReal f t := by
  rw [show -t = 0-t by ring,← integral_translate_pair]
  simp only [add_zero]
  unfold corrReal
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

theorem norm_sq_toLp_corr {f : ℝ → ℝ} (hf : MemLp f 2) :
    ‖hf.toLp f‖^2 = corrReal f 0 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, corrReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx,real_inner_self_eq_norm_sq,sq]

def shifts {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, w i*f (x+z i)

theorem corr_shifts {ι : Type*} (s : Finset ι) (w z : ι → ℝ) {f : ℝ → ℝ} (hf : MemLp f 2)
    (t : ℝ) : corrReal (shifts s w z f) t =
      ∑ i ∈ s, ∑ j ∈ s, (w i*w j) * corrReal f ((t+z j)-z i) := by
  unfold corrReal shifts
  simp_rw [add_assoc]
  rw [bilinear_integral s s w w (fun i x ↦ f (x+z i)) (fun j x ↦ f (x+(t+z j)))
    (fun i _ j _ ↦ integrable_pair_translate hf _ _)]
  simp_rw [integral_translate_pair]
  rfl

theorem memLp_step {f : ℝ → ℝ} (hf : MemLp f 2) (u : ℝ) : MemLp (stepDiff u f) 2 :=
  hf.sub (memLp_translate hf u)

theorem corr_step {f : ℝ → ℝ} (hf : MemLp f 2) (t v : ℝ) :
    corrReal (stepDiff v f) t = 2*corrReal f t - corrReal f (t+v)-corrReal f (t-v) := by
  let w : Bool → ℝ := fun b ↦ if b then -1 else 1
  let z : Bool → ℝ := fun b ↦ if b then v else 0
  have hstep : stepDiff v f = shifts Finset.univ w z f := by
    funext x
    simp [stepDiff,shifts,w,z,Fintype.sum_bool]
    ring
  rw [hstep,corr_shifts _ _ _ hf]
  simp [w,z,Fintype.sum_bool]
  ring

theorem corr_step_zero {f : ℝ → ℝ} (hf : MemLp f 2) (v : ℝ) :
    corrReal (stepDiff v f) 0 = 2*(corrReal f 0-corrReal f v) := by
  rw [corr_step hf]
  simp only [zero_add,zero_sub,corr_neg]
  ring

theorem corr_step_step {f : ℝ → ℝ} (hf : MemLp f 2) (s v : ℝ) :
    corrReal (stepDiff v (stepDiff s f)) 0 =
      4*corrReal f 0-4*(corrReal f v+corrReal f s)+
        2*(corrReal f (s-v)+corrReal f (s+v)) := by
  rw [corr_step_zero (memLp_step hf s),corr_step_zero hf,corr_step hf]
  rw [show v-s = -(s-v) by ring, corr_neg, add_comm v s]
  ring

end AquilaSpline
