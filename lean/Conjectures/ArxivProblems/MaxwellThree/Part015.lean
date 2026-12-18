import Conjectures.ArxivProblems.MaxwellThree.Part014

section

noncomputable section

namespace MaxwellCausticExtremum.Chart

open Equilateral

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def baseHeight := Real.sqrt 3/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def embed (p : Plane) : Plane := ((3*p.1+p.2)/4,Real.sqrt 3*(p.1-p.2)/4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem hsqrt : Real.sqrt 3^2=3 := Real.sq_sqrt (by norm_num)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem height_ne : baseHeight ≠ 0 := by unfold baseHeight; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem onWeights (p : Plane) :
    coordinates (1/2) baseHeight (embed p).1 (embed p).2 = weights p.1 p.2 := by
  funext i
  fin_cases i <;> dsimp [coordinates,weights,embed,baseHeight] <;>
    field_simp [show Real.sqrt 3 ≠ 0 by positivity] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem onRadii (p : Plane) :
    radii (1/2) baseHeight (embed p).1 (embed p).2 =
      ![radius p.1 p.2/4,left p.1 p.2/4,right p.1 p.2/4] := by
  funext i
  fin_cases i <;> dsimp [radii,radius,left,right,embed,baseHeight] <;>
    ring_nf <;> rw [hsqrt] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def baseCovector : Triple := ![0,-1,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def chamberSigns (c : Fin 4) : Triple := ![![1,1,1],![-1,1,1],![1,-1,1],![1,1,-1]] c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem signed_chamber (c : Fin 4) (p : Plane) :
    (∀ i, 0 < chamberSigns c i*coordinates (1/2) baseHeight (embed p).1 (embed p).2 i) ↔
      chamber c p.1 p.2 := by
  rw [onWeights]
  fin_cases c <;> simp [chamberSigns,weights,chamber,Fin.forall_fin_succ] <;> grind

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem embed_surj : Function.Surjective embed := by
  rintro ⟨x,y⟩
  refine ⟨(x+y/Real.sqrt 3,x-3*y/Real.sqrt 3),?_⟩
  apply Prod.ext <;> dsimp [embed] <;> field_simp [show Real.sqrt 3 ≠ 0 by positivity] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem slope_base (p w : Plane)
    (hp : p.1+p.2 ≠ 0) (hm : p.1-p.2 ≠ 0)
    (hU : left p.1 p.2 ≠ 0) (hW : right p.1 p.2 ≠ 0) :
    let n := normalEquations (1/2) baseHeight baseCovector (embed p)
    (embed w).1*n.1+(embed w).2*n.2=fderiv ℝ outerLog p w := by
  dsimp only
  rw [normalEquations_apply,outerLog_fderiv p.1 p.2 w hp hm hU hW]
  simp only [Fin.sum_univ_three,logVelocity,onWeights,onRadii]
  dsimp [baseCovector,weights,coordVelocity,dx,dy,embed,baseHeight]
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hp,hm,hU,hW,hroot]
  ring_nf
  simp only [hsqrt]
  ring

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem base_normal_fiber (c : Fin 4) :
    {z : Plane | (∀ i, 0 < chamberSigns c i*coordinates (1/2) baseHeight z.1 z.2 i) ∧
        normalEquations (1/2) baseHeight baseCovector z=0} = {embed (basePoint c)} := by
  ext z
  obtain ⟨p,rfl⟩ := embed_surj z
  change (_ ∧ _) ↔ embed p=embed (basePoint c)
  rw [signed_chamber]
  have inv : Function.Injective embed := by
    intro p q eq
    have X := congrArg Prod.fst eq
    have Y := congrArg Prod.snd eq
    dsimp [embed] at X Y
    have eq' : p.1-p.2=q.1-q.2 := by
      apply mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity)
      linarith
    apply Prod.ext <;> linarith
  rw [inv.eq_iff,← angular_fiber c p.1 p.2]
  apply and_congr_right
  intro hc
  have nz : 1-p.1 ≠ 0 ∧ p.1+p.2 ≠ 0 ∧ p.1-p.2 ≠ 0 := by
    fin_cases c <;> simp [chamber] at hc <;> grind
  have hl i := right_ne_zero_of_mul (((signed_chamber _ _).mpr hc) i).ne'
  have pos i := radii_pos_of_chamber (1/2) baseHeight (embed p) height_ne hl i
  simp only [onRadii] at pos
  have hr : radius p.1 p.2 ≠ 0 := by have := pos 0; dsimp at this; linarith
  have hU : left p.1 p.2 ≠ 0 := by have := pos 1; dsimp at this; linarith
  have hW : right p.1 p.2 ≠ 0 := by have := pos 2; dsimp at this; linarith
  rw [← outerLog_critical_iff p.1 p.2 nz.2.1 nz.2.2 hr hU hW]
  let n := normalEquations (1/2) baseHeight baseCovector (embed p)
  have e := fun w => slope_base p w nz.2.1 nz.2.2 hU hW
  constructor
  · intro hn
    apply ContinuousLinearMap.ext
    intro w
    have ew := (e w).symm
    rw [hn] at ew
    simpa using ew
  · intro D
    obtain ⟨u,hu⟩ := embed_surj (1,0)
    obtain ⟨v,hv⟩ := embed_surj (0,1)
    apply Prod.ext
    · simpa [D,hu] using e u
    · simpa [D,hv] using e v

end MaxwellCausticExtremum.Chart

end
end
