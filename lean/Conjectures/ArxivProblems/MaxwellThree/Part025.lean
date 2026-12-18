import Conjectures.ArxivProblems.MaxwellThree.Part024

section

noncomputable section
open Set Filter Topology
namespace MaxwellCausticExtremum.Chart.Cusp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem det_zero (s h : ℝ) (w : State) (hh : h ≠ 0)
    (hl : ∀ i, coordinates s h w.1.1 w.1.2 i ≠ 0) (eq : equations s h w=0) :
    detH s h w.1.1 w.1.2=0 := by
  let l := coordinates s h w.1.1 w.1.2
  let p := MaxwellCusp.Spatial.siteDx s w.1.1
  let q := MaxwellCusp.Spatial.siteDy h w.1.2
  let r := radiusAt s h w.1
  let x := X s h w
  let y := Y s h w
  let a := w.2.1
  let k := w.2.2
  have norm : a^2+k^2=1 := sub_eq_zero.mp (congrArg (fun z : State => z.1.1) eq)
  have xx : ∑ i, l i*x i^2=1/3 := sub_eq_zero.mp (congrArg (fun z : State => z.1.2) eq)
  have xy : ∑ i, l i*x i*y i=0 := congrArg (fun z : State => z.2.1) eq
  have P i : p i= -dx s w.1.1 i := by fin_cases i <;> dsimp [dx,p,MaxwellCusp.Spatial.siteDx] <;> ring
  have Q i : q i= -dy h w.1.2 i := by fin_cases i <;> dsimp [dy,q,MaxwellCusp.Spatial.siteDy] <;> ring
  have hr i := radii_pos_of_chamber s h w.1 hh hl i
  have nr i : r i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have rad i : r i^2=p i^2+q i^2 := (Real.sq_sqrt (hr i).le).trans (by rw [P,Q,radii_eq]; ring)
  have rx i : MaxwellCusp.Spatial.rot p q a k i=r i*x i := by
    dsimp [MaxwellCusp.Spatial.rot,x,X]; rw [P,Q]; change _=r i*(_/r i); field_simp [nr i]; ring
  have ry i : MaxwellCusp.Spatial.rot p q (-k) a i=r i*y i := by
    dsimp [MaxwellCusp.Spatial.rot,y,Y]; rw [P,Q]; change _=r i*(_/r i); field_simp [nr i]; ring
  change MaxwellCusp.Spatial.chartHessian s h w.1.1 w.1.2=0
  rw [MaxwellCusp.Spatial.chartHessian_eq]
  change MaxwellCusp.Spatial.gramDet (fun i => l i/(p i^2+q i^2)) p q=0
  rw [← MaxwellCusp.Spatial.gramDet_rotation _ _ _ a k norm]
  have form (f g : Triple) : MaxwellCusp.Spatial.gram (fun i => l i/(p i^2+q i^2))
      (fun i => r i*f i) (fun i => r i*g i) = ∑ i, l i*f i*g i := by
    apply Finset.sum_congr rfl; intro i _
    dsimp only; rw [← rad]; field_simp [nr i]
  unfold MaxwellCusp.Spatial.gramDet
  rw [funext rx,funext ry,form,form,form,xy,show (∑ i, l i*x i*x i)=1/3 by simpa only [pow_two,mul_assoc] using xx]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem equations_smooth (s h : ℝ → ℝ) (p : ℝ × State)
    (hs : ContDiffAt ℝ 1 s p.1) (ht : ContDiffAt ℝ 1 h p.1) (hh : h p.1 ≠ 0)
    (hl : ∀ i, coordinates (s p.1) (h p.1) p.2.1.1 p.2.1.2 i ≠ 0) :
    ContDiffAt ℝ 1 (fun w : ℝ × State => equations (s w.1) (h w.1) w.2) p := by
  have S : ContDiffAt ℝ 1 (fun w : ℝ × State => s w.1) p := hs.comp p contDiffAt_fst
  have H : ContDiffAt ℝ 1 (fun w : ℝ × State => h w.1) p := ht.comp p contDiffAt_fst
  have L i : ContDiffAt ℝ 1 (fun w : ℝ × State => coordinates (s w.1) (h w.1) w.2.1.1 w.2.1.2 i) p := by
    fin_cases i <;> dsimp [coordinates] <;> fun_prop (disch := exact hh)
  have hr i := radii_pos_of_chamber _ _ p.2.1 hh hl i
  have R i : ContDiffAt ℝ 1 (fun w : ℝ × State => radiusAt (s w.1) (h w.1) w.2.1 i) p := by
    have d : ContDiffAt ℝ 1 (fun w : ℝ × State => radii (s w.1) (h w.1) w.2.1.1 w.2.1.2 i) p := by
      fin_cases i <;> dsimp [radii] <;> fun_prop
    exact d.sqrt (hr i).ne'
  have nr i : radiusAt (s p.1) (h p.1) p.2.1 i ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  have dx' i : ContDiffAt ℝ 1 (fun w : ℝ × State => dx (s w.1) w.2.1.1 i) p := by
    fin_cases i <;> dsimp [dx] <;> fun_prop
  have dy' i : ContDiffAt ℝ 1 (fun w : ℝ × State => dy (h w.1) w.2.1.2 i) p := by
    fin_cases i <;> dsimp [dy] <;> fun_prop
  have x i : ContDiffAt ℝ 1 (fun w : ℝ × State => X (s w.1) (h w.1) w.2 i) p := by
    unfold X; fun_prop (disch := exact nr i)
  have y i : ContDiffAt ℝ 1 (fun w : ℝ × State => Y (s w.1) (h w.1) w.2 i) p := by
    unfold Y; fun_prop (disch := exact nr i)
  unfold equations MaxwellCusp.Spatial.cubicNull
  dsimp only
  fun_prop (disch := exact nr _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def fiber (s h : ℝ) (sign : Triple) := {w : State |
  (∀ i, 0 < sign i*coordinates s h w.1.1 w.1.2 i) ∧ equations s h w=0}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cusp_path_count (s h : ℝ → ℝ) (sign : Triple) (hs : ContDiff ℝ 1 s) (ht : ContDiff ℝ 1 h)
    (height : ∀ t ∈ Icc (0:ℝ) 1, h t ≠ 0) (signs : ∀ i, sign i ≠ 0) :
    (fiber (s 0) (h 0) sign).encard=(fiber (s 1) (h 1) sign).encard := by
  let base (p : ℝ × State) : ℝ × Plane := (p.1,p.2.1)
  let U := {p : ℝ × State | h p.1 ≠ 0 ∧
    ∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1.1 p.2.1.2 i}
  have op : IsOpen U := (path_chamber_open s h sign hs.continuous ht.continuous).preimage
    (show Continuous base by dsimp [base]; fun_prop)
  let G (p : ℝ × State) := equations (s p.1) (h p.1) p.2
  have sm (p : ℝ × State) (hp : p ∈ U) : ContDiffAt ℝ 1 G p := equations_smooth s h p
    hs.contDiffAt ht.contDiffAt hp.1 (fun i => right_ne_zero_of_mul (hp.2 i).ne')
  let T := {p : ℝ × Plane | p.1 ∈ Icc (0:ℝ) 1 ∧
    (∀ i, 0 < sign i*coordinates (s p.1) (h p.1) p.2.1 p.2.2 i) ∧
    0 ≤ detH (s p.1) (h p.1) p.2.1 p.2.2}
  let box : Set Plane := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  let D := T ×ˢ box
  have cp : IsCompact D := (path_sheet_compact s h sign hs.continuous ht.continuous height signs).prod
    (isCompact_Icc.prod isCompact_Icc)
  let := isCompact_iff_compactSpace.mp cp
  let map (v : D) : ℝ × State := (v.val.1.1,v.val.1.2,v.val.2)
  have cm : Continuous map := by dsimp [map]; fun_prop
  have hu (v : D) : map v ∈ U := ⟨height _ v.2.1.1,v.2.1.2.1⟩
  have cG : Continuous (G ∘ map) := continuous_iff_continuousAt.mpr
    (fun v => (sm _ (hu v)).continuousAt.comp cm.continuousAt)
  have compact : IsCompact {p : ℝ × State | p.1 ∈ Icc 0 1 ∧ p ∈ U ∧ G p=0} := by
    have cs := (isClosed_eq cG (g := fun _ => (0:State)) continuous_const).isCompact.image cm
    refine (show map '' {q : D | G (map q)=0} = {p : ℝ × State | p.1 ∈ Icc 0 1 ∧ p ∈ U ∧ G p=0} from ?_) ▸ cs
    ext p
    symm
    constructor
    · rintro ⟨hi,hin,hg⟩
      have eq := det_zero (s p.1) (h p.1) p.2 hin.1 (fun i => right_ne_zero_of_mul (hin.2 i).ne') hg
      have unit : p.2.2.1^2+p.2.2.2^2=1 := sub_eq_zero.mp (congrArg (fun z : State => z.1.1) hg)
      have ht' : (p.1,p.2.1) ∈ T := ⟨hi,hin.2,eq.ge⟩
      have hb : p.2.2 ∈ box := by
        refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [unit,sq_nonneg p.2.2.1,sq_nonneg p.2.2.2]
      exact ⟨⟨((p.1,p.2.1),p.2.2),ht',hb⟩,hg,rfl⟩
    · rintro ⟨v,hv,rfl⟩; exact ⟨v.2.1.1,hu v,hv⟩
  have reg (p : ℝ × State) (hp : p ∈ U) (_ : p.1 ∈ Icc (0:ℝ) 1) (eq : G p=0) :
      Function.Injective (fderiv ℝ (fun x => G (p.1,x)) p.2) := by
    exact equations_regular (s p.1) (h p.1) p.2 hp.1 (fun i => right_ne_zero_of_mul (hp.2 i).ne') eq
  have count := Transport.open_path_count (E := State) U op G compact sm reg
  simpa [U,G,fiber,height 0 (by simp),height 1 (by simp)] using count

end MaxwellCausticExtremum.Chart.Cusp

end
end
