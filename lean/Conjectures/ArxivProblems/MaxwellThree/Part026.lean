import Conjectures.ArxivProblems.MaxwellThree.Part025

section

noncomputable section
open Set
namespace MaxwellCausticExtremum.Chart.Cusp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def source (s h : ℝ) (sign : Triple) := Prod.fst '' fiber s h sign

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem opposite_iff (s h : ℝ) (p n : Plane) :
    equations s h (p,-n)=0 ↔ equations s h (p,n)=0 := by
  have x (i : Fin 3) : X s h (p,-n) i= -X s h (p,n) i := by dsimp [X]; ring
  have y (i : Fin 3) : Y s h (p,-n) i= -Y s h (p,n) i := by dsimp [Y]; ring
  have cub : MaxwellCusp.Spatial.cubicNull (coordinates s h p.1 p.2) (radiusAt s h p) (X s h (p,-n)) =
      -MaxwellCusp.Spatial.cubicNull (coordinates s h p.1 p.2) (radiusAt s h p) (X s h (p,n)) := by
    simp [MaxwellCusp.Spatial.cubicNull,Fin.sum_univ_three,x]; ring
  simp only [equations,Prod.fst_neg,Prod.snd_neg,neg_sq,x,y,mul_neg,neg_mul,neg_neg,Prod.ext_iff,
    Prod.fst_zero,Prod.snd_zero,cub,neg_eq_zero]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem two_axes (L : Plane →L[ℝ] Plane) (nz : L ≠ 0) (n m : Plane)
    (kn : L n=0) (km : L m=0) (un : n.1^2+n.2^2=1) (um : m.1^2+m.2^2=1) :
    m=n ∨ m= -n := by
  let d := n.1*m.2-n.2*m.1
  have par : d=0 := by
    by_contra hd
    apply nz; apply ContinuousLinearMap.ext; intro w
    let a := (m.2*w.1-m.1*w.2)/d
    let b := (-n.2*w.1+n.1*w.2)/d
    have e : w=a • n+b • m := by
      apply Prod.ext <;> dsimp [a,b] <;> field_simp [hd] <;> dsimp [d] <;> ring
    simp [e,kn,km]
  let k := m.1*n.1+m.2*n.2
  have e : m=k • n := by
    apply Prod.ext <;> dsimp [k,d] at *
    · linear_combination -m.1*un-n.2*par
    · linear_combination -m.2*un+n.1*par
  have sq : k^2=1 := by
    rw [e] at um; dsimp at um
    linear_combination um-k^2*un
  rcases mul_eq_zero.mp (show (k-1)*(k+1)=0 by linarith only [sq]) with a|a
  · left; simpa [show k=1 by linarith] using e
  · right; simpa [show k= -1 by linarith] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem fiber_pair_count (s h : ℝ) (hh : h ≠ 0) (sign : Triple) :
    (fiber s h sign).encard = (source s h sign).encard*2 := by
  classical
  let S := source s h sign
  have ex (p : S) : ∃ n : Plane, (p.val,n) ∈ fiber s h sign := by
    obtain ⟨w,hw,he⟩ := p.property
    exact ⟨w.2,he ▸ hw⟩
  let a (p : S) := (ex p).choose
  have root (p : S) := (ex p).choose_spec
  let f (p : S × Bool) : State := (p.1.1,if p.2 then -a p.1 else a p.1)
  have fmem (p : S × Bool) : f p ∈ fiber s h sign := by
    rcases p with ⟨p,_|_⟩
    · exact root p
    · exact ⟨(root p).1,(opposite_iff ..).mpr (root p).2⟩
  have ne (p : S) : a p ≠ -a p := by
    have unit : (a p).1^2+(a p).2^2=1 := sub_eq_zero.mp (congrArg (fun z : State => z.1.1) (root p).2)
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    change (a p).1= -(a p).1 at e1
    change (a p).2= -(a p).2 at e2
    rw [show (a p).1=0 by linarith,show (a p).2=0 by linarith] at unit; norm_num at unit
  have inj : Function.Injective f := by
    rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have same : p=q := Subtype.ext (congrArg Prod.fst eq)
    subst q
    cases i <;> cases j <;> first | rfl | exact (ne p (congrArg Prod.snd eq)).elim | exact (ne p (congrArg Prod.snd eq).symm).elim
  have sur : Set.range f=fiber s h sign := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩; exact fmem p
    · intro w hw
      let p : S := ⟨w.1,⟨w,hw,rfl⟩⟩
      have null (n : Plane) (hn : (w.1,n) ∈ fiber s h sign) :
          fderiv ℝ (chargeMap s h) w.1 n=0 ∧ n.1^2+n.2^2=1 := by
        have un : n.1^2+n.2^2=1 := sub_eq_zero.mp (congrArg (fun z : State => z.1.1) hn.2)
        have hl i := right_ne_zero_of_mul (hn.1 i).ne'
        exact ⟨(kernel_iff _ _ _ _ hh hl un).mpr
          ⟨sub_eq_zero.mp (congrArg (fun z : State => z.1.2) hn.2),congrArg (fun z : State => z.2.1) hn.2⟩,un⟩
      have A := null (a p) (root p)
      have B := null w.2 hw
      rcases two_axes _ (chargeMap_fderiv_ne _ _ _ hh (fun i => right_ne_zero_of_mul (hw.1 i).ne'))
          _ _ A.1 B.1 A.2 B.2 with pos|neg
      · exact ⟨(p,false),Prod.ext rfl pos.symm⟩
      · exact ⟨(p,true),Prod.ext rfl neg.symm⟩
  rw [← sur,← Set.image_univ,inj.encard_image,Set.encard_univ]
  simp [ENat.card_prod,S,ENat.card_eq_coe_fintype_card]
end MaxwellCausticExtremum.Chart.Cusp

end
end
