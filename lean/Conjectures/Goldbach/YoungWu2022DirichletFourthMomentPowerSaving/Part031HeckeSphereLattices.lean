import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part029FkmDivisorTail
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

-- HeckeSphereLattices
section
open Finset
open scoped Classical
namespace YoungWu

abbrev HurwitzPlane := ℤ×ℤ

def hurwitzHeckeScalarLattice (p:ℕ):AddSubgroup HurwitzPlane :=
  ((Int.castAddHom (ZMod p)).prodMap (Int.castAddHom (ZMod p))).ker

theorem hurwitz_hecke_scalar_mem (p:ℕ) (v:HurwitzPlane) :
    v∈hurwitzHeckeScalarLattice p ↔ ∃z:HurwitzPlane,v=p • z := by
  obtain ⟨x,y⟩:=v
  change ((x:ZMod p),(y:ZMod p))=(0,0) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a,ea⟩,⟨b,eb⟩⟩;exact ⟨(a,b),by simp [ea,eb]⟩
  · rintro ⟨⟨a,b⟩,eq⟩
    simpa only [Prod.smul_mk,nsmul_eq_mul,Prod.mk.injEq] using (show (p:ℤ)∣x ∧ (p:ℤ)∣y from
      ⟨⟨a,congrArg Prod.fst eq⟩,⟨b,congrArg Prod.snd eq⟩⟩)

theorem hurwitz_hecke_scalar_index (p:ℕ) [NeZero p] : (hurwitzHeckeScalarLattice p).index=p^2 := by
  let f:HurwitzPlane→+ZMod p×ZMod p:=(Int.castAddHom (ZMod p)).prodMap (Int.castAddHom (ZMod p))
  have surj:Function.Surjective f:=fun ⟨a,b⟩=>⟨((a.val:ℤ),(b.val:ℤ)),by
    change (((a.val:ℤ):ZMod p),((b.val:ℤ):ZMod p))=(a,b);simp⟩
  change f.ker.index=p^2
  rw [AddSubgroup.index_ker,f.range_eq_top.mpr surj]
  simp [Nat.card_eq_fintype_card,ZMod.card,pow_two]

theorem hurwitz_hecke_scalar_below {p:ℕ} [Fact p.Prime] (i:Option (ZMod p)):
    hurwitzHeckeScalarLattice p≤hurwitzHeckeOrbitLattice i := by
  intro v hv
  obtain ⟨z,rfl⟩:=(hurwitz_hecke_scalar_mem p v).mp hv
  simpa only [hurwitz_hecke_orbit_index] using (hurwitzHeckeOrbitLattice i).nsmul_index_mem z

theorem hurwitz_hecke_cyclic_iff {p:ℕ} [Fact p.Prime] {H:AddSubgroup HurwitzPlane} (idx:H.index=p^2):
    IsAddCyclic (HurwitzPlane ⧸ H) ↔ H≠hurwitzHeckeScalarLattice p := by
  let Q:=HurwitzPlane ⧸ H
  let f:=QuotientAddGroup.mk' H
  have card:Nat.card Q=p^2:=idx
  have pp:= (Fact.out:p.Prime)
  have : Finite Q:=Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ pp.ne_zero))
  have killed (inc:hurwitzHeckeScalarLattice p≤H) (x:Q) : p • x=0:=by
    obtain ⟨z,rfl⟩:=QuotientAddGroup.mk'_surjective H x
    rw [←map_nsmul];exact (QuotientAddGroup.eq_zero_iff _).mpr (inc ((hurwitz_hecke_scalar_mem p _).mpr ⟨_,rfl⟩))
  constructor
  · intro cyc eq
    obtain ⟨x,e⟩:=isAddCyclic_iff_exists_addOrderOf_eq_natCard.mp cyc
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (killed eq.ge x)
    rw [e,card] at dvd
    have le:=Nat.le_of_dvd pp.pos dvd
    nlinarith only [le,pp.two_le]
  · intro ne
    have no:¬hurwitzHeckeScalarLattice p≤H:=by
      intro h
      have : (hurwitzHeckeScalarLattice p).FiniteIndex:=⟨by rw [hurwitz_hecke_scalar_index];exact pow_ne_zero 2 pp.ne_zero⟩
      have lt:=AddSubgroup.index_strictAnti (lt_of_le_of_ne h (Ne.symm ne))
      rw [idx,hurwitz_hecke_scalar_index] at lt
      exact lt_irrefl _ lt
    obtain ⟨v,hv,out⟩:=Set.not_subset.mp (show ¬(hurwitzHeckeScalarLattice p:Set HurwitzPlane)⊆(H:Set HurwitzPlane) from no)
    obtain ⟨z,rfl⟩:=(hurwitz_hecke_scalar_mem p v).mp hv
    have nd:¬addOrderOf (f z)∣p:=by
      intro d;have e:=addOrderOf_dvd_iff_nsmul_eq_zero.mp d
      rw [←map_nsmul] at e
      exact out ((QuotientAddGroup.eq_zero_iff _).mp e)
    have d:addOrderOf (f z)∣p^2:=card ▸ addOrderOf_dvd_natCard (f z)
    exact isAddCyclic_iff_exists_addOrderOf_eq_natCard.mpr ⟨f z,by
      rw [card];exact Nat.eq_prime_pow_of_dvd_least_prime_pow (k:=1) pp (by simpa using nd) d⟩

theorem hurwitz_hecke_unique_intermediate {p:ℕ} [Fact p.Prime] {H:AddSubgroup HurwitzPlane}
    (idx:H.index=p^2) (ne:H≠hurwitzHeckeScalarLattice p):
    ∃! i:Option (ZMod p),H≤hurwitzHeckeOrbitLattice i := by
  let Q:=HurwitzPlane ⧸ H
  let f:=QuotientAddGroup.mk' H
  have card:Nat.card Q=p^2:=idx
  have : Finite Q:=Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ (Fact.out:p.Prime).ne_zero))
  have : IsAddCyclic Q:=(hurwitz_hecke_cyclic_iff idx).mpr ne
  obtain ⟨x,gen⟩:=isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance:IsAddCyclic Q)
  let M:=AddSubgroup.zmultiples ((p:ℤ) • x)
  have indexM:M.index=p:=by
    rw [AddSubgroup.index_zmultiples_zsmul gen,addOrderOf_eq_card_of_zmultiples_eq_top gen,card,Int.gcd_natCast_natCast]
    exact Nat.gcd_eq_left (by simp [pow_two])
  have ker:f.ker=H:=QuotientAddGroup.ker_mk' _
  have iM:(M.comap f).index=p:=(M.index_comap_of_surjective (QuotientAddGroup.mk'_surjective H)).trans indexM
  obtain ⟨i,ei⟩:=hurwitz_hecke_orbit_surjective (M.comap f) iM
  have inc:H≤M.comap f:=fun z hz=>by
    change f z∈M;rw [show f z=0 from (QuotientAddGroup.eq_zero_iff _).mpr hz];exact M.zero_mem
  refine ⟨i,by change H≤hurwitzHeckeOrbitLattice i; rwa [ei],fun j hj=>?_⟩
  have jker:f.ker≤hurwitzHeckeOrbitLattice j:=by rw [ker];exact hj
  have ji:((hurwitzHeckeOrbitLattice j).map f).index=p:=
    ((hurwitzHeckeOrbitLattice j).index_map_eq (QuotientAddGroup.mk'_surjective H) jker).trans (hurwitz_hecke_orbit_index j)
  have je:((hurwitzHeckeOrbitLattice j).map f)=M:=IsAddCyclic.addSubgroup_eq_iff_index_eq.mpr (ji.trans indexM.symm)
  apply hurwitz_hecke_orbit_injective
  rw [ei,←je,AddSubgroup.comap_map_eq_self jker]

end YoungWu
end

-- HeckeSpherePaths
section
open Finset
open scoped Classical
namespace YoungWu

def hurwitzHeckeBasis {p:ℕ} (i:Option (ZMod p)):HurwitzPlane→+HurwitzPlane where
  toFun := fun z=>match i with
    | none => (z.1,(p:ℤ)*z.2)
    | some c => ((p:ℤ)*z.1+(c.val:ℤ)*z.2,z.2)
  map_zero' := by cases i <;> simp
  map_add' := by intro x y;cases i <;> ext <;> simp <;> ring

theorem hurwitz_hecke_basis_injective {p:ℕ} [NeZero p] (i:Option (ZMod p)):
    Function.Injective (hurwitzHeckeBasis i) := by
  have pn:(p:ℤ)≠0:=by exact_mod_cast NeZero.ne p
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  cases i with
  | none =>
    change (x,(p:ℤ)*y)=(u,(p:ℤ)*v) at e
    obtain ⟨f,g⟩:=Prod.mk.inj e
    exact Prod.ext f (mul_left_cancel₀ pn g)
  | some c =>
    change ((p:ℤ)*x+(c.val:ℤ)*y,y)=((p:ℤ)*u+(c.val:ℤ)*v,v) at e
    obtain ⟨f,rfl⟩:=Prod.mk.inj e
    exact Prod.ext (mul_left_cancel₀ pn (add_right_cancel f)) rfl

theorem hurwitz_hecke_basis_range {p:ℕ} [NeZero p] (i:Option (ZMod p)):
    (hurwitzHeckeBasis i).range=hurwitzHeckeOrbitLattice i := by
  ext ⟨x,y⟩
  cases i with
  | none =>
    change (∃z:HurwitzPlane,(z.1,(p:ℤ)*z.2)=(x,y)) ↔ (y:ZMod p)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨u,v⟩,e⟩;exact ⟨v,(congrArg Prod.snd e).symm⟩
    · rintro ⟨v,e⟩;exact ⟨(x,v),Prod.ext rfl e.symm⟩
  | some c =>
    rw [hurwitz_hecke_line_integers,hurwitz_hecke_lattice_basis]
    constructor
    · rintro ⟨⟨u,v⟩,e⟩
      change ((p:ℤ)*u+(c.val:ℤ)*v,v)=(x,y) at e
      obtain ⟨h,rfl⟩:=Prod.mk.inj e
      exact ⟨u,h.symm⟩
    · rintro ⟨u,e⟩
      exact ⟨(u,y),Prod.ext e.symm rfl⟩

def hurwitzHeckePathEnd {p:ℕ} (ij:Option (ZMod p)×Option (ZMod p)) : AddSubgroup HurwitzPlane :=
  (hurwitzHeckeOrbitLattice ij.2).map (hurwitzHeckeBasis ij.1)

theorem hurwitz_hecke_path_index {p:ℕ} [NeZero p] (ij:Option (ZMod p)×Option (ZMod p)):
    (hurwitzHeckePathEnd ij).index=p^2 := by
  rw [hurwitzHeckePathEnd,AddSubgroup.index_map,(hurwitzHeckeBasis ij.1).ker_eq_bot (hurwitz_hecke_basis_injective _),
    sup_bot_eq,hurwitz_hecke_basis_range,hurwitz_hecke_orbit_index,hurwitz_hecke_orbit_index,pow_two]

theorem hurwitz_hecke_path_below {p:ℕ} [NeZero p] (ij:Option (ZMod p)×Option (ZMod p)):
    hurwitzHeckePathEnd ij≤hurwitzHeckeOrbitLattice ij.1 := by
  rw [←hurwitz_hecke_basis_range];exact AddSubgroup.map_le_range ..

theorem hurwitz_hecke_unique_second {p:ℕ} [Fact p.Prime] {H:AddSubgroup HurwitzPlane}
    (idx:H.index=p^2) (i:Option (ZMod p)) (inc:H≤hurwitzHeckeOrbitLattice i):
    ∃! j:Option (ZMod p),hurwitzHeckePathEnd (i,j)=H := by
  let f:=hurwitzHeckeBasis i
  have sub:H≤f.range:=by rw [hurwitz_hecke_basis_range];exact inc
  have idx':(H.comap f).index=p:=by
    rw [AddSubgroup.index_comap,hurwitz_hecke_basis_range]
    have eqn:=AddSubgroup.relIndex_mul_index inc
    rw [hurwitz_hecke_orbit_index,idx,pow_two] at eqn
    exact Nat.mul_right_cancel (Fact.out:p.Prime).pos eqn
  obtain ⟨j,je⟩:=hurwitz_hecke_orbit_surjective (H.comap f) idx'
  refine ⟨j,by change (hurwitzHeckeOrbitLattice j).map f=H;rw [je,AddSubgroup.map_comap_eq_self sub],?_⟩
  intro k hk
  change (hurwitzHeckeOrbitLattice k).map f=H at hk
  apply hurwitz_hecke_orbit_injective
  rw [je,←hk,AddSubgroup.comap_map_eq_self_of_injective (hurwitz_hecke_basis_injective _)]

noncomputable def hurwitzHeckePathFiber (p:ℕ) [NeZero p] (H:AddSubgroup HurwitzPlane) :
    Finset (Option (ZMod p)×Option (ZMod p)) := univ.filter (fun t=>hurwitzHeckePathEnd t=H)

theorem hurwitz_hecke_path_fiber {p:ℕ} [Fact p.Prime] {H:AddSubgroup HurwitzPlane} (idx:H.index=p^2):
    (hurwitzHeckePathFiber p H).card=if H=hurwitzHeckeScalarLattice p then p+1 else 1 := by
  classical
  by_cases scalar:H=hurwitzHeckeScalarLattice p
  · rw [ite_eq_left scalar]
    have existsj (i:Option (ZMod p)):∃! j:Option (ZMod p),hurwitzHeckePathEnd (i,j)=H:=
      hurwitz_hecke_unique_second idx i (scalar.symm ▸ hurwitz_hecke_scalar_below i)
    let map : ↥(hurwitzHeckePathFiber p H) → Option (ZMod p) := fun z=>z.val.1
    have inj:Function.Injective map:=by
      rintro ⟨⟨i,j⟩,jH⟩ ⟨⟨k,l⟩,lH⟩ e
      change i=k at e
      subst k
      have eq: j=l:=(existsj i).unique (mem_filter.mp jH).2 (mem_filter.mp lH).2
      subst l;rfl
    have sur:Function.Surjective map:=by
      intro i;obtain ⟨j,je,_⟩:=existsj i
      exact ⟨⟨(i,j),mem_filter.mpr ⟨mem_univ _,je⟩⟩,rfl⟩
    have card:=Fintype.card_congr (Equiv.ofBijective map ⟨inj,sur⟩)
    simpa [ZMod.card] using card
  · rw [ite_eq_right scalar,card_eq_one]
    obtain ⟨i,inc,ui⟩:=hurwitz_hecke_unique_intermediate idx scalar
    obtain ⟨j,eqn,uj⟩:=hurwitz_hecke_unique_second idx i inc
    refine ⟨(i,j),?_⟩
    ext ⟨k,l⟩
    simp only [hurwitzHeckePathFiber,mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    constructor
    · intro e
      have h:=hurwitz_hecke_path_below (k,l)
      rw [e] at h
      have ki:=ui k h
      subst k;exact ⟨rfl,uj l e⟩
    · rintro ⟨rfl,rfl⟩;exact eqn
end YoungWu
end

-- HeckeSphericalIdentity
section
open Finset
open scoped Classical
namespace YoungWu

abbrev HurwitzHeckeLine (p:ℕ):=Option (ZMod p)

noncomputable def hurwitzHeckeEndpoints (p:ℕ) [NeZero p]:Finset (AddSubgroup HurwitzPlane):=
  (univ:Finset (HurwitzHeckeLine p×HurwitzHeckeLine p)).image hurwitzHeckePathEnd

noncomputable def hurwitzHeckeCyclicSphere (p:ℕ) [NeZero p]:Finset (AddSubgroup HurwitzPlane):=
  (hurwitzHeckeEndpoints p).erase (hurwitzHeckeScalarLattice p)

theorem hurwitz_hecke_endpoints_mem {p:ℕ} [Fact p.Prime] (H:AddSubgroup HurwitzPlane):
    H∈hurwitzHeckeEndpoints p ↔ H.index=p^2 := by
  constructor
  · rintro mem;obtain ⟨ij,_,rfl⟩:=mem_image.mp mem;exact hurwitz_hecke_path_index ij
  · intro idx
    have fiber:=hurwitz_hecke_path_fiber idx
    have nz:(hurwitzHeckePathFiber p H).Nonempty:=card_pos.mp (by rw [fiber];split <;> omega)
    obtain ⟨ij,hij⟩:=nz
    exact mem_image.mpr ⟨ij,mem_univ _,(mem_filter.mp hij).2⟩

theorem hurwitz_hecke_cyclic_sphere_mem {p:ℕ} [Fact p.Prime] (H:AddSubgroup HurwitzPlane):
    H∈hurwitzHeckeCyclicSphere p ↔ H.index=p^2 ∧ IsAddCyclic (HurwitzPlane ⧸ H) := by
  rw [hurwitzHeckeCyclicSphere,mem_erase,hurwitz_hecke_endpoints_mem]
  exact ⟨fun h=>⟨h.2,(hurwitz_hecke_cyclic_iff h.2).mpr h.1⟩,
    fun h=>⟨(hurwitz_hecke_cyclic_iff h.1).mp h.2,h.1⟩⟩

end YoungWu
end

-- HeckeMatrixSphere
section
open Matrix Module
namespace YoungWu

noncomputable def hurwitzHeckeMatrixMap (a b c d:ℤ) : HurwitzPlane→ₗ[ℤ]HurwitzPlane :=
  Matrix.toLin (Basis.finTwoProd ℤ) (Basis.finTwoProd ℤ) !![a,b;c,d]

theorem hurwitz_hecke_matrix_apply (a b c d:ℤ) (v:HurwitzPlane):
    hurwitzHeckeMatrixMap a b c d v=(a*v.1+b*v.2,c*v.1+d*v.2) := Matrix.toLin_finTwoProd_apply ..

noncomputable def hurwitzHeckeMatrixLattice (a b c d:ℤ):AddSubgroup HurwitzPlane:=
  (LinearMap.range (hurwitzHeckeMatrixMap a b c d)).toAddSubgroup

theorem hurwitz_hecke_matrix_injective {a b c d:ℤ} (ne:a*d-b*c≠0):
    Function.Injective (hurwitzHeckeMatrixMap a b c d) := by
  rintro ⟨x,y⟩ ⟨r,s⟩ e
  simp only [hurwitz_hecke_matrix_apply,Prod.mk.injEq] at e
  obtain ⟨ex,ey⟩:=e
  apply Prod.ext
  · apply mul_left_cancel₀ ne
    change (a*d-b*c)*x=(a*d-b*c)*r
    linear_combination d*ex-b*ey
  · apply mul_left_cancel₀ ne
    change (a*d-b*c)*y=(a*d-b*c)*s
    linear_combination a*ey-c*ex

theorem hurwitz_hecke_matrix_index {a b c d:ℤ} (ne:a*d-b*c≠0):
    (hurwitzHeckeMatrixLattice a b c d).index=(a*d-b*c).natAbs := by
  let f:=hurwitzHeckeMatrixMap a b c d
  let E:=LinearEquiv.ofInjective f (hurwitz_hecke_matrix_injective ne)
  have h:=(LinearMap.range f).natAbs_det_equiv E
  change (LinearMap.det f).natAbs=Nat.card (HurwitzPlane ⧸ LinearMap.range f) at h
  change Nat.card (HurwitzPlane ⧸ LinearMap.range f)=(a*d-b*c).natAbs
  rw [←h]
  dsimp only [f,hurwitzHeckeMatrixMap]
  rw [LinearMap.det_toLin,Matrix.det_fin_two_of]

theorem hurwitz_hecke_matrix_cyclic {p:ℕ} [Fact p.Prime] {a b c d:ℤ}
    (det:a*d-b*c=(p:ℤ)^2):
    hurwitzHeckeMatrixLattice a b c d∈hurwitzHeckeCyclicSphere p ↔
      ¬((p:ℤ)∣a ∧ (p:ℤ)∣b ∧ (p:ℤ)∣c ∧ (p:ℤ)∣d) := by
  have pp:(p:ℤ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have idx:(hurwitzHeckeMatrixLattice a b c d).index=p^2:=by
    rw [hurwitz_hecke_matrix_index (det.trans_ne (pow_ne_zero _ pp)),det,Int.natAbs_pow,Int.natAbs_natCast]
  rw [hurwitz_hecke_cyclic_sphere_mem,and_iff_right idx,hurwitz_hecke_cyclic_iff idx]
  apply not_congr
  let H:=hurwitzHeckeMatrixLattice a b c d
  let D:=hurwitzHeckeScalarLattice p
  have ins (x y:ℤ):(a*x+b*y,c*x+d*y)∈H:=
    ⟨(x,y),hurwitz_hecke_matrix_apply ..⟩
  constructor
  · intro e
    change H=D at e
    have x:(a,c)∈D:=by rw [←e];simpa using ins 1 0
    have y:(b,d)∈D:=by rw [←e];simpa using ins 0 1
    obtain ⟨⟨v,w⟩,vx⟩:=(hurwitz_hecke_scalar_mem p _).mp x
    obtain ⟨⟨r,s⟩,vy⟩:=(hurwitz_hecke_scalar_mem p _).mp y
    exact ⟨⟨v,congrArg Prod.fst vx⟩,⟨r,congrArg Prod.fst vy⟩,⟨w,congrArg Prod.snd vx⟩,⟨s,congrArg Prod.snd vy⟩⟩
  · rintro ⟨⟨x,ax⟩,⟨y,by'⟩,⟨u,cu⟩,⟨v,dv⟩⟩
    have le:H≤D:=by
      rintro _ ⟨⟨n,m⟩,rfl⟩
      rw [hurwitz_hecke_matrix_apply]
      exact (hurwitz_hecke_scalar_mem p _).mpr ⟨(x*n+y*m,u*n+v*m),by ext <;> simp [ax,by',cu,dv] <;> ring⟩
    have : H.FiniteIndex:=⟨idx.trans_ne (pow_ne_zero _ (Fact.out:p.Prime).ne_zero)⟩
    by_contra ne
    have bad:=AddSubgroup.index_strictAnti (lt_of_le_of_ne le ne)
    rw [show D.index=p^2 from hurwitz_hecke_scalar_index p,idx] at bad
    exact lt_irrefl _ bad

end YoungWu
end

-- HeckeIntegralLayer
section
open Matrix Real
namespace YoungWu
abbrev HurwitzIntMatrix:=Matrix (Fin 2) (Fin 2) ℤ
abbrev HurwitzIntSL:=Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev HurwitzRealSL:=Matrix.SpecialLinearGroup (Fin 2) ℝ

abbrev HurwitzHeckeIntegralLayer (N q:ℕ):={A:HurwitzIntMatrix // A.det=(N:ℤ) ∧ (q=0 ∨ ¬∀i j,(q:ℤ)∣A i j)}

def hurwitzHeckeRealEmbedding:HurwitzIntSL→*HurwitzRealSL:=Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

private theorem all_mul (A B:HurwitzIntMatrix) (q:ℤ) (all:∀i j,q∣A i j):
    ∀i j,q∣(A*B) i j :=by intro i j;rw [Matrix.mul_apply];exact Finset.dvd_sum (fun k _=>dvd_mul_of_dvd_left (all i k) _)

def hurwitzHeckeLayerRight {N q:ℕ} (γ:HurwitzIntSL) (A:HurwitzHeckeIntegralLayer N q):HurwitzHeckeIntegralLayer N q :=
  ⟨A.1*γ,by rw [det_mul,A.2.1,γ.det_coe,mul_one],A.2.2.imp_right (fun n all=>n (by
    have h:=all_mul (A.1*γ) (↑(γ⁻¹):HurwitzIntMatrix) q all
    simpa only [mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,mul_one] using h))⟩

def hurwitzHeckeLayerRightEquiv {N q:ℕ} (γ:HurwitzIntSL):HurwitzHeckeIntegralLayer N q≃HurwitzHeckeIntegralLayer N q where
  toFun:=hurwitzHeckeLayerRight γ
  invFun:=hurwitzHeckeLayerRight γ⁻¹
  left_inv:=fun A=>Subtype.ext (by change A.val*↑γ*↑(γ⁻¹)=A.val;rw [mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one,mul_one])
  right_inv:=fun A=>Subtype.ext (by change A.val*↑(γ⁻¹)*↑γ=A.val;rw [mul_assoc,←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one,mul_one])

private theorem all_adj (A:HurwitzIntMatrix) (q:ℤ) (all:∀i j,q∣A i j):
    ∀i j,q∣A.adjugate i j:=by intro i j;rw [Matrix.adjugate_fin_two];fin_cases i <;> fin_cases j <;> simpa using (all _ _)

private theorem aa (A:HurwitzIntMatrix):A.adjugate.adjugate=A:=by
  rw [Matrix.adjugate_adjugate _ (by decide)];simp

def hurwitzHeckeLayerAdj {N q:ℕ} (A:HurwitzHeckeIntegralLayer N q):HurwitzHeckeIntegralLayer N q:=
  ⟨A.1.adjugate,by rw [det_adjugate];simpa using A.2.1,A.2.2.imp_right (fun n all=>n (by simpa only [aa] using all_adj _ _ all))⟩

def hurwitzHeckeLayerAdjEquiv (N q:ℕ):HurwitzHeckeIntegralLayer N q≃HurwitzHeckeIntegralLayer N q where
  toFun:=hurwitzHeckeLayerAdj
  invFun:=hurwitzHeckeLayerAdj
  left_inv:=fun A=>Subtype.ext (aa A.val)
  right_inv:=fun A=>Subtype.ext (aa A.val)

noncomputable def hurwitzHeckeUnitMatrix {N q:ℕ} (hN:0<N) (A:HurwitzHeckeIntegralLayer N q):HurwitzRealSL:=
  ⟨(sqrt (N:ℝ))⁻¹ • (Int.castRingHom ℝ).mapMatrix A.val,by
    rw [Matrix.det_smul,←RingHom.map_det,A.2.1]
    have r:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
    have h:0<(N:ℝ):=by exact_mod_cast hN
    change (sqrt (N:ℝ))⁻¹^2*((N:ℤ):ℝ)=1
    rw [Int.cast_natCast,inv_pow,r,inv_mul_cancel₀ h.ne']⟩

theorem hurwitz_hecke_layer_right {N q:ℕ} (hN:0<N) (γ:HurwitzIntSL) (A:HurwitzHeckeIntegralLayer N q):
    hurwitzHeckeUnitMatrix hN (hurwitzHeckeLayerRightEquiv γ A)=hurwitzHeckeUnitMatrix hN A*hurwitzHeckeRealEmbedding γ:=by
  apply Subtype.ext
  change _ • (Int.castRingHom ℝ).mapMatrix (A.val*(γ:HurwitzIntMatrix))=(_ • (Int.castRingHom ℝ).mapMatrix A.val)*((Int.castRingHom ℝ).mapMatrix (γ:HurwitzIntMatrix))
  rw [map_mul,Matrix.smul_mul]

theorem hurwitz_hecke_layer_inverse {N q:ℕ} (hN:0<N) (A:HurwitzHeckeIntegralLayer N q):
    hurwitzHeckeUnitMatrix hN (hurwitzHeckeLayerAdjEquiv N q A)=(hurwitzHeckeUnitMatrix hN A)⁻¹:=by
  apply eq_inv_of_mul_eq_one_right
  apply Subtype.ext
  let f:= (Int.castRingHom ℝ).mapMatrix (m:=Fin 2)
  let c:ℝ:=(sqrt (N:ℝ))⁻¹
  change (c • f A.val)*(c • f A.val.adjugate)=1
  rw [Matrix.smul_mul,Matrix.mul_smul,←map_mul,Matrix.mul_adjugate,A.2.1]
  have cast:f ((N:ℤ) • (1:HurwitzIntMatrix))=(N:ℝ) • (1:Matrix (Fin 2) (Fin 2) ℝ):=by
    rw [map_zsmul,map_one]
    rw [Nat.cast_smul_eq_nsmul ℤ,Nat.cast_smul_eq_nsmul ℝ]
  rw [cast,smul_smul,smul_smul]
  have h:0<(N:ℝ):=by exact_mod_cast hN
  have eq:c*(c*N)=1:=by dsimp [c];rw [←mul_assoc,←sq,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  rw [mul_assoc,eq,one_smul]

end YoungWu
end

-- HeckeMatrixFactors
section
open Matrix
namespace YoungWu

def hurwitzHeckeBasisMatrix {p:ℕ} (i:HurwitzHeckeLine p) : HurwitzIntMatrix :=
  match i with
  | none=>!![1,0;0,(p:ℤ)]
  | some c=>!![(p:ℤ),(c.val:ℤ);0,1]

theorem hurwitz_hecke_basis_matrix_det {p:ℕ} (i:HurwitzHeckeLine p) : (hurwitzHeckeBasisMatrix i).det=(p:ℤ) := by
  cases i <;> simp [hurwitzHeckeBasisMatrix,Matrix.det_fin_two_of]

noncomputable def hurwitzHeckeColumns (A:HurwitzIntMatrix):AddSubgroup HurwitzPlane :=
  hurwitzHeckeMatrixLattice (A 0 0) (A 0 1) (A 1 0) (A 1 1)

theorem hurwitz_hecke_columns_index {A:HurwitzIntMatrix} (nd:A.det≠0):
    (hurwitzHeckeColumns A).index=A.det.natAbs := by
  rw [Matrix.det_fin_two] at nd ⊢;exact hurwitz_hecke_matrix_index nd

theorem hurwitz_hecke_basis_matrix_apply {p:ℕ} (i:HurwitzHeckeLine p) (v:HurwitzPlane):
    ((hurwitzHeckeBasisMatrix i) 0 0*v.1+(hurwitzHeckeBasisMatrix i) 0 1*v.2,
     (hurwitzHeckeBasisMatrix i) 1 0*v.1+(hurwitzHeckeBasisMatrix i) 1 1*v.2)=hurwitzHeckeBasis i v := by
  cases i <;> simp [hurwitzHeckeBasisMatrix,hurwitzHeckeBasis]

private def col (A:HurwitzIntMatrix) (j:Fin 2):HurwitzPlane :=(A 0 j,A 1 j)

private theorem col_mem (A:HurwitzIntMatrix) (j:Fin 2):col A j∈hurwitzHeckeColumns A:=by
  fin_cases j
  · exact ⟨(1,0),by rw [hurwitz_hecke_matrix_apply];simp [col]⟩
  · exact ⟨(0,1),by rw [hurwitz_hecke_matrix_apply];simp [col]⟩

private theorem col_mul {p:ℕ} (i:HurwitzHeckeLine p) (A:HurwitzIntMatrix) (j:Fin 2):
    col (hurwitzHeckeBasisMatrix i*A) j=hurwitzHeckeBasis i (col A j) := by
  rw [←hurwitz_hecke_basis_matrix_apply];simp [col,Matrix.mul_apply,Fin.sum_univ_two]

theorem hurwitz_hecke_columns_mul_basis {p:ℕ} [NeZero p] (i:HurwitzHeckeLine p) (A:HurwitzIntMatrix):
    hurwitzHeckeColumns (hurwitzHeckeBasisMatrix i*A)≤hurwitzHeckeOrbitLattice i := by
  intro v hv
  obtain ⟨⟨x,y⟩,rfl⟩:=hv
  let T:=hurwitzHeckeBasisMatrix i*A
  have inside (j:Fin 2):col T j∈hurwitzHeckeOrbitLattice i:=by
    rw [←hurwitz_hecke_basis_range,show col T j=hurwitzHeckeBasis i (col A j) from col_mul i A j];exact ⟨_,rfl⟩
  have h:=(hurwitzHeckeOrbitLattice i).add_mem ((hurwitzHeckeOrbitLattice i).zsmul_mem (inside 0) x)
    ((hurwitzHeckeOrbitLattice i).zsmul_mem (inside 1) y)
  rw [hurwitz_hecke_matrix_apply]
  convert h using 1
  ext <;> simp [col,T,mul_comm]

theorem hurwitz_hecke_matrix_left_factor {p:ℕ} [NeZero p] (i:HurwitzHeckeLine p) (A:HurwitzIntMatrix)
    (inc:hurwitzHeckeColumns A≤hurwitzHeckeOrbitLattice i):
    ∃! U:HurwitzIntMatrix,hurwitzHeckeBasisMatrix i*U=A := by
  have pre (j:Fin 2):∃v:HurwitzPlane,hurwitzHeckeBasis i v=col A j:=by
    have h:=inc (col_mem A j);rwa [←hurwitz_hecke_basis_range] at h
  let V (j:Fin 2):HurwitzPlane:=(pre j).choose
  let U:HurwitzIntMatrix:=Matrix.of (fun k j=>![ (V j).1, (V j).2] k)
  have columns (j:Fin 2):col U j=V j:=by simp [col,U]
  have eqn (j:Fin 2):col (hurwitzHeckeBasisMatrix i*U) j=col A j:=by
    rw [col_mul,columns];exact (pre j).choose_spec
  have extcol {X Y:HurwitzIntMatrix} (h:∀j,col X j=col Y j):X=Y:=by
    ext i j
    fin_cases i
    · exact congrArg Prod.fst (h j)
    · exact congrArg Prod.snd (h j)
  refine ⟨U,extcol eqn,fun B e=>extcol (fun j=>?_ )⟩
  apply hurwitz_hecke_basis_injective i
  rw [←col_mul,←col_mul,e,eqn]

end YoungWu
end

-- HeckeMatrixMultiplicity
section
open Finset
open scoped Classical ENNReal
namespace YoungWu

abbrev HurwitzDetFull (n:ℕ):=HurwitzHeckeIntegralLayer n 0
abbrev HurwitzAdmissibleLine (p:ℕ) (A:HurwitzIntMatrix):=
  {i:HurwitzHeckeLine p // hurwitzHeckeColumns A≤hurwitzHeckeOrbitLattice i}

noncomputable def hurwitzHeckeFactorEquiv {p n m:ℕ} [Fact p.Prime] (prod:p*n=m):
    (HurwitzHeckeLine p×HurwitzDetFull n) ≃ (Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val) := by
  let forward (z:HurwitzHeckeLine p×HurwitzDetFull n) : Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val :=
    ⟨⟨hurwitzHeckeBasisMatrix z.1*z.2.val,by rw [Matrix.det_mul,hurwitz_hecke_basis_matrix_det,z.2.2.1];exact_mod_cast prod,Or.inl rfl⟩,
      ⟨z.1,hurwitz_hecke_columns_mul_basis _ _⟩⟩
  apply Equiv.ofBijective forward
  constructor
  · rintro ⟨i,U⟩ ⟨j,V⟩ e
    have ij:=congrArg (fun z:Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val=>z.2.val) e
    change i=j at ij
    subst j
    have eqn:=congrArg (fun z:Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val=>z.1.val) e
    change hurwitzHeckeBasisMatrix i*U.val=hurwitzHeckeBasisMatrix i*V.val at eqn
    have uq:=hurwitz_hecke_matrix_left_factor i _ (hurwitz_hecke_columns_mul_basis i V.val)
    exact Prod.ext rfl (Subtype.ext (uq.unique eqn rfl))
  · rintro ⟨A,⟨i,inc⟩⟩
    obtain ⟨U,ue,_⟩:=hurwitz_hecke_matrix_left_factor i A.val inc
    have detU:U.det=n:=by
      have h:=congrArg Matrix.det ue
      rw [Matrix.det_mul,hurwitz_hecke_basis_matrix_det,A.2.1,←prod,Nat.cast_mul] at h
      exact mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero) h
    refine ⟨(i,⟨U,detU,Or.inl rfl⟩),?_⟩
    apply Sigma.ext (Subtype.ext ue)
    exact (Subtype.heq_iff_coe_eq (fun j=>by change (hurwitzHeckeColumns (hurwitzHeckeBasisMatrix i*U)≤_) ↔ _;rw [ue])).mpr rfl

theorem hurwitz_hecke_layer_fiber_sum {p n m:ℕ} [Fact p.Prime] (prod:p*n=m) (F:HurwitzIntMatrix→ℝ≥0∞):
    (∑'i:HurwitzHeckeLine p,∑' U:HurwitzDetFull n,F (hurwitzHeckeBasisMatrix i*U.val))=
    ∑'A:HurwitzDetFull m,(Nat.card (HurwitzAdmissibleLine p A.val)) • F A.val := by
  classical
  let e:=hurwitzHeckeFactorEquiv prod
  let f (z:Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val):=F z.1.val
  calc
    _ = ∑'z:HurwitzHeckeLine p×HurwitzDetFull n, f (e z):=tsum_prod.symm
    _ = ∑'z:Σ A:HurwitzDetFull m,HurwitzAdmissibleLine p A.val,f z:=e.tsum_eq f
    _ = ∑'A:HurwitzDetFull m,∑' _i:HurwitzAdmissibleLine p A.val,F A.val:=tsum_sigma' f
    _ = _:=tsum_congr (fun A=>by rw [tsum_fintype,Finset.sum_const,card_univ,Nat.card_eq_fintype_card])

theorem hurwitz_hecke_prime_line_count {p:ℕ} [Fact p.Prime] (A:HurwitzDetFull p):
    Nat.card (HurwitzAdmissibleLine p A.val)=1 := by
  let H:=hurwitzHeckeColumns A.val
  have idx:H.index=p:=by rw [hurwitz_hecke_columns_index (A.2.1.trans_ne (by exact_mod_cast (Fact.out:p.Prime).ne_zero)),A.2.1,Int.natAbs_natCast]
  obtain ⟨i,ie⟩:=hurwitz_hecke_orbit_surjective H idx
  have uq (k:HurwitzAdmissibleLine p A.val): k.val=i := by
    apply hurwitz_hecke_orbit_injective;rw [ie]
    by_contra ne
    have : H.FiniteIndex:=⟨idx.trans_ne (Fact.out:p.Prime).ne_zero⟩
    have h:=AddSubgroup.index_strictAnti (lt_of_le_of_ne k.property (Ne.symm ne))
    rw [hurwitz_hecke_orbit_index,idx] at h;exact lt_irrefl _ h
  have : Unique (HurwitzAdmissibleLine p A.val):=⟨⟨⟨i,ie.ge⟩⟩,fun k=>Subtype.ext (uq k)⟩
  exact Nat.card_unique

theorem hurwitz_hecke_square_line_count {p:ℕ} [Fact p.Prime] (A:HurwitzDetFull (p^2)):
    Nat.card (HurwitzAdmissibleLine p A.val)=if hurwitzHeckeColumns A.val=hurwitzHeckeScalarLattice p then p+1 else 1 := by
  let H:=hurwitzHeckeColumns A.val
  have idx:H.index=p^2:=by rw [hurwitz_hecke_columns_index (A.2.1.trans_ne (by exact_mod_cast pow_ne_zero 2 (Fact.out:p.Prime).ne_zero)),A.2.1,Int.natAbs_natCast]
  by_cases e:H=hurwitzHeckeScalarLattice p
  · rw [ite_eq_left e]
    let v:HurwitzAdmissibleLine p A.val≃HurwitzHeckeLine p:=
      ⟨Subtype.val,fun i=>⟨i,by change H≤_;rw [e];exact hurwitz_hecke_scalar_below i⟩,fun _=>rfl,fun _=>rfl⟩
    rw [Nat.card_congr v,Nat.card_eq_fintype_card];simp [HurwitzHeckeLine,ZMod.card]
  · rw [ite_eq_right e]
    obtain ⟨i,inc,uq⟩:=hurwitz_hecke_unique_intermediate idx e
    have : Unique (HurwitzAdmissibleLine p A.val):={default:=⟨i,inc⟩,uniq:=fun j=>Subtype.ext (uq j j.prop)}
    exact Nat.card_unique

end YoungWu
end

-- HeckeScalarMatrixEquiv
section
open Matrix
open scoped Classical ENNReal
namespace YoungWu

theorem hurwitz_hecke_columns_scalar {p:ℕ} [Fact p.Prime] (A:HurwitzDetFull (p^2)):
    hurwitzHeckeColumns A.val=hurwitzHeckeScalarLattice p ↔ ∀i j,(p:ℤ)∣A.val i j := by
  have e:A.val 0 0*A.val 1 1-A.val 0 1*A.val 1 0=(p:ℤ)^2:=by
    simpa only [Matrix.det_fin_two,Nat.cast_pow] using A.2.1
  have h:=hurwitz_hecke_matrix_cyclic e
  have idx:(hurwitzHeckeColumns A.val).index=p^2:=by
    rw [hurwitz_hecke_columns_index (A.2.1.trans_ne (by exact_mod_cast pow_ne_zero 2 (Fact.out:p.Prime).ne_zero)),A.2.1,Int.natAbs_natCast]
  change hurwitzHeckeColumns A.val∈hurwitzHeckeCyclicSphere p ↔ _ at h
  rw [hurwitz_hecke_cyclic_sphere_mem,and_iff_right (show (hurwitzHeckeColumns A.val).index=p^2 from idx),
    hurwitz_hecke_cyclic_iff (show (hurwitzHeckeColumns A.val).index=p^2 from idx)] at h
  have h':=not_congr h
  simp only [ne_eq,not_not] at h'
  rw [h']
  exact ⟨fun ⟨a,b,c,d⟩ i j=>by fin_cases i <;> fin_cases j <;> assumption,fun h=>⟨h 0 0,h 0 1,h 1 0,h 1 1⟩⟩

def hurwitzHeckeScaledIntegral (p:ℕ) (γ:HurwitzIntSL):HurwitzDetFull (p^2):=
  ⟨(p:ℤ) • (γ:HurwitzIntMatrix),by rw [Matrix.det_smul,γ.det_coe,mul_one,Nat.cast_pow,Fintype.card_fin],Or.inl rfl⟩

def hurwitzHeckeForgetCyclic {p:ℕ} (A:HurwitzHeckeIntegralLayer (p^2) p):HurwitzDetFull (p^2):=
  ⟨A.val,A.2.1,Or.inl rfl⟩

noncomputable def hurwitzHeckeSquareLayers (p:ℕ) [Fact p.Prime]:
    (HurwitzIntSL ⊕ HurwitzHeckeIntegralLayer (p^2) p)≃HurwitzDetFull (p^2):=by
  let F:HurwitzIntSL ⊕ HurwitzHeckeIntegralLayer (p^2) p→HurwitzDetFull (p^2):=Sum.elim (hurwitzHeckeScaledIntegral p) hurwitzHeckeForgetCyclic
  have pn:(p:ℤ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have no (A:HurwitzHeckeIntegralLayer (p^2) p):¬∀i j,(p:ℤ)∣A.val i j:=A.2.2.resolve_left (Fact.out:p.Prime).ne_zero
  have dv (γ:HurwitzIntSL) (i j:Fin 2):(p:ℤ)∣(hurwitzHeckeScaledIntegral p γ).val i j:=⟨γ i j,rfl⟩
  apply Equiv.ofBijective F
  constructor
  · rintro (γ|A) (δ|B) e
    · apply congrArg Sum.inl;apply Subtype.ext;ext i j
      exact mul_left_cancel₀ pn (congrArg (fun z:HurwitzDetFull (p^2)=>z.val i j) e)
    · exfalso;apply no B;intro i j;change (p:ℤ)∣(F (.inr B)).val i j;rw [←e];exact dv γ i j
    · exfalso;apply no A;intro i j;change (p:ℤ)∣(F (.inr A)).val i j;rw [e];exact dv δ i j
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun u:HurwitzDetFull (p^2)=>u.val) e))
  · intro A
    by_cases all:∀i j,(p:ℤ)∣A.val i j
    · let X:HurwitzIntMatrix:=Matrix.of (fun i j=>(all i j).choose)
      have e:A.val=(p:ℤ) • X:=by ext i j;exact (all i j).choose_spec
      have d:=A.2.1
      rw [e,Matrix.det_smul,Fintype.card_fin,Nat.cast_pow] at d
      have xd:X.det=1:=mul_left_cancel₀ (pow_ne_zero 2 pn) (d.trans (mul_one _).symm)
      exact ⟨.inl ⟨X,xd⟩,Subtype.ext e.symm⟩
    · exact ⟨.inr ⟨A.val,A.2.1,Or.inr all⟩,rfl⟩

theorem hurwitz_hecke_square_scalar_sum (p:ℕ) [Fact p.Prime] (F:HurwitzIntMatrix→ℝ≥0∞):
    (∑'i:HurwitzHeckeLine p,∑'A:HurwitzDetFull p,F (hurwitzHeckeBasisMatrix i*A.val))=
      ((p+1):ℝ≥0∞)*(∑'γ:HurwitzIntSL,F (hurwitzHeckeScaledIntegral p γ).val)+
      ∑'A:HurwitzHeckeIntegralLayer (p^2) p,F A.val := by
  rw [hurwitz_hecke_layer_fiber_sum (show p*p=p^2 by ring) F]
  let W (A:HurwitzDetFull (p^2)):=Nat.card (HurwitzAdmissibleLine p A.val) • F A.val
  change (∑'A,W A)=_
  rw [←(hurwitzHeckeSquareLayers p).tsum_eq W,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  congr 1
  · rw [←ENNReal.tsum_mul_left];apply tsum_congr;intro γ
    change Nat.card (HurwitzAdmissibleLine p (hurwitzHeckeScaledIntegral p γ).val) • _=_
    rw [hurwitz_hecke_square_line_count,ite_eq_left ((hurwitz_hecke_columns_scalar _).mpr (fun i j=>⟨γ i j,rfl⟩)),nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rfl
  · apply tsum_congr;intro A
    change Nat.card (HurwitzAdmissibleLine p (hurwitzHeckeForgetCyclic A).val) • _=_
    have no:=A.2.2.resolve_left (Fact.out:p.Prime).ne_zero
    rw [hurwitz_hecke_square_line_count,ite_eq_right (fun eq=>no ((hurwitz_hecke_columns_scalar _).mp eq)),one_smul]
    rfl

end YoungWu
end

-- HeckePrimitivity
section
namespace YoungWu

def HurwitzLatticePrimitive (H : AddSubgroup (ℤ×ℤ)) (z : ℤ×ℤ) : Prop :=
  z∈H ∧ ∀ (n:ℕ), 2≤n → ∀ w∈H, n • w ≠ z

theorem hurwitz_hecke_primitive_ambient {p : ℕ} [Fact p.Prime]
    (L : Option (ZMod p)) (z : ℤ×ℤ) (yz : (z.2:ZMod p)≠0) (hz : z∈hurwitzHeckeOrbitLattice L) :
    HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice L) z ↔
      ∀ (n:ℕ), 2≤n → ∀ w:ℤ×ℤ, n • w ≠ z := by
  refine ⟨?_,fun h=>⟨hz,fun n hn w _=>h n hn w⟩⟩
  rintro ⟨_,prim⟩ n hn w he
  have n0 : (n:ZMod p)≠0 := by
    intro nn
    apply yz
    rw [←he]
    simp [nsmul_eq_mul,nn]
  have eqv := congrArg (hurwitzHeckeProjection L) he
  have hz' : hurwitzHeckeProjection L z=0 := hz
  rw [map_nsmul,hz',nsmul_eq_mul] at eqv
  exact prim n hn w ((mul_eq_zero.mp eqv).resolve_left n0) he

private theorem prim_nat (x y : ℕ) :
    (∀ n:ℕ, 2≤n → ∀ w:ℤ×ℤ, n • w ≠ ((x:ℤ),(y:ℤ))) ↔ x.Coprime y := by
  constructor
  · intro prim
    by_cases g0 : x.gcd y=0
    · obtain ⟨rfl,rfl⟩:=Nat.gcd_eq_zero_iff.mp g0
      exact False.elim (prim 2 (by decide) (0,0) (by simp))
    by_contra notc
    have gn : 2 ≤ x.gcd y := by
      change x.gcd y≠1 at notc
      omega
    obtain ⟨u,eu⟩ := Nat.gcd_dvd_left x y
    obtain ⟨v,ev⟩ := Nat.gcd_dvd_right x y
    apply prim (x.gcd y) gn ((u:ℤ),(v:ℤ))
    ext
    · change (x.gcd y:ℤ)*u = x
      exact_mod_cast eu.symm
    · change (x.gcd y:ℤ)*v = y
      exact_mod_cast ev.symm
  · intro cp n hn w eqv
    have hx := congrArg (fun q:ℤ×ℤ=>q.1) eqv
    have hy := congrArg (fun q:ℤ×ℤ=>q.2) eqv
    change (n:ℤ)*w.1=x at hx
    change (n:ℤ)*w.2=y at hy
    have dx : (n:ℤ)∣x := ⟨w.1,hx.symm⟩
    have dy : (n:ℤ)∣y := ⟨w.2,hy.symm⟩
    have d : n∣x.gcd y := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp dx) (Int.natCast_dvd_natCast.mp dy)
    rw [cp.gcd_eq_one] at d
    exact (by omega : n≠1) (Nat.dvd_one.mp d)

theorem hurwitz_hecke_box_primitivity {p : ℕ} [Fact p.Prime] (L : Option (ZMod p))
    (x y : ℕ) (yu : (y:ZMod p)≠0) (hz : ((x:ℤ),(y:ℤ))∈hurwitzHeckeOrbitLattice L) :
    HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice L) ((x:ℤ),(y:ℤ)) ↔ x.Coprime y :=
  (hurwitz_hecke_primitive_ambient L _ (by simpa using yu) hz).trans (prim_nat x y)

theorem hurwitz_hecke_box_negative_primitivity {p : ℕ} [Fact p.Prime] (L : Option (ZMod p))
    (x y : ℕ) (yu : (y:ZMod p)≠0) (hz : (-(x:ℤ),(y:ℤ))∈hurwitzHeckeOrbitLattice L) :
    HurwitzLatticePrimitive (hurwitzHeckeOrbitLattice L) (-(x:ℤ),(y:ℤ)) ↔ x.Coprime y := by
  rw [hurwitz_hecke_primitive_ambient L _ (by simpa using yu) hz,←prim_nat]
  constructor <;> intro all n hn w eqv <;> apply all n hn (-w.1,w.2) <;>
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (n • w.1,n • w.2)=_ from eqv) <;>
    ext <;> simp_all [nsmul_eq_mul]

end YoungWu
end

-- SingleCompletion
section
open Finset
namespace YoungWu
open private long_dft_invert from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
open private range_residue_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem hurwitz_single_completion {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (k u A B v : ℕ) (vn : (v:ZMod p)≠0) :
    (p:ℂ)*(∑ h∈Ioc A B,hurwitzFkmKernel a k h u v)=
      (∑ r∈Ico 1 p,hurwitzIntervalDft p A B r*ZMod.stdAddChar ((a:ZMod p)*(k:ZMod p)*(u:ZMod p)*(r:ZMod p)*(v:ZMod p)⁻¹))-
      ((B-A:ℕ):ℂ)*((p:ℂ)-1)⁻¹ := by
  let x := (a:ZMod p)*(k:ZMod p)*(u:ZMod p)*(v:ZMod p)⁻¹
  let F:=oppositeResidueWeight (p:=p) (Ioc A B) (fun _=>1)
  have z:=long_dft_invert F x
  change (∑ r : ZMod p,hurwitzIntervalDft p A B r*ZMod.stdAddChar (x*r))=(p:ℂ)*F x at z
  rw [← range_residue_sum,Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos] at z
  simp only [Nat.cast_zero,mul_zero,AddChar.map_zero_eq_one,mul_one] at z
  have f0 : hurwitzIntervalDft p A B 0=((B-A:ℕ):ℂ) := by simp [hurwitz_interval_dft_value,MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.intervalFourier]
  rw [f0] at z
  have eq {h : ℕ} : (h:ZMod p)*v=(a:ZMod p)*(k:ZMod p)*u ↔ (h:ZMod p)=x := by
    dsimp only [x];rw [←div_eq_mul_inv,eq_div_iff vn]
  simp only [hurwitzFkmKernel,eq,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc]
  have frac : (p:ℂ)*((p:ℂ)-1)⁻¹=1+((p:ℂ)-1)⁻¹ := by
    have pp:1<(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_lt
    have nz : (p:ℂ)-1≠0 := fun q=>by have h:=congrArg Complex.re q;simp at h;linarith
    field_simp [nz];ring
  have rep : F x=∑ h∈Ioc A B,if (h:ZMod p)=x then 1 else 0 := rfl
  rw [mul_sub,←rep,←z,show (p:ℂ)*(((B-A:ℕ):ℂ)*((p:ℂ)-1)⁻¹)=((B-A:ℕ):ℂ)*((p:ℂ)*((p:ℂ)-1)⁻¹) by ring,frac]
  have sums : (∑ r∈Ico 1 p,hurwitzIntervalDft p A B r*ZMod.stdAddChar (x*(r:ZMod p)))=
      ∑ r∈Ico 1 p,hurwitzIntervalDft p A B r*ZMod.stdAddChar ((a:ZMod p)*(k:ZMod p)*(u:ZMod p)*(r:ZMod p)*(v:ZMod p)⁻¹) := by
    apply sum_congr rfl;intro r _;congr 2;dsimp only [x];ring
  rw [sums];ring

end YoungWu
end

-- KswxSpectrum
section
open Finset Real
namespace YoungWu

theorem hurwitz_kswx_spectrum {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D V : ℕ) [Fact p.Prime],3≤p → 0<M → M≤p → 0<U → U≤p → A<B → 0<V → D+V<p →
    ∀ (a : (ZMod p)ˣ) (f g h : ℕ→ℂ),
    (∀ m∈Icc 1 M,‖f m‖≤1) → (∀ u∈Icc 1 U,‖g u‖≤1) → (∀ t∈Ioc D (D+V),‖h t‖≤1) →
    ‖∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈Ico 1 p,
       (f m*hurwitzIntervalDft p A B r)*(g u*∑ t∈Ioc D (D+V),h t*hurwitzSinglePhase (a:ZMod p) m u r t)‖≤
      C*((Nat.log 2 p+1:ℕ):ℝ)*(p:ℝ)^ε*hurwitzSingleKswxCost p M U ((B-A:ℕ):ℝ) V := by
  obtain ⟨C,cp,pk⟩:=hurwitz_kswx_packet he
  refine ⟨2*C,by positivity,fun p M U A B D V _ p3 m0 mp u0 up ab v0 dv a f g h hf hg hh=>?_⟩
  let c:ℤ := (a:ZMod p).val
  have ca : (c:ZMod p)=(a:ZMod p) := by simp [c]
  have cc : c.natAbs.Coprime p := (ZMod.isUnit_iff_coprime (a:ZMod p).val p).mp (by simp)
  let F:=hurwitzIntervalDft p A B
  let W (r : ZMod p) (u m : ℕ) := (f m*F r)*(g u*∑ t∈Ioc D (D+V),h t*hurwitzSinglePhase (a:ZMod p) m u r t)
  let K (r : ZMod p) := ∑ u∈Icc 1 U,∑ m∈Icc 1 M,W r u m
  have swap (I : Finset ℕ) (z : ℕ→ZMod p) :
      (∑ r∈I,K (z r))=∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈I,W (z r) u m := by
    dsimp only [K];rw [sum_comm (s:=I) (t:=Icc 1 U)];apply sum_congr rfl;intro u _;rw [sum_comm]
  have band (b : Bool) (i : ℕ) := pk p M U D V p3 m0 mp u0 up v0 dv c cc f g h hf hg hh
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ab)) b i F (fun r hr=>hurwitz_interval_dft_envelope _ _ hr)
  change ‖∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈Ico 1 p,W (r:ZMod p) u m‖≤_
  have t0:=swap (Ico (1:ℕ) p) (fun r:ℕ=>(r:ZMod p))
  rw [←t0,hurwitz_opposite_packet_sum K]
  calc
    _ ≤ ∑ _b : Bool,∑ _i∈range (Nat.log 2 p+1),C*(p:ℝ)^ε*hurwitzSingleKswxCost p M U ((B-A:ℕ):ℝ) V := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro b _
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
      have t1:=swap (hurwitzOppositePacket p b i) (fun r:ℕ=>hurwitzOppositeSign b*(r:ZMod p))
      rw [t1]
      simpa only [ca] using band b i
    _ = _ := by simp only [sum_const,card_range,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat];ring

end YoungWu
end

-- KswxTransform
section
open Finset Real
namespace YoungWu

theorem hurwitz_kswx_rectangle_transform {p M U A B D E : ℕ} [Fact p.Prime]
    (a : (ZMod p)ˣ) (ep : E<p) (f g : ℕ→ℂ) :
    (p:ℂ)*hurwitzOppositeIntervalCell a M U A B D E f g =
      (∑ u∈Icc 1 U,∑ m∈Icc 1 M,∑ r∈Ico 1 p,
        (f m*hurwitzIntervalDft p A B r)*(g u*∑ t∈Ioc D E,hurwitzSinglePhase (a:ZMod p) m u r t))-
      ((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ) := by
  let I:=Ioc A B
  let J:=Ioc D E
  let F:=hurwitzIntervalDft p A B
  let T (m u:ℕ) (r:ZMod p) (t:ℕ):=hurwitzSinglePhase (a:ZMod p) m u r t
  let H:ℂ:=(B-A:ℕ)
  let V:ℂ:=(E-D:ℕ)
  let c:=((p:ℂ)-1)⁻¹
  have row (m u:ℕ) : (p:ℂ)*hurwitzOppositePrimitiveRow a I J (fun _=>1) (fun _=>1) m u =
      (∑ r∈Ico 1 p,F r*∑ t∈J,T m u r t)-H*c*V := by
    have e : hurwitzOppositePrimitiveRow a I J (fun _=>1) (fun _=>1) m u =
        ∑ t∈J,∑ h∈I,hurwitzFkmKernel a m h u t := by
      rw [sum_comm];unfold hurwitzOppositePrimitiveRow hurwitzFkmKernel
      simp only [one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul];ring
    rw [e,mul_sum]
    have elem (t : ℕ) (ht : t∈J) : (p:ℂ)*∑ h∈I,hurwitzFkmKernel a m h u t =
        (∑ r∈Ico 1 p,F r*T m u r t)-H*c := by
      apply hurwitz_single_completion
      intro z;have v:=congrArg ZMod.val z
      rw [ZMod.val_natCast_of_lt ((mem_Ioc.mp ht).2.trans_lt ep),ZMod.val_zero] at v
      have l:=(mem_Ioc.mp ht).1;omega
    rw [sum_congr rfl elem,sum_sub_distrib,sum_comm (s:=J) (t:=Ico 1 p)]
    simp only [←mul_sum,sum_const,nsmul_eq_mul,J,Nat.card_Ioc,V];ring
  change (p:ℂ)*(∑ m∈Icc 1 M,∑ u∈Icc 1 U,f m*g u*hurwitzOppositePrimitiveRow a I J (fun _=>1) (fun _=>1) m u)=_
  rw [mul_sum]
  simp_rw [mul_sum (Icc 1 U)]
  have elem (m u : ℕ) : (p:ℂ)*(f m*g u*hurwitzOppositePrimitiveRow a I J (fun _=>1) (fun _=>1) m u)=
    f m*g u*((p:ℂ)*hurwitzOppositePrimitiveRow a I J (fun _=>1) (fun _=>1) m u) := by ring
  simp_rw [elem,row,mul_sub,sum_sub_distrib]
  rw [sum_comm (s:=Icc 1 U) (t:=Icc 1 M)]
  apply congrArg₂ (·-·)
  · apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
    rw [mul_sum];apply sum_congr rfl;intro r _;ring
  · rw [←mul_sum]
    change (∑ m∈Icc 1 M,∑ u∈Icc 1 U,f m*g u*(H*c*V))=c*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*H*V
    simp only [←sum_mul,←mul_sum];ring

end YoungWu
end

-- KswxNormalized
section
open Finset Real
namespace YoungWu
open private prefix_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

noncomputable def hurwitzSingleKswxProfile (P M U H V : ℝ) :=
    hurwitzSingleKswxCost P M U H V/P^2+M*U/P

theorem hurwitz_kswx_normalized {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime],3≤p → M<p → 0<U → U<p → A<B → B<p → D<E → E<p →
    ∀ (a : (ZMod p)ˣ) (f g : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ‖hurwitzOppositeIntervalCell a M U A B D E f g‖/(p:ℝ)≤
      C*(p:ℝ)^ε*hurwitzSingleKswxProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ) := by
  obtain ⟨C,cp,S⟩:=hurwitz_kswx_spectrum (show 0<ε/2 by linarith)
  obtain ⟨T,tp,Lg⟩:=hurwitz_fkm_log_budget (show 0<ε/2 by linarith)
  refine ⟨C*T+2,by positivity,fun p M U A B D E _ p3 mp u0 up ab bp de ep a f g hf hg=>?_⟩
  let P:ℝ:=p
  let H:ℝ:=(B-A:ℕ)
  let V:ℝ:=(E-D:ℕ)
  let Q:=hurwitzSingleKswxCost P M U H V
  let X:=‖hurwitzOppositeIntervalCell a M U A B D E f g‖
  have pp:0<P := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1 : 1≤P := by dsimp only [P];exact_mod_cast (Fact.out:p.Prime).pos
  have p2 : 2≤P := by dsimp only [P];exact_mod_cast (Fact.out:p.Prime).two_le
  have q0 : 0≤Q := by dsimp only [Q,hurwitzSingleKswxCost,hurwitzKswxLength,H,V,P];positivity
  have ee : 1≤P^ε := one_le_rpow p1 he.le
  by_cases m0:0<M
  · have ev : D+(E-D)=E := Nat.add_sub_of_le de.le
    have b:=S p M U A B D (E-D) p3 m0 mp.le u0 up.le ab (Nat.sub_pos_of_lt de) (by rwa [ev]) a f g (fun _=>1) hf hg (by simp)
    rw [ev] at b
    simp only [one_mul] at b
    have n1 : ‖((p:ℂ)-1)⁻¹‖=(P-1)⁻¹ := by
      rw [norm_inv,show (p:ℂ)-1=((P-1:ℝ):ℂ) by dsimp [P];push_cast;rfl,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    have c : (P-1)⁻¹≤2/P := by rw [←one_div,div_le_div_iff₀ (by linarith) pp];linarith
    have hP : H≤P := Nat.cast_le.mpr ((Nat.sub_le ..).trans bp.le)
    have vP : V≤P := Nat.cast_le.mpr ((Nat.sub_le ..).trans ep.le)
    have rank : ‖((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ)‖ ≤ 2*(M:ℝ)*U*P := by
      simp only [norm_mul,Complex.norm_natCast,n1]
      change (P-1)⁻¹*_ * _*H*V≤_
      calc
        _ ≤ (2/P)*(M:ℝ)*U*P*P := by gcongr <;> first | exact prefix_bound hf | exact prefix_bound hg
        _ = _ := by field_simp
    let j:ℝ:=(Nat.log 2 p+1:ℕ)
    have lg : j≤T*P^(ε/2) := by
      apply le_trans _ (Lg (p:=p) (Fact.out:p.Prime).pos)
      have j1 : 1≤j := by dsimp only [j];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 p)]
      have ll : 1 ≤ sqrt (3+2*log P) := by
        apply (le_sqrt (by norm_num) (by linarith [log_nonneg p1])).mpr;linarith [log_nonneg p1]
      calc
        _ ≤ j^2 := by nlinarith
        _ ≤ j^2*sqrt (3+2*log P) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ll (sq_nonneg j)
    have tr:=congrArg norm (hurwitz_kswx_rectangle_transform (M:=M) (U:=U) (A:=A) (B:=B) (D:=D) a ep f g)
    simp only [norm_mul,Complex.norm_natCast] at tr
    have w : P*X≤C*j*P^(ε/2)*Q+2*(M:ℝ)*U*P := by
      rw [show P*X=_ from tr];exact (norm_sub_le ..).trans (add_le_add b rank)
    have pw : P^(ε/2)*P^(ε/2)=P^ε := by rw [←rpow_add pp];congr 1;ring
    change X/P ≤ (C*T+2)*P^ε*(Q/P^2+(M:ℝ)*U/P)
    calc
      _ = (P*X)/P^2 := by field_simp [pp.ne']
      _ ≤ (C*(T*P^(ε/2))*P^(ε/2)*Q+2*(M:ℝ)*U*P)/P^2 := by
        apply div_le_div_of_nonneg_right (w.trans _) (sq_nonneg _)
        gcongr
      _ = C*T*P^ε*(Q/P^2)+2*((M:ℝ)*U/P) := by rw [show C*(T*P^(ε/2))*P^(ε/2)=C*T*(P^(ε/2)*P^(ε/2)) by ring,pw];field_simp [pp.ne']
      _ ≤ _ := by
        have t:=mul_le_mul_of_nonneg_right ee (show 0≤(M:ℝ)*U/P by positivity)
        nlinarith only [t,mul_nonneg (show 0≤P^ε by positivity) (div_nonneg q0 (sq_nonneg P)),
          mul_nonneg (show 0≤C*T*P^ε by positivity) (show 0≤(M:ℝ)*U/P by positivity)]
  · have z : M=0 := by omega
    subst M;simp [hurwitzOppositeIntervalCell,hurwitzSingleKswxProfile,hurwitzSingleKswxCost]
end YoungWu
end

-- KswxVariation
section
open Real Finset
namespace YoungWu
open private matrix_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

theorem hurwitz_kswx_variation {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p M U A B D E : ℕ) [Fact p.Prime], 0<A → M<p → 0<U → U<p → B<p → E<p →
    ∀ (a : (ZMod p)ˣ) (f g F G : ℕ→ℂ),(∀ k∈Icc 1 M,‖f k‖≤1) → (∀ k∈Icc 1 U,‖g k‖≤1) →
    ‖∑ h∈Ioc A B,∑ v∈Ioc D E,(F h*G v)*hurwitzOppositeMatrix a M U f g h v‖≤
      (C*(p:ℝ)^ε*hurwitzSingleKswxProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ)*p)*
        hurwitzWindowVariation A B F*hurwitzWindowVariation D E G := by
  obtain ⟨C,cp,w⟩:=hurwitz_kswx_normalized et
  refine ⟨C,cp,fun p M U A B D E _ a0 mp u0 up bp ep a f g F G hf hg=>?_⟩
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have z : 0≤hurwitzSingleKswxProfile p M U ((B-A:ℕ):ℝ) ((E-D:ℕ):ℝ) := by unfold hurwitzSingleKswxProfile hurwitzSingleKswxCost hurwitzKswxLength;positivity
  apply hurwitz_rectangle_abel _ _ _ _ _ _ _ (by positivity)
  intro x hx y hy
  rw [matrix_sum]
  have h:=w p M U A x D y (by have :=(mem_Ioc.mp hx).1;have :=(mem_Ioc.mp hx).2;omega) mp u0 up (mem_Ioc.mp hx).1 ((mem_Ioc.mp hx).2.trans_lt bp)
    (mem_Ioc.mp hy).1 ((mem_Ioc.mp hy).2.trans_lt ep) a f g hf hg
  apply ((div_le_iff₀ pp).mp h).trans
  have bx : (((x-A:ℕ):ℝ))≤((B-A:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_right (mem_Ioc.mp hx).2 _)
  have ey : (((y-D:ℕ):ℝ))≤((E-D:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_right (mem_Ioc.mp hy).2 _)
  unfold hurwitzSingleKswxProfile hurwitzSingleKswxCost hurwitzKswxLength
  gcongr

end YoungWu
end

-- KswxMellinBox
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu

theorem hurwitz_kswx_mellin_box {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0<C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],0<H → H≤B → B≤3*H → B<p → 0<V → V≤E → E≤3*V → E<p →
    0<K → M<p → 0<L → 0<U → U<p → ∀ (a : (ZMod p)ˣ) (x y : ℝ),
    ‖∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzAreaMonomial (hurwitzFkmFirstArea b) (vertical 1 x)*
          conj (hurwitzAreaMonomial (hurwitzFkmSecondArea b) (vertical 1 y)))‖≤
      (C*(p:ℝ)^ε*hurwitzSingleKswxProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p*
        ((H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))))*
      (1+|x|)*(1+|y|) := by
  obtain ⟨C,cp,win⟩:=hurwitz_kswx_variation et
  refine ⟨16*C,by positivity,fun p H B V E K M L U _ hp hb bl bp vp ve el ep kp mp lp u0 up a x y=>?_⟩
  let F (n:ℕ):=hurwitzAreaMonomial n (vertical 1 x)
  let G (n:ℕ):=conj (hurwitzAreaMonomial n (vertical 1 y))
  let S:ℝ:=(K:ℝ)^(-(3/2:ℝ))
  let T:ℝ:=(L:ℝ)^(-(3/2:ℝ))
  have S0 : 0<S := rpow_pos_of_pos (Nat.cast_pos.mpr kp) _
  have T0 : 0<T := rpow_pos_of_pos (Nat.cast_pos.mpr lp) _
  let f (n:ℕ):=if K<n then F n/(S:ℂ) else 0
  let g (n:ℕ):=if L<n then G n/(T:ℂ) else 0
  have hf (n : ℕ) (_ : n∈Icc 1 M) : ‖f n‖≤1 := by
    dsimp only [f];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg S0.le]
      apply (div_le_one S0).mpr;rw [show ‖F n‖=_ from hurwitz_fkm_monomial_size (kp.trans h) x]
      exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr h.le) (by norm_num)
    · simp
  have hg (n : ℕ) (_ : n∈Icc 1 U) : ‖g n‖≤1 := by
    dsimp only [g];split_ifs with h
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg T0.le]
      apply (div_le_one T0).mpr;dsimp only [G];rw [RCLike.norm_conj,hurwitz_fkm_monomial_size (lp.trans h)]
      exact rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr lp) (Nat.cast_le.mpr h.le) (by norm_num)
    · simp
  let J:=C*(p:ℝ)^ε*hurwitzSingleKswxProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p
  have prof : 0≤hurwitzSingleKswxProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ) := by unfold hurwitzSingleKswxProfile hurwitzSingleKswxCost hurwitzKswxLength;positivity
  have J0 : 0≤J := by dsimp only [J];positivity
  have w:=win p M U H B V E hp mp u0 up bp ep a f g F G hf hg
  have sf: (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr S0.ne'
  have tf: (T:ℂ)≠0 := Complex.ofReal_ne_zero.mpr T0.ne'
  have eq : (∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzAreaMonomial (hurwitzFkmFirstArea b) (vertical 1 x)*
          conj (hurwitzAreaMonomial (hurwitzFkmSecondArea b) (vertical 1 y))))=
    ((S:ℂ)*(T:ℂ))*(∑ h∈Ioc H B,∑ v∈Ioc V E,(F h*G v)*hurwitzOppositeMatrix a M U f g h v) := by
    simp only [hurwitzFkmBox,sum_product,hurwitzOppositeMatrix,mul_sum]
    apply sum_congr rfl;intro h hh;apply sum_congr rfl;intro v hv
    apply sum_congr rfl;intro m hm;apply sum_congr rfl;intro u hu
    simp only [hurwitzFkmFirstArea,hurwitzFkmSecondArea,hurwitzFkmBoxCoefficient,f,g,F,G]
    rw [hurwitz_fkm_monomial_mul (hp.trans (mem_Ioc.mp hh).1) (mem_Icc.mp hm).1,
      hurwitz_fkm_monomial_mul (vp.trans (mem_Ioc.mp hv).1) (mem_Icc.mp hu).1,map_mul]
    by_cases km : K < m <;> by_cases lu : L<u <;> simp only [km,lu,and_self,true_and,false_and,ite_true,ite_false,zero_mul,mul_zero]
    field_simp [sf,tf]
  rw [eq,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg S0.le,Real.norm_of_nonneg T0.le]
  apply (mul_le_mul_of_nonneg_left w (mul_nonneg S0.le T0.le)).trans
  have fv:=hurwitz_fkm_monomial_variation hp hb bl x
  have gv:=hurwitz_fkm_monomial_variation vp ve el y
  change hurwitzWindowVariation H B F≤_ at fv
  have gv' : hurwitzWindowVariation V E G≤_ := (hurwitz_window_variation_conj ..).le.trans gv
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left fv J0) gv'
    (hurwitz_window_variation_nonneg ..) (by positivity)) (mul_nonneg S0.le T0.le)).trans_eq
  dsimp only [J,S,T];ring

end YoungWu
end

-- KswxRadialBox
section
open Finset Real
open scoped ComplexConjugate Classical
namespace YoungWu

theorem hurwitz_kswx_radial_box {ε : ℝ} (et : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],0<H → H≤B → B≤3*H → B<p → 0<V → V≤E → E≤3*V → E<p →
    0<K → M<p → 0<L → 0<U → U<p → 0<d → 0<e → ∀ (a : (ZMod p)ˣ) (s t : Bool),
    ‖∑ b∈hurwitzFkmBox H B V E M U,hurwitzFkmBoxCoefficient a K L b*
        (hurwitzMellinAreaWeight p s (d^2*hurwitzFkmFirstArea b)*
          conj (hurwitzMellinAreaWeight p t (e^2*hurwitzFkmSecondArea b)))‖≤
      C*(p:ℝ)^ε*hurwitzSingleKswxProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)*p^3*
        (((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))*
        (H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))) := by
  obtain ⟨T,tp,integ⟩:=hurwitz_fkm_physical_integrator
  obtain ⟨C,cp,poly⟩:=hurwitz_kswx_mellin_box et
  refine ⟨T*C,by positivity,fun p H B V E K M L U d e _ hp hb bl bp vp ve el ep kp mp lp u0 up dp e0 a s t=>?_⟩
  let S:=hurwitzFkmBox H B V E M U
  let Z:=hurwitzFkmBoxCoefficient a K L
  let Q:=hurwitzSingleKswxProfile p M U ((B-H:ℕ):ℝ) ((E-V:ℕ):ℝ)
  let X:=C*(p:ℝ)^ε*Q*p*((H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ)))
  let D:=((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))
  have q0 : 0≤Q := by dsimp only [Q,hurwitzSingleKswxProfile,hurwitzSingleKswxCost,hurwitzKswxLength];positivity
  have dd:=pow_pos dp 2
  have ee:=pow_pos e0 2
  have z:=integ (Fact.out : p.Prime).pos S (fun b=>d^2*hurwitzFkmFirstArea b) (fun b=>e^2*hurwitzFkmSecondArea b)
    Z s t (B:=D*X) (by dsimp only [D,X];positivity)
    (fun b bh=>⟨Nat.mul_pos dd (hurwitz_fkm_box_areas bh).1,Nat.mul_pos ee (hurwitz_fkm_box_areas bh).2⟩) (fun x y=>?_ )
  · apply z.trans_eq;dsimp only [D,X,Q];ring
  · let F (n:ℕ):=hurwitzAreaMonomial n (vertical 1 x)
    let G (n:ℕ):=conj (hurwitzAreaMonomial n (vertical 1 y))
    have eq : (∑ b∈S,Z b*(F (d^2*hurwitzFkmFirstArea b)*G (e^2*hurwitzFkmSecondArea b)))=
        (F (d^2)*G (e^2))*(∑ b∈S,Z b*(F (hurwitzFkmFirstArea b)*G (hurwitzFkmSecondArea b))) := by
      rw [mul_sum];apply sum_congr rfl;intro b bh
      obtain ⟨ll,rr⟩:=hurwitz_fkm_box_areas bh
      dsimp only [F,G];rw [hurwitz_fkm_monomial_mul dd ll,hurwitz_fkm_monomial_mul ee rr,map_mul];ring
    change ‖∑ b∈S,Z b*(F (d^2*hurwitzFkmFirstArea b)*G (e^2*hurwitzFkmSecondArea b))‖≤_
    rw [eq,norm_mul]
    have w:=poly p H B V E K M L U hp hb bl bp vp ve el ep kp mp lp u0 up a x y
    change ‖∑ b∈S,Z b*(F (hurwitzFkmFirstArea b)*G (hurwitzFkmSecondArea b))‖≤X*(1+|x|)*(1+|y|) at w
    have id : ‖F (d^2)*G (e^2)‖=D := by dsimp only [F,G,D];rw [norm_mul,RCLike.norm_conj,hurwitz_fkm_monomial_size dd,hurwitz_fkm_monomial_size ee]
    rw [id];exact (mul_le_mul_of_nonneg_left w (by dsimp only [D];positivity)).trans_eq (by ring)

end YoungWu
end

-- KswxEarlyBlock
section
open Real Finset
namespace YoungWu

theorem hurwitz_kswx_divisor_block_early {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime], 0<d → 0<e → d≤H → d≤K → e≤V → e≤L →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p →
    ∀ {W T δ : ℝ},0≤W → 0≤T → (p:ℝ)^2≤T*((H:ℝ)*K*V*L) →
    hurwitzSingleKswxProfile p M U B E≤(2+W)*(p:ℝ)^(-δ) →
    ∀ (phase : (ZMod p)ˣ) (s t : Bool),
    ‖hurwitzFkmDivisorBlock phase s t H B V E K M L U d e‖≤C*(2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε) := by
  obtain ⟨C,cp,R⟩:=hurwitz_kswx_radial_box ep
  refine ⟨C,cp,fun p H B V E K M L U d e _ dp e0 dh dk ev el hb bl bp ve eu ep' lu mp up {W T δ} wp tp mass prof phase s t=>?_⟩
  have pp:=(Fact.out : p.Prime).pos
  have p0:=Nat.cast_pos (α:=ℝ).mpr pp
  obtain ⟨hpos,_,bh⟩:=hurwitz_fkm_floor_bounds dp dh
  obtain ⟨vpos,_,ev'⟩:=hurwitz_fkm_floor_bounds e0 ev
  have r:=R p (H/d) (B/d) (V/e) (E/e) (K/d) (M/d) (L/e) (U/e) d e hpos (Nat.div_le_div_right hb) (bh B bl)
    ((Nat.div_le_self ..).trans_lt bp) vpos (Nat.div_le_div_right ve) (ev' E eu) ((Nat.div_le_self ..).trans_lt ep')
    (Nat.div_pos dk dp) ((Nat.div_le_self ..).trans_lt mp) (Nat.div_pos el e0) (Nat.div_pos (el.trans lu) e0)
    ((Nat.div_le_self ..).trans_lt up) dp e0 phase s t
  let Q:=hurwitzSingleKswxProfile p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ) ((B/d-H/d:ℕ):ℝ) ((E/e-V/e:ℕ):ℝ)
  let X:=(((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))*
      ((H/d:ℕ):ℝ)^(-(3/2:ℝ))*((K/d:ℕ):ℝ)^(-(3/2:ℝ))*((V/e:ℕ):ℝ)^(-(3/2:ℝ))*((L/e:ℕ):ℝ)^(-(3/2:ℝ)))
  have q:M/d≤M := Nat.div_le_self ..
  have u:U/e≤U := Nat.div_le_self ..
  have h:B/d-H/d≤B := (Nat.sub_le ..).trans (Nat.div_le_self ..)
  have v:E/e-V/e≤E := (Nat.sub_le ..).trans (Nat.div_le_self ..)
  have Qb : Q≤(2+W)*(p:ℝ)^(-δ) := by
    apply le_trans _ prof
    dsimp only [Q,hurwitzSingleKswxProfile,hurwitzSingleKswxCost,hurwitzKswxLength]
    gcongr
  have Xb:=hurwitz_fkm_rescaled_mass pp dp e0 dh dk ev el tp mass
  change (p:ℝ)^3*X≤(16*T)^(3/2:ℝ) at Xb
  apply r.trans
  change C*(p:ℝ)^ε*Q*p^3*X≤_
  calc
    _ = (C*(p:ℝ)^ε)*(Q*((p:ℝ)^3*X)) := by ring
    _ ≤ (C*(p:ℝ)^ε)*(((2+W)*(p:ℝ)^(-δ))*(16*T)^(3/2:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul Qb Xb (by dsimp only [X];positivity) (by positivity)
    _ = _ := by rw [rpow_add p0];ring

end YoungWu
end

-- FkmTailBlock
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu
open private reorder from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzFkmPhase (p : ℕ) [Fact p.Prime] (s : Bool) : (ZMod p)ˣ := if s then -1 else 1

private def box (H B V E K M L U d e : ℕ) :=
  (Ioc (K/d) (M/d) ×ˢ Ioc (H/d) (B/d)) ×ˢ (Ioc (V/e) (E/e) ×ˢ Ioc (L/e) (U/e))

private def hit (p : ℕ) (b : Bool) (z : (ℕ×ℕ)×(ℕ×ℕ)) :=
  ((z.2.1*z.1.2:ℕ):ZMod p)=(if b then -((z.1.1*z.2.2:ℕ):ZMod p) else ((z.1.1*z.2.2:ℕ):ZMod p))

private noncomputable def wt (p d e : ℕ) (s t : Bool) (z : (ℕ×ℕ)×(ℕ×ℕ)) :=
  hurwitzMellinAreaWeight p s (d^2*(z.1.1*z.1.2))*conj (hurwitzMellinAreaWeight p t (e^2*(z.2.1*z.2.2)))

private theorem box_split (p H B V E K M L U d e : ℕ) [Fact p.Prime] (b s t : Bool) :
    let S:=box H B V E K M L U d e
    let F:=wt p d e s t
    hurwitzFkmDivisorBlock (hurwitzFkmPhase p b) s t H B V E K M L U d e=
      (∑ z∈S.filter (hit p b),F z)-((p:ℂ)-1)⁻¹*(∑ z∈S,F z) := by
  classical
  intro S F;rw [hurwitzFkmDivisorBlock,reorder,sum_filter,mul_sum,←sum_sub_distrib]
  dsimp only [S,box];simp only [sum_product]
  apply sum_congr rfl;intro m _;apply sum_congr rfl;intro x _
  rw [sum_comm (s:=Ioc (L/e) (U/e)) (t:=Ioc (V/e) (E/e))]
  apply sum_congr rfl;intro y _;apply sum_congr rfl;intro n _
  have same : (x:ZMod p)*y=(hurwitzFkmPhase p b:ZMod p)*(m:ZMod p)*n ↔ hit p b ((m,x),(y,n)) := by
    cases b <;> simp [hit,hurwitzFkmPhase,mul_comm]
  simp only [hurwitzFkmKernel,same,F,wt,hurwitzFkmFirstArea,hurwitzFkmSecondArea,Nat.mul_comm x m]
  split <;> ring

private theorem scaled_lohi {d A B n : ℕ} (dp : 0<d) (m : n∈Ioc (A/d) (B/d)) :
    A<d*n ∧ d*n≤B := by
  have h:=mem_Ioc.mp m
  simpa only [Nat.mul_comm n d] using And.intro ((Nat.div_lt_iff_lt_mul dp).mp h.1) ((Nat.le_div_iff_mul_le dp).mp h.2)

private theorem dcap {p H B V E K M L U d e : ℕ} {W : ℝ} (dp : 0<d) (ep : 0<e)
    (wp : 0<W) (sep : M*U≤H*V) (cap : (M:ℝ)*B*U*E≤(W*p)^2) {z : (ℕ×ℕ)×(ℕ×ℕ)} (b : Bool)
    (hz : z∈(box H B V E K M L U d e).filter (hit p b)) :
    let a:=hurwitzCrossProducts z
    0<a.1 ∧ 0<a.2 ∧ a.1≠a.2 ∧ (a.2:ZMod p)=(if b then -(a.1:ZMod p) else a.1) ∧
    (a.1:ℝ)*a.2≤((p:ℝ)/((d:ℝ)*e/W))^2 := by
  obtain ⟨⟨m,x⟩,⟨y,n⟩⟩:=z
  obtain ⟨hz,hit'⟩:=mem_filter.mp hz
  simp only [box,mem_product] at hz
  obtain ⟨ml,mr⟩:=scaled_lohi dp hz.1.1
  obtain ⟨xl,xr⟩:=scaled_lohi dp hz.1.2
  obtain ⟨yl,yr⟩:=scaled_lohi ep hz.2.1
  obtain ⟨nl,nr⟩:=scaled_lohi ep hz.2.2
  have m0:=Nat.zero_lt_of_lt (mem_Ioc.mp hz.1.1).1
  have x0:=Nat.zero_lt_of_lt (mem_Ioc.mp hz.1.2).1
  have y0:=Nat.zero_lt_of_lt (mem_Ioc.mp hz.2.1).1
  have n0:=Nat.zero_lt_of_lt (mem_Ioc.mp hz.2.2).1
  have ne : m*n≠y*x := by
    intro eq
    have h:=(Nat.mul_le_mul mr nr).trans_lt (sep.trans_lt (Nat.mul_lt_mul_of_lt_of_lt xl yl))
    have bad : d*m*(e*n)=d*x*(e*y) := by
      calc
        _ = d*e*(m*n) := by ring
        _ = _ := by rw [eq];ring
    omega
  exact ⟨Nat.mul_pos m0 n0,Nat.mul_pos y0 x0,ne,hit',by
    change ((m*n:ℕ):ℝ)*(y*x:ℕ)≤_
    have area:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mr xr) nr) yr
    have ar : ((d:ℝ)*m)*(d*x)*(e*n)*(e*y)≤(M:ℝ)*B*U*E := by exact_mod_cast area
    have pos : 0 < (d:ℝ)*e := by positivity
    rw [show (p:ℝ)/((d:ℝ)*e/W)=(W*p)/((d:ℝ)*e) by field_simp [wp.ne',pos.ne'],div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    apply le_trans _ (ar.trans cap);push_cast;ring_nf;exact le_rfl⟩

theorem hurwitz_fkm_divisor_block_tail {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime], 0<d → 0<e → M*U≤H*V →
    ∀ {W : ℝ},0<W → W≤(d:ℝ)*e → (M:ℝ)*B*U*E≤(W*p)^2 → ∀ b s t : Bool,
    ‖hurwitzFkmDivisorBlock (hurwitzFkmPhase p b) s t H B V E K M L U d e‖≤C*W*(p:ℝ)^ε/((d:ℝ)*e)^2 := by
  obtain ⟨A,ap,coll⟩:=hurwitz_fkm_large_divisor_collisions ep
  obtain ⟨B',bp,mean⟩:=hurwitz_fkm_large_divisor_density ep
  refine ⟨A+B',add_nonneg ap bp,fun p H B V E K M L U d e _ dp e0 sep {W} wp cut cap b s t=>?_⟩
  let S:=box H B V E K M L U d e
  let F:=wt p d e s t
  let D:=(d:ℝ)*e/W
  have pp:=(Fact.out : p.Prime).pos
  have de:0<(d:ℝ)*e := by positivity
  have a:=coll p d e dp e0 b s t (D:=D) ((one_le_div wp).mpr cut) (S.filter (hit p b)) (fun z hz=>dcap dp e0 wp sep cap b hz)
  have fw (z : (ℕ×ℕ)×(ℕ×ℕ)) : ‖F z‖=‖hurwitzMellinAreaWeight p s (d^2*(z.1.1*z.1.2))‖*‖hurwitzMellinAreaWeight p t (e^2*(z.2.1*z.2.2))‖ := by dsimp only [F,wt];rw [norm_mul,RCLike.norm_conj]
  have mcap : (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤W*p := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt (Nat.cast_nonneg _)];linarith only [cap]
  have mu:=mean p d e M B U E dp e0 wp.le mcap s t
  have ind : ∑ z∈S,‖F z‖≤(∑ m∈Icc 1 (M/d),∑ h∈Icc 1 (B/d),‖hurwitzMellinAreaWeight p s (d^2*(h*m))‖)*
        (∑ n∈Icc 1 (U/e),∑ v∈Icc 1 (E/e),‖hurwitzMellinAreaWeight p t (e^2*(v*n))‖) := by
    let P:= (Icc 1 (M/d) ×ˢ Icc 1 (B/d)) ×ˢ (Icc 1 (E/e) ×ˢ Icc 1 (U/e))
    have inc : S⊆P := by
      intro z hz;simp only [S,box,mem_product,mem_Ioc] at hz
      simp only [P,mem_product,mem_Icc]
      exact ⟨⟨⟨Nat.zero_lt_of_lt hz.1.1.1,hz.1.1.2⟩,⟨Nat.zero_lt_of_lt hz.1.2.1,hz.1.2.2⟩⟩,
        ⟨⟨Nat.zero_lt_of_lt hz.2.1.1,hz.2.1.2⟩,⟨Nat.zero_lt_of_lt hz.2.2.1,hz.2.2.2⟩⟩⟩
    apply (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>norm_nonneg _)).trans_eq
    dsimp only [P];simp_rw [fw,sum_product]
    rw [sum_comm (s:=Icc 1 (U/e)) (t:=Icc 1 (E/e))]
    symm;rw [sum_mul];apply sum_congr rfl;intro m _
    rw [sum_mul];apply sum_congr rfl;intro x _
    rw [mul_sum];apply sum_congr rfl;intro y _
    rw [mul_sum];apply sum_congr rfl;intro n _;rw [Nat.mul_comm m x]
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  have nn : ‖((p:ℂ)-1)⁻¹‖=((p:ℝ)-1)⁻¹ := by
    rw [norm_inv,show (p:ℂ)-1=(((p:ℝ)-1:ℝ):ℂ) by push_cast;rfl,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr p1)]
  rw [box_split]
  apply (norm_sub_le ..).trans
  rw [norm_mul,nn]
  have x1:=((norm_sum_le ..).trans (by simpa only [fw] using a : ∑z∈S.filter (hit p b),‖F z‖≤_))
  rw [mul_assoc] at mu
  have x2:=((mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ind) (inv_nonneg.mpr (sub_nonneg.mpr p1))).trans mu)
  apply (add_le_add x1 x2).trans_eq
  dsimp only [D];field_simp [wp.ne',de.ne']

end YoungWu
end

-- KswxPrimitiveWindow
section
open Real Finset
namespace YoungWu

theorem hurwitz_kswx_primitive_window {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U Z : ℕ) [Fact p.Prime], 0<Z → Z≤H → Z≤K → Z≤V → Z≤L →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p → M*U≤H*V →
    ∀ {W T δ : ℝ},0<W → W≤(Z:ℝ) → 0≤T → (M:ℝ)*B≤W*p → (U:ℝ)*E≤W*p →
    (p:ℝ)^2≤T*((H:ℝ)*K*V*L) → hurwitzSingleKswxProfile p M U B E≤(2+W)*(p:ℝ)^(-δ) →
    ∀ phase s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p phase) s t H B V E K M L U‖≤
    C*((Z:ℝ)^2*((2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε))+W*(p:ℝ)^ε/Z) := by
  obtain ⟨A,ap,small⟩:=hurwitz_kswx_divisor_block_early ep
  obtain ⟨G,gp,large⟩:=hurwitz_fkm_divisor_block_tail ep
  refine ⟨A+4*G,by positivity,fun p H B V E K M L U Z _ z0 zh zk zv zl hb bl bp ve el eu lu mp up sep
    {W T δ} wp wz tp mh uv mass prof phase s t=>?_⟩
  have p0:=(Fact.out:p.Prime).pos
  let F:=hurwitzFkmDivisorBlock (hurwitzFkmPhase p phase) s t H B V E K M L U
  have cap : (M:ℝ)*B*U*E≤(W*p)^2 := by
    have m:=mul_le_mul mh uv (by positivity) (by positivity)
    calc
      _ = ((M:ℝ)*B)*((U:ℝ)*E) := by ring
      _ ≤ _ := m.trans_eq (by ring)
  let X:=(2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε)
  let Y:=W*(p:ℝ)^ε
  have x0 : 0≤X := by dsimp only [X];positivity
  have y0 : 0≤Y := by dsimp only [Y];positivity
  have g:=hurwitz_fkm_sieve_budget (M:=M) (U:=U) z0 F (mul_nonneg ap x0) (mul_nonneg gp y0)
    (fun d hd e he dz ez=>by
      apply (small p H B V E K M L U d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1 (dz.trans zh) (dz.trans zk)
        (ez.trans zv) (ez.trans zl) hb bl bp ve el eu lu mp up wp.le tp mass prof _ s t).trans_eq
      dsimp only [X];ring)
    (fun d hd e he lt=>by
      have z : Z≤d*e := by
        rcases lt with h|h
        · exact h.le.trans (Nat.le_mul_of_pos_right _ (mem_Icc.mp he).1)
        · exact h.le.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp hd).1)
      have w : W≤(d:ℝ)*e := wz.trans (by exact_mod_cast z)
      apply (large p H B V E K M L U d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1 sep wp w cap phase s t).trans_eq
      dsimp only [Y];ring)
  rw [hurwitz_fkm_primitive_reduction _ _ _ _ _ _ _ _ _ _ _ mp up]
  apply g.trans
  change (Z:ℝ)^2*(A*X)+4*(G*Y)/Z≤(A+4*G)*((Z:ℝ)^2*X+Y/Z)
  calc
    _=A*((Z:ℝ)^2*X)+(4*G)*(Y/Z) := by ring
    _≤(A+4*G)*((Z:ℝ)^2*X)+(A+4*G)*(Y/Z) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg (sq_nonneg _) x0)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap) (div_nonneg y0 (Nat.cast_nonneg _))
    _=_ := by ring

end YoungWu
end

-- KswxUniformCost
section
open Finset Real
namespace YoungWu

theorem hurwitz_kswx_primitive_uniform {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ {W T : ℝ},1≤W → 0≤T → ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p → M*U≤H*V →
    (M:ℝ)*B≤W*p → (U:ℝ)*E≤W*p → (p:ℝ)^2≤T*((H:ℝ)*K*V*L) →
    ∀ {δ : ℝ},hurwitzSingleKswxProfile p M U B E≤(2+W)*(p:ℝ)^(-δ) →
    let X:=(p:ℝ)^(δ/3)
    2*W≤X → X≤H → X≤K → X≤V → X≤L →
    ∀ sg s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p sg) s t H B V E K M L U‖≤
      C*((2+W)*(16*T)^(3/2:ℝ)+2*W)*(p:ℝ)^(-δ/3+ε) := by
  obtain ⟨C,cp,g⟩:=hurwitz_kswx_primitive_window ep
  refine ⟨C,cp,?_⟩
  intro W T w1 tp
  let S:=(2+W)*(16*T)^(3/2:ℝ)
  have wp:=zero_lt_one.trans_le w1
  have sp : 0≤S := by dsimp only [S];positivity
  intro p H B V E K M L U _ hb bl bp ve el eu lu mp up sep mh uv mass
    δ prof X wx xh xk xv xl sg s t
  let Z:=⌊X⌋₊
  have sx : 0<X := rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have p0:=Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have zlo : (Z:ℝ)≤X := Nat.floor_le sx.le
  have zhi : X<(Z:ℝ)+1 := Nat.lt_floor_add_one _
  have z1 : 1≤(Z:ℝ) := by linarith
  have zn : 1≤Z := by exact_mod_cast z1
  have hz : X≤2*Z := by linarith
  have conv {N : ℕ} (v : X≤N) : Z≤N := Nat.cast_le.mp (zlo.trans v)
  have h:=g p H B V E K M L U Z zn (conv xh) (conv xk) (conv xv) (conv xl) hb bl bp ve el eu lu mp up sep
    wp (by linarith : W≤(Z:ℝ)) tp mh uv mass prof sg s t
  apply h.trans
  let P:ℝ:=p
  let V':=P^(-δ/3+ε)
  have z0p : 0<(Z:ℝ) := by linarith
  have zsq:=pow_le_pow_left₀ (Nat.cast_nonneg _) zlo 2
  have id : X^2*P^(-δ+ε)=V' := by
    change (P^(δ/3))^2*P^(-δ+ε)=P^(-δ/3+ε)
    rw [←rpow_mul_natCast p0.le,←rpow_add p0];congr 1;push_cast;ring
  have q : P^ε/Z≤2*V' := by
    have k : P^ε=V'*X := by
      change P^ε=P^(-δ/3+ε)*P^(δ/3)
      rw [←rpow_add p0];congr 1;ring
    rw [k];apply (div_le_iff₀ z0p).mpr
    have u:=mul_le_mul_of_nonneg_left hz (rpow_nonneg p0.le (-δ/3+ε))
    change V'*X≤V'*(2*Z) at u
    linarith only [u]
  change C*((Z:ℝ)^2*(S*P^(-δ+ε))+W*P^ε/Z)≤C*(S+2*W)*V'
  calc
    _ = C*(S*((Z:ℝ)^2*P^(-δ+ε))+W*(P^ε/Z)) := by ring
    _ ≤ C*(S*V'+W*(2*V')) := by
      apply mul_le_mul_of_nonneg_left _ cp;apply add_le_add _ (mul_le_mul_of_nonneg_left q wp.le)
      apply mul_le_mul_of_nonneg_left _ sp
      exact (mul_le_mul_of_nonneg_right zsq (rpow_nonneg p0.le _)).trans_eq id
    _ = _ := by ring

end YoungWu
end

-- FkmEarlyBlock
section
open Real Finset
namespace YoungWu

theorem hurwitz_fkm_divisor_block_early {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime], 0<d → 0<e → d≤H → d≤K → e≤V → e≤L →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p →
    ∀ {W T δ a b : ℝ},0≤W → 0≤T → 0≤δ → (M:ℝ)*B≤W*p → (U:ℝ)*E≤W*p → (p:ℝ)^2≤T*((H:ℝ)*K*V*L) →
    (M:ℝ)≤(p:ℝ)^a → (U:ℝ)≤(p:ℝ)^b → a/2+b+δ≤1/2 → a/2+δ≤1/4 →
    ∀ (phase : (ZMod p)ˣ) (s t : Bool),
    ‖hurwitzFkmDivisorBlock phase s t H B V E K M L U d e‖≤C*(2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε) := by
  obtain ⟨C,cp,R⟩:=hurwitz_fkm_radial_box ep
  refine ⟨C,cp,fun p H B V E K M L U d e _ dp e0 dh dk ev el hb bl bp ve eu ep' lu mp up {W T δ a b} wp tp d0
    mh uv mass ma ub first second phase s t=>?_⟩
  have pp:=(Fact.out : p.Prime).pos
  have p0:=Nat.cast_pos (α:=ℝ).mpr pp
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  obtain ⟨hpos,_,bh⟩:=hurwitz_fkm_floor_bounds dp dh
  obtain ⟨vpos,_,ev'⟩:=hurwitz_fkm_floor_bounds e0 ev
  have r:=R p (H/d) (B/d) (V/e) (E/e) (K/d) (M/d) (L/e) (U/e) d e hpos (Nat.div_le_div_right hb) (bh B bl)
    ((Nat.div_le_self ..).trans_lt bp) vpos (Nat.div_le_div_right ve) (ev' E eu) ((Nat.div_le_self ..).trans_lt ep')
    (Nat.div_pos dk dp) ((Nat.div_le_self ..).trans_lt mp) (Nat.div_pos el e0) (Nat.div_pos (el.trans lu) e0)
    ((Nat.div_le_self ..).trans_lt up) dp e0 phase s t
  let Q:=hurwitzOppositeFkmProfile p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ) ((B/d-H/d:ℕ):ℝ) ((E/e-V/e:ℕ):ℝ)
  let X:=(((d^2:ℕ):ℝ)^(-(3/2:ℝ))*((e^2:ℕ):ℝ)^(-(3/2:ℝ))*
      ((H/d:ℕ):ℝ)^(-(3/2:ℝ))*((K/d:ℕ):ℝ)^(-(3/2:ℝ))*((V/e:ℕ):ℝ)^(-(3/2:ℝ))*((L/e:ℕ):ℝ)^(-(3/2:ℝ)))
  have q:M/d≤M := Nat.div_le_self ..
  have u:U/e≤U := Nat.div_le_self ..
  have h:B/d-H/d≤B := (Nat.sub_le ..).trans (Nat.div_le_self ..)
  have v:E/e-V/e≤E := (Nat.sub_le ..).trans (Nat.div_le_self ..)
  have Qb : Q≤(2+W)*(p:ℝ)^(-δ) := hurwitz_fkm_central_powers p1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) wp d0
    ((mul_le_mul (Nat.cast_le.mpr q) (Nat.cast_le.mpr h) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans mh)
    ((mul_le_mul (Nat.cast_le.mpr u) (Nat.cast_le.mpr v) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans uv)
    ((Nat.cast_le.mpr q).trans ma) ((Nat.cast_le.mpr u).trans ub) first second
  have Xb:=hurwitz_fkm_rescaled_mass pp dp e0 dh dk ev el tp mass
  change (p:ℝ)^3*X≤(16*T)^(3/2:ℝ) at Xb
  apply r.trans
  change C*(p:ℝ)^ε*Q*p^3*X≤_
  calc
    _ = (C*(p:ℝ)^ε)*(Q*((p:ℝ)^3*X)) := by ring
    _ ≤ (C*(p:ℝ)^ε)*(((2+W)*(p:ℝ)^(-δ))*(16*T)^(3/2:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul Qb Xb (by dsimp only [X];positivity) (by positivity)
    _ = _ := by rw [rpow_add p0];ring

end YoungWu
end

-- FkmPrimitiveWindow
section
open Real Finset
namespace YoungWu

theorem hurwitz_fkm_primitive_window {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U Z : ℕ) [Fact p.Prime], 0<Z → Z≤H → Z≤K → Z≤V → Z≤L →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p → M*U≤H*V →
    ∀ {W T δ a b : ℝ},0<W → W≤(Z:ℝ) → 0≤T → 0≤δ → (M:ℝ)*B≤W*p → (U:ℝ)*E≤W*p →
    (p:ℝ)^2≤T*((H:ℝ)*K*V*L) → (M:ℝ)≤(p:ℝ)^a → (U:ℝ)≤(p:ℝ)^b → a/2+b+δ≤1/2 → a/2+δ≤1/4 →
    ∀ phase s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p phase) s t H B V E K M L U‖≤
    C*((Z:ℝ)^2*((2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε))+W*(p:ℝ)^ε/Z) := by
  obtain ⟨A,ap,small⟩:=hurwitz_fkm_divisor_block_early ep
  obtain ⟨G,gp,large⟩:=hurwitz_fkm_divisor_block_tail ep
  refine ⟨A+4*G,by positivity,fun p H B V E K M L U Z _ z0 zh zk zv zl hb bl bp ve el eu lu mp up sep
    {W T δ a b} wp wz tp d0 mh uv mass ma ub first second phase s t=>?_⟩
  have p0:=(Fact.out:p.Prime).pos
  let F:=hurwitzFkmDivisorBlock (hurwitzFkmPhase p phase) s t H B V E K M L U
  have cap : (M:ℝ)*B*U*E≤(W*p)^2 := by
    have m:=mul_le_mul mh uv (by positivity) (by positivity)
    calc
      _ = ((M:ℝ)*B)*((U:ℝ)*E) := by ring
      _ ≤ _ := m.trans_eq (by ring)
  let X:=(2+W)*(16*T)^(3/2:ℝ)*(p:ℝ)^(-δ+ε)
  let Y:=W*(p:ℝ)^ε
  have x0 : 0≤X := by dsimp only [X];positivity
  have y0 : 0≤Y := by dsimp only [Y];positivity
  have g:=hurwitz_fkm_sieve_budget (M:=M) (U:=U) z0 F (mul_nonneg ap x0) (mul_nonneg gp y0)
    (fun d hd e he dz ez=>by
      apply (small p H B V E K M L U d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1 (dz.trans zh) (dz.trans zk)
        (ez.trans zv) (ez.trans zl) hb bl bp ve el eu lu mp up wp.le tp d0 mh uv mass ma ub first second _ s t).trans_eq
      dsimp only [X];ring)
    (fun d hd e he lt=>by
      have z : Z≤d*e := by
        rcases lt with h|h
        · exact h.le.trans (Nat.le_mul_of_pos_right _ (mem_Icc.mp he).1)
        · exact h.le.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp hd).1)
      have w : W≤(d:ℝ)*e := wz.trans (by exact_mod_cast z)
      apply (large p H B V E K M L U d e (mem_Icc.mp hd).1 (mem_Icc.mp he).1 sep wp w cap phase s t).trans_eq
      dsimp only [Y];ring)
  rw [hurwitz_fkm_primitive_reduction _ _ _ _ _ _ _ _ _ _ _ mp up]
  apply g.trans
  change (Z:ℝ)^2*(A*X)+4*(G*Y)/Z≤(A+4*G)*((Z:ℝ)^2*X+Y/Z)
  calc
    _=A*((Z:ℝ)^2*X)+(4*G)*(Y/Z) := by ring
    _≤(A+4*G)*((Z:ℝ)^2*X)+(A+4*G)*(Y/Z) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (mul_nonneg (sq_nonneg _) x0)
      · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap) (div_nonneg y0 (Nat.cast_nonneg _))
    _=_ := by ring

end YoungWu
end

-- FkmWindowSymmetry
section
open Finset
open scoped ComplexConjugate Classical
namespace YoungWu

theorem hurwitz_fkm_primitive_swap {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) (s t : Bool) (H B V E K M L U : ℕ) :
    hurwitzFkmPrimitiveCell a s t H B V E K M L U=conj (hurwitzFkmPrimitiveCell a t s V E H B L U K M) := by
  let rays (A B K M : ℕ):=((Ioc K M)×ˢ(Ioc A B)).filter (fun z=>z.2.Coprime z.1)
  have sum2 (A B K M : ℕ) (f : ℕ→ℕ→ℂ) :
      (∑ k∈Ioc K M,∑ h∈(Ioc A B).filter (fun h=>h.Coprime k),f k h)=∑ z∈rays A B K M,f z.1 z.2 := by simp only [rays,sum_filter,sum_product]
  have formula (H B V E K M L U : ℕ) (s t : Bool) :
      hurwitzFkmPrimitiveCell a s t H B V E K M L U=∑ i∈rays H B K M,∑ j∈rays V E L U,
        hurwitzFkmKernel a i.1 i.2 j.1 j.2*(hurwitzMellinAreaWeight p s (i.2*i.1)*conj (hurwitzMellinAreaWeight p t (j.2*j.1))) := by
    unfold hurwitzFkmPrimitiveCell;rw [sum2];apply sum_congr rfl;intro i _;exact sum2 ..
  rw [formula,formula,map_sum];simp_rw [map_sum]
  rw [sum_comm (s:=rays V E L U) (t:=rays H B K M)]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  have eq : (j.2:ZMod p)*i.2=(a:ZMod p)*(j.1:ZMod p)*i.1 ↔ (i.2:ZMod p)*j.2=(a:ZMod p)*(i.1:ZMod p)*j.1 := by ring_nf
  simp only [hurwitzFkmKernel,eq,map_mul,map_sub,map_inv₀,map_one,map_natCast,apply_ite,map_zero,RCLike.conj_conj]
  ring

end YoungWu
end

-- FkmDensityChange
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu
open private cross nonzero from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

private def rays (A B K M : ℕ) := ((Ioc K M)×ˢ(Ioc A B)).filter (fun z=>z.2.Coprime z.1)

private theorem ray_total (A B K M : ℕ) (f : ℕ→ℕ→ℂ) :
    (∑ k∈Ioc K M,∑ h∈(Ioc A B).filter (fun h=>h.Coprime k),f k h)= ∑ z∈rays A B K M,f z.1 z.2 := by
  simp only [rays,sum_filter,sum_product]

private theorem signed_mass {p : ℕ} [Fact p.Prime] (H B V E K M L U : ℕ) (s t : Bool) (bp : B<p) (up : U<p) :
    (∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t)-
        hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (s.xor t)) s t H B V E K M L U =
      (((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ))*
      ((∑ z∈rays H B K M,hurwitzMellinAreaWeight p s (z.2*z.1))*
        (∑ z∈rays V E L U,conj (hurwitzMellinAreaWeight p t (z.2*z.1)))) := by
  rw [←ray_total H B K M (fun k h=>hurwitzMellinAreaWeight p s (h*k)),←ray_total V E L U (fun u v=>conj (hurwitzMellinAreaWeight p t (v*u)))]
  simp only [hurwitzOppositeSignedWindow,hurwitzFkmPrimitiveCell]
  simp_rw [sum_comm (s:=Ioc L U) (t:=(Ioc H B).filter _)]
  rw [←sum_sub_distrib,sum_mul,mul_sum];apply sum_congr rfl;intro k hk
  rw [←sum_sub_distrib,sum_mul,mul_sum];apply sum_congr rfl;intro h hh
  rw [←sum_sub_distrib,mul_sum,mul_sum];apply sum_congr rfl;intro u hu
  rw [←sum_sub_distrib,mul_sum,mul_sum];apply sum_congr rfl;intro v _
  have hmem:=(mem_Ioc.mp (mem_filter.mp hh).1)
  have hn:=nonzero (Nat.zero_lt_of_lt hmem.1) (hmem.2.trans_lt bp)
  have un:=nonzero (Nat.zero_lt_of_lt (mem_Ioc.mp hu).1) ((mem_Ioc.mp hu).2.trans_lt up)
  have same : hurwitzSignedRayResidue p ((h,k),s)=hurwitzSignedRayResidue p ((u,v),t) ↔
    (h:ZMod p)*v=(hurwitzFkmPhase p (s.xor t):ZMod p)*(k:ZMod p)*u := by
    rw [cross hn un s t]
    cases (s.xor t) <;> simp [hurwitzSignedArea,hurwitzFkmPhase]
  have ray (h k : ℕ) (s : Bool) : hurwitzMellinSignedRayWeight p ((h,k),s)=hurwitzMellinAreaWeight p s (h*k) := rfl
  simp only [ray,same,hurwitzFkmKernel,Nat.mul_comm u v]
  ring

theorem hurwitz_fkm_change_density {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],B<p → U<p → ∀ {W : ℝ},0≤W →
    (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤W*p → ∀ s t : Bool,
    ‖(∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t)-
        hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (s.xor t)) s t H B V E K M L U‖≤C*W*(p:ℝ)^(-1+ε) := by
  obtain ⟨C,cp,ind⟩:=hurwitz_fkm_large_divisor_density ep
  refine ⟨2*C,by positivity,fun p H B V E K M L U _ bp up {W} wp cap s t=>?_⟩
  have pr:=(Fact.out : p.Prime)
  have p2 : 2≤(p:ℝ) := by exact_mod_cast pr.two_le
  have pp : 0<(p:ℝ) := by linarith
  have d0 : 0<(p:ℝ)-1 := by linarith
  have den : ‖((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ)‖≤(2/(p:ℝ))*((p:ℝ)-1)⁻¹ := by
    have val : hurwitzHyperbolaDensity p=((p:ℝ)-1)/(p:ℝ)^2 := by
      unfold hurwitzHyperbolaDensity;rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    have e : ((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ)=(((((p:ℝ)-1)⁻¹-((p:ℝ)-1)/(p:ℝ)^2):ℝ):ℂ) := by rw [val];push_cast;rfl
    rw [e,Complex.norm_real,Real.norm_eq_abs]
    have y : ((p:ℝ)-1)⁻¹-((p:ℝ)-1)/(p:ℝ)^2=(2*(p:ℝ)-1)/((p:ℝ)^2*((p:ℝ)-1)) := by field_simp [pp.ne',d0.ne'];ring
    rw [y,abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    field_simp [pp.ne',d0.ne'];nlinarith
  have bound (A B K M : ℕ) (b : Bool) : ‖∑ z∈rays A B K M,hurwitzMellinAreaWeight p b (z.2*z.1)‖≤
      ∑ k∈Icc 1 M,∑ h∈Icc 1 B,‖hurwitzMellinAreaWeight p b (h*k)‖ := by
    apply (norm_sum_le ..).trans
    rw [←sum_product (f:=fun z:ℕ×ℕ=>‖hurwitzMellinAreaWeight p b (z.2*z.1)‖)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>norm_nonneg _)
    intro z hz;obtain ⟨v,h⟩:=mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp v).1,(mem_Ioc.mp v).2⟩,
      mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩⟩
  have g:=ind p 1 1 M B U E (by decide) (by decide) wp cap s t
  simp only [Nat.div_one,one_pow,one_mul,Nat.cast_one,div_one] at g
  rw [signed_mass _ _ _ _ _ _ _ _ s t bp up,norm_mul,norm_mul,←map_sum,RCLike.norm_conj]
  apply (mul_le_mul den (mul_le_mul (bound H B K M s) (bound V E L U t) (norm_nonneg _) (sum_nonneg fun _ _=>sum_nonneg fun _ _=>norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
  rw [mul_assoc] at g
  apply le_trans _ ((mul_le_mul_of_nonneg_left g (by positivity : 0≤2/(p:ℝ))).trans_eq ?_)
  · ring_nf;exact le_rfl
  · rw [rpow_add pp,rpow_neg_one];ring

end YoungWu
end

-- FkmDyadicSector
section
open Finset Real
namespace YoungWu

structure HurwitzFkmDirectedCell (p H K V L : ℕ) (W T δ : ℝ) : Prop where
  longLeft : 2*H<p
  shortLeft : 2*K<p
  longRight : 2*V<p
  shortRight : 2*L<p
  angle : (2*K)*(2*L)≤H*V
  leftArea : ((2*K:ℕ):ℝ)*((2*H:ℕ):ℝ)≤W*p
  rightArea : ((2*L:ℕ):ℝ)*((2*V:ℕ):ℝ)≤W*p
  lowerArea : (p:ℝ)^2≤T*((H:ℝ)*K*V*L)
  cutoff : 2*W≤(p:ℝ)^(δ/3)
  axes : (p:ℝ)^(δ/3)≤H ∧ (p:ℝ)^(δ/3)≤K ∧ (p:ℝ)^(δ/3)≤V ∧ (p:ℝ)^(δ/3)≤L
  powers : ∃ a b : ℝ,((2*K:ℕ):ℝ)≤(p:ℝ)^a ∧ ((2*L:ℕ):ℝ)≤(p:ℝ)^b ∧ a/2+b+δ≤1/2 ∧ a/2+δ≤1/4

noncomputable def hurwitzFkmSignedBox (p H K V L : ℕ) [Fact p.Prime] (s t : Bool) : ℂ :=
  ∑ k∈Ioc K (2*K),∑ u∈Ioc L (2*L),hurwitzOppositeSignedWindow p k u H (2*H) V (2*V) s t

end YoungWu
end

-- KswxUniformSigned
section
open Finset Real
namespace YoungWu

structure HurwitzKswxDirectedCell (p H K V L : ℕ) (W T δ : ℝ) : Prop where
  longLeft : 2*H<p
  shortLeft : 2*K<p
  longRight : 2*V<p
  shortRight : 2*L<p
  angle : (2*K)*(2*L)≤H*V
  leftArea : ((2*K:ℕ):ℝ)*((2*H:ℕ):ℝ)≤W*p
  rightArea : ((2*L:ℕ):ℝ)*((2*V:ℕ):ℝ)≤W*p
  lowerArea : (p:ℝ)^2≤T*((H:ℝ)*K*V*L)
  cutoff : 2*W≤(p:ℝ)^(δ/3)
  axes : (p:ℝ)^(δ/3)≤H ∧ (p:ℝ)^(δ/3)≤K ∧ (p:ℝ)^(δ/3)≤V ∧ (p:ℝ)^(δ/3)≤L
  profile : hurwitzSingleKswxProfile p (2*K:ℕ) (2*L:ℕ) (2*H:ℕ) (2*V:ℕ)≤(2+W)*(p:ℝ)^(-δ)

theorem hurwitz_kswx_signed_uniform {ε : ℝ} (et : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ {W T δ : ℝ},1≤W → 0≤T → 0≤δ → δ≤1 → ∀ (p H K V L : ℕ) [Fact p.Prime],
    HurwitzKswxDirectedCell p H K V L W T δ ∨ HurwitzKswxDirectedCell p V L H K W T δ →
    ∀ s t : Bool,‖hurwitzFkmSignedBox p H K V L s t‖≤C*((2+W)*(16*T)^(3/2:ℝ)+2*W)*(p:ℝ)^(-δ/3+ε) := by
  obtain ⟨A,ap,uniform⟩:=hurwitz_kswx_primitive_uniform et
  obtain ⟨B,bp,diff⟩:=hurwitz_fkm_change_density et
  refine ⟨A+B,add_nonneg ap bp,?_⟩
  intro W T δ w1 tp d0 du
  let R:=(2+W)*(16*T)^(3/2:ℝ)+2*W
  have one:=uniform w1 tp
  have wp:=zero_lt_one.trans_le w1
  intro p H K V L _ dir s t
  let q:=hurwitzFkmPhase p (s.xor t)
  let F:=hurwitzFkmPrimitiveCell q s t H (2*H) V (2*V) K (2*K) L (2*L)
  have bound (H K V L : ℕ) (h : HurwitzKswxDirectedCell p H K V L W T δ) (s t : Bool) :
      ‖hurwitzFkmPrimitiveCell q s t H (2*H) V (2*V) K (2*K) L (2*L)‖≤A*R*(p:ℝ)^(-δ/3+ε) := by
    dsimp only [q]
    exact one p H (2*H) V (2*V) K (2*K) L (2*L) (by omega) le_rfl h.longLeft (by omega) le_rfl h.longRight
        (by omega) h.shortLeft h.shortRight h.angle h.leftArea h.rightArea h.lowerArea h.profile
        h.cutoff h.axes.1 h.axes.2.1 h.axes.2.2.1 h.axes.2.2.2 _ s t
  have facts : ‖F‖≤A*R*(p:ℝ)^(-δ/3+ε) ∧ 2*H<p ∧ 2*L<p ∧
      ((2*K:ℕ):ℝ)*((2*H:ℕ):ℝ)≤W*p ∧ ((2*L:ℕ):ℝ)*((2*V:ℕ):ℝ)≤W*p := by
    rcases dir with h|h
    · exact ⟨bound _ _ _ _ h s t,h.longLeft,h.shortRight,h.leftArea,h.rightArea⟩
    · have w:=hurwitz_fkm_primitive_swap q s t H (2*H) V (2*V) K (2*K) L (2*L)
      change F=_ at w
      exact ⟨by rw [w,RCLike.norm_conj];exact bound _ _ _ _ h t s,h.longRight,h.shortLeft,h.rightArea,h.leftArea⟩
  obtain ⟨orig,hcap,lcap,left,right⟩:=facts
  have vol : (sqrt ((2*K:ℕ):ℝ)*sqrt ((2*H:ℕ):ℝ))*(sqrt ((2*L:ℕ):ℝ)*sqrt ((2*V:ℕ):ℝ))≤W*p := by
    rw [←sqrt_mul (Nat.cast_nonneg _),←sqrt_mul (Nat.cast_nonneg _)]
    apply (mul_le_mul (sqrt_le_sqrt left) (sqrt_le_sqrt right) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
    rw [←sq,sq_sqrt (by positivity)]
  have err:=diff p H (2*H) V (2*V) K (2*K) L (2*L) hcap lcap wp.le vol s t
  let X:=hurwitzFkmSignedBox p H K V L s t
  change ‖X-F‖≤B*W*(p:ℝ)^(-1+ε) at err
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have expb:=rpow_le_rpow_of_exponent_le (x:=(p:ℝ)) p1 (show -1+ε≤-δ/3+ε by linarith)
  have triangle:=norm_add_le (X-F) F
  rw [sub_add_cancel] at triangle
  apply triangle.trans
  have wr : W≤R := by dsimp only [R];linarith [mul_nonneg (show 0≤2+W by linarith) (rpow_nonneg (by positivity : 0≤16*T) (3/2:ℝ))]
  have e1:=mul_le_mul (mul_le_mul_of_nonneg_left wr bp) expb (rpow_nonneg (Nat.cast_nonneg _) _) (by dsimp only [R];positivity)
  change ‖X-F‖+‖F‖≤(A+B)*R*(p:ℝ)^(-δ/3+ε)
  linarith only [orig,err,e1]

end YoungWu
end

-- FkmUniformCost
section
open Finset Real
namespace YoungWu

theorem hurwitz_fkm_primitive_uniform {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ {W T : ℝ},1≤W → 0≤T → ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → L≤U → M<p → U<p → M*U≤H*V →
    (M:ℝ)*B≤W*p → (U:ℝ)*E≤W*p → (p:ℝ)^2≤T*((H:ℝ)*K*V*L) →
    ∀ {a b δ : ℝ},0≤δ → (M:ℝ)≤(p:ℝ)^a → (U:ℝ)≤(p:ℝ)^b → a/2+b+δ≤1/2 → a/2+δ≤1/4 →
    let X:=(p:ℝ)^(δ/3)
    2*W≤X → X≤H → X≤K → X≤V → X≤L →
    ∀ sg s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p sg) s t H B V E K M L U‖≤
      C*((2+W)*(16*T)^(3/2:ℝ)+2*W)*(p:ℝ)^(-δ/3+ε) := by
  obtain ⟨C,cp,g⟩:=hurwitz_fkm_primitive_window ep
  refine ⟨C,cp,?_⟩
  intro W T w1 tp
  let S:=(2+W)*(16*T)^(3/2:ℝ)
  have wp:=zero_lt_one.trans_le w1
  have sp : 0≤S := by dsimp only [S];positivity
  intro p H B V E K M L U _ hb bl bp ve el eu lu mp up sep mh uv mass
    a b δ d0 ma ub first second X wx xh xk xv xl sg s t
  let Z:=⌊X⌋₊
  have sx : 0<X := rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have p0:=Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have zlo : (Z:ℝ)≤X := Nat.floor_le sx.le
  have zhi : X<(Z:ℝ)+1 := Nat.lt_floor_add_one _
  have z1 : 1≤(Z:ℝ) := by linarith
  have zn : 1≤Z := by exact_mod_cast z1
  have hz : X≤2*Z := by linarith
  have conv {N : ℕ} (v : X≤N) : Z≤N := Nat.cast_le.mp (zlo.trans v)
  have h:=g p H B V E K M L U Z zn (conv xh) (conv xk) (conv xv) (conv xl) hb bl bp ve el eu lu mp up sep
    wp (by linarith : W≤(Z:ℝ)) tp d0 mh uv mass ma ub first second sg s t
  apply h.trans
  let P:ℝ:=p
  let V':=P^(-δ/3+ε)
  have z0p : 0<(Z:ℝ) := by linarith
  have zsq:=pow_le_pow_left₀ (Nat.cast_nonneg _) zlo 2
  have id : X^2*P^(-δ+ε)=V' := by
    change (P^(δ/3))^2*P^(-δ+ε)=P^(-δ/3+ε)
    rw [←rpow_mul_natCast p0.le,←rpow_add p0];congr 1;push_cast;ring
  have q : P^ε/Z≤2*V' := by
    have k : P^ε=V'*X := by
      change P^ε=P^(-δ/3+ε)*P^(δ/3)
      rw [←rpow_add p0];congr 1;ring
    rw [k];apply (div_le_iff₀ z0p).mpr
    have u:=mul_le_mul_of_nonneg_left hz (rpow_nonneg p0.le (-δ/3+ε))
    change V'*X≤V'*(2*Z) at u
    linarith only [u]
  change C*((Z:ℝ)^2*(S*P^(-δ+ε))+W*P^ε/Z)≤C*(S+2*W)*V'
  calc
    _ = C*(S*((Z:ℝ)^2*P^(-δ+ε))+W*(P^ε/Z)) := by ring
    _ ≤ C*(S*V'+W*(2*V')) := by
      apply mul_le_mul_of_nonneg_left _ cp;apply add_le_add _ (mul_le_mul_of_nonneg_left q wp.le)
      apply mul_le_mul_of_nonneg_left _ sp
      exact (mul_le_mul_of_nonneg_right zsq (rpow_nonneg p0.le _)).trans_eq id
    _ = _ := by ring

end YoungWu
end

-- FkmUniformSigned
section
open Finset Real
namespace YoungWu

theorem hurwitz_fkm_signed_uniform {ε : ℝ} (et : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ {W T δ : ℝ},1≤W → 0≤T → 0≤δ → δ≤1 → ∀ (p H K V L : ℕ) [Fact p.Prime],
    HurwitzFkmDirectedCell p H K V L W T δ ∨ HurwitzFkmDirectedCell p V L H K W T δ →
    ∀ s t : Bool,‖hurwitzFkmSignedBox p H K V L s t‖≤C*((2+W)*(16*T)^(3/2:ℝ)+2*W)*(p:ℝ)^(-δ/3+ε) := by
  obtain ⟨A,ap,uniform⟩:=hurwitz_fkm_primitive_uniform et
  obtain ⟨B,bp,diff⟩:=hurwitz_fkm_change_density et
  refine ⟨A+B,add_nonneg ap bp,?_⟩
  intro W T δ w1 tp d0 du
  let R:=(2+W)*(16*T)^(3/2:ℝ)+2*W
  have one:=uniform w1 tp
  have wp:=zero_lt_one.trans_le w1
  intro p H K V L _ dir s t
  let q:=hurwitzFkmPhase p (s.xor t)
  let F:=hurwitzFkmPrimitiveCell q s t H (2*H) V (2*V) K (2*K) L (2*L)
  have bound (H K V L : ℕ) (h : HurwitzFkmDirectedCell p H K V L W T δ) (s t : Bool) :
      ‖hurwitzFkmPrimitiveCell q s t H (2*H) V (2*V) K (2*K) L (2*L)‖≤A*R*(p:ℝ)^(-δ/3+ε) := by
    obtain ⟨a,b,ma,ub,first,second⟩:=h.powers
    dsimp only [q]
    exact one p H (2*H) V (2*V) K (2*K) L (2*L) (by omega) le_rfl h.longLeft (by omega) le_rfl h.longRight
        (by omega) h.shortLeft h.shortRight h.angle h.leftArea h.rightArea h.lowerArea d0 ma ub first second
        h.cutoff h.axes.1 h.axes.2.1 h.axes.2.2.1 h.axes.2.2.2 _ s t
  have facts : ‖F‖≤A*R*(p:ℝ)^(-δ/3+ε) ∧ 2*H<p ∧ 2*L<p ∧
      ((2*K:ℕ):ℝ)*((2*H:ℕ):ℝ)≤W*p ∧ ((2*L:ℕ):ℝ)*((2*V:ℕ):ℝ)≤W*p := by
    rcases dir with h|h
    · exact ⟨bound _ _ _ _ h s t,h.longLeft,h.shortRight,h.leftArea,h.rightArea⟩
    · have w:=hurwitz_fkm_primitive_swap q s t H (2*H) V (2*V) K (2*K) L (2*L)
      change F=_ at w
      exact ⟨by rw [w,RCLike.norm_conj];exact bound _ _ _ _ h t s,h.longRight,h.shortLeft,h.rightArea,h.leftArea⟩
  obtain ⟨orig,hcap,lcap,left,right⟩:=facts
  have vol : (sqrt ((2*K:ℕ):ℝ)*sqrt ((2*H:ℕ):ℝ))*(sqrt ((2*L:ℕ):ℝ)*sqrt ((2*V:ℕ):ℝ))≤W*p := by
    rw [←sqrt_mul (Nat.cast_nonneg _),←sqrt_mul (Nat.cast_nonneg _)]
    apply (mul_le_mul (sqrt_le_sqrt left) (sqrt_le_sqrt right) (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
    rw [←sq,sq_sqrt (by positivity)]
  have err:=diff p H (2*H) V (2*V) K (2*K) L (2*L) hcap lcap wp.le vol s t
  let X:=hurwitzFkmSignedBox p H K V L s t
  change ‖X-F‖≤B*W*(p:ℝ)^(-1+ε) at err
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have expb:=rpow_le_rpow_of_exponent_le (x:=(p:ℝ)) p1 (show -1+ε≤-δ/3+ε by linarith)
  have triangle:=norm_add_le (X-F) F
  rw [sub_add_cancel] at triangle
  apply triangle.trans
  have wr : W≤R := by dsimp only [R];linarith [mul_nonneg (show 0≤2+W by linarith) (rpow_nonneg (by positivity : 0≤16*T) (3/2:ℝ))]
  have e1:=mul_le_mul (mul_le_mul_of_nonneg_left wr bp) expb (rpow_nonneg (Nat.cast_nonneg _) _) (by dsimp only [R];positivity)
  change ‖X-F‖+‖F‖≤(A+B)*R*(p:ℝ)^(-δ/3+ε)
  linarith only [orig,err,e1]

end YoungWu
end

-- FkmDyadicGrid
section
open Finset Real
namespace YoungWu

abbrev HurwitzFkmGridIndex := (ℕ×ℕ)×(ℕ×ℕ)

def HurwitzFkmGridCell (p : ℕ) (W T δ : ℝ) (i : HurwitzFkmGridIndex) : Prop :=
  HurwitzFkmDirectedCell p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) W T δ ∨
  HurwitzFkmDirectedCell p (2^i.2.1) (2^i.2.2) (2^i.1.1) (2^i.1.2) W T δ

noncomputable def hurwitzFkmGridValue (p : ℕ) [Fact p.Prime] (i : HurwitzFkmGridIndex) (s t : Bool) :=
  hurwitzFkmSignedBox p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) s t

private theorem grid_card {p : ℕ} [Fact p.Prime] (S : Finset HurwitzFkmGridIndex)
    (ad : ∀ i∈S,2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p) :
    (S.card:ℝ)≤(1+1/log 2)^4*(1+log (p:ℝ))^4 := by
  let N:=Nat.log 2 p+1
  let g:=range N
  have ins {j : ℕ} (v : 2*2^j<p) : j∈g := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^j≤p))
  have sub : S⊆(g×ˢg)×ˢ(g×ˢg) := by
    intro i hi
    obtain ⟨a,b,c,d⟩:=ad i hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨ins a,ins b⟩,mem_product.mpr ⟨ins c,ins d⟩⟩
  have card: (S.card:ℝ)≤(N:ℝ)^4 := by
    exact_mod_cast ((card_le_card sub).trans_eq (by simp only [card_product,g,card_range];ring) : S.card≤N^4)
  have pp:=(Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast pp
  have l2 : 0<log 2 := log_pos (by norm_num)
  have a : (2:ℝ)^(Nat.log 2 p)≤(p:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 pp.ne'
  have l:=log_le_log (by positivity) a
  rw [log_pow] at l
  have n := (le_div_iff₀ l2).mpr l
  have b : (N:ℝ)≤(1+1/log 2)*(1+log (p:ℝ)) := by
    dsimp only [N];push_cast
    rw [show (1+1/log 2)*(1+log (p:ℝ))=1+1/log 2+log p+log p/log 2 by ring]
    linarith only [n,log_nonneg p1,div_nonneg (by norm_num : (0:ℝ)≤1) l2.le]
  apply card.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) b 4).trans_eq (mul_pow ..))

private theorem polylog_loss (k : ℕ) {η : ℝ} (ep : 0<η) : ∃ C : ℝ,0≤C ∧ ∀ {P : ℝ},1≤P →
    (1+log P)^k≤C*P^η := by
  let t:=η/((k:ℝ)+1)
  have tp : 0<t := by dsimp only [t];positivity
  refine ⟨(1+1/t)^k,by positivity,fun {P} p1=>?_⟩
  have p0:=zero_lt_one.trans_le p1
  have w:=log_le_rpow_div p0.le tp
  have h:=one_le_rpow p1 tp.le
  have e : 1+log P≤(1+1/t)*P^t := by rw [show (1+1/t)*P^t=P^t+P^t/t by ring];exact add_le_add h w
  apply (pow_le_pow_left₀ (by linarith [log_nonneg p1]) e k).trans
  rw [mul_pow,←rpow_mul_natCast p0.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply rpow_le_rpow_of_exponent_le p1
  have z : t*((k:ℝ)+1)=η := by dsimp only [t];field_simp
  linarith only [tp,z]

theorem hurwitz_fkm_dyadic_grid {ε : ℝ} (ep : 0<ε) (A : ℕ) {D : ℝ} (d1 : 1≤D) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ},0≤δ → δ≤1 →
      ∀ (S : Finset HurwitzFkmGridIndex) (s t : HurwitzFkmGridIndex→Bool),
      (∀ i∈S,∃ W T : ℝ,1≤W ∧ 0≤T ∧ W≤D*(1+log p)^A ∧ T≤D*(1+log p)^A ∧ HurwitzFkmGridCell p W T δ i) →
      (∑ i∈S,‖hurwitzFkmGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-δ/3+ε) := by
  let η:=ε/2
  have et:0<η := by dsimp [η];linarith
  obtain ⟨G,gp,single⟩:=hurwitz_fkm_signed_uniform et
  obtain ⟨B,bp,logb⟩:=polylog_loss (4+3*A) et
  let R:=(1+1/log 2)^4
  have rp : 0≤R := by dsimp only [R];positivity
  let C:=R*G*(770*D^3)*B
  have dp:=zero_lt_one.trans_le d1
  refine ⟨C,by dsimp only [C];positivity,fun p _ {δ} d0 du S s t mem=>?_⟩
  let L:=1+log (p:ℝ)
  let Z:=D*L^A
  have p0:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1 : 1≤L := by dsimp only [L];linarith [log_nonneg p1]
  have z1 : 1≤Z := one_le_mul_of_one_le_of_one_le d1 (one_le_pow₀ l1)
  have common (i) (hi : i∈S) : ∃ W T : ℝ,1≤W ∧ 0≤T ∧ W≤Z ∧ T≤Z ∧ HurwitzFkmGridCell p W T δ i := mem i hi
  have card' : (S.card:ℝ)≤R*L^4 := by
    have all : ∀ i∈S,2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p := by
      intro i hi;obtain ⟨W,T,_,_,_,_,h⟩:=common i hi
      rcases h with h|h
      · exact ⟨h.longLeft,h.shortLeft,h.longRight,h.shortRight⟩
      · exact ⟨h.longRight,h.shortRight,h.longLeft,h.shortLeft⟩
    exact grid_card S all
  let Y:=G*(770*Z^3)*(p:ℝ)^(-δ/3+η)
  have point (i) (hi : i∈S) : ‖hurwitzFkmGridValue p i (s i) (t i)‖≤Y := by
    obtain ⟨W,T,wp,tp,wz,tz,h⟩:=common i hi
    have qb : (16*T)^(3/2:ℝ)≤(16*Z)^2 := by
      apply (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left tz (by norm_num : (0:ℝ)≤16)) (by norm_num : (0:ℝ)≤3/2)).trans
      rw [←rpow_two];apply rpow_le_rpow_of_exponent_le (by linarith);norm_num
    have z0:=zero_le_one.trans z1
    have Rb : (2+W)*(16*T)^(3/2:ℝ)+2*W≤770*Z^3 := by
      apply (add_le_add (mul_le_mul (show 2+W≤3*Z by linarith) qb (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left wz (by norm_num : (0:ℝ)≤2))).trans
      have boost : Z≤Z^3 := le_self_pow₀ z1 (by decide : 3≠0)
      nlinarith only [boost]
    exact (single wp tp d0 du p _ _ _ _ h (s i) (t i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Rb gp) (rpow_nonneg p0.le _))
  have y0 : 0≤Y := by dsimp only [Y];positivity [zero_le_one.trans z1]
  calc
    _ ≤ ∑ _i∈S,Y := sum_le_sum point
    _ = (S.card:ℝ)*Y := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (R*L^4)*Y := mul_le_mul_of_nonneg_right card' y0
    _ = (R*G*(770*D^3))*L^(4+3*A)*(p:ℝ)^(-δ/3+η) := by dsimp only [Y,Z];rw [pow_add,show 3*A=A*3 by omega,pow_mul];ring
    _ ≤ (R*G*(770*D^3))*(B*(p:ℝ)^η)*(p:ℝ)^(-δ/3+η) := by gcongr;exact logb p1
    _ = _ := by
      dsimp only [C]
      rw [show -δ/3+ε=η+(-δ/3+η) by dsimp [η];ring,rpow_add p0 η (-δ/3+η)];ring

end YoungWu
end

-- KswxDyadicGrid
section
open Finset Real
namespace YoungWu



def HurwitzKswxGridCell (p : ℕ) (W T δ : ℝ) (i : HurwitzFkmGridIndex) : Prop :=
  HurwitzKswxDirectedCell p (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2) W T δ ∨
  HurwitzKswxDirectedCell p (2^i.2.1) (2^i.2.2) (2^i.1.1) (2^i.1.2) W T δ

theorem hurwitz_kswx_dyadic_grid {ε : ℝ} (ep : 0<ε) (A : ℕ) {D : ℝ} (d1 : 1≤D) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {δ : ℝ},0≤δ → δ≤1 →
      ∀ (S : Finset HurwitzFkmGridIndex) (s t : HurwitzFkmGridIndex→Bool),
      (∀ i∈S,∃ W T : ℝ,1≤W ∧ 0≤T ∧ W≤D*(1+log p)^A ∧ T≤D*(1+log p)^A ∧ HurwitzKswxGridCell p W T δ i) →
      (∑ i∈S,‖hurwitzFkmGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-δ/3+ε) := by
  let η:=ε/2
  have et:0<η := by dsimp [η];linarith
  obtain ⟨G,gp,single⟩:=hurwitz_kswx_signed_uniform et
  obtain ⟨B,bp,logb⟩:=polylog_loss (4+3*A) et
  let R:=(1+1/log 2)^4
  have rp : 0≤R := by dsimp only [R];positivity
  let C:=R*G*(770*D^3)*B
  have dp:=zero_lt_one.trans_le d1
  refine ⟨C,by dsimp only [C];positivity,fun p _ {δ} d0 du S s t mem=>?_⟩
  let L:=1+log (p:ℝ)
  let Z:=D*L^A
  have p0:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1 : 1≤L := by dsimp only [L];linarith [log_nonneg p1]
  have z1 : 1≤Z := one_le_mul_of_one_le_of_one_le d1 (one_le_pow₀ l1)
  have common (i) (hi : i∈S) : ∃ W T : ℝ,1≤W ∧ 0≤T ∧ W≤Z ∧ T≤Z ∧ HurwitzKswxGridCell p W T δ i := mem i hi
  have card' : (S.card:ℝ)≤R*L^4 := by
    have all : ∀ i∈S,2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p := by
      intro i hi;obtain ⟨W,T,_,_,_,_,h⟩:=common i hi
      rcases h with h|h
      · exact ⟨h.longLeft,h.shortLeft,h.longRight,h.shortRight⟩
      · exact ⟨h.longRight,h.shortRight,h.longLeft,h.shortLeft⟩
    exact grid_card S all
  let Y:=G*(770*Z^3)*(p:ℝ)^(-δ/3+η)
  have point (i) (hi : i∈S) : ‖hurwitzFkmGridValue p i (s i) (t i)‖≤Y := by
    obtain ⟨W,T,wp,tp,wz,tz,h⟩:=common i hi
    have qb : (16*T)^(3/2:ℝ)≤(16*Z)^2 := by
      apply (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left tz (by norm_num : (0:ℝ)≤16)) (by norm_num : (0:ℝ)≤3/2)).trans
      rw [←rpow_two];apply rpow_le_rpow_of_exponent_le (by linarith);norm_num
    have z0:=zero_le_one.trans z1
    have Rb : (2+W)*(16*T)^(3/2:ℝ)+2*W≤770*Z^3 := by
      apply (add_le_add (mul_le_mul (show 2+W≤3*Z by linarith) qb (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left wz (by norm_num : (0:ℝ)≤2))).trans
      have boost : Z≤Z^3 := le_self_pow₀ z1 (by decide : 3≠0)
      nlinarith only [boost]
    exact (single wp tp d0 du p _ _ _ _ h (s i) (t i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Rb gp) (rpow_nonneg p0.le _))
  have y0 : 0≤Y := by dsimp only [Y];positivity [zero_le_one.trans z1]
  calc
    _ ≤ ∑ _i∈S,Y := sum_le_sum point
    _ = (S.card:ℝ)*Y := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (R*L^4)*Y := mul_le_mul_of_nonneg_right card' y0
    _ = (R*G*(770*D^3))*L^(4+3*A)*(p:ℝ)^(-δ/3+η) := by dsimp only [Y,Z];rw [pow_add,show 3*A=A*3 by omega,pow_mul];ring
    _ ≤ (R*G*(770*D^3))*(B*(p:ℝ)^η)*(p:ℝ)^(-δ/3+η) := by gcongr;exact logb p1
    _ = _ := by
      dsimp only [C]
      rw [show -δ/3+ε=η+(-δ/3+η) by dsimp [η];ring,rpow_add p0 η (-δ/3+η)];ring

end YoungWu
end

-- OppositePowerSector
section
open Finset Real
namespace YoungWu

private theorem area_geometry {P K U H V : ℝ} (pp : 0<P) (kp : 0<K) (up : 0<U) (hp : 0<H) (vp : 0<V)
    (sector : P^(8/7:ℝ)*(K*U)≤H*V) :
    (K*U)/(sqrt (H*K)*sqrt (V*U))≤P^(-(4/7:ℝ)) := by
  let T := K*U
  have tp : 0<T := mul_pos kp up
  have loc : (P^(4/7:ℝ)*T)^2≤(H*K)*(V*U) := by
    have h := mul_le_mul_of_nonneg_right sector tp.le
    rw [mul_pow,←rpow_mul_natCast pp.le,show (4/7:ℝ)*(2:ℕ)=8/7 by norm_num]
    dsimp only [T] at *;convert h using 1 <;> ring
  have top := sqrt_le_sqrt loc
  rw [sqrt_sq (by positivity : 0≤P^(4/7:ℝ)*T),sqrt_mul (mul_nonneg hp.le kp.le)] at top
  rw [rpow_neg pp.le,div_le_iff₀ (mul_pos (sqrt_pos.mpr (mul_pos hp kp)) (sqrt_pos.mpr (mul_pos vp up)))]
  rw [←div_eq_inv_mul,le_div_iff₀ (rpow_pos_of_pos pp _)]
  simpa only [T,mul_comm (K*U) _] using top

set_option maxHeartbeats 650000 in

theorem hurwitz_opposite_sector_saving {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p : ℕ) [Fact p.Prime] {K U H V : ℕ},0<K → 0<U → 0<H → 0<V →
    (p:ℝ)^(8/7:ℝ)*((K:ℝ)*U)≤(H:ℝ)*V →
    ∀ (S : Finset (ℕ×ℕ)),S⊆Icc K (2*K)×ˢIcc U (2*U) → ∀ (b d : ℕ×ℕ→ℕ),
    (∀ z∈S,z.1<p ∧ z.2<p ∧ H≤b z ∧ b z≤2*H ∧ b z<p ∧ V≤d z ∧ d z≤2*V ∧ d z<p) →
    ∀ s t : Bool,‖∑ z∈S,hurwitzOppositeSignedWindow p z.1 z.2 H (b z) V (d z) s t‖≤C*(p:ℝ)^(-(1/14:ℝ)+ε) := by
  let a := ε/5
  have ap : 0<a := by dsimp only [a];linarith
  obtain ⟨C,cp,E⟩ := hurwitz_opposite_ray_window ap
  obtain ⟨D,dp,tau⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss ap
  let L := 1+1/a
  have l0 : 0≤L := by dsimp [L];positivity
  refine ⟨4*C*D^2*L^2,by positivity,?_⟩
  intro p _ K U H V kn un hn vn sec S sub b d ok s t
  have pp := Nat.cast_pos (α:=ℝ).mpr (Fact.out : p.Prime).pos
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have kr := Nat.cast_pos (α:=ℝ).mpr kn
  have ur := Nat.cast_pos (α:=ℝ).mpr un
  have hr := Nat.cast_pos (α:=ℝ).mpr hn
  have vr := Nat.cast_pos (α:=ℝ).mpr vn
  let P := (p:ℝ)^a
  have pf : 1≤P := one_le_rpow p1 ap.le
  have p0 := zero_le_one.trans pf
  have cost {n : ℕ} (np : 0<n) (np' : n<p) : (n.divisors.card:ℝ)≤D*P := by
    have n1 : (1:ℝ)≤n := by exact_mod_cast np
    apply (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [log_nonneg n1] : 1≤3+2*log (n:ℝ))).trans ((tau n np).trans ?_)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr np'.le) ap.le) dp.le
  have logp : 1+log (p:ℝ)≤L*P := by
    have h := log_le_rpow_div pp.le ap
    change log (p:ℝ)≤P/a at h
    dsimp only [L];rw [add_mul,one_mul]
    apply (add_le_add pf h).trans_eq;ring
  have env {n D T : ℕ} (np : 0<D) (tp : 0<T) (nd : D≤n) :
      hurwitzRayWindowEnvelope p n T≤L*P/sqrt ((T:ℝ)*D) := by
    have dz := Nat.cast_pos (α:=ℝ).mpr np
    have tz := Nat.cast_pos (α:=ℝ).mpr tp
    have low : (1:ℝ)≤(T:ℝ)*n := by exact_mod_cast Nat.mul_pos tp (np.trans_le nd)
    have rpos : 0<(T:ℝ)*n := zero_lt_one.trans_le low
    have logbound := log_le_log (div_pos pp rpos) (div_le_self pp.le low)
    apply div_le_div₀ (mul_nonneg l0 p0) _ (sqrt_pos.mpr (mul_pos tz dz)) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr nd) tz.le))
    exact (add_le_add le_rfl (max_le (log_nonneg p1) logbound)).trans logp
  let Q := sqrt ((H:ℝ)*K)*sqrt ((V:ℝ)*U)
  let coeff := C*(p:ℝ)^((1/2:ℝ)+a)*(D*P)^2*(L*P)^2/Q
  have coeff0 : 0≤coeff := by dsimp [coeff,Q];positivity
  have dom (z : ℕ×ℕ) (hz : z∈S) : ‖hurwitzOppositeSignedWindow p z.1 z.2 H (b z) V (d z) s t‖≤coeff := by
    obtain ⟨kk,uu⟩ := mem_product.mp (sub hz)
    have kz := (mem_Icc.mp kk).1
    have uz := (mem_Icc.mp uu).1
    obtain ⟨kl,ul,hb,bl,bp,vd,dl,dp'⟩ := ok z hz
    have e := E p (kn.trans_le kz) kl (un.trans_le uz) ul hn hb bl bp vn vd dl dp' s t
    have non (n T : ℕ) : 0≤hurwitzRayWindowEnvelope p n T := by dsimp [hurwitzRayWindowEnvelope];positivity
    apply e.trans
    calc
      _ ≤ C*(p:ℝ)^((1/2:ℝ)+a)*(D*P)*(D*P)*(L*P/sqrt ((H:ℝ)*K))*(L*P/sqrt ((V:ℝ)*U)) := by
        have ta := mul_le_mul (cost (kn.trans_le kz) kl) (cost (un.trans_le uz) ul) (Nat.cast_nonneg _) (by positivity)
        have en := mul_le_mul (env kn hn kz) (env un vn uz) (non _ _) (by positivity)
        have both := mul_le_mul ta en (mul_nonneg (non _ _) (non _ _)) (by positivity)
        have prod := mul_le_mul_of_nonneg_left both (by positivity : 0≤C*(p:ℝ)^((1/2:ℝ)+a))
        simpa only [mul_assoc] using prod
      _ = _ := by dsimp only [coeff,Q];ring
  have sc : (S.card:ℝ)≤4*((K:ℝ)*U) := by
    have c1 : (Icc K (2*K)).card≤2*K := by rw [Nat.card_Icc];omega
    have c2 : (Icc U (2*U)).card≤2*U := by rw [Nat.card_Icc];omega
    have cap := (card_le_card sub).trans ((card_product ..).le.trans (Nat.mul_le_mul c1 c2))
    exact (show (S.card:ℝ)≤(2*K:ℕ)*(2*U:ℕ) by exact_mod_cast cap).trans_eq (by push_cast;ring)
  have geo := area_geometry pp kr ur hr vr sec
  have ex : (p:ℝ)^((1/2:ℝ)+a)*P^4*(p:ℝ)^(-(4/7:ℝ))=(p:ℝ)^(-(1/14:ℝ)+ε) := by
    dsimp only [P,a];rw [←rpow_mul_natCast pp.le,←rpow_add pp,←rpow_add pp];congr 1;push_cast;ring
  apply (norm_sum_le ..).trans ((sum_le_sum dom).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right sc coeff0).trans
  calc
    _= (4*C*D^2*L^2)*((p:ℝ)^((1/2:ℝ)+a)*P^4)*(((K:ℝ)*U)/Q) := by dsimp only [coeff];ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left geo (by positivity)).trans_eq (by rw [mul_assoc,ex])

end YoungWu
end

-- ForwardDistinct
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzForwardRays (p : ℕ) := (hurwitzUnitRays p (p^2)).filter (fun z=>z.2<z.1)

noncomputable def hurwitzForwardRayCell (p : ℕ) (a : ℕ×ℕ) :=
  (hurwitzForwardRays p).filter (fun z=>hurwitzOrientedLevel z=a)

noncomputable def hurwitzDistinctPhysicalDiscrepancy (p : ℕ) [Fact p.Prime] (S : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (s t : Bool) (W : (ℕ×ℕ)×Bool→ℂ) : ℂ :=
  ∑ z∈S,(W (z.1,s)*conj (W (z.2,t)))*
    (((if z.1≠z.2 ∧ hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
      then (1:ℝ) else 0)-1/p:ℝ):ℂ)

end YoungWu
end

-- TwoAxisChordScale
section
open Real
namespace YoungWu

theorem hurwitz_two_axis_length_normalize {p K L k l : ℝ} (pp : 0<p) (kp : 0<K) (lp : 0<L)
    (kn : 0<k) (ln : 0<l) (m : ℝ) (s : Bool) (x X y Y : ℝ) :
    hurwitzDeterminantLength k l (p*m) s x X y Y/k=
    (p/(K*L))*hurwitzNormalizedChord (k/K) (l/L) m s (x/(p/L)) (X/(p/L)) (y/(p/K)) (Y/(p/K)) := by
  let H:=p/L
  let J:=p/K
  have h0 : 0<H:=div_pos pp lp
  have j0 : 0<J:=div_pos pp kp
  have can (w : ℝ) : H*(w/H)=w:=by field_simp
  have pos (w : ℝ) : (p*m+k*w)/l=H*((m+(k/K)*(w/J))/(l/L)) := by dsimp only [H,J];field_simp
  have neg (w : ℝ) : (p*m+ -(k*w))/l=H*((m+ -((k/K)*(w/J)))/(l/L)) := by dsimp only [H,J];field_simp
  have len : hurwitzDeterminantLength k l (p*m) s x X y Y=
      H*hurwitzDeterminantLength (k/K) (l/L) m s (x/H) (X/H) (y/J) (Y/J) := by
    unfold hurwitzDeterminantLength hurwitzDeterminantLower hurwitzDeterminantUpper
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,pos,neg,mul_max_of_nonneg _ _ h0.le,mul_zero,mul_sub,mul_min_of_nonneg _ _ h0.le,can]
  rw [len]
  unfold hurwitzNormalizedChord
  change H*_ / k = (p/(K*L))*(hurwitzDeterminantLength (k/K) (l/L) m s (x/H) (X/H) (y/J) (Y/J)/(k/K))
  generalize hurwitzDeterminantLength (k/K) (l/L) m s (x/H) (X/H) (y/J) (Y/J)=w
  dsimp only [H];field_simp

end YoungWu
end
