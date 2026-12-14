import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part042HeckeBoundaryMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

-- NarrowGridReconstruction
section
open Finset Real
open scoped Classical
namespace YoungWu

theorem hurwitz_cut_grid_reconstruction :
    ∃ j:ℕ,6≤j ∧ ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (P:(ℕ×ℕ)→Prop),
    let T:=((1+log (p:ℝ))^j)^2
    let G:=hurwitzForwardWindow p T
    let A:=hurwitzCutRays p T P
    let I:=hurwitzCutGrid p T P
    ∀ s t:Bool,
    let F:=fun S=>hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))
    ‖hurwitzTrueOppositeMass p s t-(∑i∈I,hurwitzFiniteOppositeGridValue p i s t)-
      (F (hurwitzOppositeProduct G)-F (hurwitzOppositeProduct A))‖≤C:=by
  obtain ⟨j,j6,C,c0,ext⟩:=hurwitz_distinct_log_exterior
  obtain ⟨D,d0,den⟩:=hurwitz_opposite_global_density
  let R:ℝ:=(1+6/(1:ℝ))^6
  have r0:0≤R:=by norm_num [R]
  refine ⟨j,j6,2*C+D*R,by positivity,?_⟩
  intro p _ pred T G A I s t F
  let B:=I.biUnion hurwitzPhysicalOppositeCell
  let P:=hurwitzPhysicalOppositePairs p
  let G₂:=hurwitzOppositeProduct G
  let A₂:=hurwitzOppositeProduct A
  let L:=1+log (p:ℝ)
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have pp:=zero_lt_one.trans_le p1
  have l1:1≤L:=by dsimp [L];linarith only [log_nonneg p1]
  have t1:1≤T:=one_le_pow₀ (one_le_pow₀ l1)
  obtain ⟨asub,bsub,missing⟩:=hurwitz_cut_grid_cover (p:=p) t1 pred
  have gsub:G₂⊆P:=by
    intro z hz
    obtain ⟨a,b⟩:=hurwitz_opposite_product_mem.mp hz
    have f {v:ℕ×ℕ} (w:v∈G):v∈hurwitzForwardRays p:=by
      change v∈hurwitzForwardWindow p T at w
      obtain ⟨unit,win⟩:=mem_filter.mp w
      exact mem_filter.mpr ⟨unit,win.1⟩
    exact hurwitz_opposite_product_mem.mpr ⟨f a,f b⟩
  have outer {X Y:Finset ((ℕ×ℕ)×(ℕ×ℕ))} (xy:X⊆Y) (yp:Y⊆P)
      (miss:∀ z∈Y,z∉X→z∉G₂):‖F Y-F X‖≤C:=by
    have eq:F Y-F X=F (Y\X):=sub_eq_iff_eq_add.mpr (sum_sdiff xy).symm
    rw [eq]
    apply ext p _ (fun _ hz=>(hurwitz_physical_opposite_facts (yp (mem_sdiff.mp hz).1)).1)
    intro z hz
    have h:=mem_sdiff.mp hz
    have u:=yp h.1
    exact ⟨(hurwitz_physical_opposite_facts u).2.2.2,
      hurwitz_opposite_product_exterior (pow_pos (zero_lt_one.trans_le l1) _) u (miss z h.1 h.2)⟩
  have full:‖F P-F G₂‖≤C:=outer gsub (fun _ h=>h) (fun _ _ h=>h)
  have exc:‖F B-F A₂‖≤C:=outer asub bsub missing
  let M:=∑i∈I,hurwitzFiniteOppositeGridValue p i s t
  have center:‖F B-M‖≤D*R:=by
    dsimp only [M];rw [←hurwitz_physical_opposite_grid_identity]
    have z:=den p B (fun _ hz=>(hurwitz_physical_opposite_facts (bsub hz)).1)
      (fun _ hz=>(hurwitz_physical_opposite_facts (bsub hz)).2.2.2) s t
    apply z.trans
    have l:L^6≤R*p:=by simpa only [R,rpow_one] using hurwitz_log_six (by norm_num : (0:ℝ)<1) p1
    apply (div_le_iff₀ pp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left l d0]
  unfold hurwitzTrueOppositeMass
  rw [dite_eq_left (Fact.out:p.Prime)]
  change ‖F P-M-(F G₂-F A₂)‖≤_
  rw [show F P-M-(F G₂-F A₂)=(F P-F G₂)-(F B-F A₂)+(F B-M) by abel]
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add full exc)) center).trans_eq (by ring))
end YoungWu
end

-- NarrowBoundaryEnergy
section
open Real Finset
open scoped Classical
namespace YoungWu
open private enclosure geom from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition
open private short_bracket from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part044ShortBandPartition

theorem hurwitz_narrow_physical_boundary {F B:ℝ} (f0:0≤F) (b0:0≤B):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime],
    let L:=1+log (p:ℝ)
    let T:=L^F
    let G:=hurwitzForwardWindow p T
    let N:=hurwitzCutRays p T (HurwitzNarrowShort p B)
    ∀s t:Bool,
    let M:=fun U=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzOppositeProduct U) s t (hurwitzSignedRayWeight p (p^2))
    ‖M G-M N‖≤C*L^(3/4:ℝ):=by
  obtain ⟨C,c0,edge⟩:=hurwitz_opposite_interior_boundary_energy f0
  obtain ⟨D,d0,crit⟩:=hurwitz_critical_window_energy
  obtain ⟨Z,z0,cover⟩:=enclosure f0 b0
  obtain ⟨Y,y0,full⟩:=hurwitz_forward_window_variance f0 (show 0<(1/4:ℝ) by norm_num)
  let E:=2*(C+D*Z)
  let V:=max E Y
  have e0:0≤E:=by dsimp [E];positivity
  have v0:0≤V:=e0.trans (le_max_left ..)
  refine ⟨3*(sqrt E*sqrt V),by positivity,?_⟩
  intro p _ L T G N s t M
  let A:=hurwitzOppositeInteriorRays p T
  let X:=G \ A
  let R:=A \ N
  let en (H:Finset (ℕ×ℕ)) (sg:Bool):=‖hurwitzSignedPairDiscrepancy p (H×ˢH) sg sg (hurwitzSignedRayWeight p (p^2))‖
  have lp:1≤L:=by dsimp only [L];linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have ag:A⊆G:=filter_subset ..
  have na:N⊆A:=filter_subset ..
  have gf:G⊆hurwitzForwardRays p:=by
    intro v hv;obtain ⟨w,o,_,_⟩:=mem_filter.mp hv;exact mem_filter.mpr ⟨w,o⟩
  have dis:Disjoint X R:=disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)
  have un:X∪R=G \ N:=by
    ext u;simp only [X,R,mem_union,mem_sdiff]
    constructor
    · rintro (⟨ug,ua⟩|⟨ua,un⟩)
      exact ⟨ug,fun un=>ua (na un)⟩
      exact ⟨ag ua,un⟩
    · rintro ⟨ug,un⟩;by_cases ua:u∈A
      exact Or.inr ⟨ua,un⟩
      exact Or.inl ⟨ug,ua⟩
  have rg:R⊆G:=sdiff_subset.trans ag
  have tall (v:ℕ×ℕ) (h:v∈R):sqrt (p:ℝ)/L^B≤v.2:=by
    obtain ⟨ha,hn⟩:=mem_sdiff.mp h
    have bad:¬HurwitzNarrowShort p B (hurwitzOppositeRayIndex v):=fun q=>hn (mem_filter.mpr ⟨ha,q⟩)
    have low:=(short_bracket (hurwitz_second_ray_facts (mem_filter.mp (mem_filter.mp (ag ha)).1).1).2.1).1
    have yl:hurwitzGridShort (hurwitzOppositeRayIndex v)≤(v.2:ℝ):=by exact_mod_cast low
    apply (div_le_iff₀ (rpow_pos_of_pos (zero_lt_one.trans_le lp) B)).mpr
    exact (le_of_not_ge bad).trans (mul_le_mul_of_nonneg_right yl (rpow_nonneg (zero_le_one.trans lp) _))
  have small (sg:Bool):en (G \ N) sg≤E*L^(1/4:ℝ):=by
    have old:en X sg≤C*L^(1/4:ℝ):=edge p sg
    have r:=crit p (one_le_rpow lp f0) (one_le_rpow lp b0) R rg tall sg
    have n:en R sg≤(D*Z)*L^(1/4:ℝ):=r.trans (by
      rw [mul_assoc D];exact (mul_le_mul_of_nonneg_left (cover lp) d0).trans_eq (mul_assoc ..).symm)
    have both:=hurwitz_direction_union_energy p (p^2) dis sg
    rw [un] at both
    exact both.trans (by change 2*(en X sg+en R sg)≤_;dsimp only [E];nlinarith only [old,n])
  have large (sg:Bool):en G sg≤V*L^(5/4:ℝ):=by
    have h:=full p sg sg;rw [show 1+(1/4:ℝ)=5/4 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have ev:E*L^(1/4:ℝ)≤V*L^(5/4:ℝ):=mul_le_mul (le_max_left ..) (rpow_le_rpow_of_exponent_le lp (by norm_num)) (by positivity) v0
  have z:=hurwitz_opposite_difference_energy p (na.trans ag) gf ev small large s t
  rw [geom e0 v0 (zero_lt_one.trans_le lp)] at z
  exact z.trans_eq (mul_assoc ..).symm

end YoungWu
end

-- NarrowHighClose
section
open Real Finset Filter
open scoped Topology Classical
namespace YoungWu

noncomputable def hurwitzNarrowHighCloseGrid (j:ℕ) (B:ℝ) (p:ℕ) [Fact p.Prime]:Finset HurwitzFkmGridIndex:=
  (hurwitzCutGrid p (((1+log (p:ℝ))^j)^2) (HurwitzNarrowShort p B)).filter (HurwitzHighCloseCell p)

noncomputable def hurwitzNarrowHighCloseMass (j:ℕ) (B:ℝ) (p:ℕ) (s t:Bool):ℂ:=
  if hp:p.Prime then letI:Fact p.Prime:=⟨hp⟩
                     ∑i∈hurwitzNarrowHighCloseGrid j B p,hurwitzFiniteOppositeGridValue p i s t
  else 0

theorem hurwitz_true_narrow_high_close:
    ∃j:ℕ,6≤j ∧ ∀{B:ℝ},0≤B→∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (s t:Bool),
      ‖hurwitzTrueOppositeMass p s t-hurwitzNarrowHighCloseMass j B p s t‖≤C*(1+log (p:ℝ))^(3/4:ℝ):=by
  obtain ⟨j,j6,K,k0,recon⟩:=hurwitz_cut_grid_reconstruction
  refine ⟨j,j6,fun {B} b0=>?_⟩
  obtain ⟨C,c0,edge⟩:=hurwitz_narrow_physical_boundary (F:=((2*j:ℕ):ℝ)) (by positivity) b0
  obtain ⟨D,d0,remove⟩:=hurwitz_interior_outside_high_close (2*j)
  refine ⟨K+C+D,by positivity,?_⟩
  intro p _ s t
  let L:=1+log (p:ℝ)
  let T:=(L^j)^2
  let P:=HurwitzNarrowShort p B
  let I:=hurwitzCutGrid p T P
  let S:=hurwitzNarrowHighCloseGrid j B p
  let M:=fun U=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzOppositeProduct U) s t (hurwitzSignedRayWeight p (p^2))
  let E:=M (hurwitzForwardWindow p T)-M (hurwitzCutRays p T P)
  let w:=fun i=>hurwitzFiniteOppositeGridValue p i s t
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1:1≤L:=by dsimp only [L];linarith only [log_nonneg p1]
  have tt:L^((2*j:ℕ):ℝ)=T:=by rw [rpow_natCast,Nat.mul_comm,pow_mul]
  have raw:‖hurwitzTrueOppositeMass p s t-(∑i∈I,w i)-E‖≤K:=recon p P s t
  have ne:‖E‖≤C*L^(3/4:ℝ):=by
    have h:=edge p s t
    change ‖M (hurwitzForwardWindow p (L^((2*j:ℕ):ℝ)))-M (hurwitzCutRays p (L^((2*j:ℕ):ℝ)) P)‖≤_ at h
    rwa [tt] at h
  have sub:S⊆I:=filter_subset ..
  have big:I⊆hurwitzOppositeInteriorGrid p (L^(2*j)):=by
    rw [show 2*j=j*2 by omega,pow_mul];exact filter_subset ..
  have off:=remove p (I \ S) (fun _=>s) (fun _=>t) (sdiff_subset.trans big)
    (fun i hi hh=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hh⟩))
  have extra:‖(∑i∈I,w i)-(∑i∈S,w i)‖≤D:=by
    rw [sub_eq_iff_eq_add.mpr (sum_sdiff (f:=w) sub).symm]
    exact (norm_sum_le ..).trans (off.trans (mul_le_of_le_one_right d0
      (rpow_le_one_of_one_le_of_nonpos p1 (by norm_num))))
  rw [hurwitzNarrowHighCloseMass,dite_eq_left (Fact.out:p.Prime)]
  change ‖hurwitzTrueOppositeMass p s t-(∑i∈S,w i)‖≤(K+C+D)*L^(3/4:ℝ)
  rw [show hurwitzTrueOppositeMass p s t-(∑i∈S,w i)=
    (hurwitzTrueOppositeMass p s t-(∑i∈I,w i)-E)+E+((∑i∈I,w i)-(∑i∈S,w i)) by abel]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add raw ne)) extra).trans
    (by nlinarith only [le_mul_of_one_le_right k0 (one_le_rpow l1 (by norm_num:(0:ℝ)≤3/4)),
      le_mul_of_one_le_right d0 (one_le_rpow l1 (by norm_num:(0:ℝ)≤3/4))]))

theorem hurwitz_narrow_high_close_time {j p:ℕ} [Fact p.Prime] {B:ℝ} {i:HurwitzFkmGridIndex}
    (h:i∈hurwitzNarrowHighCloseGrid j B p):
    HurwitzHighCloseCell p i ∧ (1+log (p:ℝ))^(2*B)≤p/(hurwitzGridShort i.1*hurwitzGridShort i.2):=by
  obtain ⟨inside,tall⟩:=mem_filter.mp h
  obtain ⟨_,x,y⟩:=mem_filter.mp inside
  exact ⟨tall,hurwitz_narrow_flow_time x y⟩

end YoungWu
end

-- HeckeNarrowGeometry
section
open Real Finset
open scoped Classical
namespace YoungWu
open private grid_card from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

abbrev hurwitzGridLong (a:ℕ×ℕ):ℝ:=((2^a.1:ℕ):ℝ)

noncomputable def hurwitzGridRatio (p:ℕ) (a:ℕ×ℕ):ℝ:=hurwitzGridLong a*hurwitzGridShort a/p

noncomputable def hurwitzGridFlowTime (p:ℕ) (i:HurwitzFkmGridIndex):ℝ:=
  p/(hurwitzGridShort i.1*hurwitzGridShort i.2)

theorem hurwitz_hecke_narrow_geometry {j p:ℕ} [Fact p.Prime] {B:ℝ} {i:HurwitzFkmGridIndex}
    (hi:i∈hurwitzNarrowHighCloseGrid j B p):
    let W:=(1+log (p:ℝ))^(2*j)
    let T:=hurwitzGridFlowTime p i
    (2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p) ∧
    (2*2^i.1.2≤2^i.1.1 ∧ 2*2^i.2.2≤2^i.2.1) ∧
    (1/(16*W)≤hurwitzGridRatio p i.1 ∧ hurwitzGridRatio p i.1≤4*W) ∧
    (1/(16*W)≤hurwitzGridRatio p i.2 ∧ hurwitzGridRatio p i.2≤4*W) ∧
    ((p:ℝ)^(31/100:ℝ)≤hurwitzGridShort i.1 ∧ (p:ℝ)^(31/100:ℝ)≤hurwitzGridShort i.2) ∧
    ((1+log (p:ℝ))^(2*B)≤T ∧ T≤p) := by
  intro W T
  have p0:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have l1:1≤1+log (p:ℝ):=by linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have w1:1≤W:=one_le_pow₀ l1
  have ins:= (mem_filter.mp (mem_filter.mp hi).1).1
  change i∈hurwitzOppositeInteriorGrid p (((1+log (p:ℝ))^j)^2) at ins
  rw [←pow_mul,show j*2=2*j by omega] at ins
  obtain ⟨left,right⟩:=mem_product.mp ins
  obtain ⟨h,k,kh,a,b⟩:=hurwitz_opposite_interior_geometry p w1 left
  obtain ⟨v,u,uv,c,d⟩:=hurwitz_opposite_interior_geometry p w1 right
  have area (z:ℕ×ℕ) (lo:(p:ℝ)≤16*W*(hurwitzGridLong z*hurwitzGridShort z))
      (up:hurwitzGridLong z*hurwitzGridShort z≤4*W*p):
      1/(16*W)≤hurwitzGridRatio p z ∧ hurwitzGridRatio p z≤4*W:=by
    dsimp only [hurwitzGridRatio]
    constructor
    · rw [div_le_div_iff₀ (show 0<16*W by positivity) p0];linarith only [lo]
    · exact (div_le_iff₀ p0).mpr up
  obtain ⟨high,time⟩:=hurwitz_narrow_high_close_time hi
  have bottom:=(hurwitz_high_close_minimum p high).le
  have short1 (v:ℕ×ℕ):1≤hurwitzGridShort v:=by exact_mod_cast (Nat.one_le_pow _ _ (by decide):1≤(2:ℕ)^v.2)
  refine ⟨⟨h,k,v,u⟩,⟨kh,uv⟩,area _ a b,area _ c d,
    ⟨bottom.trans (min_le_left ..),bottom.trans (min_le_right ..)⟩,time,?_⟩
  exact div_le_self p0.le (one_le_mul_of_one_le_of_one_le (short1 _) (short1 _))

theorem hurwitz_hecke_narrow_grid_card {j p:ℕ} [Fact p.Prime] {B:ℝ} (S:Finset HurwitzFkmGridIndex)
    (sub:S⊆hurwitzNarrowHighCloseGrid j B p):
    (S.card:ℝ)≤(1+1/log 2)^4*(1+log (p:ℝ))^4:=by
  exact grid_card S (fun i hi=>(hurwitz_hecke_narrow_geometry (sub hi)).1)

end YoungWu
end

-- HeckeNarrowCovariance
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzHeckeFirstTest (p H K:ℕ) (s:Bool): (ℝ×ℝ)→ℂ:=
  hurwitzHeckeSignedBoxTest p false H (2*H) K (2*K) (hurwitzHeckeUnitArea p s)

noncomputable def hurwitzHeckeSecondTest (p V U:ℕ) (b t:Bool): (ℝ×ℝ)→ℂ:=
  hurwitzHeckeSignedBoxTest p b U (2*U) V (2*V) (fun z=>conj (hurwitzHeckeUnitArea p t z))

noncomputable def hurwitzHeckeFiniteCovariance (p:ℕ) [Fact p.Prime] (f g:(ℝ×ℝ)→ℂ):ℂ:=
  let F:=hurwitzPrimitiveSiegel f
  let G:=hurwitzPrimitiveSiegel g
  let P:=fun Φ=>hurwitzHeckeComplexAverage p Φ 1
  (((p:ℂ)+1)/p)*(P (fun x=>F x*G x)-(((p:ℂ)+1)/((p:ℂ)-1))*P F*P G)

noncomputable def hurwitzHeckeGridCovariance (p:ℕ) [Fact p.Prime] (i:HurwitzFkmGridIndex) (s t:Bool):ℂ:=
  hurwitzHeckeFiniteCovariance p (hurwitzHeckeFirstTest p (2^i.1.1) (2^i.1.2) s)
    (hurwitzHeckeSecondTest p (2^i.2.1) (2^i.2.2) (s.xor t) t)

theorem hurwitz_hecke_grid_covariance_exact (p:ℕ) [Fact p.Prime] (i:HurwitzFkmGridIndex)
    (k:2*2^i.1.2<p) (v:2*2^i.2.1<p) (s t:Bool):
    hurwitzHeckeGridCovariance p i s t=
      hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (s.xor t)) s t
        (2^i.1.1) (2*2^i.1.1) (2^i.2.1) (2*2^i.2.1) (2^i.1.2) (2*2^i.1.2) (2^i.2.2) (2*2^i.2.2):=
  (hurwitz_hecke_physical_covariance (s.xor t) s t _ _ _ _ _ _ _ _ k v).symm

theorem hurwitz_hecke_narrow_covariance_replacement :
    ∃C:ℝ,0≤C ∧ ∀ (j p:ℕ) [Fact p.Prime] (B:ℝ) (I:Finset HurwitzFkmGridIndex)
    (s t:HurwitzFkmGridIndex→Bool), I⊆hurwitzNarrowHighCloseGrid j B p →
    ∑i∈I,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)-hurwitzHeckeGridCovariance p i (s i) (t i)‖ ≤
      C*(1+log (p:ℝ))^(4+2*j)*(p:ℝ)^(-(1/2):ℝ) := by
  obtain ⟨A,a0,fin⟩:=hurwitz_finite_opposite_difference (by norm_num : 0≤(1/2:ℝ))
  obtain ⟨C,c0,den⟩:=hurwitz_fkm_change_density (by norm_num : 0<(1/2:ℝ))
  let D:=(1+1/log 2)^4
  have dp:0≤D:=by dsimp only [D];positivity
  refine ⟨D*(A+16*C),by positivity,?_⟩
  intro j p _ B I s t sub
  let L:=1+log (p:ℝ)
  let W:=L^(2*j)
  let E:=(p:ℝ)^(-(1/2):ℝ)
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have l1:1≤L:=by dsimp only [L];linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have w1:1≤W:=one_le_pow₀ l1
  have e0:0≤E:=rpow_nonneg pp.le _
  have each (i:HurwitzFkmGridIndex) (hi:i∈I):
    ‖hurwitzFiniteOppositeGridValue p i (s i) (t i)-hurwitzHeckeGridCovariance p i (s i) (t i)‖≤(A+16*C)*W*E:=by
    obtain ⟨⟨h,k,v,u⟩,_,ar,br,_,_⟩:=hurwitz_hecke_narrow_geometry (sub hi)
    have vol (z:ℕ×ℕ) (eq:hurwitzGridRatio p z≤4*W):
        sqrt ((2*2^z.2:ℕ):ℝ)*sqrt ((2*2^z.1:ℕ):ℝ) ≤ sqrt (16*W*p):=by
      rw [←sqrt_mul (Nat.cast_nonneg _)]
      apply sqrt_le_sqrt
      have hz:hurwitzGridLong z*hurwitzGridShort z≤4*W*p:=(div_le_iff₀ pp).mp eq
      dsimp only [hurwitzGridLong,hurwitzGridShort] at hz
      push_cast at hz ⊢
      linarith only [show (2*(2:ℝ)^z.2)*(2*2^z.1)=4*(2^z.1*2^z.2) by ring,hz]
    have vv:=mul_le_mul (vol _ ar.2) (vol _ br.2) (by positivity) (by positivity)
    rw [Real.mul_self_sqrt (show 0≤16*W*p by positivity)] at vv
    have z:=den p (2^i.1.1) (2*2^i.1.1) (2^i.2.1) (2*2^i.2.1) (2^i.1.2) (2*2^i.1.2) (2^i.2.2) (2*2^i.2.2) h u (by positivity:0≤16*W) vv (s i) (t i)
    rw [show (-1+1/2:ℝ)= -(1/2) by norm_num] at z
    rw [hurwitz_hecke_grid_covariance_exact p i k v (s i) (t i)]
    have a:=fin p _ _ _ _ h k v u (s i) (t i)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (hurwitzFkmSignedBox p _ _ _ _ (s i) (t i)) _).trans
    apply (add_le_add a z).trans
    change A*E+C*(16*W)*E≤(A+16*C)*W*E
    nlinarith only [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a0 w1) e0]
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (hurwitz_hecke_narrow_grid_card I sub) (by positivity : 0≤(A+16*C)*W*E)).trans_eq
  change D*L^4*((A+16*C)*L^(2*j)*E)=D*(A+16*C)*L^(4+2*j)*E
  rw [pow_add];ring

end YoungWu
end

-- OrbitGainPhysical
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzOrbitCoefficient (p:ℕ) (H K : ℝ) (s c : Bool) (z : ℕ×ℕ) : ℂ :=
  ((hurwitzOrbitWindow ((z.2:ℝ)/K) * hurwitzOrbitWindow ((z.1:ℝ)/H) : ℝ) : ℂ) *
    (if c then conj (hurwitzMellinAreaWeight p s (z.1*z.2)) else hurwitzMellinAreaWeight p s (z.1*z.2))

noncomputable def hurwitzOrbitPhysicalProfile (p:ℕ) (H K : ℝ) (s c : Bool) (z : HurwitzOrbitPlane) : ℂ :=
  ((hurwitzOrbitWindow (z.2/K) * hurwitzOrbitWindow (z.1/H) : ℝ) : ℂ) *
    (if c then conj (hurwitzHeckeUnitArea p s z) else hurwitzHeckeUnitArea p s z)

theorem hurwitz_orbit_coefficient_exact (p:ℕ) [Fact p.Prime] (H K : ℝ) (s c : Bool) (z:ℕ×ℕ) :
    hurwitzOrbitPhysicalProfile p H K s c ((z.1:ℝ),(z.2:ℝ)) =
      (sqrt p:ℂ)*hurwitzOrbitCoefficient p H K s c z := by
  have obs : hurwitzHeckeUnitArea p s ((z.1:ℝ),(z.2:ℝ)) =
      (sqrt p:ℂ)*hurwitzMellinAreaWeight p s (z.1*z.2) :=
    (hurwitz_signed_profile_exact p (Fact.out:p.Prime).pos z.1 z.2 s).symm
  cases c <;> simp only [hurwitzOrbitPhysicalProfile,hurwitzOrbitCoefficient,obs,
    Bool.false_eq_true,ite_false,ite_true,map_mul,Complex.conj_ofReal] <;> ring

theorem hurwitz_orbit_packet_formula {A B : ℝ} (ap : 0 < A) (bp : 0 < B)
    (b s c : Bool) (v : HurwitzOrbitPlane) :
    let y := hurwitzOrbitOrdinate b v
    let q := hurwitzNormalizedSignedProfile s (v.1*y)
    hurwitzOrbitPacket A B b s c v =
      ((hurwitzOrbitWindow (v.1/A)*hurwitzOrbitWindow (2*(y/B)) : ℝ) : ℂ) *
        (if c then conj q else q) := by
  intro y q
  have sg : hurwitzOrbitOrdinate b (hurwitzOrbitCoordinates A B v) = y/B := by
    cases b <;> simp [hurwitzOrbitOrdinate,hurwitzOrbitCoordinates,y,neg_div]
  simp only [hurwitzOrbitPacket,hurwitzOrbitScaledTest,hurwitzOrbitMellinPacket,
    hurwitzOrbitWindowPair,sg,Real.exp_log (mul_pos ap bp)]
  have eq : A*B*(hurwitzOrbitCoordinates A B v).1*(y/B)=v.1*y := by
    change A*B*(v.1/A)*(y/B)=v.1*y
    field_simp
  rw [eq]
  rfl

theorem hurwitz_orbit_packet_box (p:ℕ) [Fact p.Prime] {H K : ℝ}
    (hp : 0 < H) (kp : 0 < K) (hu : 2*H ≤ (↑(p-1:ℕ):ℝ)) (ku : 2*K ≤ (↑(p-1:ℕ):ℝ))
    (b s c : Bool) :
    let r := sqrt (p:ℝ)
    hurwitzOrbitPacket (K/r) (2*H/r) b s c =
      hurwitzHeckeSignedBoxTest p b 0 (p-1) 0 (p-1) (hurwitzOrbitPhysicalProfile p H K s c) := by
  intro r
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have rp : 0 < r := sqrt_pos.mpr pp
  funext v
  rw [hurwitz_orbit_packet_formula (by positivity) (by positivity)]
  let y := hurwitzOrbitOrdinate b v
  let x := y*r
  let z := v.1*r
  have a : v.1/(K/r)=z/K := by dsimp only [z];field_simp
  have d : 2*(y/(2*H/r))=x/H := by dsimp only [x];field_simp
  have ar : v.1*y = x*z/p := by
    dsimp only [x,z]
    field_simp
    have rr : r^2=(p:ℝ) := Real.sq_sqrt pp.le
    linear_combination -(v.1*y)*rr
  change ((hurwitzOrbitWindow (v.1/(K/r))*hurwitzOrbitWindow (2*(y/(2*H/r))) : ℝ) : ℂ) *
    (if c then conj (hurwitzNormalizedSignedProfile s (v.1*y)) else hurwitzNormalizedSignedProfile s (v.1*y)) =
    if ((0:ℕ):ℝ)<x ∧ x≤(↑(p-1:ℕ):ℝ) ∧ ((0:ℕ):ℝ)<z ∧ z≤(↑(p-1:ℕ):ℝ)
    then hurwitzOrbitPhysicalProfile p H K s c (x,z) else 0
  rw [a,d,ar,Nat.cast_zero]
  by_cases hi : 0<x ∧ x≤(↑(p-1:ℕ):ℝ) ∧ 0<z ∧ z≤(↑(p-1:ℕ):ℝ)
  · rw [ite_eq_left hi]; rfl
  · rw [ite_eq_right hi]
    by_cases hx : hurwitzOrbitWindow (x/H) = 0
    · simp [hx]
    by_cases hz : hurwitzOrbitWindow (z/K) = 0
    · simp [hz]
    obtain ⟨x1,x2⟩ := hurwitz_orbit_window_support hx
    obtain ⟨z1,z2⟩ := hurwitz_orbit_window_support hz
    exfalso
    apply hi
    exact ⟨by linarith [(lt_div_iff₀ hp).mp x1],by linarith [(div_lt_iff₀ hp).mp x2],
      by linarith [(lt_div_iff₀ kp).mp z1],by linarith [(div_lt_iff₀ kp).mp z2]⟩

end YoungWu
end

-- OrbitGainCell
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private second_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzOrbitCell (p:ℕ) [Fact p.Prime] (H K V U : ℝ) (s t : Bool) : ℂ :=
  let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  let a := hurwitzHeckeSignedUnit p (s.xor t)
  ∑ x∈X, ∑ y∈X, hurwitzFkmKernel a x.2 x.1 y.1 y.2 *
    (hurwitzOrbitCoefficient p H K s false x * hurwitzOrbitCoefficient p U V t true y)

private theorem packet_sample (p:ℕ) [Fact p.Prime] {H K : ℝ}
    (hp : 0 < H) (kp : 0 < K) (hu : 2*H ≤ (↑(p-1:ℕ):ℝ)) (ku : 2*K ≤ (↑(p-1:ℕ):ℝ))
    (b s c : Bool) (i : HurwitzHeckeLine p) :
    let r := sqrt (p:ℝ)
    let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
    hurwitzPrimitiveSiegel (hurwitzOrbitPacket (K/r) (2*H/r) b s c) (hurwitzHeckeRowRepresentative i) =
      (r:ℂ)*hurwitzHeckePacket i (hurwitzHeckeSignedUnit p b) X (hurwitzOrbitCoefficient p H K s c) := by
  intro r X
  rw [hurwitz_orbit_packet_box p hp kp hu ku]
  have pn : 0 < p := (Fact.out:p.Prime).pos
  have h := hurwitz_hecke_signed_box_sample i b 0 (p-1) 0 (p-1) (by omega)
    (hurwitzOrbitPhysicalProfile p H K s c)
  apply h.trans
  rw [hurwitzHeckePacket,hurwitzHeckePacket,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [hurwitz_orbit_coefficient_exact]
  dsimp only [r]
  ring

theorem hurwitz_orbit_cell_exact (p:ℕ) [Fact p.Prime] {H K V U : ℝ}
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hu : 2*H ≤ (↑(p-1:ℕ):ℝ)) (ku : 2*K ≤ (↑(p-1:ℕ):ℝ))
    (vu : 2*V ≤ (↑(p-1:ℕ):ℝ)) (uu : 2*U ≤ (↑(p-1:ℕ):ℝ)) (s t : Bool) :
    let r := sqrt (p:ℝ)
    let f := hurwitzOrbitPacket (K/r) (2*H/r) false s false
    let g := hurwitzOrbitPacket (V/r) (2*U/r) (s.xor t) t true
    hurwitzOrbitCell p H K V U s t = hurwitzHeckeFiniteCovariance p f g := by
  intro r f g
  let F := hurwitzPrimitiveSiegel f
  let G := hurwitzPrimitiveSiegel g
  let P := fun φ => hurwitzHeckeComplexAverage p φ 1
  let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  let a := hurwitzHeckeSignedUnit p (s.xor t)
  let w := hurwitzOrbitCoefficient p H K s false
  let u := hurwitzOrbitCoefficient p U V t true
  let A := fun i : HurwitzHeckeLine p => hurwitzHeckePacket i 1 X w
  let B := fun i : HurwitzHeckeLine p => hurwitzHeckePacket i a X u
  let n : ℂ := (p:ℂ)+1
  have pn := (Fact.out:p.Prime).pos
  have pr : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have r2 : (r:ℂ)*r=(p:ℂ) := by dsimp only [r];exact_mod_cast Real.mul_self_sqrt pr.le
  have n0 : n≠0 := by dsimp only [n];exact_mod_cast (by omega : p+1≠0)
  have p0 : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr pn.ne'
  have fi (i:HurwitzHeckeLine p) : F (hurwitzHeckeRowRepresentative i)=(r:ℂ)*A i := by
    have h := packet_sample p hp kp hu ku false s false i
    simpa only [hurwitzHeckeSignedUnit,Bool.false_eq_true,ite_false,Units.val_one] using h
  have gi (i:HurwitzHeckeLine p) : G (hurwitzHeckeRowRepresentative i)=(r:ℂ)*B i :=
    packet_sample p up vp uu vu (s.xor t) t true i
  have den : ∀z∈X, (z.2:ZMod p)≠0 := second_unit (by omega)
  have mA : (∑i,A i)=∑z∈X,w z := hurwitz_hecke_packet_mean _ X w den
  have mB : (∑i,B i)=∑z∈X,u z := hurwitz_hecke_packet_mean _ X u den
  have eval (Φ:HurwitzRealSL→ℂ) : P Φ=n⁻¹*(∑i:HurwitzHeckeLine p,Φ (hurwitzHeckeRowRepresentative i)) := by
    simp only [P,hurwitzHeckeComplexAverage,Complex.real_smul,n,mul_one,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have prod (i:HurwitzHeckeLine p) : F (hurwitzHeckeRowRepresentative i)*G (hurwitzHeckeRowRepresentative i)=
      (p:ℂ)*(A i*B i) := by rw [fi,gi,←r2];ring
  have orig := hurwitz_hecke_physical_orbit a X X w u den den
  have ori : hurwitzOrbitCell p H K V U s t =
      (∑i,A i*B i)-((p:ℂ)-1)⁻¹*(∑z∈X,w z)*(∑z∈X,u z) := by
    simpa only [hurwitzOrbitCell,X,a,w,u,A,B,hurwitzHeckePacket,one_mul] using orig
  apply ori.trans
  change (∑i,A i*B i)-((p:ℂ)-1)⁻¹*(∑z∈X,w z)*(∑z∈X,u z) =
    (n/p)*(P (fun x => F x*G x) - (n/((p:ℂ)-1))*P F*P G)
  simp_rw [eval,prod,fi,gi,←mul_sum,mA,mB]
  have rr : (r:ℂ)^2=(p:ℂ) := by rw [pow_two,r2]
  field_simp [n0,p0,show (p:ℂ)-1≠0 by exact sub_ne_zero.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_one)]
  ring_nf
  rw [rr];ring

end YoungWu
end

-- RTFlexBase
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzRTFlexWeight (s:ℂ) (x:ℝ):ℂ:=
  (hurwitzOrbitWindow x:ℂ) * (x:ℂ)^(-s)

noncomputable def hurwitzRTFlexCell (p:ℕ) [Fact p.Prime] (H K V U:ℝ) (b:Bool) (s t u v:ℂ):ℂ:=
  let X:=hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  let a:=hurwitzHeckeSignedUnit p b
  (∑ x∈X, ∑ y∈X, hurwitzFkmKernel a x.2 x.1 y.1 y.2 *
    ((hurwitzRTFlexWeight s ((x.1:ℝ)/H)*hurwitzRTFlexWeight t ((x.2:ℝ)/K)) *
     (hurwitzRTFlexWeight u ((y.2:ℝ)/V)*hurwitzRTFlexWeight v ((y.1:ℝ)/U)))) /
    (Real.sqrt (H*K*V*U):ℂ)

end YoungWu
end

-- RadialExhaustion
section
open Filter Real Set
open scoped Topology
namespace YoungWu

abbrev hurwitzRadialWindowFilter : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)

private theorem radial_window_event {r₀ R₀:ℝ} (hr:0<r₀) :
    ∀ᶠ q:ℝ×ℝ in hurwitzRadialWindowFilter,0<q.1 ∧ q.1<r₀ ∧ R₀<q.2 := by
  have lo : ∀ᶠ r:ℝ in 𝓝[>] 0,0<r ∧ r<r₀ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hy
    exact ⟨hx,hy⟩
  filter_upwards [tendsto_fst.eventually lo,tendsto_snd.eventually (eventually_gt_atTop R₀)] with q h g
  exact ⟨h.1,h.2,g⟩

private theorem radial_tail_zero (C:ℝ) :
    Tendsto (fun q:ℝ×ℝ=>C*(q.1^(1/4:ℝ)+q.2^(-(1/2):ℝ))) hurwitzRadialWindowFilter (𝓝 0) := by
  have fst : Tendsto (fun q:ℝ×ℝ=>q.1) hurwitzRadialWindowFilter (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have a:=(continuousAt_rpow_const (0:ℝ) (1/4:ℝ) (Or.inr (by norm_num))).tendsto.comp fst
  have b:=(tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp
    (tendsto_snd : Tendsto (fun q:ℝ×ℝ=>q.2) hurwitzRadialWindowFilter atTop)
  simpa only [Function.comp_def,zero_rpow (show (1/4:ℝ)≠0 by norm_num),zero_add,mul_zero] using (a.add b).const_mul C

theorem hurwitz_radial_exhaustion
    (F:ℕ→ℂ) (W:ℝ→ℝ→ℕ→ℂ) (M:ℝ→ℝ→ℂ) {C r₀ R₀:ℝ}
    (hr:0<r₀)
    (windows:∀ r R:ℝ,0<r → r<r₀ → R₀<R →
      Tendsto (W r R) hurwitzPrimeConductorFilter (𝓝 (M r R)))
    (tails:∀ r R:ℝ,0<r → r<r₀ → R₀<R →
      ∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,‖F p-W r R p‖≤C*(r^(1/4:ℝ)+R^(-(1/2):ℝ))) :
    ∃ c:ℂ,Tendsto F hurwitzPrimeConductorFilter (𝓝 c) ∧
      (∀ r R:ℝ,0<r → r<r₀ → R₀<R → ‖M r R-c‖≤C*(r^(1/4:ℝ)+R^(-(1/2):ℝ))) ∧
      Tendsto (fun q:ℝ×ℝ=>M q.1 q.2) hurwitzRadialWindowFilter (𝓝 c) := by
  let _ : NeBot hurwitzPrimeConductorFilter := hurwitz_prime_conductor_neBot
  have valid := radial_window_event (R₀:=R₀) hr
  have decay := radial_tail_zero C
  have existsFull : ∃ c:ℂ,Tendsto F hurwitzPrimeConductorFilter (𝓝 c) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε ep
    have u:0<ε/4 := by positivity
    obtain ⟨q,⟨h₁,h₂,h₃⟩,small⟩ := (valid.and (decay.eventually_lt_const u)).exists
    have cut := (Metric.tendsto_nhds.mp (windows _ _ h₁ h₂ h₃)) (ε/4) u
    have mass : ∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,dist (F p) (M q.1 q.2)<ε/2 := by
      filter_upwards [tails _ _ h₁ h₂ h₃,cut] with p h g
      have tr := dist_triangle (F p) (W q.1 q.2 p) (M q.1 q.2)
      rw [←dist_eq_norm] at h
      linarith only [tr,h,g,small]
    refine ⟨Metric.ball (M q.1 q.2) (ε/2),mass,?_⟩
    intro x hx y hy
    exact (dist_triangle_right x y _).trans_lt (by linarith only [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy])
  obtain ⟨c,lim⟩ := existsFull
  have bound (r R:ℝ) (h₁:0<r) (h₂:r<r₀) (h₃:R₀<R) :
      ‖M r R-c‖≤C*(r^(1/4:ℝ)+R^(-(1/2):ℝ)) := by
    rw [norm_sub_rev]
    exact le_of_tendsto ((lim.sub (windows r R h₁ h₂ h₃)).norm) (tails r R h₁ h₂ h₃)
  refine ⟨c,lim,bound,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [valid,decay.eventually_lt_const ep] with q h e
  rw [dist_eq_norm]
  exact (bound _ _ h.1 h.2.1 h.2.2).trans_lt e

end YoungWu
end

-- HeightWindowGeometry
section
open Real Finset Filter
open scoped ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_height_clip_eq_physical {p k l:ℕ} {r U:ℝ}
    (kl:k≤⌊r*p⌋₊) (ll:l≤⌊r*p⌋₊) (ku:⌊U*p⌋₊≤p^2/k) (lu:⌊U*p⌋₊≤p^2/l)
    (n:ℤ) (s w z:Bool) :
    hurwitzClippedHeightMass p k l n s w z r U =
    hurwitzFixedShortPhysical p k l n s w z r U r U := by
  dsimp only [hurwitzClippedHeightMass,hurwitzFixedShortPhysical,hurwitzHeightWeight]
  apply congrArg (fun S:Finset (ℕ×ℕ)=>∑i∈S,hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2))
  ext i
  simp only [hurwitzHeightSupport,hurwitzPrimitiveDeterminantPoints,mem_filter,mem_product,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨⟨_,hk⟩,⟨_,jl⟩⟩,det⟩,h,j⟩
    exact ⟨⟨⟨h,hk⟩,⟨j,jl⟩⟩,det⟩
  · rintro ⟨⟨⟨h,hk⟩,⟨j,jl⟩⟩,det⟩
    exact ⟨⟨⟨⟨⟨kl.trans_lt h.1,h.2.trans ku⟩,hk⟩,⟨⟨ll.trans_lt j.1,j.2.trans lu⟩,jl⟩⟩,det⟩,h,j⟩

private theorem height_axis (k:ℕ) (kp:0<k) {r U:ℝ} (rp:0<r) (up:0≤U) :
    ∀ᶠ p:ℕ in atTop,k≤⌊r*p⌋₊ ∧ ⌊U*p⌋₊≤p^2/k := by
  have T:Tendsto (fun p:ℕ=>(p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [T.eventually_ge_atTop ((k:ℝ)/r),T.eventually_ge_atTop (U*k)] with p a b
  refine ⟨Nat.le_floor (by linarith only [(div_le_iff₀ rp).mp a]),(Nat.le_div_iff_mul_le kp).mpr ?_⟩
  have h:=mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg up (Nat.cast_nonneg (α:=ℝ) p))) (Nat.cast_nonneg (α:=ℝ) k)
  have b':=mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) p)
  exact_mod_cast (show (⌊U*p⌋₊:ℝ)*k≤(p:ℝ)^2 by linarith only [h,b'])

theorem hurwitz_height_clip_eventually {k l:ℕ} (kp:0<k) (lp:0<l) {r U:ℝ} (rp:0<r) (up:0≤U) :
    ∀ᶠ p:ℕ in atTop,∀(n:ℤ) (s w z:Bool),
    hurwitzClippedHeightMass p k l n s w z r U = hurwitzFixedShortPhysical p k l n s w z r U r U := by
  filter_upwards [height_axis k kp rp up,height_axis l lp rp up] with p h j
  exact hurwitz_height_clip_eq_physical h.1 j.1 h.2 j.2

theorem hurwitz_height_clip_limit {k l:ℕ} (kp:0<k) (lp:0<l) (n:ℤ) (s w z:Bool)
    {r U:ℝ} (rp:0<r) (ru:r<U) :
    Tendsto (fun p:ℕ=>hurwitzClippedHeightMass p k l n s w z r U)
      hurwitzPrimeConductorFilter (𝓝 (hurwitzFixedShortMain k l n s w z r U r U)) := by
  obtain ⟨T,C,_,_,H⟩:=hurwitz_fixed_short_physical_constant rp ru rp ru kp lp n
  have P:∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,p.Prime :=
    (eventually_principal.mpr (fun _ h=>h)).filter_mono (show hurwitzPrimeConductorFilter≤Filter.principal {p:ℕ|p.Prime} from inf_le_right)
  have growth:Tendsto (fun p:ℕ=>(p:ℝ)) hurwitzPrimeConductorFilter atTop := tendsto_natCast_atTop_atTop.mono_left inf_le_left
  have decay:Tendsto (fun p:ℕ=>C/(p:ℝ)) hurwitzPrimeConductorFilter (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp growth).const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [P,growth.eventually_ge_atTop T,(hurwitz_height_clip_eventually kp lp rp (rp.trans ru).le).filter_mono inf_le_left,
    decay.eventually_lt_const ep] with p prime high cut small
  rw [dist_eq_norm,cut n s w z]
  exact (H prime high s w z).trans_lt small

end YoungWu
end

-- FullHeightLimit
section
open Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_full_height_limit {k l:ℕ} (kp:0<k) (lp:0<l) {n:ℤ} (nz:n≠0) :
    ∃ δ R C:ℝ,0<δ ∧ δ≤1 ∧ 2≤R ∧ 0≤C ∧ ∀s w z:Bool,∃ b:ℂ,
      Tendsto (fun p:ℕ=>hurwitzHeightMass p k l n s w z) hurwitzPrimeConductorFilter (𝓝 b) ∧
      (∀r U:ℝ,0<r → r<δ → R<U → ‖hurwitzFixedShortMain k l n s w z r U r U-b‖≤C*(r^(1/4:ℝ)+U^(-(1/2):ℝ))) ∧
      Tendsto (fun q:ℝ×ℝ=>hurwitzFixedShortMain k l n s w z q.1 q.2 q.1 q.2) hurwitzRadialWindowFilter (𝓝 b) := by
  obtain ⟨δ,R,C,dp,R2,c0,error⟩ := hurwitz_height_clip_error kp lp nz
  have d0 : 0 < min δ 1 := lt_min dp zero_lt_one
  refine ⟨min δ 1,R,C,d0,min_le_right ..,R2,c0,?_⟩
  intro s w z
  apply hurwitz_radial_exhaustion (fun p=>hurwitzHeightMass p k l n s w z)
    (fun r U p=>hurwitzClippedHeightMass p k l n s w z r U)
    (fun r U=>hurwitzFixedShortMain k l n s w z r U r U) d0
  · intro r U rp rd uR
    exact hurwitz_height_clip_limit kp lp n s w z rp
      (by linarith only [rd,min_le_right δ 1,R2,uR])
  · intro r U rp rd uR
    have prim : ∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,0<p :=
      (eventually_gt_atTop 0).filter_mono inf_le_left
    filter_upwards [prim] with p pp
    exact error rp (rd.trans_le (min_le_left ..)) uR pp s w z

end YoungWu
end

-- FullHeightSeries
section
open Real Filter Set
open scoped Topology Classical
namespace YoungWu

private theorem radial_path :
    Tendsto (fun t:ℕ=>(((t:ℝ)+1)⁻¹,2*((t:ℝ)+1))) atTop hurwitzRadialWindowFilter:=by
  let b:=fun t:ℕ=>(t:ℝ)+1
  have big:Tendsto b atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have small:Tendsto (fun t=>(b t)⁻¹) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero.comp big,.of_forall (fun t=>show 0<(b t)⁻¹ by dsimp only [b];positivity)⟩
  have large:Tendsto (fun t=>2*b t) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num:0<(2:ℝ))).mpr big
  exact small.prodMk large

theorem hurwitz_full_height_explicit {k l:ℕ} (kp:0<k) (lp:0<l) {n:ℤ} (hn:n≠0) (s w z:Bool):
    Tendsto (fun p:ℕ=>hurwitzHeightMass p k l n s w z) hurwitzPrimeConductorFilter
      (𝓝 (hurwitzFixedShortFullChord k l n s w z)):=by
  obtain ⟨_,_,_,_,_,_,_,H⟩:=hurwitz_full_height_limit kp lp hn
  obtain ⟨b,limit,_,window⟩:=H s w z
  have full:=hurwitz_fixed_short_full_limit kp lp hn s w z
  have eq:b=hurwitzFixedShortFullChord k l n s w z:=tendsto_nhds_unique (window.comp radial_path) full
  exact eq ▸ limit

private theorem masked_bound {f:ℤ→ℂ} {C:ℝ} (c0:0≤C) (H:∀{n:ℤ},n≠0→‖f n‖≤C/|(n:ℝ)|^2) (n:ℤ):
    ‖if n=0 then 0 else f n‖≤C*(1/(n:ℝ)^2):=by
  by_cases hn:n=0
  · rw [ite_eq_left hn,norm_zero];positivity
  · rw [ite_eq_right hn]
    simpa only [sq_abs,mul_one_div] using H hn

theorem hurwitz_full_height_series_limit {k l:ℕ} (kp:0<k) (lp:0<l) (s w z:Bool):
    Tendsto (fun p:ℕ=>∑'n:ℤ,if n=0 then 0 else hurwitzHeightMass p k l n s w z)
      hurwitzPrimeConductorFilter (𝓝 (∑'n:ℤ,if n=0 then 0 else hurwitzFixedShortFullChord k l n s w z)):=by
  let f:=fun (p:ℕ) (n:ℤ)=>if n=0 then 0 else hurwitzHeightMass p k l n s w z
  let g:=fun n:ℤ=>if n=0 then 0 else hurwitzFixedShortFullChord k l n s w z
  have lim (n:ℤ):Tendsto (fun p=>f p n) hurwitzPrimeConductorFilter (𝓝 (g n)):=by
    by_cases hn:n=0
    · simpa only [f,g,ite_eq_left hn] using (tendsto_const_nhds (x:=(0:ℂ)) (f:=hurwitzPrimeConductorFilter))
    · simpa only [f,g,ite_eq_right hn] using hurwitz_full_height_explicit kp lp hn s w z
  obtain ⟨C,c0,H⟩:=hurwitz_height_summable_bound kp lp
  have bound:∀ᶠ p in hurwitzPrimeConductorFilter,∀n:ℤ,‖f p n‖≤C*(1/(n:ℝ)^2):=by
    filter_upwards [(eventually_gt_atTop 0).filter_mono (show hurwitzPrimeConductorFilter≤atTop from inf_le_left)] with p pp
    exact masked_bound c0 (fun {_} hn=>H pp hn s w z)
  exact tendsto_tsum_of_dominated_convergence ((Real.summable_one_div_int_pow.mpr (by norm_num:1<(2:ℕ))).mul_left C) lim bound

end YoungWu
end

-- HeightProfileMesh
section
open Finset Real
namespace YoungWu

private theorem parity_far (κ:ℕ) (A:ℝ) : ∃ C:ℝ,0≤C ∧ ∀{y:ℝ},1≤y →
    ‖hurwitzNormalizedParityProfile κ y‖≤C*y^(-A) := by
  obtain ⟨C,c0,H⟩:=hurwitz_radial_far_derivative κ A
  refine ⟨C,c0,fun {y} y1=>?_⟩
  have sq : 1 ≤ sqrt y:=by simpa only [sqrt_one] using sqrt_le_sqrt y1
  rw [hurwitzNormalizedParityProfile,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) sq).trans (H y1).2.1

theorem hurwitz_height_profile_power {A:ℝ} (al:3/4≤A) :
    ∃ C:ℝ,0≤C ∧ ∀(s:Bool) {y:ℝ},0<y → ‖hurwitzNormalizedSignedProfile s y‖≤C*y^(-A) := by
  obtain ⟨V,v0,G⟩:=hurwitz_signed_profile_derivative (σ:=3/4) (by norm_num) (by norm_num)
  obtain ⟨B,b0,H⟩:=parity_far 0 A
  obtain ⟨D,d0,J⟩:=parity_far 1 A
  refine ⟨max V ((B+D)/2),v0.trans (le_max_left ..),fun s {y} yp=>?_⟩
  have pos:=rpow_nonneg yp.le (-A)
  rcases le_total y 1 with low|high
  · apply (G s yp).2.1.trans
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge yp low (neg_le_neg al)) v0).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
    rw [hurwitzNormalizedSignedProfile,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have eq:‖(if s then -(1:ℂ) else 1)‖=1:=by cases s <;> simp
    apply (norm_add_le ..).trans;rw [norm_mul,eq,one_mul]
    linarith only [H high,J high]

end YoungWu
end

-- FullMarginalWindow
section
open Finset Real Filter MeasureTheory
open scoped Topology
namespace YoungWu
open private is_small is_large from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice



noncomputable def hurwitzFullMarginal (p k:ℕ) (s:Bool) (W:HurwitzSignedRay→ℂ) : ℂ :=
  (∑h∈hurwitzFixedRayUnits p k k (p^2/k),W ((h,k),s))/(sqrt p:ℂ)

noncomputable def hurwitzFullMarginalMain (k:ℕ) (s:Bool) : ℂ :=
  ((k.totient:ℂ)/k)*∫ x in Set.Ioi (0:ℝ),hurwitzNormalizedSignedProfile s (k*x)

theorem hurwitz_full_marginal_model {k:ℕ} (kp:0<k) (s:Bool) :
    Tendsto (fun q:ℝ×ℝ=>hurwitzFixedMarginalMain k q.1 q.2 s) hurwitzRadialWindowFilter
      (𝓝 (hurwitzFullMarginalMain k s)) := by
  have e:= (hurwitz_full_signed_profile_mellin s (z:=1) (by norm_num)).1
  have it:IntegrableOn (hurwitzNormalizedSignedProfile s) (Set.Ioi (0:ℝ)):=by simpa [MellinConvergent] using e
  let f:=fun x:ℝ=>hurwitzNormalizedSignedProfile s (k*x)
  have hf:IntegrableOn f (Set.Ioi 0):= (integrableOn_Ioi_comp_mul_left_iff _ _ (Nat.cast_pos.mpr kp)).mpr (by simpa using it)
  have lo:Tendsto (fun q:ℝ×ℝ=>q.1) hurwitzRadialWindowFilter (𝓝 (0:ℝ)):=tendsto_fst.mono_right nhdsWithin_le_nhds
  have hi:Tendsto (fun q:ℝ×ℝ=>q.2) hurwitzRadialWindowFilter atTop:=tendsto_snd
  have cov:AECover (volume.restrict (Set.Ioi (0:ℝ))) hurwitzRadialWindowFilter (fun q=>Set.Ioc q.1 q.2):=
    (aecover_Ioi_of_Ioi lo).inter (aecover_Iic hi)
  have full:Tendsto (fun q:ℝ×ℝ=>∫x in q.1..q.2,f x) hurwitzRadialWindowFilter (𝓝 (∫x in Set.Ioi (0:ℝ),f x)):=by
    apply (cov.integral_tendsto_of_countably_generated hf).congr'
    filter_upwards [radial_window_event (r₀:=1) (R₀:=1) zero_lt_one] with q e
    rw [intervalIntegral.integral_of_le (e.2.1.trans e.2.2).le,
      Measure.restrict_restrict_of_subset (show Set.Ioc q.1 q.2⊆Set.Ioi (0:ℝ) from fun _ h=>e.1.trans h.1)]
  exact full.const_mul _

theorem hurwitz_full_marginal_window_point {k:ℕ} (kp:0<k) :
    ∃ C:ℝ,0≤C ∧ ∀{r U:ℝ},0<r → 2≤U → ∀{p:ℕ},0<p → k≤⌊r*p⌋₊ ∧ ⌊U*p⌋₊≤p^2/k → ∀s:Bool,
    ‖hurwitzFullMarginal p k s (hurwitzMellinSignedRayWeight p)-hurwitzFixedMarginal p k r U s (hurwitzMellinSignedRayWeight p)‖≤
      C*(r^(1/4:ℝ)+U^(-(1/2):ℝ)) := by
  obtain ⟨B,b0,H⟩:=hurwitz_height_profile_power (A:=3/4) (by norm_num)
  obtain ⟨D,d0,J⟩:=hurwitz_height_profile_power (A:=3/2) (by norm_num)
  refine ⟨4*max B D,by positivity [b0.trans (le_max_left B D)],?_⟩
  intro r U rp U2 p pp caps s
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  let S:=hurwitzFixedRayUnits p k k (p^2/k)
  let A:=⌊r*p⌋₊;let V:=⌊U*p⌋₊
  let good (h:ℕ):=h∈Ioc A V
  let W (h:ℕ):=hurwitzMellinSignedRayWeight p ((h,k),s)/(sqrt p:ℂ)
  have limits (h:ℕ) (hh:h∈S):0<h ∧ h≤p^2/k := by
    have j:=mem_Ioc.mp (mem_filter.mp (mem_filter.mp hh).1).1;exact ⟨kp.trans j.1,j.2⟩
  have price {G a:ℝ} (g0:0≤G) (a0:0≤a) (g:∀s:Bool,∀{y:ℝ},0<y → ‖hurwitzNormalizedSignedProfile s y‖≤G*y^(-a))
      {h:ℕ} (hh:h∈S) : (p:ℝ)*‖W h‖≤G*((h:ℝ)/p)^(-a) := by
    have eq:=congrArg norm (hurwitz_signed_profile_exact p pp h k s)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at eq
    have x0:=div_pos (Nat.cast_pos (α:=ℝ).mpr (limits h hh).1) pr
    have le':(h:ℝ)/p≤(k:ℝ)*(h/p):=le_mul_of_one_le_left x0.le (by exact_mod_cast kp)
    calc _=sqrt p*‖hurwitzMellinSignedRayWeight p ((h,k),s)‖:=by
            dsimp only [W];rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
            field_simp [ne_of_gt (sqrt_pos.mpr pr)];nlinarith only [Real.sq_sqrt pr.le,show (0:ℝ)≤‖hurwitzMellinSignedRayWeight p ((h,k),s)‖ by positivity]
         _=‖hurwitzNormalizedSignedProfile s ((k:ℝ)*(h/p))‖:=by convert eq using 3;ring
         _≤_ := (g s (x0.trans_le le')).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos x0 le' (neg_nonpos.mpr a0)) g0)
  have small:=is_small pp rp.le b0 S W id (Set.injOn_id _) (fun h hh=>(limits h hh).1) (fun _ hh _=>price b0 (by norm_num) H hh)
  have large:=is_large pp U2 d0 S W id (Set.injOn_id _) (fun h hh=>(limits h hh).2) (fun _ hh _=>price d0 (by norm_num) J hh)
  have cuts : hurwitzFixedRayUnits p k A V=S.filter good := by
    ext h
    simp only [S,hurwitzFixedRayUnits,good,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨a,b⟩,uk⟩,up⟩;exact ⟨⟨⟨⟨caps.1.trans_lt a,b.trans caps.2⟩,uk⟩,up⟩,a,b⟩
    · rintro ⟨⟨⟨_,uk⟩,up⟩,a,b⟩;exact ⟨⟨⟨a,b⟩,uk⟩,up⟩
  have removed:(∑i∈S,W i)-(∑i∈S.filter good,W i)=∑i∈S.filter (fun i=>¬good i),W i:=by
    have h:=sum_filter_add_sum_filter_not S good W;linear_combination -h
  dsimp only [hurwitzFullMarginal,hurwitzFixedMarginal]
  simp only [sum_div];change ‖(∑i∈S,W i)-(∑i∈hurwitzFixedRayUnits p k A V,W i)‖≤_
  rw [cuts,removed];apply (norm_sum_le ..).trans
  apply le_trans _ ((add_le_add small large).trans _)
  · simp only [sum_filter,←sum_add_distrib,id_eq]
    apply sum_le_sum;intro i _
    dsimp only [good,A,V];simp only [mem_Ioc]
    split_ifs <;> first | linarith only [norm_nonneg (W i)] | omega
  · have x:=mul_le_mul_of_nonneg_right (le_max_left B D) (rpow_nonneg rp.le (1/4:ℝ))
    have y:=mul_le_mul_of_nonneg_right (le_max_right B D) (rpow_nonneg (by linarith only [U2] : 0≤U) (-(1/2):ℝ))
    linarith only [x,y]

theorem hurwitz_full_marginal_window_error {k:ℕ} (kp:0<k) :
    ∃ C:ℝ,0≤C ∧ ∀{r U:ℝ},0<r → 2≤U → ∀ᶠ p:ℕ in atTop,∀s:Bool,
    ‖hurwitzFullMarginal p k s (hurwitzMellinSignedRayWeight p)-hurwitzFixedMarginal p k r U s (hurwitzMellinSignedRayWeight p)‖≤
      C*(r^(1/4:ℝ)+U^(-(1/2):ℝ)) := by
  obtain ⟨C,c0,H⟩:=hurwitz_full_marginal_window_point kp
  refine ⟨C,c0,fun {r U} rp U2=>?_⟩
  filter_upwards [height_axis k kp rp (by linarith only [U2] : 0≤U),eventually_gt_atTop 0] with p caps pp
  exact H rp U2 pp caps

end YoungWu
end

-- FixedHeightMoebius
section
open Real MeasureTheory Set Filter
open scoped Topology Classical
namespace YoungWu

noncomputable def hurwitzBareChord (R:ℝ) (n:ℤ) (s w z:Bool):ℂ:=
  if n=0 then 0 else ∫a in hurwitzCrossDomain n s,hurwitzCrossChordTest R n a s w z

private theorem bare_summable {R:ℝ} (rp:0<R) (s w z:Bool):Summable (fun n:ℤ=>hurwitzBareChord R n s w z):=by
  obtain ⟨C,_,H⟩:=hurwitz_cross_section_L1 (lt_min rp (inv_pos.mpr rp))
  apply ((Real.summable_one_div_int_pow.mpr (by norm_num:1<(2:ℕ))).mul_left C).of_norm_bounded
  intro n
  by_cases hn:n=0
  · simp [hn,hurwitzBareChord]
  · have h:=H (min_le_left ..) (min_le_right ..) (by exact_mod_cast hn:(n:ℝ)≠0) s w z (hurwitzCrossDomain n s) (hurwitz_cross_domain_meas ..) Subset.rfl
    simpa only [hurwitzBareChord,ite_eq_right hn,sq_abs,mul_one_div] using (norm_integral_le_integral_norm _).trans h.2

private theorem multiples (f:ℤ→ℂ) (r:ℕ) (rp:0<r):
    (∑'n:ℤ,if r∣n.natAbs then f n else 0)=∑'m:ℤ,f ((r:ℤ)*m):=by
  let h:=fun n:ℤ=>if r∣n.natAbs then f n else 0
  have inj:Function.Injective (fun m:ℤ=>(r:ℤ)*m):=fun a b eq=>mul_left_cancel₀ (Nat.cast_ne_zero.mpr rp.ne') eq
  have sub:Function.support h⊆range (fun m:ℤ=>(r:ℤ)*m):=by
    intro n hn
    by_contra p
    have no:¬r∣n.natAbs:=fun u=>p (by obtain ⟨m,eq⟩:=Int.natCast_dvd.mpr u;exact ⟨m,eq.symm⟩)
    exact hn (ite_eq_right no)
  rw [←show (∑'m:ℤ,h ((r:ℤ)*m))=∑'n:ℤ,h n from inj.tsum_eq sub]
  apply tsum_congr;intro m
  exact ite_eq_left (Int.natCast_dvd.mp (dvd_mul_right (r:ℤ) m))

theorem hurwitz_fixed_height_moebius {k l:ℕ} (kp:0<k) (lp:0<l) (s w z:Bool):
    (∑'n:ℤ,if n=0 then 0 else hurwitzFixedShortFullChord k l n s w z)=
    ((k:ℂ)*l)⁻¹*∑d∈k.divisors,∑e∈l.divisors,
      let g:=(k/d).gcd (l/e)
      (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g*
        ∑'m:ℤ,hurwitzBareChord ((l:ℝ)/k) ((d*e*g:ℕ)*m) s w z:=by
  let f:=fun n:ℤ=>hurwitzBareChord ((l:ℝ)/k) n s w z
  have fs:Summable f:=bare_summable (div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr kp)) s w z
  let g:=fun (d e:ℕ)=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let c:=fun d e=>(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g d e
  let j:=fun d e (n:ℤ)=>if r d e∣n.natAbs then f n else 0
  let u:=fun d e n=>c d e*j d e n
  have js d e:Summable (j d e):=by
    have eq:j d e=({n:ℤ|r d e∣n.natAbs}).indicator f:=by funext n;by_cases h:r d e∣n.natAbs <;> simp [j,h,Set.indicator]
    rw [eq];exact fs.indicator _
  have us d e:Summable (u d e):=(js d e).mul_left _
  let Q:=((k:ℂ)*l)⁻¹
  have point (n:ℤ):(if n=0 then 0 else hurwitzFixedShortFullChord k l n s w z)=Q*∑d∈k.divisors,∑e∈l.divisors,u d e n:=by
    have base:(if n=0 then 0 else hurwitzFixedShortFullChord k l n s w z)=Q*((hurwitzDeterminantDensity n.natAbs k l:ℂ)*f n):=by
      by_cases hn:n=0
      · simp only [hn,hurwitzBareChord,f,ite_true,mul_zero]
      · simp only [hn,ite_false,hurwitzFixedShortFullChord,hurwitzFixedChordFactor,f,hurwitzBareChord,Q,div_eq_mul_inv];ring
    rw [base];congr 1
    unfold hurwitzDeterminantDensity
    push_cast
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro d _
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro e _
    by_cases h:r d e∣n.natAbs
    · simp only [u,j,ite_eq_left h,r,g,c] at *
      simp
    · simp only [u,j,ite_eq_right h,mul_zero]
      change ((if d*e*((k/d).gcd (l/e))∣n.natAbs then _ else 0:ℝ):ℂ)*f n=0
      rw [ite_eq_right h,Complex.ofReal_zero,zero_mul]
  simp_rw [point]
  rw [tsum_mul_left,Summable.tsum_finsetSum (fun d _=>summable_sum (fun e _=>us d e))]
  apply congrArg (Q*·);apply Finset.sum_congr rfl;intro d hd
  rw [Summable.tsum_finsetSum (fun e _=>us d e)]
  apply Finset.sum_congr rfl;intro e he
  have rd:0<r d e:=Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he))
    (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)))
  change (∑'n:ℤ,c d e*j d e n)=c d e*∑'m:ℤ,f ((r d e:ℤ)*m)
  rw [tsum_mul_left]
  exact congrArg (c d e*·) (multiples f (r d e) rd)

theorem hurwitz_full_marginal_transform {k:ℕ} (kp:0<k) (s:Bool):
    hurwitzFullMarginalMain k s=((k.totient:ℂ)/(k:ℂ)^2)*hurwitzProfileTransform s 1:=by
  have M:= (hurwitz_full_signed_profile_mellin s (z:=1) (by norm_num)).2
  have val:(∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile s x)=hurwitzProfileTransform s 1:=by
    simpa only [mellin,sub_self,Complex.cpow_zero,one_smul] using M
  rw [hurwitzFullMarginalMain,integral_comp_mul_left_Ioi _ 0 (Nat.cast_pos (α:=ℝ).mpr kp),mul_zero,val,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

end YoungWu
end

-- FullPairTransfer
section
open Finset Real Filter
open scoped ComplexConjugate Topology
namespace YoungWu

noncomputable def hurwitzTrueFixedPair (p k l : ℕ) (w z : Bool) : ℂ :=
  if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzFullShortRays p k×ˢhurwitzFullShortRays p l) w z (hurwitzSignedRayWeight p (p^2))
  else 0

noncomputable def hurwitzFixedPairConstant (k l : ℕ) (w z : Bool) : ℂ :=
  (∑' n:ℤ,if n=0 then 0 else hurwitzFixedShortFullChord k l n (w.xor z) w z)-
  hurwitzFullMarginalMain k w*conj (hurwitzFullMarginalMain l z)

private theorem marginal (p k:ℕ) (w:Bool) :
    hurwitzFullShortOne p k w/(sqrt p:ℂ)=hurwitzFullMarginal p k w (hurwitzMellinSignedRayWeight p) := by
  unfold hurwitzFullShortOne hurwitzFullMarginal hurwitzFixedRayUnits
  congr 1;simp only [sum_filter];apply sum_congr rfl;intro h _
  by_cases hu:p∣h <;> simp [hurwitzSieveUnitWeight,hu]

theorem hurwitz_full_pair_physical_transfer {J:ℝ} (j0:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀{p k l:ℕ},p.Prime → p≠2 → 0<k → 0<l → ¬p∣k → ¬p∣l → ∀w z:Bool,
    ‖hurwitzTrueFixedPair p k l w z-
      ((∑' n:ℤ,if n=0 then 0 else hurwitzHeightMass p k l n (w.xor z) w z)-
        hurwitzFullMarginal p k w (hurwitzMellinSignedRayWeight p)*conj (hurwitzFullMarginal p l z (hurwitzMellinSignedRayWeight p)))‖≤
    C*(p:ℝ)^(-J) := by
  obtain ⟨C,c0,H⟩:=hurwitz_distinct_physical_weight_replacement j0
  refine ⟨C,c0,?_⟩;intro p k l hp odd kp lp uk ul w z
  let _ : Fact p.Prime:=⟨hp⟩
  have sub (j:ℕ) : hurwitzFullShortRays p j⊆hurwitzUnitRays p (p^2):=(filter_subset ..).trans (filter_subset ..)
  have q:=H p _ (product_subset_product (sub k) (sub l)) w z
  rw [hurwitz_full_short_pair_rows kp lp uk ul,hurwitz_full_short_height_split odd lp ul] at q
  rw [hurwitzTrueFixedPair,dite_eq_left hp,←marginal,←marginal,map_div₀,Complex.conj_ofReal,div_mul_div_comm]
  have sq:(sqrt p:ℂ)*(sqrt p:ℂ)=p:=by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) p)
  rw [sq];exact q

theorem hurwitz_fixed_pair_limit_of_marginals {k l:ℕ} (kp:0<k) (lp:0<l) (w z:Bool)
    (left : Tendsto (fun p:ℕ=>hurwitzFullMarginal p k w (hurwitzMellinSignedRayWeight p)) hurwitzPrimeConductorFilter (𝓝 (hurwitzFullMarginalMain k w)))
    (right : Tendsto (fun p:ℕ=>hurwitzFullMarginal p l z (hurwitzMellinSignedRayWeight p)) hurwitzPrimeConductorFilter (𝓝 (hurwitzFullMarginalMain l z))) :
    Tendsto (fun p:ℕ=>hurwitzTrueFixedPair p k l w z) hurwitzPrimeConductorFilter (𝓝 (hurwitzFixedPairConstant k l w z)) := by
  let F:=hurwitzPrimeConductorFilter
  let M (p:ℕ):=(∑' n:ℤ,if n=0 then 0 else hurwitzHeightMass p k l n (w.xor z) w z)-
    hurwitzFullMarginal p k w (hurwitzMellinSignedRayWeight p)*conj (hurwitzFullMarginal p l z (hurwitzMellinSignedRayWeight p))
  have lim : Tendsto M F (𝓝 (hurwitzFixedPairConstant k l w z)) := (hurwitz_full_height_series_limit kp lp (w.xor z) w z).sub
    (left.mul (Complex.continuous_conj.continuousAt.tendsto.comp right))
  obtain ⟨C,c0,H⟩:=hurwitz_full_pair_physical_transfer (by norm_num : (0:ℝ)≤1)
  have primes : ∀ᶠ p:ℕ in F,p.Prime :=
    (eventually_principal.mpr (fun _ h=>h)).filter_mono (show F≤Filter.principal {p:ℕ|p.Prime} from inf_le_right)
  have tail : Tendsto (fun p:ℕ=>C*(p:ℝ)^(-(1:ℝ))) F (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
      (tendsto_natCast_atTop_atTop.mono_left (show F≤atTop from inf_le_left)))
  have err : Tendsto (fun p=>hurwitzTrueFixedPair p k l w z-M p) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ tail
    filter_upwards [primes,(eventually_gt_atTop (max (max k l) 2)).filter_mono (show F≤atTop from inf_le_left)] with p hp big
    have kk:= (le_max_left k l).trans_lt ((le_max_left ..).trans_lt big)
    have ll:= (le_max_right k l).trans_lt ((le_max_left ..).trans_lt big)
    exact H hp ((le_max_right ..).trans_lt big).ne' kp lp (Nat.not_dvd_of_pos_of_lt kp kk) (Nat.not_dvd_of_pos_of_lt lp ll) w z
  simpa only [sub_add_cancel,zero_add] using err.add lim

end YoungWu
end

-- FixedPairProgressions
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzCenteredChordProgression (r:ℕ) (R:ℝ) (s w z:Bool):ℂ:=
  (∑'m:ℤ,hurwitzBareChord R ((r:ℤ)*m) s w z)-
    hurwitzProfileTransform w 1*conj (hurwitzProfileTransform z 1)/(r:ℂ)

private theorem moebius_fraction_complex {k:ℕ} (kp:0<k):
    (∑d∈k.divisors,(ArithmeticFunction.moebius d:ℂ)/(d:ℂ))=(k.totient:ℂ)/k:=by
  have h:=congrArg Complex.ofReal (hurwitz_totient_moebius_fraction kp)
  simpa only [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_intCast] using h

theorem hurwitz_fixed_pair_progressions {k l:ℕ} (kp:0<k) (lp:0<l) (w z:Bool):
    hurwitzFixedPairConstant k l w z=((k:ℂ)*l)⁻¹*∑d∈k.divisors,∑e∈l.divisors,
      let g:=(k/d).gcd (l/e)
      (ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g*
        hurwitzCenteredChordProgression (d*e*g) ((l:ℝ)/k) (w.xor z) w z:=by
  let g:=fun (d e:ℕ)=>(k/d).gcd (l/e)
  let r:=fun d e=>d*e*g d e
  let c:=fun d e=>(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*g d e
  let S:=fun d e=>∑'m:ℤ,hurwitzBareChord ((l:ℝ)/k) ((r d e:ℤ)*m) (w.xor z) w z
  let W:=hurwitzProfileTransform w 1*conj (hurwitzProfileTransform z 1)
  let Q:=((k:ℂ)*l)⁻¹
  let a:=fun d:ℕ=>(ArithmeticFunction.moebius d:ℂ)/(d:ℂ)
  have div (d e:ℕ) (hd:d∈k.divisors) (he:e∈l.divisors):c d e*(W/(r d e:ℂ))=(a d*a e)*W:=by
    have d0:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have e0:(e:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
    have g0:((g d e:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))).ne'
    dsimp only [a,c,r]
    push_cast
    field_simp
  have ind:(∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)))=
      (((k.totient:ℂ)/k)*((l.totient:ℂ)/l))*W:=by
    rw [←moebius_fraction_complex kp,←moebius_fraction_complex lp]
    change _=((∑d∈k.divisors,a d)*(∑e∈l.divisors,a e))*W
    rw [sum_mul,sum_mul]
    apply sum_congr rfl;intro d hd
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun e he=>div d e hd he
  have bg:hurwitzFullMarginalMain k w*conj (hurwitzFullMarginalMain l z)=
      Q*∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)):=by
    rw [hurwitz_full_marginal_transform kp,hurwitz_full_marginal_transform lp,ind]
    dsimp only [Q,W]
    simp only [map_mul,map_div₀,map_pow,map_natCast]
    ring
  rw [hurwitzFixedPairConstant,hurwitz_fixed_height_moebius kp lp,bg]
  change Q*(∑d∈k.divisors,∑e∈l.divisors,c d e*S d e)-Q*(∑d∈k.divisors,∑e∈l.divisors,c d e*(W/(r d e:ℂ)))=
      Q*∑d∈k.divisors,∑e∈l.divisors,c d e*(S d e-W/(r d e:ℂ))
  rw [←mul_sub,←sum_sub_distrib]
  apply congrArg (Q*·);apply sum_congr rfl;intro d _
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro e _;ring

end YoungWu
end

-- CompleteChordArea
section
open Real MeasureTheory Set Filter
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzRealBareChord (R m:ℝ) (s w z:Bool):ℂ:=
  ∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z

private theorem mass_scaled {c:ℝ} (cp:0<c) (w:Bool):
    let f:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun y=>hurwitzNormalizedSignedProfile w (c*y))
    Integrable f ∧ Measurable f ∧ (∫y,f y)=(c⁻¹:ℝ) • hurwitzProfileTransform w 1:=by
  intro f
  have M:=(hurwitz_full_signed_profile_mellin w (z:=1) (by norm_num)).2
  have val:(∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)=hurwitzProfileTransform w 1:=by
    simpa only [mellin,sub_self,Complex.cpow_zero,one_smul] using M
  have ii:=((integrableOn_Ioi_comp_mul_left_iff (hurwitzNormalizedSignedProfile w) 0 cp).mpr
    (by simpa only [mul_zero] using hurwitz_signed_profile_positive_L1 w))
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr ii,
    ((hurwitz_signed_profile_measurable w).comp (measurable_const.mul measurable_id)).indicator measurableSet_Ioi,?_⟩
  rw [show (∫y,f y)=∫y in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w (c*y) from integral_indicator measurableSet_Ioi,integral_comp_mul_left_Ioi _ 0 cp,mul_zero,val]

private theorem chord_translation (s:Bool) (a:ℝ) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g:ℝ→E) (gi:Integrable g):
    Integrable (fun m=>g (hurwitzCrossPartner m s a)) ∧ (∫m,g (hurwitzCrossPartner m s a))=∫x,g x:=by
  cases s
  · exact ⟨gi.comp_sub_left a,integral_sub_left_eq_self g volume a⟩
  · exact ⟨gi.comp_sub_right a,integral_sub_right_eq_self g a⟩

theorem hurwitz_complete_chord_area {R:ℝ} (rp:0<R) (s w z:Bool):
    Integrable (fun m:ℝ=>hurwitzRealBareChord R m s w z) ∧
    (∫m:ℝ,hurwitzRealBareChord R m s w z)=hurwitzProfileTransform w 1*conj (hurwitzProfileTransform z 1):=by
  let f:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun a=>hurwitzNormalizedSignedProfile w (R⁻¹*a))
  let g:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun b=>hurwitzNormalizedSignedProfile z (R*b))
  obtain ⟨fi,fm,fa⟩:=mass_scaled (inv_pos.mpr rp) w
  obtain ⟨gi,gm,ga⟩:=mass_scaled rp z
  change Integrable f at fi
  change Integrable g at gi
  change Measurable f at fm
  change Measurable g at gm
  change (∫x,f x)=_ at fa
  change (∫x,g x)=_ at ga
  let G:=fun (a m:ℝ)=>f a*conj (g (hurwitzCrossPartner m s a))
  have geom:Measurable (fun x:ℝ×ℝ=>hurwitzCrossPartner x.2 s x.1):=by cases s <;> simp only [hurwitzCrossPartner,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  have gm':Measurable G.uncurry:=(fm.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (gm.comp geom))
  have joint:Integrable G.uncurry (volume.prod volume):=by
    apply (integrable_prod_iff gm'.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun a=>(chord_translation s a (fun x=>conj (g x)) ((@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr gi)).1.const_mul (f a)),?_⟩
    apply (fi.norm.mul_const (∫b,‖g b‖)).congr
    filter_upwards with a
    dsimp only [G,Function.uncurry]
    simp only [norm_mul,Complex.norm_conj]
    rw [integral_const_mul,(chord_translation s a (fun x=>‖g x‖) gi.norm).2]
  have sliceEq (m:ℝ):hurwitzRealBareChord R m s w z=∫a,G a m:=by
    rw [hurwitzRealBareChord,←integral_indicator (hurwitz_cross_domain_meas ..)]
    apply integral_congr_ae
    filter_upwards with a
    by_cases ap:a∈Ioi (0:ℝ)
    · by_cases bp:hurwitzCrossPartner m s a∈Ioi (0:ℝ)
      · rw [indicator_of_mem (show a∈hurwitzCrossDomain m s from ⟨ap,bp⟩)]
        simp only [G,f,g,indicator_of_mem ap,indicator_of_mem bp,hurwitzCrossChordTest,div_eq_inv_mul,mul_comm R]
      · rw [indicator_of_notMem (show a∉hurwitzCrossDomain m s from fun h=>bp h.2)]
        simp only [G,g,indicator_of_notMem bp,map_zero,mul_zero]
    · rw [indicator_of_notMem (show a∉hurwitzCrossDomain m s from fun h=>ap h.1)]
      simp only [G,f,indicator_of_notMem ap,zero_mul]
  refine ⟨joint.integral_prod_right.congr (.of_forall (fun m=>(sliceEq m).symm)),?_⟩
  simp_rw [sliceEq]
  rw [integral_integral_swap (f:=fun m a=>G a m) joint.swap]
  have inner (a:ℝ):(∫m,G a m)=f a*conj (∫b,g b):=by
    change (∫m,f a*conj (g (hurwitzCrossPartner m s a)))=_
    rw [integral_const_mul,integral_conj,(chord_translation s a g gi).2]
  simp_rw [inner]
  rw [integral_mul_const,fa,ga,inv_inv]
  simp only [Complex.real_smul,map_mul,Complex.ofReal_inv,map_inv₀,Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne']

theorem hurwitz_centered_chord_is_discrepancy {R:ℝ} (rp:0<R) (r:ℕ) (s w z:Bool):
    hurwitzCenteredChordProgression r R s w z=
      (∑'m:ℤ,hurwitzBareChord R ((r:ℤ)*m) s w z)-(∫y:ℝ,hurwitzRealBareChord R y s w z)/(r:ℂ):=by
  rw [(hurwitz_complete_chord_area rp s w z).2];rfl

end YoungWu
end

-- SignedChordDerivative
section
open Real MeasureTheory Filter Set
open scoped Topology
namespace YoungWu

noncomputable def hurwitzHalfChord (R:ℝ) (s w z neg:Bool) (y:ℝ):ℂ:=
  hurwitzRealBareChord R (if neg then -y else y) s w z

theorem hurwitz_signed_chord_derivative:∃C:ℝ,0≤C ∧ ∀{R:ℝ},0<R→∀ s w z neg:Bool,∀{y:ℝ},0<y→
    DifferentiableAt ℝ (hurwitzHalfChord R s w z neg) y ∧
    ‖hurwitzHalfChord R s w z neg y‖≤C*hurwitzAspectGain R*y^(-(1/2):ℝ) ∧
    ‖deriv (hurwitzHalfChord R s w z neg) y‖≤C*hurwitzAspectGain R*y^(-(3/2):ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_uniform_aspect_slice false
  obtain ⟨B,b0,J⟩:=hurwitz_uniform_aspect_slice true
  let C:=A+B
  refine ⟨C,add_nonneg a0 b0,?_⟩
  intro R rp s w z neg y yp
  let f:=hurwitzHalfChord R s w z neg
  have e0:0≤hurwitzAspectGain R:=(exp_pos _).le
  have transfer (d i j:Bool) {r:ℝ} (r0:0<r) (gain:hurwitzAspectGain r=hurwitzAspectGain R)
      (eq:∀{x:ℝ},0<x→f x=hurwitzAspectSlice d i j r x):
      DifferentiableAt ℝ f y ∧ ‖f y‖≤C*hurwitzAspectGain R*y^(-(1/2):ℝ) ∧ ‖deriv f y‖≤C*hurwitzAspectGain R*y^(-(3/2):ℝ):=by
    have ae:f=ᶠ[𝓝 y] hurwitzAspectSlice d i j r:=(eventually_gt_nhds yp).mono (fun _ hx=>eq hx)
    obtain ⟨_,_,dr⟩:=hurwitz_aspect_slice_derivative d i j r0
    refine ⟨(dr yp).1.differentiableAt.congr_of_eventuallyEq ae,?_⟩
    rw [eq yp,ae.deriv_eq]
    cases d
    · obtain ⟨P,Q⟩:=H i j r0 yp
      rw [gain] at P Q
      exact ⟨P.trans (by dsimp only [C];gcongr <;> linarith),Q.trans (by dsimp only [C];gcongr <;> linarith)⟩
    · obtain ⟨P,Q⟩:=J i j r0 yp
      rw [gain] at P Q
      exact ⟨P.trans (by dsimp only [C];gcongr <;> linarith),Q.trans (by dsimp only [C];gcongr <;> linarith)⟩
  cases s <;> cases neg
  · exact transfer true z w (inv_pos.mpr rp) (hurwitz_aspect_gain_inv R) (fun px=>(hurwitz_cross_chord_branches rp px w z).2.2.2)
  · exact transfer true w z rp rfl (fun px=>(hurwitz_cross_chord_branches rp px w z).2.2.1)
  · exact transfer false w z rp rfl (fun px=>(hurwitz_cross_chord_branches rp px w z).2.1)
  · have eq:f=ᶠ[𝓝 y] (fun _=>0):=(eventually_gt_nhds yp).mono (fun x hx=>(hurwitz_cross_chord_branches rp hx w z).1)
    change DifferentiableAt ℝ f y ∧ ‖f y‖≤_ ∧ ‖deriv f y‖≤_
    refine ⟨(differentiableAt_const (c:=(0:ℂ)) (x:=y) (𝕜:=ℝ)).congr_of_eventuallyEq eq,?_⟩
    rw [eq.eq_of_nhds,eq.deriv_eq,deriv_const,norm_zero]
    constructor <;> apply mul_nonneg (mul_nonneg (add_nonneg a0 b0) e0) (Real.rpow_nonneg yp.le _)

end YoungWu
end

-- ChordProgressionTail
section
open Real Filter MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

theorem hurwitz_chord_progression_tail {c:ℝ} (cp:0<c):∃C:ℝ,0≤C ∧ ∀{R:ℝ},c≤R→c≤R⁻¹→
    ∀{r:ℕ},0<r→∀s w z:Bool,
    Summable (fun m:ℤ=>‖hurwitzBareChord R ((r:ℤ)*m) s w z‖) ∧
    ‖hurwitzCenteredChordProgression r R s w z+
      hurwitzProfileTransform w 1*conj (hurwitzProfileTransform z 1)/(r:ℂ)‖≤C/(r:ℝ)^2:=by
  obtain ⟨B,b0,H⟩:=hurwitz_cross_section_L1 cp
  let v:=fun m:ℤ=>(1:ℝ)/(m:ℝ)^2
  have sv:Summable v:=Real.summable_one_div_int_pow.mpr (by norm_num:1<(2:ℕ))
  let V:=∑'m:ℤ,v m
  have v0:0≤V:=tsum_nonneg (fun m=>by dsimp only [v];positivity)
  refine ⟨B*V,mul_nonneg b0 v0,?_⟩
  intro R cr ci r rp s w z
  have rr:=Nat.cast_pos (α:=ℝ).mpr rp
  let f:=fun m:ℤ=>hurwitzBareChord R ((r:ℤ)*m) s w z
  let A:=B/(r:ℝ)^2
  have bd (m:ℤ):‖f m‖≤A*v m:=by
    by_cases m0:m=0
    · simp [m0,v,f,hurwitzBareChord]
    · have nz:(r:ℤ)*m≠0:=mul_ne_zero (Nat.cast_ne_zero.mpr rp.ne') m0
      have h:=H cr ci (by exact_mod_cast nz:(((r:ℤ)*m:ℤ):ℝ)≠0) s w z _ (hurwitz_cross_domain_meas ..) Set.Subset.rfl
      change ‖if _ then _ else _‖≤_
      rw [ite_eq_right nz]
      apply ((norm_integral_le_integral_norm _).trans h.2).trans_eq
      dsimp only [A,v]
      rw [sq_abs,Int.cast_mul,Int.cast_natCast,mul_pow];ring
  have si:=sv.mul_left A
  have sf:Summable (fun m=>‖f m‖):=si.of_nonneg_of_le (fun m=>norm_nonneg _) bd
  refine ⟨sf,?_⟩
  rw [hurwitzCenteredChordProgression,sub_add_cancel]
  apply (norm_tsum_le_tsum_norm sf).trans
  apply (sf.tsum_le_tsum bd si).trans_eq
  rw [tsum_mul_left];dsimp only [A,V];ring

end YoungWu
end

-- AspectGainProgression
section
open Real MeasureTheory Set
namespace YoungWu

theorem hurwitz_aspect_gain_quadrature : ∃C:ℝ,0≤C ∧ ∀{r B:ℝ},0<r→0≤B→∀f:ℝ→ℂ,
    IntegrableOn f (Ioi 0)→Summable (fun n:ℕ=>f (r*((n:ℝ)+1)))→
    (∀{x:ℝ},0<x→DifferentiableAt ℝ f x ∧ ‖f x‖≤B*x^(-(1/2):ℝ) ∧ ‖deriv f x‖≤B*x^(-(3/2):ℝ))→
    ‖(∑'n:ℕ,f (r*((n:ℝ)+1)))-(∫x in Ioi (0:ℝ),f x)/(r:ℂ)‖≤C*B*r^(-(1/2):ℝ):=by
  obtain ⟨C,c0,Q⟩:=hurwitz_unit_step_quadrature
  refine ⟨C,c0,?_⟩
  intro r B rp b0 f fi fs H
  let g:=fun x:ℝ=>f (r*x)
  have gi:IntegrableOn g (Ioi 0):=(integrableOn_Ioi_comp_mul_left_iff f 0 rp).mpr (by simpa using fi)
  have area:(∫x in Ioi (0:ℝ),g x)=(∫x in Ioi (0:ℝ),f x)/(r:ℂ):=by
    dsimp only [g]
    rw [integral_comp_mul_left_Ioi _ _ rp,mul_zero,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [←area,mul_assoc]
  apply Q g (mul_nonneg b0 (Real.rpow_nonneg rp.le _)) gi fs
  intro x xp
  obtain ⟨fd,bd,bd'⟩:=H (mul_pos rp xp)
  have gd:HasDerivAt g (r • deriv f (r*x)) x:=by
    simpa only [g,Function.comp_def,mul_one] using fd.hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul r)
  refine ⟨gd.differentiableAt,bd.trans_eq ?_,?_⟩
  · rw [Real.mul_rpow rp.le xp.le,mul_assoc]
  · rw [gd.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    apply (mul_le_mul_of_nonneg_left bd' rp.le).trans_eq
    rw [Real.mul_rpow rp.le xp.le,show -(1/2:ℝ)=1+ -(3/2:ℝ) by norm_num,Real.rpow_add rp,Real.rpow_one]
    ring

theorem hurwitz_aspect_gain_progression : ∃C:ℝ,0≤C ∧ ∀{R:ℝ},0<R→∀{r:ℕ},0<r→∀s w z:Bool,
    ‖hurwitzCenteredChordProgression r R s w z‖≤C*hurwitzAspectGain R*(r:ℝ)^(-(1/2):ℝ):=by
  obtain ⟨A,a0,D⟩:=hurwitz_signed_chord_derivative
  obtain ⟨B,b0,Q⟩:=hurwitz_aspect_gain_quadrature
  refine ⟨2*B*A,by positivity,?_⟩
  intro R rp r hr s w z
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  let F:=fun y:ℝ=>hurwitzRealBareChord R y s w z
  let u:=fun m:ℤ=>hurwitzBareChord R ((r:ℤ)*m) s w z
  have fi:Integrable F:=(hurwitz_complete_chord_area rp s w z).1
  obtain ⟨_,_,H⟩:=hurwitz_chord_progression_tail (lt_min rp (inv_pos.mpr rp))
  have us:Summable u:=(H (min_le_left ..) (min_le_right ..) hr s w z).1.of_norm
  have p:Summable (fun n:ℕ=>u ((n:ℤ)+1)):=us.comp_injective (i:=fun n:ℕ=>(n:ℤ)+1) (fun i j e=>by simpa using e)
  have m:Summable (fun n:ℕ=>u (-((n:ℤ)+1))):=us.comp_injective (i:=fun n:ℕ=>-((n:ℤ)+1)) (fun i j e=>by simpa using e)
  have pos (n:ℕ):u ((n:ℤ)+1)=F ((r:ℝ)*((n:ℝ)+1)):=by
    have nz:(r:ℤ)*((n:ℤ)+1)≠0:=by positivity
    simp only [u,hurwitzBareChord,ite_eq_right nz,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one,F,hurwitzRealBareChord]
  have neg (n:ℕ):u (-((n:ℤ)+1))=F (-((r:ℝ)*((n:ℝ)+1))):=by
    have nz:(r:ℤ)*(-((n:ℤ)+1))≠0:=mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))
    simp only [u,hurwitzBareChord,ite_eq_right nz,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,mul_neg,F,hurwitzRealBareChord]
  have g0:0≤A*hurwitzAspectGain R:=mul_nonneg a0 (exp_pos _).le
  rw [hurwitz_centered_chord_is_discrepancy rp]
  change ‖(∑'n:ℤ,u n)-(∫y,F y)/(r:ℂ)‖≤_
  rw [tsum_of_add_one_of_neg_add_one p m,show u 0=0 by simp [u,hurwitzBareChord],add_zero]
  simp_rw [pos] at p ⊢
  simp_rw [neg] at m ⊢
  have a:=Q rr g0 F fi.integrableOn p (fun hp=>D rp s w z false hp)
  have b:=Q rr g0 (fun y=>F (-y)) fi.comp_neg.integrableOn m (fun hp=>D rp s w z true hp)
  rw [integral_comp_neg_Ioi,neg_zero,←compl_Ioi] at b
  rw [←integral_add_compl measurableSet_Ioi fi,add_div,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

end YoungWu
end

-- AspectGainDerivative
section
open Real MeasureTheory Set
namespace YoungWu
open private geometric_factor from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
open private shape from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part045UniformAspectSlice
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

set_option maxHeartbeats 1000000 in
private noncomputable def ray (d s t:Bool) (y a u:ℝ):ℂ:=
  hurwitzNormalizedSignedProfile s (y*(a/exp u))*
  hurwitzNormalizedSignedProfile t (y*(hurwitzChordPartnerUnit d a*exp u))

set_option maxHeartbeats 1000000 in
private theorem ray_derivative : ∃C:ℝ,0≤C ∧ ∀d s t:Bool,∀{y a:ℝ},0<y→a∈hurwitzUnitChordDomain d→
    ∀u:ℝ,DifferentiableAt ℝ (ray d s t y a) u ∧
    ‖deriv (ray d s t y a) u‖≤C*exp (-|u|/4)*y^(-(3/2):ℝ)*hurwitzChordEnvelope d a:=by
  obtain ⟨A,a0,E⟩:=hurwitz_signed_profile_derivative (σ:=5/8) (by norm_num) (by norm_num)
  obtain ⟨B,b0,H⟩:=hurwitz_signed_profile_derivative (σ:=7/8) (by norm_num) (by norm_num)
  let C:=max A B
  have c0:0≤C:=a0.trans (le_max_left ..)
  refine ⟨2*C*C,by positivity,?_⟩
  intro d s t y a yp ha u
  let R:=exp u
  have rp:0<R:=exp_pos u
  let b:=hurwitzChordPartnerUnit d a
  let X:=fun v:ℝ=>y*(a/exp v)
  let Z:=fun v:ℝ=>y*(b*exp v)
  have pos:=hurwitz_chord_partner_pos d ha
  have xp:0<X u:=mul_pos yp (div_pos pos.1 rp)
  have zp:0<Z u:=mul_pos yp (mul_pos pos.2 rp)
  let f:=hurwitzNormalizedSignedProfile s
  let g:=hurwitzNormalizedSignedProfile t
  have xd:HasDerivAt X (-(X u)) u:=by
    simp only [X,div_eq_mul_inv,←exp_neg]
    simpa only [Function.comp_def,mul_one,mul_neg,neg_mul,Pi.neg_apply] using!
      ((((hasDerivAt_id' u).neg.exp).const_mul a).const_mul y)
  have zd:HasDerivAt Z (Z u) u:=((Real.hasDerivAt_exp u).const_mul b).const_mul y
  have fd:HasDerivAt (fun v=>f (X v)) (-((X u:ℂ)*deriv f (X u))) u:=by
    simpa only [Function.comp_def,Complex.real_smul,Complex.ofReal_neg,neg_mul] using! (E s xp).1.hasDerivAt.scomp u xd
  have gd:HasDerivAt (fun v=>g (Z v)) ((Z u:ℂ)*deriv g (Z u)) u:=by
    simpa only [Function.comp_def,Complex.real_smul] using! (E t zp).1.hasDerivAt.scomp u zd
  have dr:=fd.fun_mul gd
  refine ⟨dr.differentiableAt,?_⟩
  change ‖deriv (fun v=>f (X v)*g (Z v)) u‖≤_
  rw [dr.deriv]
  have h (j:Bool) (x:ℝ) (hx:0<x) (σ:ℝ) (one:σ=5/8 ∨ σ=7/8) :
      ‖hurwitzNormalizedSignedProfile j x‖≤C*x^(-σ) ∧ ‖(x:ℂ)*deriv (hurwitzNormalizedSignedProfile j) x‖≤C*x^(-σ) :=by
    rcases one with rfl|rfl
    · have M:=mul_le_mul_of_nonneg_right (le_max_left A B) (Real.rpow_nonneg hx.le (-(5/8):ℝ))
      exact ⟨(E j hx).2.1.trans M,(E j hx).2.2.trans M⟩
    · have M:=mul_le_mul_of_nonneg_right (le_max_right A B) (Real.rpow_nonneg hx.le (-(7/8):ℝ))
      exact ⟨(H j hx).2.1.trans M,(H j hx).2.2.trans M⟩
  have step (σ τ:ℝ) (hs:σ=5/8 ∨ σ=7/8) (ht:τ=5/8 ∨ τ=7/8) (sum:σ+τ=3/2)
      (r:R^(σ-τ-1)=hurwitzRatioDecay R) :
      ‖-((X u:ℂ)*deriv f (X u))*g (Z u)+f (X u)*((Z u:ℂ)*deriv g (Z u))‖≤
        2*C*C*exp (-|u|/4)*y^(-(3/2):ℝ)*hurwitzChordEnvelope d a:=by
    obtain ⟨hf,hd⟩:=h s (X u) xp σ hs
    obtain ⟨hg,he⟩:=h t (Z u) zp τ ht
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_neg,norm_mul (f (X u))]
    apply (add_le_add (mul_le_mul hd hg (norm_nonneg _) (by positivity))
      (mul_le_mul hf he (norm_nonneg _) (by positivity))).trans
    have ch:=hurwitz_chord_mixed_bound d ha (σ:=σ) (τ:=τ) (by rcases hs with rfl|rfl <;> norm_num) (by rcases ht with rfl|rfl <;> norm_num)
      (by rcases hs with rfl|rfl <;> norm_num) (by rcases ht with rfl|rfl <;> norm_num) sum
    have pw:X u^(-σ)*Z u^(-τ)=y^(-(3/2):ℝ)*(a^(-σ)*b^(-τ))*exp (-|u|/4):=by
      have eq:=geometric_factor yp pos.1 pos.2 rp sum
      rw [r] at eq
      have gain:exp (-|u|/4)=R*hurwitzRatioDecay R:=by rw [shape rp,hurwitzAspectGain,show log R=u from Real.log_exp u]
      rw [gain,←mul_assoc,mul_right_comm _ R,←div_eq_iff rp.ne']
      exact eq
    calc
      _=2*C*C*(X u^(-σ)*Z u^(-τ)):=by ring
      _≤2*C*C*(y^(-(3/2):ℝ)*hurwitzChordEnvelope d a*exp (-|u|/4)):=by
        rw [pw];gcongr
      _=_:=by ring
  by_cases lo:R≤1
  · exact step (7/8) (5/8) (Or.inr rfl) (Or.inl rfl) (by norm_num) (by simp [hurwitzRatioDecay,lo];norm_num)
  · exact step (5/8) (7/8) (Or.inl rfl) (Or.inr rfl) (by norm_num) (by simp [hurwitzRatioDecay,lo];norm_num)

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_gain_local {u x:ℝ} (hx:|x-u|≤2) :
    exp (-|x|/4)≤exp 1*exp (-|u|/4):=by
  rw [←Real.exp_add,Real.exp_le_exp]
  have e:|u|≤|x-u|+|x|:=by simpa only [sub_add_cancel,abs_sub_comm x u] using abs_add_le (u-x) x
  linarith

set_option maxHeartbeats 1000000 in
private theorem ray_integrable (d s t:Bool) {y:ℝ} (yp:0<y) (u:ℝ) :
    IntegrableOn (fun a=>ray d s t y a u) (hurwitzUnitChordDomain d):=by
  obtain ⟨C,_,H⟩:=hurwitz_ratio_physical_bounds
  let R:=exp u
  have rp:0<R:=exp_pos u
  have fm:Measurable (fun a=>ray d s t y a u):=by
    let b:=hurwitzChordPartnerUnit d
    have bm:Measurable (fun a=>b a):=by cases d <;> dsimp [b,hurwitzChordPartnerUnit] <;> fun_prop
    exact ((hurwitz_signed_profile_measurable s).comp (measurable_const.mul (measurable_id.div measurable_const))).mul
      ((hurwitz_signed_profile_measurable t).comp (measurable_const.mul (bm.mul measurable_const)))
  apply ((hurwitz_chord_envelope_integrable d).const_mul (C*y^(-(3/2):ℝ)*hurwitzAspectGain R)).mono' fm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (chord_domain d)] with a ha
  have b:= (H d s t yp ha rp).1
  change ‖ray d s t y a u/(R:ℂ)‖≤_ at b
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,div_le_iff₀ rp] at b
  apply b.trans_eq
  rw [←shape rp]
  ring

set_option maxHeartbeats 1000000 in
private theorem slice_oscillation (d:Bool):∃C:ℝ,0≤C ∧ ∀{u x z:ℝ},|x-u|≤2→|z-u|≤2→∀s t:Bool,∀{y:ℝ},0<y→
    ‖hurwitzAspectSlice d s t (exp x) y-hurwitzAspectSlice d s t (exp z) y‖≤
      C*exp (-|u|/4)*y^(-(1/2):ℝ)*|x-z|:=by
  obtain ⟨A,a0,D⟩:=ray_derivative
  let J:=∫a in hurwitzUnitChordDomain d,hurwitzChordEnvelope d a
  refine ⟨A*exp 1*|J|,by positivity,?_⟩
  intro u x z hx hz s t y yp
  let K:=A*(exp 1*exp (-|u|/4))*y^(-(3/2):ℝ)
  have k0:0≤K:=by dsimp only [K];positivity
  have osc (a:ℝ) (ha:a∈hurwitzUnitChordDomain d):
      ‖ray d s t y a x-ray d s t y a z‖≤(K*|x-z|)*hurwitzChordEnvelope d a:=by
    let F:=ray d s t y a
    have e:0≤hurwitzChordEnvelope d a:=by
      simpa [hurwitzRatioEnvelope,hurwitzRatioDecay] using hurwitz_ratio_envelope_nonneg d (v:=(a,1)) ha zero_lt_one
    have dr (v:ℝ) (hv:v∈Icc (u-2) (u+2)):‖deriv F v‖≤K*hurwitzChordEnvelope d a:=by
      apply (D d s t yp ha v).2.trans
      have h:=hurwitz_aspect_gain_local (x:=v) (u:=u) (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)
      dsimp only [K];gcongr
    have m:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=F) (s:=Icc (u-2) (u+2)) (x:=z) (y:=x)
      (fun v _=>(D d s t yp ha v).1) dr (convex_Icc _ _)
    have h:=m ⟨by linarith [(abs_le.mp hz).1],by linarith [(abs_le.mp hz).2]⟩
      ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
    simpa only [Real.norm_eq_abs,mul_right_comm K] using h
  have eq (v:ℝ):hurwitzAspectSlice d s t (exp v) y=(y:ℂ)*∫a in hurwitzUnitChordDomain d,ray d s t y a v:=by
    simp only [hurwitzAspectSlice,ray,hurwitzChordPartnerUnit,mul_div_assoc,mul_assoc]
  rw [eq,eq,←mul_sub,←integral_sub (ray_integrable d s t yp x) (ray_integrable d s t yp z),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
  have cmp:=norm_integral_le_of_norm_le ((hurwitz_chord_envelope_integrable d).const_mul (K*|x-z|))
    ((ae_restrict_mem (μ:=volume) (chord_domain d)).mono osc)
  rw [MeasureTheory.integral_const_mul] at cmp
  apply (mul_le_mul_of_nonneg_left (cmp.trans (mul_le_mul_of_nonneg_left (le_abs_self J) (by positivity))) yp.le).trans_eq
  have yy:y^(-(1/2):ℝ)=y*y^(-(3/2):ℝ):=by
    rw [show -(1/2:ℝ)=1+ -(3/2:ℝ) by norm_num,Real.rpow_add yp,Real.rpow_one]
  rw [yy];dsimp only [K];ring

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_gain_half_oscillation :
    ∃C:ℝ,0≤C ∧ ∀{u x z:ℝ},|x-u|≤2→|z-u|≤2→∀s w t neg:Bool,∀{y:ℝ},0<y→
    ‖hurwitzHalfChord (exp x) s w t neg y-hurwitzHalfChord (exp z) s w t neg y‖≤
      C*exp (-|u|/4)*y^(-(1/2):ℝ)*|x-z|:=by
  obtain ⟨A,a0,H⟩:=slice_oscillation true
  obtain ⟨B,b0,J⟩:=slice_oscillation false
  refine ⟨A+B,add_nonneg a0 b0,?_⟩
  intro u x z hx hz s w t neg y yp
  have eq (v:ℝ):=hurwitz_cross_chord_branches (exp_pos v) yp w t
  have left (v:ℝ):hurwitzHalfChord (exp v) false w t false y=hurwitzAspectSlice true t w (exp (-v)) y:=by
    rw [exp_neg];exact (eq v).2.2.2
  have right (v:ℝ):hurwitzHalfChord (exp v) false w t true y=hurwitzAspectSlice true w t (exp v) y:=(eq v).2.2.1
  have plus (v:ℝ):hurwitzHalfChord (exp v) true w t false y=hurwitzAspectSlice false w t (exp v) y:=(eq v).2.1
  have zero (v:ℝ):hurwitzHalfChord (exp v) true w t true y=0:=(eq v).1
  cases s <;> cases neg
  · rw [left,left]
    have h:=H (u:=-u) (x:=-x) (z:=-z) (by rw [neg_sub_neg,abs_sub_comm]; exact hx)
      (by rw [neg_sub_neg,abs_sub_comm]; exact hz) t w yp
    rw [abs_neg,neg_sub_neg,abs_sub_comm z x] at h
    apply h.trans;gcongr;linarith
  · rw [right,right];apply (H hx hz w t yp).trans;gcongr;linarith
  · rw [plus,plus];apply (J hx hz w t yp).trans;gcongr;linarith
  · rw [zero,zero,sub_self,norm_zero];positivity

end YoungWu
end

-- AspectGainInterpolation
section
open Real MeasureTheory Set Filter
namespace YoungWu

private theorem min_pow {a δ:ℝ} (ap:0<a) (d0:0≤δ):
    min (δ*a^(-(1/2):ℝ)) (a^(-(3/2):ℝ)) ≤ δ^(1/3:ℝ)*a^(-(7/6):ℝ):=by
  let L:=δ*a^(-(1/2):ℝ)
  let U:=a^(-(3/2):ℝ)
  have l0:0≤L:=by dsimp [L];positivity
  have u0:0≤U:=Real.rpow_nonneg ap.le _
  have m0:=le_min l0 u0
  calc
    min L U=(min L U)^(1/3:ℝ)*(min L U)^(2/3:ℝ):=by
      rw [←Real.rpow_add_of_nonneg m0 (by norm_num) (by norm_num)];norm_num
    _≤L^(1/3:ℝ)*U^(2/3:ℝ):=by gcongr <;> [exact min_le_left ..; exact min_le_right ..]
    _=_:=by
      dsimp only [L,U]
      rw [Real.mul_rpow d0 (by positivity),←Real.rpow_mul ap.le,←Real.rpow_mul ap.le,mul_assoc,←Real.rpow_add ap]
      norm_num

theorem hurwitz_aspect_gain_interpolation : ∃C:ℝ,0≤C ∧ ∀(f:ℝ→ℂ) {B δ:ℝ},0≤B→0≤δ→δ≤4→
    IntegrableOn f (Ioi 0)→Summable (fun n:ℕ=>f ((n:ℝ)+1))→
    (∀{x:ℝ},0<x→DifferentiableAt ℝ f x ∧ ‖f x‖≤B*δ*x^(-(1/2):ℝ) ∧ ‖deriv f x‖≤B*x^(-(3/2):ℝ))→
    ‖(∑'n:ℕ,f ((n:ℝ)+1))-∫x in Ioi (0:ℝ),f x‖≤C*B*δ^(1/3:ℝ):=by
  let v:=fun n:ℕ=>(if n=0 then (12:ℝ) else 0)+2*(n:ℝ)^(-(7/6):ℝ)
  have finite:Summable (fun n:ℕ=>if n=0 then (12:ℝ) else 0):=summable_of_ne_finset_zero (s:={0}) (fun n hn=>ite_eq_right (by simpa using hn))
  have vs:Summable v:=finite.add ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2)
  have v0 (n:ℕ):0≤v n:=by dsimp only [v];split <;> positivity
  let C:=∑'n:ℕ,v n
  refine ⟨C,tsum_nonneg v0,?_⟩
  intro f B δ b0 d0 d4 fi fs bound
  let I:=fun n:ℕ=>∫x in (n:ℝ)..((n:ℝ)+1),f x
  have ii (n:ℕ):IntervalIntegrable f volume (n:ℝ) ((n:ℝ)+1):=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    exact fi.mono_set (fun x h=>(Nat.cast_nonneg n).trans_lt h.1)
  have step (n:ℕ):‖f ((n:ℝ)+1)-I n‖≤(B*δ^(1/3:ℝ))*v n:=by
    rcases Nat.eq_zero_or_pos n with rfl|np
    · have b:= (bound (x:=1) zero_lt_one).2.1
      have cap:‖∫x in Ioc (0:ℝ) 1,f x‖≤2*(B*δ):=by
        have p:IntegrableOn (fun x:ℝ=>x^(-(1/2):ℝ)) (Ioc 0 1):=(intervalIntegral.intervalIntegrable_rpow' (by norm_num:(-1:ℝ)< -(1/2:ℝ))).1
        have q:=norm_integral_le_of_norm_le (p.const_mul (B*δ)) ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono (fun x hx=>(bound hx.1).2.1))
        rw [MeasureTheory.integral_const_mul,←intervalIntegral.integral_of_le (f:=fun x:ℝ=>x^(-(1/2):ℝ)) zero_le_one,integral_rpow (Or.inl (by norm_num:(-1:ℝ)< -(1/2:ℝ)))] at q
        norm_num at q;linarith
      simp only [Real.one_rpow,mul_one] at b
      simp only [v,I,Nat.cast_zero,zero_add,ite_true,Real.zero_rpow (by norm_num:-(7/6:ℝ)≠0),mul_zero,add_zero,intervalIntegral.integral_of_le zero_le_one]
      have small:δ≤4*δ^(1/3:ℝ):=by
        by_cases h:δ≤1
        · have a:=Real.self_le_rpow_of_le_one d0 h (by norm_num:(1/3:ℝ)≤1)
          linarith
        · have a:=Real.one_le_rpow (le_of_not_ge h) (by norm_num:0≤(1/3:ℝ))
          linarith
      exact (norm_sub_le ..).trans (by linarith only [b,cap,mul_le_mul_of_nonneg_left small b0])
    · let a:ℝ:=n
      have ap:0<a:=Nat.cast_pos.mpr np
      let D:=B*a^(-(3/2):ℝ)
      have dd:0≤D:=mul_nonneg b0 (Real.rpow_nonneg ap.le _)
      let L:=B*δ^(1/3:ℝ)*(2*a^(-(7/6):ℝ))
      have osc {x:ℝ} (hx:x∈Ioc a (a+1)):‖f (a+1)-f x‖≤L:=by
        have pos:=ap.trans hx.1
        have dr (u:ℝ) (hu:u∈Icc x (a+1)):‖deriv f u‖≤D:=(bound (pos.trans_le hu.1)).2.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ap (hx.1.le.trans hu.1) (by norm_num)) b0)
        have mv:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=x) (b:=a+1) (f':=deriv f) (fun u hu=>(bound (pos.trans_le hu.1)).1.hasDerivAt.hasDerivWithinAt) (fun u hu=>dr u ⟨hu.1,hu.2.le⟩) (a+1) ⟨hx.2,le_rfl⟩
        have q:‖f (a+1)-f x‖≤D:=mv.trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (show a+1-x≤1 by linarith only [hx.1]) dd)
        have point {z:ℝ} (az:a≤z):‖f z‖≤B*δ*a^(-(1/2):ℝ):=
          (bound (ap.trans_le az)).2.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ap az (by norm_num)) (by positivity))
        have p:‖f (a+1)-f x‖≤2*(B*δ*a^(-(1/2):ℝ)):=(norm_sub_le ..).trans
          ((add_le_add (point (by linarith)) (point hx.1.le)).trans_eq (by ring))
        have h:=min_pow ap (show 0≤δ by assumption)
        have bound' : ‖f (a+1)-f x‖≤(2*B)*min (δ*a^(-(1/2):ℝ)) (a^(-(3/2):ℝ)):=by
          rw [mul_min_of_nonneg _ _ (by positivity)]
          exact le_min (p.trans_eq (by ring)) (q.trans (by dsimp only [D];linarith only [mul_nonneg b0 (Real.rpow_nonneg ap.le (-(3/2):ℝ))]))
        exact bound'.trans ((mul_le_mul_of_nonneg_left h (by positivity:0≤2*B)).trans_eq (by dsimp only [L];ring))
      have e:(∫x in a..a+1,f (a+1)-f x)=f (a+1)-I n:=by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (ii n),intervalIntegral.integral_const]
        simp only [add_sub_cancel_left,one_smul];rfl
      have q:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=a+1) (f:=fun x=>f (a+1)-f x) (C:=L) (fun x hx=>osc (by simpa only [uIoc_of_le (by linarith:a≤a+1)] using hx))
      rw [e,add_sub_cancel_left,abs_one,mul_one] at q
      simpa only [v,ite_eq_right np.ne',zero_add,a,L] using q
  let A (n:ℕ):=Ioc (0:ℝ) (n:ℝ)
  have un:(⋃n:ℕ,A n)=Ioi 0:=by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,hx⟩;exact hx.1
    · intro hx;obtain ⟨n,hn⟩:=exists_nat_ge x;exact mem_iUnion.mpr ⟨n,hx,hn⟩
  have cv:=tendsto_setIntegral_of_monotone (f:=f) (s:=A) (fun _=>measurableSet_Ioc) (fun n m le=>Ioc_subset_Ioc_right (Nat.cast_le.mpr le)) (un.symm ▸ fi)
  rw [un] at cv
  apply le_of_tendsto ((fs.hasSum.tendsto_sum_nat.sub cv).norm)
  apply Filter.Eventually.of_forall;intro N
  have glue:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun n:ℕ=>(n:ℝ)) (n:=N) (fun n _=>by simpa only [Nat.cast_add,Nat.cast_one] using ii n)
  change ‖(∑n∈Finset.range N,f ((n:ℝ)+1))-(∫x in Ioc (0:ℝ) N,f x)‖≤_
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at glue
  rw [←intervalIntegral.integral_of_le (Nat.cast_nonneg N),←glue,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun n _=>step n)).trans
  rw [←Finset.mul_sum,show C*B*δ^(1/3:ℝ)=B*δ^(1/3:ℝ)*C by ring]
  exact mul_le_mul_of_nonneg_left (vs.sum_le_tsum _ (fun n _=>v0 n)) (by positivity)

theorem hurwitz_aspect_gain_scaled_interpolation : ∃C:ℝ,0≤C ∧ ∀{r B δ:ℝ},0<r→0≤B→0≤δ→δ≤4→∀f:ℝ→ℂ,
    IntegrableOn f (Ioi 0)→Summable (fun n:ℕ=>f (r*((n:ℝ)+1)))→
    (∀{x:ℝ},0<x→DifferentiableAt ℝ f x ∧ ‖f x‖≤B*δ*x^(-(1/2):ℝ) ∧ ‖deriv f x‖≤B*x^(-(3/2):ℝ))→
    ‖(∑'n:ℕ,f (r*((n:ℝ)+1)))-(∫x in Ioi (0:ℝ),f x)/(r:ℂ)‖≤C*B*r^(-(1/2):ℝ)*δ^(1/3:ℝ):=by
  obtain ⟨C,c0,Q⟩:=hurwitz_aspect_gain_interpolation
  refine ⟨C,c0,?_⟩
  intro r B δ rp b0 d0 d4 f fi fs H
  let g:=fun x:ℝ=>f (r*x)
  have gi:IntegrableOn g (Ioi 0):=(integrableOn_Ioi_comp_mul_left_iff f 0 rp).mpr (by simpa using fi)
  have area:(∫x in Ioi (0:ℝ),g x)=(∫x in Ioi (0:ℝ),f x)/(r:ℂ):=by
    dsimp only [g]
    rw [integral_comp_mul_left_Ioi _ _ rp,mul_zero,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [←area,mul_assoc C B]
  apply Q g (mul_nonneg b0 (Real.rpow_nonneg rp.le _)) d0 d4 gi fs
  intro x xp
  obtain ⟨fd,bd,bd'⟩:=H (mul_pos rp xp)
  have gd:HasDerivAt g (r • deriv f (r*x)) x:=by
    simpa only [g,Function.comp_def,mul_one] using fd.hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul r)
  refine ⟨gd.differentiableAt,bd.trans_eq ?_,?_⟩
  · rw [Real.mul_rpow rp.le xp.le];ring
  · rw [gd.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    apply (mul_le_mul_of_nonneg_left bd' rp.le).trans_eq
    rw [Real.mul_rpow rp.le xp.le,show -(1/2:ℝ)=1+ -(3/2:ℝ) by norm_num,Real.rpow_add rp,Real.rpow_one]
    ring

end YoungWu
end

-- AspectGainHolder
section
open Real MeasureTheory Set
namespace YoungWu

private noncomputable def half (r:ℕ) (s w z n:Bool) (R:ℝ):ℂ:=
  let f:=hurwitzHalfChord R s w z n
  (∑'m:ℕ,f ((r:ℝ)*((m:ℝ)+1)))-(∫x in Ioi 0,f x)/(r:ℂ)

private theorem split {r:ℕ} (hr:0<r) (s w z:Bool) {R:ℝ} (rp:0<R):
    hurwitzCenteredChordProgression r R s w z=half r s w z false R+half r s w z true R ∧
    ∀n:Bool,IntegrableOn (hurwitzHalfChord R s w z n) (Ioi 0) ∧
      Summable (fun m:ℕ=>hurwitzHalfChord R s w z n ((r:ℝ)*((m:ℝ)+1))):=by
  let F:=fun y:ℝ=>hurwitzRealBareChord R y s w z
  let u:=fun m:ℤ=>hurwitzBareChord R ((r:ℤ)*m) s w z
  have fi:Integrable F:=(hurwitz_complete_chord_area rp s w z).1
  obtain ⟨_,_,H⟩:=hurwitz_chord_progression_tail (lt_min rp (inv_pos.mpr rp))
  have us:Summable u:=(H (min_le_left ..) (min_le_right ..) hr s w z).1.of_norm
  have p:Summable (fun n:ℕ=>u ((n:ℤ)+1)):=us.comp_injective (i:=fun n:ℕ=>(n:ℤ)+1) (fun i j e=>by simpa using e)
  have m:Summable (fun n:ℕ=>u (-((n:ℤ)+1))):=us.comp_injective (i:=fun n:ℕ=>-((n:ℤ)+1)) (fun i j e=>by simpa using e)
  have pos (n:ℕ):u ((n:ℤ)+1)=F ((r:ℝ)*((n:ℝ)+1)):=by
    have nz:(r:ℤ)*((n:ℤ)+1)≠0:=by positivity
    simp only [u,hurwitzBareChord,ite_eq_right nz,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one,F,hurwitzRealBareChord]
  have neg (n:ℕ):u (-((n:ℤ)+1))=F (-((r:ℝ)*((n:ℝ)+1))):=by
    have nz:(r:ℤ)*(-((n:ℤ)+1))≠0:=mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity))
    simp only [u,hurwitzBareChord,ite_eq_right nz,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,mul_neg,F,hurwitzRealBareChord]
  rw [hurwitz_centered_chord_is_discrepancy rp]
  change (∑'n:ℤ,u n)-(∫y,F y)/(r:ℂ)=_ ∧ _
  rw [tsum_of_add_one_of_neg_add_one p m,show u 0=0 by simp [u,hurwitzBareChord],add_zero]
  simp_rw [pos] at p ⊢
  simp_rw [neg] at m ⊢
  refine ⟨?_,?_⟩
  · have j:(∫y in Ioi (0:ℝ),F (-y))=∫y in (Ioi 0)ᶜ,F y:=by rw [integral_comp_neg_Ioi,neg_zero,←compl_Ioi]
    rw [←integral_add_compl measurableSet_Ioi fi,←j,add_div,add_sub_add_comm]
    rfl
  · intro n
    cases n
    · exact ⟨fi.integrableOn,p⟩
    · exact ⟨fi.comp_neg.integrableOn,m⟩

theorem hurwitz_aspect_gain_holder :
    ∃C:ℝ,0≤C ∧ ∀{r:ℕ},0<r→∀s w t:Bool,∀{u x z:ℝ},|x-u|≤2→|z-u|≤2→
    ‖hurwitzCenteredChordProgression r (exp x) s w t-hurwitzCenteredChordProgression r (exp z) s w t‖≤
      C*exp (-|u|/4)*(r:ℝ)^(-(1/2):ℝ)*|x-z|^(1/3:ℝ):=by
  obtain ⟨A,a0,H⟩:=hurwitz_aspect_gain_half_oscillation
  obtain ⟨B,b0,D⟩:=hurwitz_signed_chord_derivative
  obtain ⟨C,c0,Q⟩:=hurwitz_aspect_gain_scaled_interpolation
  let M:=A+2*B*exp 1
  have m0:0≤M:=by dsimp only [M];positivity
  refine ⟨2*C*M,by positivity,?_⟩
  intro r hr s w t u x z hx hz
  have rr:=Nat.cast_pos (α:=ℝ).mpr hr
  have d4:|x-z|≤4:=by
    have a:=abs_sub_le x u z
    rw [abs_sub_comm u z] at a;linarith
  let U:=exp (-|u|/4)
  let W:=fun (n:Bool) (x:ℝ)=>hurwitzHalfChord (exp x) s w t n
  have h (n:Bool):‖half r s w t n (exp x)-half r s w t n (exp z)‖≤
      C*(M*U)*(r:ℝ)^(-(1/2):ℝ)*|x-z|^(1/3:ℝ):=by
    obtain ⟨ix,sx⟩:=(split hr s w t (exp_pos x)).2 n
    obtain ⟨iz,sz⟩:=(split hr s w t (exp_pos z)).2 n
    let f:=fun y=>W n x y-W n z y
    have d {v y:ℝ} (hv:|v-u|≤2) (yp:0<y):
        DifferentiableAt ℝ (W n v) y ∧ ‖deriv (W n v) y‖≤B*(exp 1*U)*y^(-(3/2):ℝ):=by
      have e:=D (exp_pos v) s w t n yp
      refine ⟨e.1,e.2.2.trans ?_⟩
      rw [hurwitzAspectGain,log_exp];gcongr;exact hurwitz_aspect_gain_local hv
    have bound {y:ℝ} (yp:0<y):DifferentiableAt ℝ f y ∧ ‖f y‖≤M*U*|x-z| *y^(-(1/2):ℝ) ∧
        ‖deriv f y‖≤M*U*y^(-(3/2):ℝ):=by
      have dx:=d hx yp;have dz:=d hz yp
      refine ⟨dx.1.fun_sub dz.1,?_,?_⟩
      · apply (H hx hz s w t n yp).trans
        rw [mul_right_comm _ _ |x-z|]
        dsimp only [M,U];gcongr;exact le_add_of_nonneg_right (by positivity)
      · rw [show deriv f y=deriv (W n x) y-deriv (W n z) y from (dx.1.hasDerivAt.fun_sub dz.1.hasDerivAt).deriv]
        apply (norm_sub_le ..).trans
        apply (add_le_add dx.2 dz.2).trans
        dsimp only [M,U]
        linarith only [mul_nonneg (mul_nonneg a0 (exp_pos (-|u|/4)).le) (Real.rpow_nonneg yp.le (-(3/2):ℝ))]
    have est:=Q rr (mul_nonneg m0 (show 0≤U from (exp_pos _).le)) (abs_nonneg (x-z)) d4 f (ix.sub iz) (sx.sub sz) (fun yp=>bound yp)
    dsimp only [f,W] at est
    rw [sx.tsum_sub sz,integral_sub ix iz,sub_div,sub_sub_sub_comm] at est
    exact est
  rw [(split hr s w t (exp_pos x)).1,(split hr s w t (exp_pos z)).1,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (h false) (h true)).trans_eq (by dsimp only [U];ring))

end YoungWu
end

-- AspectGainGrid
section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace YoungWu

structure HurwitzAspectRegular (A:ℝ) (f:ℝ→ℂ) : Prop where
  cap:∀x∈Set.Icc (1:ℝ) 2,‖f x‖≤A
  diff:∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,‖f x-f y‖≤A*|x-y|^(1/3:ℝ)

theorem HurwitzAspectRegular.cont {A:ℝ} {f:ℝ→ℂ} (h:HurwitzAspectRegular A f):
    ContinuousOn f (Set.Icc (1:ℝ) 2):=by
  intro y hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t:ContinuousAt (fun x:ℝ=>A*|x-y|^(1/3:ℝ)) y:=by fun_prop (disch:=norm_num)
  have v:Tendsto (fun x:ℝ=>A*|x-y|^(1/3:ℝ)) (𝓝[Set.Icc 1 2] y) (𝓝 0):=by
    simpa only [ContinuousWithinAt,sub_self,abs_zero,Real.zero_rpow (by norm_num:(1/3:ℝ)≠0),mul_zero] using
      t.continuousWithinAt (s:=Set.Icc 1 2) (f:=fun x:ℝ=>A*|x-y|^(1/3:ℝ))
  exact squeeze_zero' (.of_forall (fun x=>norm_nonneg _))
    (by filter_upwards [self_mem_nhdsWithin] with x hx;exact h.diff x hx y hy) v

theorem HurwitzAspectRegular.integrable {A:ℝ} {f:ℝ→ℂ} (h:HurwitzAspectRegular A f):
    IntervalIntegrable f volume 1 2:=h.cont.intervalIntegrable_of_Icc (by norm_num)

theorem HurwitzAspectRegular.integral_cap {A:ℝ} {f:ℝ→ℂ} (h:HurwitzAspectRegular A f):
    ‖∫x in (1:ℝ)..2,f x‖≤A:=by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) (fun x hx=>h.cap x ?_)).trans_eq
  · norm_num
  · rw [Set.uIoc_of_le (by norm_num:(1:ℝ)≤2)] at hx
    exact Set.Ioc_subset_Icc_self hx

noncomputable def hurwitzAspectGrid (K m:ℕ) (f:ℝ→ℂ):ℂ:=
  ((m:ℝ)/K) • ∑k∈(Ioc K (2*K)).filter (fun k=>m∣k),f ((k:ℝ)/K)

theorem hurwitz_aspect_grid_mass {K m:ℕ} (kp:0<K) (mp:0 < m):
    ((m:ℝ)/K)*(((Ioc K (2*K)).filter (fun k=>m∣k)).card:ℝ)≤2:=by
  have b:=hurwitz_divisor_window mp K (2*K) (fun _=>(1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc] at b
  rw [b,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr kp)]
  exact_mod_cast (show m*(2*K/m-K/m)≤2*K from (Nat.mul_le_mul_left m (Nat.sub_le ..)).trans (by rw [mul_comm];exact Nat.div_mul_le_self ..))

theorem hurwitz_aspect_grid_error {K m:ℕ} (kp:0<K) (mp:0 < m) {A:ℝ} (a0:0≤A)
    (f:ℝ→ℂ) (h:HurwitzAspectRegular A f):
    ‖hurwitzAspectGrid K m f-(∫x in (1:ℝ)..2,f x)‖≤6*A*((m:ℝ)/K)^(1/3:ℝ):=by
  let q:ℝ:=m/(K:ℝ)
  let a:=K/m;let b:=2*K/m
  let t:=fun i:ℕ=>q*i
  let g:=fun x:ℝ=>f (max x 1)
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have qp:0<q:=div_pos (Nat.cast_pos.mpr mp) kr
  have ab:a≤b:=Nat.div_le_div_right (by omega:K≤2*K)
  have mono:Monotone t:=fun _ _ e=>mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) qp.le
  have dist (i:ℕ):t (i+1)-t i=q:=by simp only [t,Nat.cast_add,Nat.cast_one];ring
  have cap (n:ℕ):t (n/m)≤(n:ℝ)/K ∧ (n:ℝ)/K<t (n/m)+q:=by
    dsimp only [t,q]
    rw [div_mul_eq_mul_div,←add_div,div_le_div_iff_of_pos_right kr,div_lt_div_iff_of_pos_right kr,mul_comm (m:ℝ)]
    exact_mod_cast (show n/m*m≤n ∧ n<n/m*m+m from ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add mp⟩)
  have lo:t a≤1 ∧ 1<t a+q:=by simpa only [div_self kr.ne'] using cap K
  have hi:t b≤2 ∧ 2<t b+q:=by
    have p:=cap (2*K)
    rw [show ((2*K:ℕ):ℝ)/(K:ℝ)=2 by push_cast;field_simp] at p;exact p
  have ta:0≤t a:=mul_nonneg qp.le (Nat.cast_nonneg _)
  have gc:ContinuousOn g (Set.Iic 2):=h.cont.comp ((continuous_id.max continuous_const).continuousOn)
    (fun x hx=>⟨le_max_right ..,max_le hx (by norm_num)⟩)
  have gi {x y:ℝ} (xy:x≤y) (y2:y≤2):IntervalIntegrable g volume x y:=
    (gc.mono (fun _ h=>h.2.trans y2:Set.Icc x y ⊆ Set.Iic 2)).intervalIntegrable_of_Icc xy
  have cost (x y:ℝ) (xy:x≤y) (y2:y≤2) (gap:y-x≤q) (x0:0≤x):
      ‖∫u in x..y,g u‖≤2*A*q^(1/3:ℝ):=by
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y) (f:=g) (C:=A)
      (fun u hu=>h.cap _ ⟨le_max_right ..,max_le (by rw [Set.uIoc_of_le xy] at hu;exact hu.2.trans y2) (by norm_num)⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr xy)] at v
    have e:y-x≤2*q^(1/3:ℝ):=by
      by_cases hq:q≤1
      · have p:=Real.self_le_rpow_of_le_one qp.le hq (by norm_num:(1/3:ℝ)≤1)
        linarith
      · have p:=Real.one_le_rpow (le_of_not_ge hq) (by norm_num:0≤(1/3:ℝ))
        linarith
    exact v.trans ((mul_le_mul_of_nonneg_left e a0).trans_eq (by ring))
  have I (i:ℕ) (hi':i∈Ico a b):IntervalIntegrable g volume (t i) (t (i+1)):=
    gi (mono (Nat.le_succ _)) ((mono (mem_Ico.mp hi').2).trans hi.1)
  have sample (i:ℕ) (hi':i∈Ico a b):1≤t (i+1):=by
    have d:=dist a
    exact (show 1≤t (a+1) by linarith only [lo.2,d]).trans (mono (Nat.add_le_add_right (mem_Ico.mp hi').1 _))
  have step {i:ℕ} (hi':i∈Ico a b):
      ‖q • f (t (i+1))-(∫x in t i..t (i+1),g x)‖≤A*q^(1/3:ℝ)*q:=by
    have order:=mono (Nat.le_succ i)
    have right:t (i+1)∈Set.Icc (1:ℝ) 2:=⟨sample _ hi',(mono (mem_Ico.mp hi').2).trans hi.1⟩
    have eq:=intervalIntegral.integral_const (a:=t i) (b:=t (i+1)) (f (t (i+1)))
    rw [dist] at eq
    rw [←eq,←intervalIntegral.integral_sub intervalIntegrable_const (I i hi')]
    have v:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=A*q^(1/3:ℝ))
      (a:=t i) (b:=t (i+1)) (f:=fun x=>f (t (i+1))-g x) (fun x hx=>by
        rw [Set.uIoc_of_le order] at hx
        have e:max x 1≤t (i+1):=max_le hx.2 right.1
        apply (h.diff _ right (max x 1) ⟨le_max_right ..,e.trans right.2⟩).trans
        apply mul_le_mul_of_nonneg_left _ a0
        apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
        rw [abs_of_nonneg (sub_nonneg.mpr e),←dist i]
        exact sub_le_sub_left (hx.1.le.trans (le_max_left ..)) _)
    simpa only [dist,abs_of_pos qp] using v
  have glue:=intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=t) ab (fun i m=>I i (mem_Ico.mpr m))
  have grid:hurwitzAspectGrid K m f=q • ∑i∈Ico a b,f (t (i+1)):=by
    rw [hurwitzAspectGrid,hurwitz_divisor_window mp]
    change q • (∑i∈Ioc a b,f (((m*i:ℕ):ℝ)/K))=_
    apply congrArg (q • ·);symm;apply sum_bij (fun i _=>i+1)
    · intro i h;obtain ⟨l,r⟩:=mem_Ico.mp h;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e;omega
    · intro k hk
      obtain ⟨l,r⟩:=mem_Ioc.mp hk
      cases k with
      | zero => exact (Nat.not_lt_zero _ l).elim
      | succ j => exact ⟨j,mem_Ico.mpr ⟨Nat.le_of_lt_succ l,r⟩,rfl⟩
    · intro i _;apply congrArg f;dsimp only [t,q];push_cast;ring
  have main:‖hurwitzAspectGrid K m f-(∫x in t a..t b,g x)‖≤2*A*q^(1/3:ℝ):=by
    rw [grid,←glue,smul_sum,←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun i mi=>step mi)).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ab]
    have len:((b:ℝ)-a)*q≤2:=by rw [sub_mul,mul_comm _ q,mul_comm (a:ℝ) q];exact (sub_le_self _ ta).trans hi.1
    exact (show ((b:ℝ)-a)*(A*q^(1/3:ℝ)*q)=((b:ℝ)-a)*q*(A*q^(1/3:ℝ)) by ring).le.trans
      ((mul_le_mul_of_nonneg_right len (by positivity)).trans_eq (by ring))
  have e:(∫x in (1:ℝ)..2,f x)=(∫x in t a..t b,g x)+(∫x in t b..2,g x)-(∫x in t a..1,g x):=by
    rw [intervalIntegral.integral_add_adjacent_intervals (gi (mono ab) hi.1) (gi hi.1 le_rfl),
      intervalIntegral.integral_interval_sub_left (gi (lo.1.trans (by norm_num)) le_rfl) (gi lo.1 (by norm_num))]
    apply intervalIntegral.integral_congr;intro x hx
    rw [Set.uIcc_of_le (by norm_num:(1:ℝ)≤2)] at hx;dsimp only [g];rw [max_eq_left hx.1]
  rw [e,show ∀w x y z:ℂ,w-(x+y-z)=(w-x+z)-y from fun _ _ _ _=>by abel]
  have l:=cost (t a) 1 lo.1 (by norm_num) (by linarith only [lo.2]) ta
  have r:=cost (t b) 2 hi.1 le_rfl (by linarith only [hi.2]) (ta.trans (mono ab))
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add main l)) r).trans_eq (by ring))

end YoungWu
end

-- AspectGainSieve
section
open Finset
namespace YoungWu

noncomputable def hurwitzAspectMu (d:ℕ):ℂ:=ArithmeticFunction.moebius d

theorem hurwitz_aspect_mu_bound (d:ℕ):‖hurwitzAspectMu d‖≤1:=by
  rw [hurwitzAspectMu,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)

private theorem masked_divisors {N k:ℕ} (kp:0<k) (kn:k≤N):
    (Ioc 0 N).filter (fun d=>d∣k)=k.divisors:=by
  ext d
  simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
  exact ⟨fun h=>⟨h.2,kp.ne'⟩,fun h=>⟨⟨Nat.pos_of_dvd_of_pos h.1 kp,(Nat.le_of_dvd kp h.1).trans kn⟩,h.1⟩⟩

private theorem mobius_mask {N k:ℕ} (kp:0<k) (kn:k≤N):
    (∑d∈Ioc 0 N,if d∣k then hurwitzAspectMu d else 0)=if k=1 then 1 else 0:=by
  rw [←sum_filter,masked_divisors kp kn]
  have h:=DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ)) k
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,ArithmeticFunction.intCoe_apply,hurwitzAspectMu] using h

private theorem common_mask {N k g:ℕ} (kp:0<k) (kn:k≤N) (gp:0<g):
    (∑c∈Ioc 0 N,if g*c∣k then hurwitzAspectMu c else 0)=if g=k then 1 else 0:=by
  by_cases h:g∣k
  · simp_rw [←Nat.dvd_div_iff_mul_dvd h]
    have p:=Nat.div_pos (Nat.le_of_dvd kp h) gp
    rw [mobius_mask p ((Nat.div_le_self _ _).trans kn)]
    have eq:k/g=1 ↔ g=k:=by
      constructor
      · intro e;simpa only [e,one_mul] using Nat.div_mul_cancel h
      · rintro rfl;exact Nat.div_self gp
    simp only [eq]
  · rw [ite_eq_right (show g≠k from fun eq=>h (eq ▸ dvd_refl _))]
    exact sum_eq_zero (fun c _=>ite_eq_right (fun e=>h ((dvd_mul_right g c).trans e)))

private theorem two_mask {N k l d e g:ℕ} (kp:0<k) (kn:k≤N) (dp:d∣k) (ep:e∣l) (gp:0<g):
    (∑c∈Ioc 0 N,if d*g*c∣k ∧ e*g*c∣l then hurwitzAspectMu c else 0)=
      if g=(k/d).gcd (l/e) then 1 else 0:=by
  have pp:=Nat.div_pos (Nat.le_of_dvd kp dp) (Nat.pos_of_dvd_of_pos dp kp)
  have qp:=Nat.gcd_pos_of_pos_left (l/e) pp
  have le:=((Nat.gcd_le_left (l/e) pp).trans (Nat.div_le_self k d)).trans kn
  rw [←common_mask qp le gp]
  simp only [Nat.mul_assoc,Nat.dvd_gcd_iff,Nat.dvd_div_iff_mul_dvd dp,Nat.dvd_div_iff_mul_dvd ep]

private theorem weighted_common {N k l:ℕ} (kp:0<k) (lp:0<l) (kn:k*l≤N)
    (d e:ℕ) (F:ℕ→ℂ):
    (∑g∈Ioc 0 N,∑c∈Ioc 0 N,if d*e*g≤N ∧ d*g*c∣k ∧ e*g*c∣l then F g*hurwitzAspectMu c else 0)=
      if d∣k ∧ e∣l then F ((k/d).gcd (l/e)) else 0:=by
  by_cases h:d∣k ∧ e∣l
  · rw [ite_eq_left h]
    let G:ℕ:=(k/d).gcd (l/e)
    have kk:k≤N:=(Nat.le_mul_of_pos_right k lp).trans kn
    have pp:=Nat.div_pos (Nat.le_of_dvd kp h.1) (Nat.pos_of_dvd_of_pos h.1 kp)
    have gp:0<G:=Nat.gcd_pos_of_pos_left _ pp
    have upper:G≤N:=((Nat.gcd_le_left (l/e) pp).trans (Nat.div_le_self k d)).trans kk
    have r:d*e*G≤N:=by
      have dg:d*G∣k:=(Nat.dvd_div_iff_mul_dvd h.1).mp (Nat.gcd_dvd_left ..)
      rw [Nat.mul_right_comm]
      exact (Nat.mul_le_mul (Nat.le_of_dvd kp dg) (Nat.le_of_dvd lp h.2)).trans kn
    have inner (g:ℕ) (hg:g∈Ioc 0 N):
        (∑c∈Ioc 0 N,if d*e*g≤N ∧ d*g*c∣k ∧ e*g*c∣l then F g*hurwitzAspectMu c else 0)=
        if g=G then F g else 0:=by
      by_cases w:d*e*g≤N
      · simp only [w,true_and,←mul_ite_zero,←mul_sum]
        rw [two_mask kp kk h.1 h.2 (mem_Ioc.mp hg).1]
        simp only [mul_ite,mul_one,mul_zero,G]
      · have ne:g≠G:=fun eq=>w (eq ▸ r)
        simp only [w,false_and,ite_false,ne,sum_const_zero]
    rw [sum_congr rfl inner]
    rw [sum_ite_eq',ite_eq_left (mem_Ioc.mpr ⟨gp,upper⟩:G∈Ioc 0 N)]
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun g _=>sum_eq_zero (fun c _=>ite_eq_right (fun u=>h
      ⟨(dvd_mul_of_dvd_left (dvd_mul_right d g) c).trans u.2.1,
       (dvd_mul_of_dvd_left (dvd_mul_right e g) c).trans u.2.2⟩)))

noncomputable def hurwitzAspectTerm (w z:Bool) (N k l d e g c:ℕ):ℂ:=
  if d*e*g≤N ∧ d*g*c∣k ∧ e*g*c∣l then
    (((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
      hurwitzCenteredChordProgression (d*e*g) ((l:ℝ)/k) (w.xor z) w z))*hurwitzAspectMu c
  else 0

theorem hurwitz_aspect_gain_sieve {N k l:ℕ} (kp:0<k) (lp:0<l) (kn:k*l≤N) (w z:Bool):
    hurwitzFixedPairConstant k l w z=
      ∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectTerm w z N k l d e g c:=by
  let F:=fun (d e g:ℕ)=>(((k:ℂ)*l)⁻¹*(hurwitzAspectMu d*hurwitzAspectMu e*g*
    hurwitzCenteredChordProgression (d*e*g) ((l:ℝ)/k) (w.xor z) w z))
  rw [hurwitz_fixed_pair_progressions kp lp,mul_sum,
    ←masked_divisors kp ((Nat.le_mul_of_pos_right k lp).trans kn),
    ←masked_divisors lp ((Nat.le_mul_of_pos_left l kp).trans kn),sum_filter]
  apply sum_congr rfl;intro d _
  rw [mul_sum,sum_filter]
  have eq (e:ℕ):(∑g∈Ioc 0 N,∑c∈Ioc 0 N,hurwitzAspectTerm w z N k l d e g c)=
      if d∣k ∧ e∣l then F d e ((k/d).gcd (l/e)) else 0:=weighted_common kp lp kn d e (F d e)
  simp_rw [eq]
  by_cases h:d∣k
  · simp only [h,true_and,ite_true];rfl
  · simp only [h,false_and,ite_false,sum_const_zero]

end YoungWu
end

-- AspectGainCollapse
section
open Real Finset Filter
open scoped Topology
namespace YoungWu


private theorem collapse (N:ℕ) (e:ℕ) (ep:0<e) (en:e≤N) (F:ℕ→ℂ):
    (∑d∈Ioc 0 N,∑g∈Ioc 0 N,if d*e*g≤N then hurwitzAspectMu d*F (d*e*g) else 0)=F e:=by
  let U:=fun n:ℕ=>if n*e≤N then F (n*e) else 0
  have row (d:ℕ) (hd:d∈Ioc 0 N):
      (∑g∈Ioc 0 N,if d*e*g≤N then hurwitzAspectMu d*F (d*e*g) else 0)=
        ∑n∈Ioc 0 N,if d∣n then hurwitzAspectMu d*U n else 0:=by
    have dp:0<d:=(mem_Ioc.mp hd).1
    conv_rhs => rw [←sum_filter,hurwitz_divisor_window dp,Nat.zero_div]
    have sub:Ioc 0 (N/d)⊆Ioc 0 N:=Ioc_subset_Ioc_right (Nat.div_le_self ..)
    rw [←sum_subset sub (f:=fun g:ℕ=>if d*e*g≤N then hurwitzAspectMu d*F (d*e*g) else 0) (by
      intro g hg hn
      have h:d*g*e>N:=lt_of_not_ge (fun bad=>hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hg).1,
        (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm];exact (Nat.le_mul_of_pos_right _ ep).trans bad)⟩))
      rw [Nat.mul_right_comm,ite_eq_right h.not_ge])]
    exact sum_congr rfl (fun g _=>by simp only [U,Nat.mul_right_comm d e g,mul_ite,mul_zero])
  rw [sum_congr rfl row,sum_comm]
  have col (n:ℕ) (hn:n∈Ioc 0 N):
      (∑d∈Ioc 0 N,if d∣n then hurwitzAspectMu d*U n else 0)=if n=1 then U n else 0:=by
    have p:=mem_Ioc.mp hn
    rw [←sum_filter,←sum_mul,sum_filter,mobius_mask p.1 p.2]
    simp only [ite_mul,one_mul,zero_mul]
  rw [sum_congr rfl col,sum_ite_eq',ite_eq_left (show 1∈Ioc 0 N from mem_Ioc.mpr ⟨by decide,ep.trans_le en⟩)]
  simp only [U,one_mul,ite_eq_left en]

noncomputable def hurwitzAspectCoeff (d e g c:ℕ):ℂ:=
  hurwitzAspectMu d*hurwitzAspectMu e*hurwitzAspectMu c/((d*e*g:ℕ):ℂ)/(c:ℂ)^2

noncomputable def hurwitzAspectMeanPrefix (N:ℕ) (F:ℕ→ℂ):ℂ:=
  (∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2)*
  (∑r∈Ioc 0 N,hurwitzAspectMu r/(r:ℂ)*F r)

theorem hurwitz_aspect_gain_collapse (N:ℕ) (F:ℕ→ℂ):
    (∑d∈Ioc 0 N,∑e∈Ioc 0 N,∑g∈Ioc 0 N,∑c∈Ioc 0 N,
      if d*e*g≤N then hurwitzAspectCoeff d e g c*F (d*e*g) else 0)=hurwitzAspectMeanPrefix N F:=by
  let b:=∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2
  let G:=fun (e r:ℕ)=>b*(hurwitzAspectMu e/(r:ℂ)*F r)
  rw [hurwitzAspectMeanPrefix,mul_sum,sum_comm (s:=Ioc 0 N) (t:=Ioc 0 N)]
  apply sum_congr rfl
  intro e he
  have h:=collapse N e (mem_Ioc.mp he).1 (mem_Ioc.mp he).2 (G e)
  change _=G e e
  rw [←h]
  apply sum_congr rfl;intro d _;apply sum_congr rfl;intro g _
  by_cases m:d*e*g≤N
  · simp only [ite_eq_left m,G,b,sum_mul,mul_sum]
    apply sum_congr rfl;intro c _;unfold hurwitzAspectCoeff;ring
  · simp only [ite_eq_right m,sum_const_zero]

theorem hurwitz_aspect_gain_densities :
    Tendsto (fun N:ℕ=>∑c∈Ioc 0 N,hurwitzAspectMu c/(c:ℂ)^2) atTop (𝓝 (((6/π^2:ℝ):ℂ))):=by
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hurwitz_moebius_density.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  apply h.congr;intro N
  have e:range (N+1)=insert 0 (Ioc 0 N):=by ext;simp
  dsimp only [Function.comp_def]
  rw [e,sum_insert (by simp)]
  simp only [hurwitzAspectMu,Nat.cast_zero,zero_pow (by decide:2≠0),div_zero,zero_add]
  push_cast
  rfl

end YoungWu
end
