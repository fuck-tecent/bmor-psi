import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
import Mathlib.Data.Nat.PrimeFin
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

-- ShortBandPartition
section
open Finset Real Filter
open scoped Classical ComplexConjugate Topology
namespace YoungWu

noncomputable def hurwitzShortBand (I : Finset ℕ) (n : ℕ) :=
  (I×ˢI).filter (fun q=>q.1≤q.2+n ∧ q.2≤q.1+n)

theorem hurwitz_short_band_sum {M : Type*} [AddCommMonoid M] (I : Finset ℕ) (n : ℕ) (f : ℕ×ℕ→M) :
    (∑q∈hurwitzShortBand I n,f q)=
    (∑d∈range (n+1),∑j∈I.filter (fun j=>j+d∈I),f (j,j+d))+
    (∑d∈range n,∑j∈I.filter (fun j=>j+(d+1)∈I),f (j+(d+1),j)) := by
  let X:=((range (n+1))×ˢI).filter (fun w=>w.2+w.1∈I)
  let Y:=(range n×ˢI).filter (fun w=>w.2+(w.1+1)∈I)
  let x (w:ℕ×ℕ):=(w.2,w.2+w.1)
  let y (w:ℕ×ℕ):=(w.2+(w.1+1),w.2)
  have ix:Function.Injective x:=by rintro ⟨d,j⟩ ⟨e,k⟩ h;obtain ⟨a,b⟩:=Prod.mk.inj h;dsimp at a b;congr 1;omega
  have iy:Function.Injective y:=by rintro ⟨d,j⟩ ⟨e,k⟩ h;obtain ⟨a,b⟩:=Prod.mk.inj h;dsimp at a b;congr 1;omega
  have dis:Disjoint (X.image x) (Y.image y):=by
    apply disjoint_left.mpr
    rintro q h g
    obtain ⟨⟨d,j⟩,_,e⟩:=mem_image.mp h
    obtain ⟨⟨a,k⟩,_,b⟩:=mem_image.mp g
    obtain ⟨s,t⟩:=Prod.mk.inj (e.trans b.symm)
    dsimp at s t;omega
  have eq:hurwitzShortBand I n=X.image x∪Y.image y:=by
    ext q
    constructor
    · intro h
      obtain ⟨pair,a,b⟩:=mem_filter.mp h
      obtain ⟨i,j⟩:=mem_product.mp pair
      by_cases le:q.1≤q.2
      · apply mem_union_left;apply mem_image.mpr;refine ⟨(q.2-q.1,q.1),?_,?_⟩
        · apply mem_filter.mpr;exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),i⟩,by simpa only [Nat.add_sub_cancel' le] using j⟩
        · exact Prod.ext rfl (by dsimp only [x];omega)
      · apply mem_union_right;apply mem_image.mpr;refine ⟨(q.1-q.2-1,q.2),?_,?_⟩
        · apply mem_filter.mpr;refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),j⟩,?_⟩
          change q.2+(q.1-q.2-1+1)∈I
          rwa [show q.2+(q.1-q.2-1+1)=q.1 by omega]
        · exact Prod.ext (by dsimp only [y];omega) rfl
    · intro h
      rcases mem_union.mp h with left|right
      · obtain ⟨⟨d,j⟩,m,rfl⟩:=mem_image.mp left
        obtain ⟨b,up⟩:=mem_filter.mp m;obtain ⟨d0,j0⟩:=mem_product.mp b
        have dn:=mem_range.mp d0
        exact mem_filter.mpr ⟨mem_product.mpr ⟨j0,up⟩,by dsimp [x];omega,by dsimp [x];omega⟩
      · obtain ⟨⟨d,j⟩,m,rfl⟩:=mem_image.mp right
        obtain ⟨b,up⟩:=mem_filter.mp m;obtain ⟨d0,j0⟩:=mem_product.mp b
        have dn:=mem_range.mp d0
        exact mem_filter.mpr ⟨mem_product.mpr ⟨up,j0⟩,by dsimp [y];omega,by dsimp [y];omega⟩
  rw [eq,sum_union dis,sum_image ix.injOn,sum_image iy.injOn]
  dsimp only [X,Y,x,y]
  simp only [sum_filter,sum_product]

end YoungWu
end

-- InteriorPhysicalIdentity
section
open Real Finset
open scoped Classical
namespace YoungWu

private theorem angular_mem {p : ℕ} [Fact p.Prime] {δ:ℝ} (dp:0≤δ) (j:ℕ) :
    j∈hurwitzAngularInterior p δ ↔ (p:ℝ)^δ≤(2:ℝ)^j ∧ (2:ℝ)^j≤(p:ℝ)^(1/2-δ) := by
  have p1 : (1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  simp only [hurwitzAngularInterior,mem_filter,mem_range,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · exact And.right
  · intro h
    have hi:=h.2.trans (show (p:ℝ)^(1/2-δ)≤p by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le p1 (show 1/2-δ≤1 by linarith))
    exact ⟨Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by exact_mod_cast hi)),h⟩

theorem hurwitz_interior_physical_identity (p:ℕ) [Fact p.Prime] (D:ℝ) {δ:ℝ} (dp:0≤δ) (n:ℕ) :
    let U:=hurwitzInteriorLevels p (D+log 2) δ
    hurwitzRadialPartPairs p D (hurwitzNearbyShortLevels U n) .central .central=
      hurwitzPhysicalShortSectors p (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) (hurwitzShortBand (hurwitzAngularInterior p δ) n) := by
  intro U;ext z
  constructor
  · intro m
    obtain ⟨f,c₁,c₂⟩:=mem_filter.mp m
    obtain ⟨forward,near⟩:=mem_filter.mp f
    obtain ⟨pair,ga,gb⟩:=mem_filter.mp near
    obtain ⟨a,b⟩:=mem_product.mp pair
    have ia:=(angular_mem dp _).mpr (mem_filter.mp a).2
    have ib:=(angular_mem dp _).mpr (mem_filter.mp b).2
    exact mem_filter.mpr ⟨forward,mem_filter.mpr ⟨mem_product.mpr ⟨ia,ib⟩,ga,gb⟩,mem_Ioc.mpr c₁,mem_Ioc.mpr c₂⟩
  · intro m
    obtain ⟨fw,band,x,y⟩:=mem_filter.mp m
    obtain ⟨l,r⟩:=mem_product.mp fw
    obtain ⟨pair,ga,gb⟩:=mem_filter.mp band
    obtain ⟨a,b⟩:=mem_product.mp pair
    have get {v:ℕ×ℕ} (h:v∈hurwitzForwardRays p) (iv:(hurwitzOrientedLevel v).2∈hurwitzAngularInterior p δ)
        (c:v.1∈Ioc (hurwitzRadialCut p (hurwitzOrientedLevel v) (exp (-D))) (hurwitzRadialCut p (hurwitzOrientedLevel v) (2*exp D))) :
        hurwitzOrientedLevel v∈U:=
      mem_filter.mpr ⟨hurwitz_central_ray_log_annulus (mem_filter.mpr ⟨h,rfl⟩) (mem_Ioc.mp c).1 (mem_Ioc.mp c).2,(angular_mem dp _).mp iv⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨fw,mem_filter.mpr ⟨mem_product.mpr ⟨get l a x,get r b y⟩,ga,gb⟩⟩,mem_Ioc.mp x,mem_Ioc.mp y⟩

end YoungWu
end

-- FiniteBandLimit
section
open Finset Real Filter
open scoped Classical ComplexConjugate Topology
namespace YoungWu

noncomputable def hurwitzFiniteBandMass (p n:ℕ) (δ α β γ η:ℝ) (s t:Bool) : ℂ :=
  ∑q∈hurwitzShortBand (hurwitzAngularInterior p δ) n,hurwitzFiniteOwnWindow p (2^q.1) (2^q.2) α β γ η s t

noncomputable def hurwitzBandContinuousMass (n:ℕ) (α β γ η:ℝ) (s t:Bool) : ℂ :=
  (∑d∈range (n+1),hurwitzOwnWindowMain ((2^d:ℕ):ℝ)⁻¹ α β γ η (s.xor t) s t)+
  (∑d∈range n,conj (hurwitzOwnWindowMain ((2^(d+1):ℕ):ℝ)⁻¹ γ η α β (t.xor s) t s))

private theorem positive_band (d : ℕ) {δ α β γ η : ℝ} (dp : 0 < δ) (du : δ ≤ 1/4)
    (ap : 0 < α) (ab : α < β) (gp : 0 < γ) (ge : γ < η) (s t : Bool) :
    let ρ:=((2^d:ℕ):ℝ)⁻¹
    Tendsto (fun p : ℕ=>(∑j∈hurwitzTwoShortInterior p δ d,hurwitzFiniteOwnWindow p (2^j) (2^(j+d)) α β γ η s t)/(log (p:ℝ):ℂ))
    (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
    (𝓝 ((((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzOwnWindowMain ρ α β γ η (s.xor t) s t)) := by
  intro ρ
  have rp : 0 < ρ:=inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos d))
  have lim:=hurwitz_finite_missing_linear_limit d dp du (div_pos ap rp) (div_lt_div_of_pos_right ab rp)
    (mul_pos rp gp) (mul_lt_mul_of_pos_left ge rp) s t
  rw [hurwitz_own_window_main rp] at lim
  apply lim.congr;intro p
  apply congrArg (fun q:ℂ=>q/(log (p:ℝ):ℂ))
  apply sum_congr rfl;intro j _
  have id : ((2^j:ℕ):ℝ)/(2^(j+d):ℕ)=ρ := by
    rw [pow_add];push_cast;dsimp only [ρ];push_cast;field_simp
  rw [hurwitz_finite_own_window_box (Nat.two_pow_pos _) (Nat.two_pow_pos _),id]

theorem hurwitz_finite_band_limit (n : ℕ) {δ α β γ η : ℝ} (dp : 0 < δ) (du : δ ≤ 1/4)
    (ap : 0 < α) (ab : α < β) (gp : 0 < γ) (ge : γ < η) (s t : Bool) :
    Tendsto (fun p : ℕ=>hurwitzFiniteBandMass p n δ α β γ η s t/(log (p:ℝ):ℂ))
    (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
    (𝓝 ((((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzBandContinuousMass n α β γ η s t)) := by
  let c:ℂ:=((1/2-2*δ)/log 2:ℝ)
  let pos (p d:ℕ):=(∑j∈hurwitzTwoShortInterior p δ d,hurwitzFiniteOwnWindow p (2^j) (2^(j+d)) α β γ η s t)/(log (p:ℝ):ℂ)
  let neg (p d:ℕ):=(∑j∈hurwitzTwoShortInterior p δ (d+1),hurwitzFiniteOwnWindow p (2^(j+(d+1))) (2^j) α β γ η s t)/(log (p:ℝ):ℂ)
  let F (d:ℕ):=hurwitzOwnWindowMain ((2^d:ℕ):ℝ)⁻¹ α β γ η (s.xor t) s t
  let G (d:ℕ):=conj (hurwitzOwnWindowMain ((2^(d+1):ℕ):ℝ)⁻¹ γ η α β (t.xor s) t s)
  let L:=atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have hp (d:ℕ):Tendsto (fun p=>pos p d) L (𝓝 (c*F d)):=positive_band d dp du ap ab gp ge s t
  have hn (d:ℕ):Tendsto (fun p=>neg p d) L (𝓝 (c*G d)):=by
    have g:=Complex.continuous_conj.continuousAt.tendsto.comp (positive_band (d+1) dp du gp ge ap ab t s)
    simp only [Function.comp_def,map_div₀,map_mul,map_sum,Complex.conj_ofReal] at g
    apply g.congr;intro p
    unfold neg;congr 1;apply sum_congr rfl;intro j _;exact (hurwitz_finite_own_window_swap ..).symm
  have tot:=(tendsto_finsetSum (range (n+1)) (fun d _=>hp d)).add (tendsto_finsetSum (range n) (fun d _=>hn d))
  simp only [←mul_sum,←mul_add] at tot
  apply tot.congr;intro p
  unfold hurwitzFiniteBandMass
  rw [hurwitz_short_band_sum,add_div]
  simp only [pos,neg,hurwitzTwoShortInterior,sum_div]
end YoungWu
end

-- RemoveAngularEnds
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_selected_square_difference (p : ℕ) [Fact p.Prime] {S U : Finset (ℕ×ℕ)} (h : U⊆S)
    (s t : Bool) (W : HurwitzSignedRay→ℂ) :
    let D:=fun M N=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzSelectedRays p M ×ˢ hurwitzSelectedRays p N) s t W
    D S S-D U U=D (S\U) S+D U (S\U) := by
  intro D
  dsimp only [D]
  simp_rw [hurwitz_distinct_selected_sum]
  let f (a b : ℕ×ℕ):=hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRayCell p a×ˢhurwitzForwardRayCell p b) s t W
  have outer:=(sum_sdiff h : (∑a∈S\U,∑b∈S,f a b)+(∑a∈U,∑b∈S,f a b)=∑a∈S,∑b∈S,f a b)
  have inner : (∑a∈U,∑b∈S\U,f a b)+(∑a∈U,∑b∈U,f a b)=∑a∈U,∑b∈S,f a b := by
    rw [←sum_add_distrib];exact sum_congr rfl (fun a _=>sum_sdiff h)
  change (∑a∈S,∑b∈S,f a b)-(∑a∈U,∑b∈U,f a b)=_
  rw [←outer,←inner];abel

theorem hurwitz_remove_angular_ends {r D : ℝ} (rp : 0<r) {B : ℕ} (width : D≤r*(2:ℝ)^B) :
    ∃ C : ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] {δ:ℝ},0≤δ → ∀ {S U : Finset (ℕ×ℕ)},
    HurwitzInAnnulus p r D S → U⊆S → (∀ a∈S\U,HurwitzPowerEdge p δ a) → ∀ s t : Bool,
    let F:=fun M=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzSelectedRays p M ×ˢ hurwitzSelectedRays p M) s t (hurwitzSignedRayWeight p (p^2))
    ‖F S-F U‖≤C*sqrt (1+δ*log p)*sqrt (1+log p) := by
  obtain ⟨A,a0,E⟩:=hurwitz_finite_distinct_edge rp width
  refine ⟨2*A,by positivity,?_⟩
  intro p _ δ d0 S U hs sub edge s t F
  have ann {V : Finset (ℕ×ℕ)} (v : V⊆S) : HurwitzInAnnulus p r D V:=
    ⟨v.trans hs.1,fun a ha=>hs.2 a (v ha)⟩
  have x:=E p d0 (ann sdiff_subset) hs edge s t
  have y:=E p d0 (ann sdiff_subset) (ann sub) edge t s
  dsimp only [F];rw [hurwitz_selected_square_difference p sub]
  apply (norm_add_le ..).trans
  dsimp only
  rw [hurwitz_distinct_physical_swap p (hurwitzSelectedRays p U) (hurwitzSelectedRays p (S\U)),Complex.norm_conj]
  exact (add_le_add x y).trans_eq (by ring)

end YoungWu
end

-- GlobalForwardApproximation
section
open Finset Real Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzTrueForwardMass (p:ℕ) (s t:Bool) : ℂ :=
  if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRays p×ˢhurwitzForwardRays p) s t (hurwitzSignedRayWeight p (p^2))
  else 0

theorem hurwitz_global_forward_approximation :
    ∃ C : ℝ,0≤C ∧ ∀ {D:ℝ},0≤D → ∃ E : ℝ,0≤E ∧ ∀ {δ:ℝ},0≤δ →
    ∀ (n:ℕ) (p:ℕ) [Fact p.Prime],(n:ℝ)*log 2≤2*δ*log (p:ℝ)-(D+log 2) → ∀ s t:Bool,
    ‖hurwitzTrueForwardMass p s t-hurwitzFiniteBandMass p n δ (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t‖≤
      C*((exp (-D/32)+exp (-((n:ℝ)*log 2)/32))*(1+log (p:ℝ))+1)+E*sqrt (1+δ*log p)*sqrt (1+log p) := by
  obtain ⟨A,a0,outer⟩:=hurwitz_annular_selection_tail (J:=0) le_rfl
  obtain ⟨B,b0,radial⟩:=hurwitz_physical_radial_tail (J:=0) le_rfl
  obtain ⟨G,g0,angular⟩:=hurwitz_distant_short_bands (J:=0) le_rfl
  refine ⟨A+B+G,by positivity,?_⟩
  intro D dp
  let R:=D+log 2
  let r:=exp (-R);let hi:=exp R
  have r0:0<r:=exp_pos _
  obtain ⟨k,hk⟩:=exists_nat_ge (hi/r)
  have kk:(k:ℝ)≤(2:ℝ)^k:=by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have width : hi≤r*(2:ℝ)^k:=((div_le_iff₀ r0).mp (hk.trans kk)).trans_eq (mul_comm ..)
  obtain ⟨E,e0,ends⟩:=hurwitz_remove_angular_ends r0 width
  refine ⟨E,e0,?_⟩;intro δ δ0 n p _ separated s t
  let S:=hurwitzLogAnnulus p R
  let U:=hurwitzInteriorLevels p R δ
  let A₀:=hurwitzSelectedRays p S;let U₀:=hurwitzSelectedRays p U
  let W:=hurwitzSignedRayWeight p (p^2)
  let F (T : Finset HurwitzRayLevelPair):=hurwitzDistinctPhysicalDiscrepancy p T s t W
  let aside:=F (A₀×ˢA₀);let inside:=F (U₀×ˢU₀)
  let crop:=F (hurwitzRadialPartPairs p D (U×ˢU) .central .central)
  let near:=F (hurwitzRadialPartPairs p D (hurwitzNearbyShortLevels U n) .central .central)
  let M:=hurwitzTrueForwardMass p s t
  let price (x:ℝ):=exp (-x/32)*(1+log (p:ℝ))+1
  have p1:(1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  have w0 : 0≤1+log (p:ℝ):=by linarith only [log_nonneg p1]
  have e : exp (-R/32)≤exp (-D/32):=exp_le_exp.mpr (by dsimp [R];linarith only [log_nonneg (by norm_num : (1:ℝ)≤2)])
  have o:‖M-aside‖≤A*price D:=by
    have h:=outer p R s t
    simp only [neg_zero,rpow_zero] at h
    dsimp only [M,hurwitzTrueForwardMass];rw [dite_eq_left (Fact.out:p.Prime)]
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right e w0) le_rfl) a0)
  have sub:U⊆S:=filter_subset ..
  have ed : ‖aside-inside‖≤E*sqrt (1+δ*log p)*sqrt (1+log p):=
    ends p δ0 (hurwitz_log_annulus p R) sub (fun _ h=>hurwitz_log_annulus_interior_edge h) s t
  have us : U⊆hurwitzLevelSupport p:=sub.trans (filter_subset ..)
  have ra : ‖inside-crop‖≤B*price D:=by
    have h:=radial p dp (U×ˢU) (product_subset_product us us) s t
    simp only [neg_zero,rpow_zero,hurwitz_selected_level_product] at h
    exact h
  have an : ‖crop-near‖≤G*price ((n:ℝ)*log 2):=by
    have h:=angular p D R δ n separated s t
    simpa only [neg_zero,rpow_zero] using h
  have id:near=hurwitzFiniteBandMass p n δ (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t:=by
    dsimp only [near,F,U,W,R]
    rw [hurwitz_interior_physical_identity p D δ0 n,hurwitz_physical_short_sectors_sum]
    rfl
  rw [←id]
  change ‖M-near‖≤_
  have q:=((norm_sub_le_norm_sub_add_norm_sub M aside inside).trans (add_le_add o ed))
  have v:=(norm_sub_le_norm_sub_add_norm_sub M inside crop).trans (add_le_add q ra)
  apply (norm_sub_le_norm_sub_add_norm_sub M crop near).trans ((add_le_add v an).trans ?_)
  dsimp only [price]
  nlinarith only [mul_nonneg g0 (mul_nonneg (exp_nonneg (-D/32)) w0),
    mul_nonneg (add_nonneg a0 b0) (mul_nonneg (exp_nonneg (-((n:ℝ)*log 2)/32)) w0)]
end YoungWu
end

-- ForwardNormalizedPrice
section
open Real Filter
open scoped Topology
namespace YoungWu

abbrev hurwitzPrimeConductorFilter : Filter ℕ := atTop ⊓ Filter.principal {p : ℕ | p.Prime}

private theorem price_identity (C E c : ℝ) {l δ:ℝ} (lp:0<l) :
    (C*(c*(1+l)+1)+E*sqrt (1+δ*l)*sqrt (1+l))/l =
    C*(c*(l⁻¹+1)+l⁻¹)+E*sqrt (l⁻¹+δ)*sqrt (l⁻¹+1) := by
  have s (a:ℝ) : sqrt (1+a*l)=sqrt l*sqrt (l⁻¹+a):=by
    rw [←sqrt_mul lp.le];congr 1;field_simp
  have s1 : sqrt (1+l)=sqrt l*sqrt (l⁻¹+1):=by simpa only [one_mul] using s 1
  rw [s δ,s1]
  have eq : E*(sqrt l*sqrt (l⁻¹+δ))*(sqrt l*sqrt (l⁻¹+1))=l*(E*sqrt (l⁻¹+δ)*sqrt (l⁻¹+1)):=by
    calc
      _ = (sqrt l*sqrt l)*(E*sqrt (l⁻¹+δ)*sqrt (l⁻¹+1)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt lp.le]
  rw [eq];field_simp

private theorem price_limit (C E c δ:ℝ) :
    Tendsto (fun p:ℕ=>
      let u:=(log (p:ℝ))⁻¹
      C*(c*(u+1)+u)+E*sqrt (u+δ)*sqrt (u+1))
      atTop (𝓝 (C*c+E*sqrt δ)) := by
  have inv:=tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have cont:Continuous (fun u:ℝ=>C*(c*(u+1)+u)+E*sqrt (u+δ)*sqrt (u+1)):=by fun_prop
  simpa only [Function.comp_def,zero_add,add_zero,mul_one,sqrt_one] using cont.continuousAt.tendsto.comp inv

theorem hurwitz_forward_normalized_price :
    ∃ C:ℝ,0≤C ∧ ∀ {D:ℝ},0≤D → ∃ E:ℝ,0≤E ∧ ∀ {δ:ℝ},0<δ → δ≤1/4 → ∀ n:ℕ,∀ s t:Bool,∀ {η:ℝ},0<η →
    ∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,
    ‖hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)-
      (((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzBandContinuousMass n (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t‖
    < C*(exp (-D/32)+exp (-((n:ℝ)*log 2)/32))+E*sqrt δ+η := by
  obtain ⟨C,c0,F⟩:=hurwitz_global_forward_approximation
  refine ⟨C,c0,?_⟩;intro D d0
  obtain ⟨E,e0,Ea⟩:=F d0
  refine ⟨E,e0,?_⟩;intro δ dp du n s t η ep
  let c:=exp (-D/32)+exp (-((n:ℝ)*log 2)/32)
  let β:=2*exp D
  have ab:exp (-D)<β:=(exp_le_exp.mpr (by linarith only [d0])).trans_lt (by dsimp only [β];linarith only [exp_pos D])
  let B (p:ℕ):=hurwitzFiniteBandMass p n δ (exp (-D)) β (exp (-D)) β s t/(log (p:ℝ):ℂ)
  let M:=(((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzBandContinuousMass n (exp (-D)) β (exp (-D)) β s t
  have band:Tendsto B hurwitzPrimeConductorFilter (𝓝 M):=hurwitz_finite_band_limit n dp du (exp_pos _) ab (exp_pos _) ab s t
  have near:= (Metric.tendsto_nhds.mp band) (η/2) (half_pos ep)
  have prime:∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,p.Prime:=(eventually_principal.mpr (fun _ h=>h)).filter_mono inf_le_right
  have g:=((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((((n:ℝ)*log 2)+(D+log 2))/(2*δ)))
  have ap: C*c+E*sqrt δ<C*c+E*sqrt δ+η/2:=lt_add_of_pos_right _ (half_pos ep)
  have hprice:=(price_limit C E c δ).eventually_lt_const ap
  filter_upwards [prime,near,(g.and hprice).filter_mono (show hurwitzPrimeConductorFilter≤atTop from inf_le_left)] with p hp b hg
  let _ : Fact p.Prime:=⟨hp⟩
  have pl:=log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have sep:(n:ℝ)*log 2≤2*δ*log (p:ℝ)-(D+log 2):=by
    have ge:((n:ℝ)*log 2+(D+log 2))/(2*δ)≤log (p:ℝ):=hg.1
    linarith only [(div_le_iff₀ (by positivity : (0:ℝ)<2*δ)).mp ge]
  have phys:=Ea dp.le n p sep s t
  have scaled:‖hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)-B p‖<C*c+E*sqrt δ+η/2:=by
    dsimp only [B];rw [←sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pl]
    apply (div_le_div_of_nonneg_right phys pl.le).trans_lt
    rw [price_identity C E _ pl]
    exact hg.2
  change ‖hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)-M‖<C*c+E*sqrt δ+η
  rw [dist_eq_norm] at b
  exact (norm_sub_le_norm_sub_add_norm_sub _ (B p) M).trans_lt (by linarith only [scaled,b])
end YoungWu
end

-- ForwardSlopeExists
section
open Finset Real Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_prime_conductor_neBot : NeBot hurwitzPrimeConductorFilter :=
  frequently_iff_neBot.mp (frequently_atTop.mpr (fun a=>Nat.exists_infinite_primes a))

theorem hurwitz_angle_decay :
    Tendsto (fun n:ℕ=>exp (-((n:ℝ)*log 2)/32)) atTop (𝓝 0) := by
  have p:0<log 2/32:=div_pos (log_pos (by norm_num)) (by norm_num)
  have h:= (tendsto_mul_const_atTop_of_pos p).mpr (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g:=tendsto_exp_neg_atTop_nhds_zero.comp h
  apply g.congr;intro n;dsimp;congr 1;ring

theorem hurwitz_small_angular_edge {E ε:ℝ} (e0:0≤E) (ep:0<ε) :
    ∃ δ:ℝ,0<δ ∧ δ≤1/4 ∧ E*sqrt δ<ε := by
  let r:=ε/(2*(E+1))
  have rp:0<r:=by dsimp [r];positivity
  let δ:=min (1/4:ℝ) (r^2)
  have dp:0<δ:=lt_min (by norm_num) (sq_pos_of_pos rp)
  have small : sqrt δ≤r:=(sqrt_le_sqrt (min_le_right ..)).trans_eq (sqrt_sq rp.le)
  have g:E*r<ε:= by
    dsimp only [r]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity : (0:ℝ)<2*(E+1))).mpr (by nlinarith only [ep,mul_nonneg e0 ep.le])
  exact ⟨δ,dp,min_le_left ..,(mul_le_mul_of_nonneg_left small e0).trans_lt g⟩

theorem hurwitz_true_forward_slope_exists (s t:Bool) :
    ∃ b:ℂ,Tendsto (fun p:ℕ=>hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)) hurwitzPrimeConductorFilter (𝓝 b) := by
  let _ : NeBot hurwitzPrimeConductorFilter:=hurwitz_prime_conductor_neBot
  let F:=fun p:ℕ=>hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε ep
  obtain ⟨C,c0,H⟩:=hurwitz_forward_normalized_price
  let u:=ε/8
  have up:0<u:=by dsimp [u];positivity
  let b:=fun n:ℕ=>exp (-((n:ℝ)*log 2)/32)
  have van:=hurwitz_angle_decay.const_mul (2*C)
  rw [mul_zero] at van
  obtain ⟨n,hn⟩:=(van.eventually_lt_const up).exists
  let D:ℝ:=(n:ℝ)*log 2
  have d0:0≤D:=mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  obtain ⟨E,e0,G⟩:=H d0
  obtain ⟨δ,dp,du,hδ⟩:=hurwitz_small_angular_edge e0 up
  let c:=(((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzBandContinuousMass n (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t
  have near:=G dp du n s t up
  have bound:∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,dist (F p) c<ε/2:=by
    filter_upwards [near] with p h
    rw [dist_eq_norm]
    change ‖F p-c‖<C*(b n+b n)+E*sqrt δ+u at h
    change (2*C)*b n<u at hn
    dsimp only [u] at hn h hδ
    linarith only [ep,h,hn,hδ]
  refine ⟨Metric.ball c (ε/2),bound,?_⟩
  intro x hx y hy
  exact (dist_triangle_right x y c).trans_lt (by linarith only [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy])

noncomputable def hurwitzTrueForwardSlope (s t:Bool) : ℂ := Classical.choose (hurwitz_true_forward_slope_exists s t)

theorem hurwitz_true_forward_slope (s t:Bool) :
    Tendsto (fun p:ℕ=>hurwitzTrueForwardMass p s t/(log (p:ℝ):ℂ)) hurwitzPrimeConductorFilter (𝓝 (hurwitzTrueForwardSlope s t)) :=
  Classical.choose_spec (hurwitz_true_forward_slope_exists s t)
end YoungWu
end

-- ForwardInfiniteBands
section
open Real Finset Filter
open scoped Classical ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_forward_slope_radial_angular_bound :
    ∃ C:ℝ,0≤C ∧ ∀ {D:ℝ},0≤D → ∀ n:ℕ,∀ s t:Bool,
    ‖hurwitzTrueForwardSlope s t-((1/(2*log 2):ℝ):ℂ)*hurwitzBandContinuousMass n (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t‖
      ≤ C*(exp (-D/32)+exp (-((n:ℝ)*log 2)/32)) := by
  let _ : NeBot hurwitzPrimeConductorFilter:=hurwitz_prime_conductor_neBot
  obtain ⟨C,c0,F⟩:=hurwitz_forward_normalized_price
  refine ⟨C,c0,?_⟩;intro D dp n s t
  obtain ⟨E,e0,A⟩:=F dp
  let M:=hurwitzBandContinuousMass n (exp (-D)) (2*exp D) (exp (-D)) (2*exp D) s t
  let q:=C*(exp (-D/32)+exp (-((n:ℝ)*log 2)/32))
  let b:=hurwitzTrueForwardSlope s t
  let f (δ:ℝ):=‖b-(((1/2-2*δ)/log 2:ℝ):ℂ)*M‖
  have bound {δ:ℝ} (pos:0<δ) (small:δ≤1/4) : f δ≤q+E*sqrt δ:=by
    apply le_of_forall_pos_le_add;intro η ep
    exact le_of_tendsto ((hurwitz_true_forward_slope s t).sub_const _).norm ((A pos small n s t ep).mono (fun _ h=>h.le))
  let L:Filter ℝ:=𝓝[>] 0
  have x:∀ᶠ δ:ℝ in L,0<δ:=self_mem_nhdsWithin
  have y:∀ᶠ δ:ℝ in L,δ<(1/4:ℝ):=(gt_mem_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds
  have h:∀ᶠ δ:ℝ in L,f δ≤q+E*sqrt δ:=by filter_upwards [x,y] with δ p c;exact bound p c.le
  have cfun (v m:ℂ): Continuous (fun δ:ℝ=>‖v-(((1/2-2*δ)/log 2:ℝ):ℂ)*m‖):=by fun_prop
  have fc:Continuous f:=cfun b M
  have gc:Continuous (fun δ:ℝ=>q+E*sqrt δ):=continuous_const.add (continuous_const.mul continuous_sqrt)
  have lim:=le_of_tendsto_of_tendsto (fc.continuousAt.tendsto.mono_left (show L≤𝓝 0 from nhdsWithin_le_nhds))
    (gc.continuousAt.tendsto.mono_left (show L≤𝓝 0 from nhdsWithin_le_nhds)) h
  have eq : (1/2:ℝ)/log 2=1/(2*log 2):=by ring
  simpa only [f,mul_zero,sub_zero,eq,sqrt_zero,add_zero] using lim

noncomputable def hurwitzInfiniteBandMass (n:ℕ) (s t:Bool) : ℂ :=
  (∑d∈range (n+1),hurwitzOwnInfiniteMain ((2^d:ℕ):ℝ)⁻¹ (s.xor t) s t)+
  (∑d∈range n,conj (hurwitzOwnInfiniteMain ((2^(d+1):ℕ):ℝ)⁻¹ (t.xor s) t s))

theorem hurwitz_band_radial_limit (n:ℕ) (s t:Bool) :
    Tendsto (fun k:ℕ=>let a:=((k:ℝ)+1)⁻¹;let b:=2*((k:ℝ)+1)
      hurwitzBandContinuousMass n a b a b s t) atTop (𝓝 (hurwitzInfiniteBandMass n s t)) := by
  let g (d:ℕ):ℝ:=((2^d:ℕ):ℝ)⁻¹
  have pos (d:ℕ):0<g d:=by dsimp [g];positivity
  have plus:=tendsto_finsetSum (range (n+1)) (fun d _=>hurwitz_own_radial_limit (pos d) (s.xor t) s t)
  have minus:=tendsto_finsetSum (range n) (fun d _=>Complex.continuous_conj.continuousAt.tendsto.comp (hurwitz_own_radial_limit (pos (d+1)) (t.xor s) t s))
  exact plus.add minus

theorem hurwitz_forward_slope_infinite_band :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,∀ s t:Bool,
    ‖hurwitzTrueForwardSlope s t-((1/(2*log 2):ℝ):ℂ)*hurwitzInfiniteBandMass n s t‖≤C*exp (-((n:ℝ)*log 2)/32) := by
  obtain ⟨C,c0,H⟩:=hurwitz_forward_slope_radial_angular_bound
  refine ⟨C,c0,?_⟩;intro n s t
  let u (k:ℕ):ℝ:=k+1
  have pos(k:ℕ):0<u k:=by dsimp [u];positivity
  have big:Tendsto u atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  let D(k:ℕ):=log (u k)
  have d0(k:ℕ):0≤D k:=log_nonneg (by dsimp only [u];linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have largeD:Tendsto D atTop atTop:=tendsto_log_atTop.comp big
  have van:=tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_mul_const_atTop_of_pos (by norm_num : (0:ℝ)<1/32)).mpr largeD)
  have tend:Tendsto (fun k=>exp (-D k/32)) atTop (𝓝 0):=by apply van.congr;intro k;dsimp;congr 1;ring
  have near (k:ℕ):=H (d0 k) n s t
  have ev(k:ℕ):exp (D k)=u k:=exp_log (pos k)
  simp only [exp_neg,ev] at near
  have lim:=(tend.add_const (exp (-((n:ℝ)*log 2)/32))).const_mul C
  rw [zero_add] at lim
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ((hurwitz_band_radial_limit n s t).const_mul _)).norm) lim (.of_forall near)

theorem hurwitz_infinite_bands_recover_forward (s t:Bool) :
    Tendsto (fun n:ℕ=>((1/(2*log 2):ℝ):ℂ)*hurwitzInfiniteBandMass n s t) atTop (𝓝 (hurwitzTrueForwardSlope s t)) := by
  obtain ⟨C,c0,H⟩:=hurwitz_forward_slope_infinite_band
  have lim:=hurwitz_angle_decay.const_mul C
  rw [mul_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) (.of_forall (fun n=> (norm_sub_rev ..).le.trans (H n s t))) lim
end YoungWu
end

-- RatioWindowDerivative
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu

set_option maxHeartbeats 1000000 in
noncomputable def hurwitzAspectWindowLayer (d s t:Bool) (χ:ℝ→ℂ) (y:ℝ) : ℂ :=
  ∫ v:ℝ×ℝ,χ v.2*((y:ℂ)*hurwitzChordRadialPair d s t y v.1 v.2) ∂hurwitzRatioMeasure d

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_window_layer (d s t:Bool) :
    ∃B:ℝ,0≤B ∧ ∀(χ:ℝ→ℂ),Measurable χ→(∀R:ℝ,0<R→‖χ R‖≤1)→∀{y:ℝ},0<y→
      HasDerivAt (hurwitzAspectWindowLayer d s t χ)
        (∫v:ℝ×ℝ,χ v.2*hurwitzChordRadialDerivative d s t y v.1 v.2 ∂hurwitzRatioMeasure d) y ∧
      ‖hurwitzAspectWindowLayer d s t χ y‖≤B*y^(-(1/2):ℝ) ∧
      ‖(y:ℂ)*deriv (hurwitzAspectWindowLayer d s t χ) y‖≤B*y^(-(1/2):ℝ) :=by
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  let μ:=hurwitzRatioMeasure d
  let E:=hurwitzRatioEnvelope d
  have ei:Integrable E μ:=hurwitz_ratio_envelope_integrable d
  have ae:=hurwitz_ratio_measure_ae d
  let B:=C*∫v:ℝ×ℝ,E v ∂μ
  have e0:0≤∫v:ℝ×ℝ,E v ∂μ:=integral_nonneg_of_ae (ae.mono fun _ hv=>hurwitz_ratio_envelope_nonneg d hv.1 hv.2)
  refine ⟨B,mul_nonneg c0 e0,fun χ hm hb {y} yp=>?_⟩
  let P (y:ℝ) (v:ℝ×ℝ):=χ v.2*hurwitzChordRadialPair d s t y v.1 v.2
  let Q (y:ℝ) (v:ℝ×ℝ):=χ v.2*hurwitzChordRadialDerivative d s t y v.1 v.2
  let F (y:ℝ) (v:ℝ×ℝ):=χ v.2*((y:ℂ)*hurwitzChordRadialPair d s t y v.1 v.2)
  have m:=hurwitz_ratio_kernels_measurable d s t
  have cm (w:ℝ):Measurable (fun v:ℝ×ℝ=>(w,v)):=measurable_const.prodMk measurable_id
  have vm:Measurable (fun v:ℝ×ℝ=>χ v.2):=hm.comp measurable_snd
  have mP (w:ℝ):Measurable (P w):=by have m':=m.1.comp (cm w);exact vm.mul m'
  have mQ (w:ℝ):Measurable (Q w):=by have m':=m.2.comp (cm w);exact vm.mul m'
  have fe (w:ℝ) (v:ℝ×ℝ): F w v=(w:ℂ)*P w v:=by dsimp only [F,P];ring
  have mF (w:ℝ):Measurable (F w):=by simp_rw [funext (fe w)];exact measurable_const.mul (mP w)
  have bd {w:ℝ} (wp:0<w) {v:ℝ×ℝ} (a:v.1∈hurwitzUnitChordDomain d) (r:0<v.2) :
      ‖P w v‖≤(C*w^(-(3/2):ℝ))*E v ∧ ‖Q w v‖≤(C*w^(-(3/2):ℝ))*E v :=by
    have e:=H d s t wp a r
    constructor
    · dsimp only [P];rw [norm_mul];exact ((mul_le_of_le_one_left (norm_nonneg _) (hb _ r)).trans e.1).trans_eq (by dsimp only [E,hurwitzRatioEnvelope];ring)
    · dsimp only [Q];rw [norm_mul];exact ((mul_le_of_le_one_left (norm_nonneg _) (hb _ r)).trans e.2).trans_eq (by dsimp only [E,hurwitzRatioEnvelope];ring)
  have pi:Integrable (P y) μ:=(ei.const_mul (C*y^(-(3/2):ℝ))).mono' (mP _).aestronglyMeasurable (ae.mono fun _ h=>(bd yp h.1 h.2).1)
  have fi:Integrable (F y) μ:=by rw [funext (fe y)];exact pi.const_mul _
  let I:=Ioi (y/2)
  have iv:I∈𝓝 y:=Ioi_mem_nhds (by linarith)
  have d:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=Q) (μ:=μ) iv (.of_forall (fun w=>(mF w).aestronglyMeasurable))
    fi (mQ _).aestronglyMeasurable
    (bound:=fun v=>(C*(y/2)^(-(3/2):ℝ))*E v) (ae.mono (fun v hv w (hw:y/2<w)=>by
      apply (bd ((half_pos yp).trans hw) hv.1 hv.2).2.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos yp) hw.le (by norm_num)) c0)
        (hurwitz_ratio_envelope_nonneg _ hv.1 hv.2)))
    (ei.const_mul _) (ae.mono (fun v hv w (hw:y/2<w)=>(hurwitz_ratio_physical_derivative d s t ((half_pos yp).trans hw) hv.1 hv.2).const_mul (χ v.2)))
  have est (G:ℝ×ℝ→ℂ) (hl:∀ᵐ v ∂μ,‖G v‖≤(C*y^(-(3/2):ℝ))*E v) : y*‖∫v,G v ∂μ‖≤B*y^(-(1/2):ℝ):=by
    have h:=norm_integral_le_of_norm_le (ei.const_mul (C*y^(-(3/2):ℝ))) hl
    rw [MeasureTheory.integral_const_mul] at h
    apply (mul_le_mul_of_nonneg_left h yp.le).trans_eq
    have k:y*y^(-(3/2):ℝ)=y^(-(1/2):ℝ):=by rw [show -(1/2:ℝ)=1+ -(3/2:ℝ) by norm_num,Real.rpow_add yp,Real.rpow_one]
    dsimp only [B];linear_combination C*(∫v,E v ∂μ)*k
  refine ⟨d.2,?_,?_⟩
  · change ‖∫v,F y v ∂μ‖≤_;rw [funext (fe y),MeasureTheory.integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
    exact est _ (ae.mono fun _ h=>(bd yp h.1 h.2).1)
  · change ‖(y:ℂ)*deriv (fun w=>∫v,F w v ∂μ) y‖≤_
    rw [d.2.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp]
    exact est _ (ae.mono fun _ h=>(bd yp h.1 h.2).2)

end YoungWu
end

-- AspectHaarContinuum
section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace YoungWu
open private chord_domain from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

set_option maxHeartbeats 1000000 in
private noncomputable def kernel (d s t:Bool) (y a R:ℝ):=(hurwitzTotientDiscrepancy y:ℂ)*hurwitzChordRadialDerivative d s t y a R

set_option maxHeartbeats 1000000 in
private theorem kernel_integrable (d s t:Bool) :
    Integrable (fun v:ℝ×(ℝ×ℝ)=>kernel d s t v.1 v.2.1 v.2.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (hurwitzRatioMeasure d)) :=by
  simpa only [one_mul,kernel] using hurwitz_ratio_discrepancy_integrable d s t (fun _=>1) measurable_const (fun _ _=>by simp)

private theorem slice_integral_swap {R:ℝ} (rp:0<R) (D S : ℝ → ℂ)
    (F : ℝ → ℝ → ℂ) (A : Set ℝ)
    (i : Integrable (fun v : ℝ × ℝ => D v.1 * F v.1 v.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict A)))
    (val : ∀ y : ℝ, 0 < y → S y = (R:ℂ) * ∫ a in A, F y a) :
    R⁻¹ • (-(∫ y in Ioi (0:ℝ), D y * S y)) =
      -(∫ a in A, ∫ y in Ioi (0:ℝ), D y * F y a) := by
  have h (y : ℝ) (hy : 0 < y) :
      D y * S y = (R:ℂ) * (∫ a in A, D y * F y a) := by
    rw [val y hy, MeasureTheory.integral_const_mul]
    exact mul_left_comm _ _ _
  rw [setIntegral_congr_fun (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi) (fun y hy => h y hy),
    MeasureTheory.integral_const_mul, integral_integral_swap i, Complex.real_smul,
    Complex.ofReal_inv, mul_neg, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr rp.ne')]

private theorem full_integral_swap (A : Set ℝ) (m : MeasurableSet A)
    (P : ℝ × ℝ → ℂ) (c : ℂ) (G : ℝ → ℝ → ℂ)
    (i : Integrable P ((volume.restrict A).prod (volume.restrict (Ioi (0:ℝ)))))
    (val : ∀ a r : ℝ, P (a,r) = G a r) :
    (∫ v : ℝ × ℝ, (1:ℂ) * (c * P v)
      ∂((volume.restrict A).prod (volume.restrict (Ioi (0:ℝ))))) =
      c * ∫ a in A, ∫ r in Ioi (0:ℝ), G a r := by
  simp only [one_mul]
  rw [MeasureTheory.integral_const_mul, integral_prod _ i]
  apply congrArg (fun z : ℂ => c*z)
  apply setIntegral_congr_fun m
  intro a _
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  exact val a r

set_option maxHeartbeats 750000 in
private theorem slice_kernel (d s t:Bool) {R:ℝ} (rp:0<R) :
    R⁻¹ • hurwitzAspectDensity d s t R=
      -(∫a in hurwitzUnitChordDomain d,∫y in Ioi (0:ℝ),kernel d s t y a R) :=by
  have qi:=hurwitz_ratio_kernels_measurable d s t
  let μ:=volume.restrict (hurwitzUnitChordDomain d)
  let ν:=volume.restrict (Ioi (0:ℝ))
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  have coord : Measurable (fun u : ℝ × ℝ => (u.1, (u.2, R))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have disc : Measurable (fun u : ℝ × ℝ => (hurwitzTotientDiscrepancy u.1 : ℂ)) :=
    Complex.measurable_ofReal.comp (hurwitz_totient_discrepancy_measurable.comp measurable_fst)
  have me : Measurable (fun u:ℝ×ℝ=>kernel d s t u.1 u.2 R) := by
    have inner := qi.2.comp coord
    exact disc.mul inner
  let h (y:ℝ):=|hurwitzTotientDiscrepancy y| *y^(-(3/2):ℝ)
  have raw:=(hurwitz_totient_discrepancy_mellin (z:=1/2) (by norm_num) (by norm_num)).1.norm
  have hi:Integrable h ν:=by
    apply IntegrableOn.congr_fun raw _ measurableSet_Ioi
    intro y (yp:0<y);dsimp only [h];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos yp];norm_num
  have i:Integrable (fun u:ℝ×ℝ=>kernel d s t u.1 u.2 R) (ν.prod μ):=by
    apply ((hi.mul_prod (hurwitz_chord_envelope_integrable d)).mul_const (C*hurwitzRatioDecay R)).mono' me.aestronglyMeasurable ?_
    have ae:∀ᵐ u:ℝ×ℝ ∂ν.prod μ,0<u.1 ∧ u.2∈hurwitzUnitChordDomain d:=by
      dsimp only [ν,μ];rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod (chord_domain d))
    filter_upwards [ae] with u hu
    dsimp only [kernel,h];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (H d s t hu.1 hu.2 rp).2 (abs_nonneg _)).trans_eq (by ring)
  obtain ⟨_,_,der⟩:=hurwitz_aspect_slice_derivative d s t rp
  exact slice_integral_swap rp (fun y => (hurwitzTotientDiscrepancy y : ℂ))
    (deriv (hurwitzAspectSlice d s t R)) (fun y a => hurwitzChordRadialDerivative d s t y a R)
    (hurwitzUnitChordDomain d) i (fun y hy => (der hy).1.deriv)

set_option maxHeartbeats 750000 in
private theorem full_slice {d s t:Bool} {y:ℝ} (yp:0<y) :
    hurwitzAspectWindowLayer d s t (fun _=>1) y=hurwitzAngularLayer d s t y :=by
  obtain ⟨C,c0,H⟩:=hurwitz_ratio_physical_bounds
  let μ:=hurwitzRatioMeasure d
  let P (v:ℝ×ℝ):=hurwitzChordRadialPair d s t y v.1 v.2
  have coord : Measurable (fun v : ℝ × ℝ => (y, v)) :=
    measurable_const.prodMk measurable_id
  have m : Measurable P := by
    have inner := (hurwitz_ratio_kernels_measurable d s t).1.comp coord
    exact inner
  have pi:Integrable P μ:=by
    apply ((hurwitz_ratio_envelope_integrable d).const_mul (C*y^(-(3/2):ℝ))).mono' m.aestronglyMeasurable ?_
    exact (hurwitz_ratio_measure_ae d).mono fun v h=>(H d s t yp h.1 h.2).1.trans_eq (by dsimp only [hurwitzRatioEnvelope];ring)
  rw [hurwitz_layer_ratio_integral d s t yp]
  refine full_integral_swap (hurwitzUnitChordDomain d) (chord_domain d) P (y:ℂ)
    (fun a r => hurwitzNormalizedSignedProfile s (y*a/r)*
      hurwitzNormalizedSignedProfile t (y*(if d then 1+a else 1-a)*r)/(r:ℂ)) pi ?_
  intro a R
  change hurwitzNormalizedSignedProfile s (y*(a/R))*
    hurwitzNormalizedSignedProfile t (y*((if d then 1+a else 1-a)*R))/(R:ℂ) = _
  rw [← mul_div_assoc, ← mul_assoc y (if d then 1+a else 1-a) R]

set_option maxHeartbeats 1000000 in
theorem hurwitz_aspect_haar_continuum (d s t:Bool) :
    IntegrableOn (fun R:ℝ=>R⁻¹ • hurwitzAspectDensity d s t R) (Ioi 0) ∧
    (∫R in Ioi (0:ℝ),R⁻¹ • hurwitzAspectDensity d s t R)=hurwitzAngularContinuum d s t :=by
  let μ:=hurwitzRatioMeasure d
  let _ : SFinite μ:=by dsimp only [μ,hurwitzRatioMeasure];infer_instance
  let ν:=volume.restrict (Ioi (0:ℝ))
  let T (v:ℝ×(ℝ×ℝ)):=kernel d s t v.1 v.2.1 v.2.2
  let J (v:ℝ×ℝ):=∫y,kernel d s t y v.1 v.2 ∂ν
  have i:Integrable T (ν.prod μ):=kernel_integrable d s t
  have j:Integrable J μ:=i.integral_prod_right
  have l:=j.integral_prod_right.neg
  refine ⟨IntegrableOn.congr_fun l (fun R h=>(slice_kernel d s t h).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun R h=>slice_kernel d s t h),integral_neg]
  have re:(∫R in Ioi (0:ℝ),∫a in hurwitzUnitChordDomain d,∫y in Ioi (0:ℝ),kernel d s t y a R)=
      ∫y in Ioi (0:ℝ),∫v:ℝ×ℝ,kernel d s t y v.1 v.2 ∂μ:=by
    calc
      _=∫v,J v ∂μ:=(integral_prod_symm _ j).symm
      _=∫v,T v ∂ν.prod μ:=(integral_prod_symm _ i).symm
      _=_:=integral_prod _ i
  rw [re,hurwitzAngularContinuum]
  apply congrArg Neg.neg
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y (yp:0<y)
  obtain ⟨_,_,w⟩:=hurwitz_aspect_window_layer d s t
  have der:=(w (fun _=>1) measurable_const (fun _ _=>by simp) yp).1
  have eq:hurwitzAngularLayer d s t=ᶠ[𝓝 y] hurwitzAspectWindowLayer d s t (fun _=>1):=
    (eventually_gt_nhds yp).mono fun _ hp=>(full_slice hp).symm
  dsimp only;rw [eq.deriv_eq,der.deriv]
  dsimp only [kernel];simp only [one_mul,MeasureTheory.integral_const_mul];rfl

end YoungWu
end

-- ComputedForwardSlope
section
open Real MeasureTheory Filter Finset Set
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzForwardContinuum (s t:Bool) : ℂ :=
  if s.xor t then hurwitzAngularContinuum false s t else
    hurwitzAngularContinuum true s t+hurwitzAngularContinuum true t s

private theorem forward_Haar (s t:Bool) :
    let F:=hurwitzSignedAspectDensity (s.xor t) s t
    IntegrableOn (fun R:ℝ=>R⁻¹ • F R) (Ioi 0) ∧
    (∫R in Ioi (0:ℝ),R⁻¹ • F R)=hurwitzForwardContinuum s t:=by
  intro F
  by_cases h:s.xor t=true
  · simpa only [F,hurwitzSignedAspectDensity,hurwitzForwardContinuum,h,ite_true] using hurwitz_aspect_haar_continuum false s t
  · have f:=hurwitz_aspect_haar_continuum true s t
    have g:=hurwitz_aspect_haar_continuum true t s
    have gi:=hurwitz_haar_density_inv _ g.1
    simp only [F,hurwitzSignedAspectDensity,hurwitzForwardContinuum,h,Bool.false_eq_true,ite_false,smul_add]
    exact ⟨f.1.add gi.1,by rw [integral_add f.1 gi.1,gi.2,f.2,g.2]⟩

private theorem exact_bands (n:ℕ) (s t:Bool) :
    let F:=hurwitzSignedAspectDensity (s.xor t) s t
    hurwitzInfiniteBandMass n s t=((6/π^2:ℝ):ℂ)*
      ((∑d∈range (n+1),hurwitzHaarAspectCell ((2:ℝ)^d) F)+
      (∑d∈range n,hurwitzHaarAspectCell ((2:ℝ)^(d+1)) (fun R=>F R⁻¹))) :=by
  intro F
  let Z:ℂ:=((6/π^2:ℝ):ℂ)
  have cell (i:ℕ) (a b:Bool):hurwitzOwnInfiniteMain ((2^i:ℕ):ℝ)⁻¹ (a.xor b) a b=
      Z*hurwitzHaarAspectCell ((2:ℝ)^i) (hurwitzSignedAspectDensity (a.xor b) a b):=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,inv_inv] using
      hurwitz_own_infinite_cell (inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos i))) (a.xor b) a b
  have realZ:conj Z=Z:=Complex.conj_ofReal _
  unfold hurwitzInfiniteBandMass
  rw [mul_add,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun d _=>cell d s t
  · apply sum_congr rfl;intro d _
    rw [cell,map_mul,realZ,Bool.xor_comm t s,hurwitz_haar_cell_conj (by positivity)]

theorem hurwitz_computed_forward_slope (s t:Bool) :
    hurwitzTrueForwardSlope s t=(((6/π^2)/2:ℝ):ℂ)*hurwitzForwardContinuum s t :=by
  let F:=hurwitzSignedAspectDensity (s.xor t) s t
  obtain ⟨hi,eq⟩:=forward_Haar s t
  have H:=hurwitz_angular_gap_join F hi
  rw [show (∫R in Ioi (0:ℝ),R⁻¹ • F R)=hurwitzForwardContinuum s t from eq] at H
  let Z:ℂ:=((6/π^2:ℝ):ℂ)
  let a:ℂ:=((1/(2*log 2):ℝ):ℂ)
  have lim: Tendsto (fun n:ℕ=>a*hurwitzInfiniteBandMass n s t) atTop (𝓝 (a*(Z*(log 2 • hurwitzForwardContinuum s t)))) :=by
    apply ((H.const_mul Z).const_mul a).congr;intro n
    rw [exact_bands]
  have res:=tendsto_nhds_unique (hurwitz_infinite_bands_recover_forward s t) lim
  rw [res]
  dsimp only [a,Z];simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_one]
  have g:((log 2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp

theorem hurwitz_computed_forward_total :
    2*(hurwitzTrueForwardSlope false false+hurwitzTrueForwardSlope true true+
      hurwitzTrueForwardSlope false true+hurwitzTrueForwardSlope true false)=
    hurwitzWuCandidateLinear-(hurwitzExactDiagonalCoefficients 1:ℂ) :=by
  rw [←hurwitz_continuum_physical_slope]
  simp only [hurwitz_computed_forward_slope,hurwitzForwardContinuum,Bool.false_xor,Bool.true_xor,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem hurwitz_true_forward_total_computed :
    Tendsto (fun p:ℕ=>2*(hurwitzTrueForwardMass p false false+hurwitzTrueForwardMass p true true+
      hurwitzTrueForwardMass p false true+hurwitzTrueForwardMass p true false)/(log (p:ℝ):ℂ))
      hurwitzPrimeConductorFilter (𝓝 (hurwitzWuCandidateLinear-(hurwitzExactDiagonalCoefficients 1:ℂ))) := by
  rw [←hurwitz_computed_forward_total]
  apply (((((hurwitz_true_forward_slope false false).add (hurwitz_true_forward_slope true true)).add
    (hurwitz_true_forward_slope false true)).add (hurwitz_true_forward_slope true false)).const_mul (2:ℂ)).congr
  intro p;ring

end YoungWu
end

-- FourDirectionSplit
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

noncomputable def hurwitzTrueOppositeMass (p:ℕ) (s t:Bool) : ℂ :=
  if hp:p.Prime then
    letI : Fact p.Prime:=⟨hp⟩
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRays p ×ˢ (hurwitzForwardRays p).image Prod.swap)
      s t (hurwitzSignedRayWeight p (p^2))
  else 0

private noncomputable def point (p:ℕ) [Fact p.Prime] (s t:Bool) (u v:ℕ×ℕ) : ℂ :=
  hurwitzSignedRayWeight p (p^2) (u,s)*conj (hurwitzSignedRayWeight p (p^2) (v,t))*
  (((if u≠v ∧ hurwitzSignedRayResidue p (u,s)=hurwitzSignedRayResidue p (v,t) then (1:ℝ) else 0)-1/p:ℝ):ℂ)

private theorem product_discrepancy (p:ℕ) [Fact p.Prime] (s t:Bool) (A B:Finset (ℕ×ℕ)) :
    hurwitzDistinctPhysicalDiscrepancy p (A×ˢB) s t (hurwitzSignedRayWeight p (p^2))=
      ∑u∈A,∑v∈B,point p s t u v :=by unfold hurwitzDistinctPhysicalDiscrepancy;rw [sum_product];rfl

private theorem swap_point (p:ℕ) [Fact p.Prime] (s t:Bool) {u v:ℕ×ℕ}
    (hu:u∈hurwitzUnitRays p (p^2)) (hv:v∈hurwitzUnitRays p (p^2)):
    point p s t u.swap v.swap=point p s t u v:=by
  unfold point
  simp only [hurwitz_signed_weight_swap hu,hurwitz_signed_weight_swap hv,hurwitz_signed_residue_swap,
    inv_inj,show (u.swap≠v.swap) ↔ u≠v from not_congr Prod.swap_injective.eq_iff]

private theorem swap_rectangle (p:ℕ) [Fact p.Prime] (s t:Bool) {A B:Finset (ℕ×ℕ)}
    (ha:A⊆hurwitzUnitRays p (p^2)) (hb:B⊆hurwitzUnitRays p (p^2)) :
    (∑u∈A.image Prod.swap,∑v∈B.image Prod.swap,point p s t u v)=∑u∈A,∑v∈B,point p s t u v:=by
  rw [sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
  apply sum_congr rfl;intro u hu;rw [sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
  exact sum_congr rfl fun v hv=>swap_point p s t (ha hu) (hb hv)

theorem hurwitz_nonsquare_direction_split (p:ℕ) [Fact p.Prime] (s t:Bool) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzNonsquareRays p×ˢhurwitzNonsquareRays p) s t
      (hurwitzSignedRayWeight p (p^2))=2*(hurwitzTrueForwardMass p s t+hurwitzTrueOppositeMass p s t) :=by
  let A:=hurwitzForwardRays p
  let B:=A.image Prod.swap
  have subA:A⊆hurwitzUnitRays p (p^2):=filter_subset ..
  have subB:B⊆hurwitzUnitRays p (p^2):=by
    intro v hv
    have ns:v∈hurwitzNonsquareRays p:=by rw [hurwitz_nonsquare_orientations];exact mem_union_right _ hv
    exact (mem_erase.mp ns).2
  have dis:Disjoint A B:=by
    apply Finset.disjoint_left.mpr;intro v hv hg
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hg
    have a:= (mem_filter.mp hv).2;have b:=(mem_filter.mp hw).2
    exact (lt_asymm b a)
  have ss:B.image Prod.swap=A:=by
    unfold B;rw [image_image,show (Prod.swap ∘ Prod.swap : ℕ×ℕ→ℕ×ℕ)=id from funext Prod.swap_swap,Finset.image_id]
  have diag:=swap_rectangle p s t subA subA
  have opp:=swap_rectangle p s t subA subB
  change (∑u∈B,∑v∈B.image Prod.swap,point p s t u v)=_ at opp
  rw [ss] at opp
  unfold hurwitzTrueForwardMass hurwitzTrueOppositeMass
  rw [dite_eq_left (Fact.out:p.Prime),dite_eq_left (Fact.out:p.Prime)]
  simp only [product_discrepancy,hurwitz_nonsquare_orientations]
  change (∑u∈A∪B,∑v∈A∪B,point p s t u v)=2*((∑u∈A,∑v∈A,point p s t u v)+(∑u∈A,∑v∈B,point p s t u v))
  rw [sum_union dis];simp_rw [sum_union dis];rw [sum_add_distrib,sum_add_distrib,opp,diag];ring

noncomputable def hurwitzDirectionWeightTotal (p:ℕ) (A:Finset (ℕ×ℕ)):ℂ:=∑u∈A,hurwitzRaySignTotal p (p^2) u

theorem hurwitz_direction_rectangle_total (p:ℕ) [Fact p.Prime] (A:Finset (ℕ×ℕ)) :
    (∑s:Bool,∑t:Bool,hurwitzDistinctPhysicalDiscrepancy p (A×ˢA) s t (hurwitzSignedRayWeight p (p^2)))=
    hurwitzRayBucket p (p^2) ((A×ˢA).filter fun z=>z.1≠z.2)-
      (((‖hurwitzDirectionWeightTotal p A‖^2/(p:ℝ):ℝ):ℂ)) :=by
  let W:=hurwitzSignedRayWeight p (p^2)
  let P:=A×ˢA
  let f (s t:Bool) (z:(ℕ×ℕ)×(ℕ×ℕ)):=W (z.1,s)*conj (W (z.2,t))
  have h (s t:Bool):hurwitzDistinctPhysicalDiscrepancy p P s t W=
      (∑z∈(P.filter (fun z=>z.1≠z.2)).filter (fun z=>hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)),f s t z)-
      (∑z∈P,f s t z)/(p:ℂ):=by
    simp only [hurwitzDistinctPhysicalDiscrepancy,sum_filter,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,mul_sub,sum_sub_distrib]
    congr 1
    · apply sum_congr rfl;intro z hz
      by_cases n:z.1=z.2 <;> by_cases r:hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t) <;> simp [n,r,f]
    · simp only [f,mul_one_div,sum_div]
  have total:(∑s:Bool,∑t:Bool,∑z∈P,f s t z)=hurwitzDirectionWeightTotal p A*conj (hurwitzDirectionWeightTotal p A):=by
    let X (s:Bool):=∑u∈A,W (u,s)
    have e (s t:Bool):(∑z∈P,f s t z)=X s*conj (X t):=by
      dsimp only [P,f,X];rw [map_sum,sum_mul_sum,sum_product]
    have id:hurwitzDirectionWeightTotal p A=∑s:Bool,X s:=by
      unfold hurwitzDirectionWeightTotal hurwitzRaySignTotal
      exact sum_comm
    simp_rw [e];rw [id,map_sum,sum_mul_sum]
  change (∑s:Bool,∑t:Bool,hurwitzDistinctPhysicalDiscrepancy p P s t W)=_
  simp_rw [h,sum_sub_distrib,←sum_div];rw [total,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast];rfl

end YoungWu
end

-- OppositeLogWindow
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_distinct_off_diagonal_bound (p:ℕ) [Fact p.Prime]
    (S:Finset ((ℕ×ℕ)×(ℕ×ℕ))) (ne:∀ z∈S,z.1≠z.2) (s t:Bool):
    ‖hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))‖
      ≤hurwitzRayAbsoluteBucket p (p^2) S+hurwitzIndependentAbsoluteMass p S s t:=by
  let W:=hurwitzSignedRayWeight p (p^2)
  let rwgt (z:(ℕ×ℕ)×(ℕ×ℕ)):=‖W (z.1,s)‖*‖W (z.2,t)‖
  let hit (i j:Bool) := S.filter fun z=>hurwitzSignedRayResidue p (z.1,i)=hurwitzSignedRayResidue p (z.2,j)
  let C (i j:Bool):=∑z∈hit i j,‖W (z.1,i)‖*‖W (z.2,j)‖
  have c0 (i j:Bool):0≤C i j:=sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have sub:C s t≤hurwitzRayAbsoluteBucket p (p^2) S:=
    (single_le_sum (fun j _=>c0 s j) (mem_univ t)).trans
      (single_le_sum (fun i _=>sum_nonneg (fun j _=>c0 i j)) (mem_univ s))
  have pp:0<(p-1:ℕ):=by have q:=(Fact.out:p.Prime).two_le;omega
  have cmp:(∑z∈S,rwgt z)/(p:ℝ)≤hurwitzIndependentAbsoluteMass p S s t:=by
    apply div_le_div_of_nonneg_left (sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr (Nat.sub_le ..))
  unfold hurwitzDistinctPhysicalDiscrepancy
  apply (norm_sum_le ..).trans
  apply le_trans _ (add_le_add sub cmp)
  change _≤(∑z∈hit s t,rwgt z)+(∑z∈S,rwgt z)/(p:ℝ)
  dsimp only [hit];rw [sum_filter,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  dsimp only [rwgt,W]
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
  have p0:0≤(1:ℝ)/p:=by positivity
  by_cases e:hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
  · rw [ite_eq_left ⟨ne z hz,e⟩,ite_eq_left e]
    have a:|(1:ℝ)-1/p|≤1+1/p:=(abs_sub ..).trans_eq (by rw [abs_one,abs_of_nonneg p0])
    apply (mul_le_mul_of_nonneg_left a (mul_nonneg (norm_nonneg (W (z.1,s))) (norm_nonneg (W (z.2,t))))).trans_eq
    dsimp only [W]
    ring
  · simp only [e,and_false,ite_false,zero_sub,abs_neg,abs_of_nonneg p0,zero_add]
    ring_nf
    rfl

theorem hurwitz_distinct_log_exterior :
    ∃ j:ℕ,6≤j ∧ ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime]
      (S:Finset ((ℕ×ℕ)×(ℕ×ℕ))), S⊆hurwitzRayPairs p (p^2) →
      (∀ z∈S,z.1≠z.2 ∧ (hurwitzOutsideWindow p ((1+log (p:ℝ))^j) (hurwitzRayArea z.1) ∨
        hurwitzOutsideWindow p ((1+log (p:ℝ))^j) (hurwitzRayArea z.2))) → ∀ s t:Bool,
      ‖hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))‖≤C:=by
  obtain ⟨j,j6,A,a0,F⟩:=hurwitz_distinct_outside_absolute
  obtain ⟨B,b0,G⟩:=hurwitz_independent_outside
  refine ⟨j,j6,A+B,by positivity,?_⟩
  intro p _ S sub ext s t
  let L:=1+log (p:ℝ)
  have l1:1≤L:=by dsimp [L];linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  have z:=F p (T:=L^j) le_rfl S sub ext
  have w:=G p (one_le_pow₀ l1 (n:=j)) S sub (fun x hx=>(ext x hx).2) s t
  have q: B*L^6/L^j≤B:=(div_le_iff₀ (pow_pos (zero_lt_one.trans_le l1) j)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 j6) b0)
  exact (hurwitz_distinct_off_diagonal_bound p S (fun x hx=>(ext x hx).1) s t).trans (add_le_add z (w.trans q))

noncomputable def hurwitzPhysicalOppositePairs (p:ℕ) :=
  hurwitzForwardRays p ×ˢ (hurwitzForwardRays p).image Prod.swap

open private swap_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

theorem hurwitz_physical_opposite_facts {p:ℕ} {z:(ℕ×ℕ)×(ℕ×ℕ)}
    (hz:z∈hurwitzPhysicalOppositePairs p):
    z∈hurwitzRayPairs p (p^2) ∧ z.2.1<z.2.2 ∧ z.1.2<z.1.1 ∧ z.1≠z.2:=by
  obtain ⟨u,v⟩:=mem_product.mp hz
  obtain ⟨w,hw,wh⟩:=mem_image.mp v
  have e: z.2.1<z.2.2:=by rw [←wh];exact (mem_filter.mp hw).2
  have f:z.1.2<z.1.1:=(mem_filter.mp u).2
  refine ⟨mem_product.mpr ⟨(mem_filter.mp u).1,wh ▸ swap_unit (mem_filter.mp hw).1⟩,e,f,?_⟩
  intro q;rw [q] at f;exact lt_asymm e f

end YoungWu
end

-- OppositeDensityTransfer
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_opposite_global_density :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (S:Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) → (∀ z∈S,z.1≠z.2) → ∀ s t:Bool,
    ‖hurwitzDistinctPhysicalDiscrepancy p S s t (hurwitzSignedRayWeight p (p^2))-
      hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) S s t (hurwitzSignedRayWeight p (p^2))‖
      ≤C*(1+log (p:ℝ))^6/p:=by
  obtain ⟨A,a0,P⟩:=hurwitz_signed_ray_sqrt_l1
  refine ⟨A^2,sq_nonneg _,?_⟩
  intro p _ S sub ne s t
  let W:=hurwitzSignedRayWeight p (p^2)
  let U:=hurwitzUnitRays p (p^2)
  let L:=1+log (p:ℝ)
  have pr:=(Fact.out:p.Prime)
  have pp:=Nat.cast_pos (α:=ℝ).mpr pr.pos
  have l0:0≤L:=by dsimp [L];linarith only [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pr.one_le)]
  have center:(hurwitzHyperbolaDensity p:ℂ)-1/(p:ℂ)=-((p:ℂ)^2)⁻¹:=by
    unfold hurwitzHyperbolaDensity
    rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr pr.ne_zero]
    ring
  let g (z:(ℕ×ℕ)×(ℕ×ℕ)):=W (z.1,s)*conj (W (z.2,t))
  have eq:hurwitzDistinctPhysicalDiscrepancy p S s t W-
      hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) S s t W=
      (∑z∈S,g z)*(-((p:ℂ)^2)⁻¹):=by
    unfold hurwitzDistinctPhysicalDiscrepancy hurwitzCenteredPairSum
    rw [←sum_sub_distrib,sum_mul]
    apply sum_congr rfl;intro z hz
    by_cases e:hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
    · rw [ite_eq_left ⟨ne z hz,e⟩,ite_eq_left e,←center]
      push_cast;dsimp only [g];ring
    · rw [ite_eq_right (fun h=>e h.2),ite_eq_right e,←center]
      push_cast;dsimp only [g];ring
  have h:‖∑z∈S,g z‖≤(A*sqrt p*L^3)^2:=by
    apply (norm_sum_le ..).trans
    have z: (∑z∈S,‖g z‖)≤∑z∈U×ˢU,‖g z‖:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>norm_nonneg _)
    apply z.trans
    simp only [sum_product,g,norm_mul,Complex.norm_conj,←mul_sum,←sum_mul]
    rw [sq]
    exact mul_le_mul (P p s) (P p t) (sum_nonneg fun _ _=>norm_nonneg _) (by positivity)
  change ‖hurwitzDistinctPhysicalDiscrepancy p S s t W-hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) S s t W‖≤_
  rw [eq,norm_mul,norm_neg,norm_inv,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  change (A*sqrt (p:ℝ)*L^3)^2*((p:ℝ)^2)⁻¹=A^2*L^6/p
  rw [mul_pow,mul_pow,sq_sqrt pp.le]
  field_simp
end YoungWu
end

-- PhysicalOppositeGrid
section
open Finset Real
open scoped Classical
namespace YoungWu
open private box mem_box from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
open private swap_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

def hurwitzPhysicalOppositeIndex (z:(ℕ×ℕ)×(ℕ×ℕ)):HurwitzFkmGridIndex :=
  ((hurwitzRightDyadicIndex z.1.1,hurwitzRightDyadicIndex z.1.2),
   (hurwitzRightDyadicIndex z.2.2,hurwitzRightDyadicIndex z.2.1))

noncomputable def hurwitzPhysicalOppositeCell (i:HurwitzFkmGridIndex) :=
  box (2^i.1.1) (2^i.1.2) (2^i.2.1) (2^i.2.2)

def HurwitzPhysicalOppositeRegular (p:ℕ) (i:HurwitzFkmGridIndex):Prop :=
  2*2^i.1.1<p ∧ 2*2^i.1.2<p ∧ 2*2^i.2.1<p ∧ 2*2^i.2.2<p ∧
  2*2^i.1.2≤2^i.1.1 ∧ 2*2^i.2.2≤2^i.2.1

theorem hurwitz_physical_opposite_cell_index {i:HurwitzFkmGridIndex} {z:(ℕ×ℕ)×(ℕ×ℕ)}
    (hz:z∈hurwitzPhysicalOppositeCell i):hurwitzPhysicalOppositeIndex z=i:=by
  obtain ⟨⟨h,k⟩,u,v⟩:=z
  obtain ⟨k0,u0,h0,_,v0,_⟩:=mem_box.mp hz
  have eq {x j:ℕ} (hx:x∈Ioc (2^j) (2*2^j)):hurwitzRightDyadicIndex x=j:=
    (hurwitz_right_dyadic_mem ((Nat.one_le_pow j 2 (by decide)).trans_lt (mem_Ioc.mp hx).1)).mp hx
  exact Prod.ext (Prod.ext (eq h0) (eq k0)) (Prod.ext (eq v0) (eq u0))

theorem hurwitz_physical_opposite_cell_contains {p:ℕ} {z:(ℕ×ℕ)×(ℕ×ℕ)}
    (hz:z∈hurwitzPhysicalOppositePairs p) (k1:1<z.1.2) (u1:1<z.2.1):
    z∈hurwitzPhysicalOppositeCell (hurwitzPhysicalOppositeIndex z):=by
  obtain ⟨mem,e,f,_⟩:=hurwitz_physical_opposite_facts hz
  obtain ⟨a,b⟩:=mem_product.mp mem
  have ac:=(hurwitz_second_ray_facts (mem_filter.mp a).1).2.2.1
  have bc:=(hurwitz_second_ray_facts (mem_filter.mp b).1).2.2.1
  have same {x:ℕ} (x1:1<x):x∈Ioc (2^hurwitzRightDyadicIndex x) (2*2^hurwitzRightDyadicIndex x):=
    (hurwitz_right_dyadic_mem x1).mpr rfl
  exact mem_box.mpr ⟨same k1,same u1,same (k1.trans f),ac,same (u1.trans e),bc.symm⟩

theorem hurwitz_physical_opposite_regular_subset (p:ℕ) [Fact p.Prime] {i:HurwitzFkmGridIndex}
    (ok:HurwitzPhysicalOppositeRegular p i):hurwitzPhysicalOppositeCell i⊆hurwitzPhysicalOppositePairs p:=by
  obtain ⟨ph,pk,pv,pl,kh,uv⟩:=ok
  have sub:hurwitzPhysicalOppositeCell i⊆hurwitzRayPairs p (p^2):=by
    apply hurwitz_opposite_box_unit
    intro z hz;obtain ⟨c,d⟩:=mem_product.mp hz
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp c).1,(mem_Ioc.mp c).2.trans_lt pk,
      Nat.zero_lt_of_lt (mem_Ioc.mp d).1,(mem_Ioc.mp d).2.trans_lt pl,ph,pv⟩
  intro z hz
  obtain ⟨a,b⟩:=mem_product.mp (sub hz)
  obtain ⟨k0,u0,h0,_,v0,_⟩:=mem_box.mp hz
  have f:z.1.2<z.1.1:=(mem_Ioc.mp k0).2.trans_lt (kh.trans_lt (mem_Ioc.mp h0).1)
  have g:z.2.1<z.2.2:=(mem_Ioc.mp u0).2.trans_lt (uv.trans_lt (mem_Ioc.mp v0).1)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨a,f⟩,mem_image.mpr ⟨z.2.swap,mem_filter.mpr ⟨swap_unit b,g⟩,Prod.swap_swap _⟩⟩

theorem hurwitz_physical_opposite_grid_identity (p:ℕ) [Fact p.Prime] (I:Finset HurwitzFkmGridIndex) (s t:Bool):
    hurwitzCenteredPairSum p (hurwitzHyperbolaDensity p) (I.biUnion hurwitzPhysicalOppositeCell) s t
      (hurwitzSignedRayWeight p (p^2))=∑i∈I,hurwitzFiniteOppositeGridValue p i s t:=by
  unfold hurwitzCenteredPairSum hurwitzFiniteOppositeGridValue hurwitzFiniteOppositeBox
  rw [sum_biUnion]
  · rfl
  · intro i _ j _ ij
    apply disjoint_left.mpr
    intro z a b
    exact ij ((hurwitz_physical_opposite_cell_index a).symm.trans (hurwitz_physical_opposite_cell_index b))

end YoungWu
end

-- OppositeInteriorGeometry
section
open Finset Real
open scoped Classical
namespace YoungWu

def hurwitzOppositeRayIndex (v:ℕ×ℕ):ℕ×ℕ :=
  (hurwitzRightDyadicIndex v.1,hurwitzRightDyadicIndex v.2)

def HurwitzInteriorShort (p:ℕ) (T:ℝ) (j:ℕ):Prop :=
  16*T<((2^j:ℕ):ℝ) ∧ ((2^j:ℕ):ℝ)* (16*T)<sqrt (p:ℝ)

noncomputable def hurwitzOppositeInteriorRays (p:ℕ) [Fact p.Prime] (T:ℝ) :=
  (hurwitzForwardWindow p T).filter (fun v=>HurwitzInteriorShort p T (hurwitzRightDyadicIndex v.2))

noncomputable def hurwitzOppositeInteriorIndices (p:ℕ) [Fact p.Prime] (T:ℝ) :=
  (hurwitzOppositeInteriorRays p T).image hurwitzOppositeRayIndex

theorem hurwitz_opposite_interior_geometry (p:ℕ) [Fact p.Prime] {T:ℝ}
    (t1:1≤T) {a:ℕ×ℕ} (ha:a∈hurwitzOppositeInteriorIndices p T) :
    let H:ℕ:=2^a.1; let K:ℕ:=2^a.2
    2*H<p ∧ 2*K<p ∧ 2*K≤H ∧ (p:ℝ)≤16*T*((H:ℝ)*K) ∧ (H:ℝ)*K≤4*T*p:=by
  obtain ⟨v,hv,rfl⟩:=mem_image.mp ha
  obtain ⟨win,lo,hi⟩:=mem_filter.mp hv
  obtain ⟨unit,orient,areaL,areaH⟩:=mem_filter.mp win
  obtain ⟨hp,kp,_,_⟩:=hurwitz_second_ray_facts (mem_filter.mp unit).1
  let H:ℕ:=2^hurwitzRightDyadicIndex v.1
  let K:ℕ:=2^hurwitzRightDyadicIndex v.2
  change 16*T<(K:ℝ) at lo
  change (K:ℝ)*(16*T)<sqrt (p:ℝ) at hi
  have k1 : 1<v.2:=by
    by_contra! h
    have q:v.2=1:=by omega
    have powone:K=1:=by simp [K,q,hurwitzRightDyadicIndex]
    rw [powone,Nat.cast_one] at lo;linarith
  have a:=(mem_Ioc.mp ((hurwitz_right_dyadic_mem (k1.trans orient)).mpr rfl))
  have b:=(mem_Ioc.mp ((hurwitz_right_dyadic_mem k1).mpr rfl))
  change H<v.1 ∧ v.1≤2*H at a
  change K<v.2 ∧ v.2≤2*K at b
  have hlo:(H:ℝ)≤v.1:=by exact_mod_cast a.1.le
  have hhi:(v.1:ℝ)≤2*H:=by exact_mod_cast a.2
  have klo:(K:ℝ)≤v.2:=by exact_mod_cast b.1.le
  have khi:(v.2:ℝ)≤2*K:=by exact_mod_cast b.2
  let D:=hurwitzLevelArea (hurwitzOrientedLevel v)
  change (p:ℝ)/(4*T)≤(D:ℝ) at areaL
  change (D:ℝ)≤p*T at areaH
  have og:=(hurwitz_oriented_area kp orient)
  have actualLow:(p:ℝ)≤4*T*((v.1:ℝ)*v.2):=by
    have d1:(D:ℝ)≤(v.1:ℝ)*v.2:=by exact_mod_cast og.1
    have bound:=(div_le_iff₀ (show 0<4*T by positivity)).mp areaL
    nlinarith only [bound,mul_le_mul_of_nonneg_left d1 (show 0≤4*T by positivity)]
  have actualHigh:(v.1:ℝ)*v.2≤4*T*p:=by
    have d2:(v.1:ℝ)*v.2≤4*D:=by exact_mod_cast og.2
    nlinarith only [d2,areaH]
  have low:(p:ℝ)≤16*T*((H:ℝ)*K):=by
    nlinarith only [actualLow,mul_le_mul_of_nonneg_left (mul_le_mul hhi khi (Nat.cast_nonneg _) (by positivity)) (show 0≤4*T by positivity)]
  have high: (H:ℝ)*K≤4*T*p:=(mul_le_mul hlo klo (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans actualHigh
  have Hpos:0<(H:ℝ):=by dsimp only [H];positivity
  have Kpos:0<(K:ℝ):=by dsimp only [K];positivity
  have Hcap:2*H<p:=by
    have m:=mul_lt_mul_of_pos_left lo Hpos
    have m1 : (4*T)*(4*(H:ℝ)) < (4*T)*p := by nlinarith only [m,high]
    have m2:4*(H:ℝ)<p:=(mul_lt_mul_iff_right₀ (show 0<4*T by positivity)).mp m1
    have z:2*(H:ℝ)<p:=by linarith
    exact_mod_cast z
  have eq : (K:ℝ)*(16*T)*((K:ℝ)*(16*T))<(p:ℝ):=by
    have bnd:=mul_self_lt_mul_self (show 0≤(K:ℝ)*(16*T) by positivity) hi
    simpa only [←sq,sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)] using bnd
  have aspect:2*K≤H:=by
    have zz:2*(K:ℝ)≤H:=by
      have e:(16*T*(K:ℝ))*(16*T*(K:ℝ)) < (16*T*(K:ℝ))*H:=by nlinarith only [eq,low]
      have m:16*T*(K:ℝ)<H:=(mul_lt_mul_iff_right₀ (show 0<16*T*(K:ℝ) by positivity)).mp e
      nlinarith only [m,mul_le_mul_of_nonneg_right t1 Kpos.le,Kpos]
    exact_mod_cast zz
  exact ⟨Hcap,aspect.trans_lt (by omega),aspect,low,high⟩

end YoungWu
end

-- OppositeInteriorCover
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzOppositeProduct (A:Finset (ℕ×ℕ)):=A×ˢA.image Prod.swap

theorem hurwitz_opposite_product_mem {A:Finset (ℕ×ℕ)} {z:(ℕ×ℕ)×(ℕ×ℕ)} :
    z∈hurwitzOppositeProduct A ↔ z.1∈A ∧ z.2.swap∈A:=by
  constructor
  · intro hz;obtain ⟨a,b⟩:=mem_product.mp hz
    obtain ⟨w,hw,e⟩:=mem_image.mp b
    exact ⟨a,by rw [←e,Prod.swap_swap];exact hw⟩
  · rintro ⟨a,b⟩;exact mem_product.mpr ⟨a,mem_image.mpr ⟨_,b,Prod.swap_swap _⟩⟩

theorem hurwitz_forward_physical_missing {p:ℕ} [Fact p.Prime] {T:ℝ} (tp:0<T) {v:ℕ×ℕ}
    (mem:v∈hurwitzForwardRays p) (no:v∉hurwitzForwardWindow p (T^2)):
    hurwitzOutsideWindow p T (hurwitzRayArea v):=by
  obtain ⟨hm,f⟩:=mem_filter.mp mem
  obtain ⟨_,kp,_,_⟩:=hurwitz_second_ray_facts (mem_filter.mp hm).1
  obtain ⟨a,b⟩:=hurwitz_oriented_area kp f
  let d:ℝ:=hurwitzLevelArea (hurwitzOrientedLevel v)
  have dl:d≤hurwitzRayArea v:=by dsimp only [d,hurwitzRayArea];exact_mod_cast a
  have du:hurwitzRayArea v≤4*d:=by dsimp only [d,hurwitzRayArea];exact_mod_cast b
  by_cases l:(p:ℝ)/(4*T^2)≤d
  · exact Or.inr ((le_of_not_ge (fun h=>no (mem_filter.mpr ⟨hm,f,l,h⟩))).trans dl)
  · have lt:=(lt_div_iff₀ (show 0<4*T^2 by positivity)).mp (lt_of_not_ge l)
    exact Or.inl ((mul_le_mul_of_nonneg_right du (sq_nonneg _)).trans (by linarith only [lt]))

theorem hurwitz_opposite_product_exterior {p:ℕ} [Fact p.Prime] {T:ℝ} (tp:0<T)
    {z:(ℕ×ℕ)×(ℕ×ℕ)} (hz:z∈hurwitzPhysicalOppositePairs p)
    (no:z∉hurwitzOppositeProduct (hurwitzForwardWindow p (T^2))) :
    hurwitzOutsideWindow p T (hurwitzRayArea z.1) ∨ hurwitzOutsideWindow p T (hurwitzRayArea z.2):=by
  obtain ⟨a,b⟩:=hurwitz_opposite_product_mem.mp hz
  by_cases x:z.1∈hurwitzForwardWindow p (T^2)
  · have y:=hurwitz_forward_physical_missing tp b (fun w=>no (hurwitz_opposite_product_mem.mpr ⟨x,w⟩))
    exact Or.inr (by simpa only [hurwitzRayArea,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm z.2.2 z.2.1] using y)
  · exact Or.inl (hurwitz_forward_physical_missing tp a x)

noncomputable def hurwitzOppositeInteriorGrid (p:ℕ) [Fact p.Prime] (T:ℝ):Finset HurwitzFkmGridIndex :=
   let J:=hurwitzOppositeInteriorIndices p T
   J×ˢJ

theorem hurwitz_opposite_interior_grid_regular {p:ℕ} [Fact p.Prime] {T:ℝ} (t1:1≤T) {i:HurwitzFkmGridIndex}
    (hi:i∈hurwitzOppositeInteriorGrid p T):HurwitzPhysicalOppositeRegular p i:=by
  obtain ⟨a,b⟩:=mem_product.mp hi
  obtain ⟨h,k,kh,_,_⟩:=hurwitz_opposite_interior_geometry p t1 a
  obtain ⟨v,l,lv,_,_⟩:=hurwitz_opposite_interior_geometry p t1 b
  exact ⟨h,k,v,l,kh,lv⟩

theorem hurwitz_opposite_interior_grid_cover {p:ℕ} [Fact p.Prime] {T:ℝ} (t1:1≤T):
    let A:=hurwitzOppositeInteriorRays p T
    let I:=hurwitzOppositeInteriorGrid p T
    hurwitzOppositeProduct A⊆I.biUnion hurwitzPhysicalOppositeCell ∧
    I.biUnion hurwitzPhysicalOppositeCell⊆hurwitzPhysicalOppositePairs p ∧
    ∀ z∈I.biUnion hurwitzPhysicalOppositeCell,z∉hurwitzOppositeProduct A →
      z∉hurwitzOppositeProduct (hurwitzForwardWindow p T):=by
  intro A I
  have f {v:ℕ×ℕ} (hv:v∈A):v∈hurwitzForwardRays p ∧ 1<v.2:=by
    obtain ⟨win,low,_⟩:=mem_filter.mp hv
    obtain ⟨unit,orient,_,_⟩:=mem_filter.mp win
    obtain ⟨_,kp,_,_⟩:=hurwitz_second_ray_facts (mem_filter.mp unit).1
    refine ⟨mem_filter.mpr ⟨unit,orient⟩,?_⟩
    by_contra! n
    have h:v.2=1:=by omega
    simp [h,hurwitzRightDyadicIndex] at low;linarith
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,b⟩:=hurwitz_opposite_product_mem.mp hz
    have hp:z∈hurwitzPhysicalOppositePairs p:=hurwitz_opposite_product_mem.mpr ⟨(f a).1,(f b).1⟩
    apply mem_biUnion.mpr
    exact ⟨hurwitzPhysicalOppositeIndex z,mem_product.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b⟩,
      hurwitz_physical_opposite_cell_contains hp (f a).2 (f b).2⟩
  · intro z hz;obtain ⟨i,hi,c⟩:=mem_biUnion.mp hz
    exact hurwitz_physical_opposite_regular_subset p (hurwitz_opposite_interior_grid_regular t1 hi) c
  · intro z hz out win
    obtain ⟨i,hi,c⟩:=mem_biUnion.mp hz
    obtain ⟨a,b⟩:=mem_product.mp hi
    have ind:=hurwitz_physical_opposite_cell_index c
    have keep {j:ℕ×ℕ} (mem:j∈hurwitzOppositeInteriorIndices p T):HurwitzInteriorShort p T j.2:=by
      obtain ⟨w,hw,rfl⟩:=mem_image.mp mem;exact (mem_filter.mp hw).2
    obtain ⟨za,zb⟩:=hurwitz_opposite_product_mem.mp win
    rw [←ind] at a b
    have ka:=keep (j:=(hurwitzPhysicalOppositeIndex z).1) a
    have kb:=keep (j:=(hurwitzPhysicalOppositeIndex z).2) b
    exact out (hurwitz_opposite_product_mem.mpr ⟨mem_filter.mpr ⟨za,ka⟩,mem_filter.mpr ⟨zb,kb⟩⟩)

end YoungWu
end

-- AxisPrincipalError
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu

noncomputable def hurwitzNonsquareDensity (p:ℕ) : ℝ :=
  ‖hurwitzDirectionWeightTotal p (hurwitzNonsquareRays p)‖^2/(p:ℝ)

private theorem ray_totals :
    ∃A:ℝ,0≤A ∧ ∀(p:ℕ) [Fact p.Prime],
    let L:=1+log (p:ℝ)
    let N:=hurwitzDirectionWeightTotal p (hurwitzNonsquareRays p)
    let T:=hurwitzRayTotal p (p^2)
    ‖N‖≤A*sqrt p*L^3 ∧ ‖T‖≤A*sqrt p*L^3 ∧ ‖N-T‖≤A*L :=by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_ray_sqrt_l1
  obtain ⟨D,d0,V⟩:=hurwitz_signed_ray_decay
  let A:=2*C+2*D
  have ca:2*C≤A:=by dsimp [A];linarith
  have da:2*D≤A:=by dsimp [A];linarith
  refine ⟨A,(by dsimp [A];positivity),fun p _=>?_⟩
  let R:=hurwitzUnitRays p (p^2)
  let S:=hurwitzNonsquareRays p
  let W:=hurwitzSignedRayWeight p (p^2)
  let L:=1+log (p:ℝ)
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have lp:0≤L:=by dsimp [L];linarith [log_nonneg p1]
  have total:hurwitzRayTotal p (p^2)=hurwitzDirectionWeightTotal p R:=by
    change (∑i∈R×ˢ(univ:Finset Bool),W i)=_
    rw [sum_product];rfl
  have bound {U:Finset (ℕ×ℕ)} (sub:U⊆R) : ‖hurwitzDirectionWeightTotal p U‖≤A*sqrt p*L^3 :=by
    unfold hurwitzDirectionWeightTotal hurwitzRaySignTotal
    rw [sum_comm]
    apply (norm_sum_le ..).trans
    have one(s:Bool):‖∑u∈U,W (u,s)‖≤C*sqrt p*L^3:=(norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>norm_nonneg _)).trans (H p s))
    apply (sum_le_sum (fun s _=>one s)).trans
    rw [Fintype.sum_bool]
    exact (show C*sqrt p*L^3+C*sqrt p*L^3=2*C*sqrt p*L^3 by ring).le.trans (by gcongr)
  dsimp only
  rw [total]
  refine ⟨bound (erase_subset ..),bound Subset.rfl,?_⟩
  by_cases axis:(1,1)∈R
  · have eq:=sum_erase_add R (hurwitzRaySignTotal p (p^2)) axis
    change hurwitzDirectionWeightTotal p S+hurwitzRaySignTotal p (p^2) (1,1)=hurwitzDirectionWeightTotal p R at eq
    rw [←eq,sub_add_cancel_left,norm_neg]
    apply (norm_sum_le ..).trans
    have pt(s:Bool):‖W ((1,1),s)‖≤D*L:=by
      have e:=V p axis s
      have inc:0≤D*L:=mul_nonneg d0 lp
      exact e.trans (by simpa only [hurwitzRayArea,one_mul,Nat.cast_one,sqrt_one,div_one] using mul_le_of_le_one_right inc (min_le_left 1 (sqrt ((p:ℝ)/hurwitzRayArea (1,1)))))
    apply (sum_le_sum (fun s _=>pt s)).trans
    rw [Fintype.sum_bool];exact (show D*L+D*L=2*D*L by ring).le.trans (mul_le_mul_of_nonneg_right da lp)
  · have sr:S=R:=Finset.erase_eq_of_notMem axis
    change ‖hurwitzDirectionWeightTotal p S-hurwitzDirectionWeightTotal p R‖≤A*L
    rw [sr,sub_self,norm_zero];exact mul_nonneg (by dsimp [A];positivity) lp

theorem hurwitz_nonsquare_principal_error : HurwitzPrimeError (fun p _=>hurwitzNonsquareDensity p-hurwitzRayPrincipalMass p (p^2)) :=by
  obtain ⟨A,a0,H⟩:=ray_totals
  let B:=4*A^2*(1+6/(1/4:ℝ))^6
  have b0:0≤B:=by dsimp [B];positivity
  intro ε ep
  refine ⟨B+1,by linarith,fun p _ hp=>?_⟩
  let L:=1+log (p:ℝ)
  let n:=‖hurwitzDirectionWeightTotal p (hurwitzNonsquareRays p)‖
  let t:=‖hurwitzRayTotal p (p^2)‖
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have pp:=zero_lt_one.trans_le p1
  have pn:(p:ℝ)≥3:=by exact_mod_cast hp
  have sp:=sqrt_pos.mpr pp
  have l1:1≤L:=by dsimp [L];linarith [log_nonneg p1]
  have lp:=zero_le_one.trans l1
  obtain ⟨nb,tb,wb⟩:=H p
  change n≤A*sqrt p*L^3 at nb
  change t≤A*sqrt p*L^3 at tb
  have st:|n-t|≤A*L:=(abs_norm_sub_norm_le ..).trans wb
  have di:|n^2-t^2|≤2*A^2*sqrt p*L^4:=by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have e:=mul_le_mul (add_le_add nb tb) st (abs_nonneg _) (by positivity : 0≤A*sqrt p*L^3+A*sqrt p*L^3)
    calc
      _≤(A*sqrt p*L^3+A*sqrt p*L^3)*(A*L):=e
      _= 2*A^2*sqrt p*L^4:=by ring
  have pm:0<(p:ℝ)-1:=by linarith
  have t2:t^2≤A^2*(p:ℝ)*L^6:=by convert pow_le_pow_left₀ (norm_nonneg _) tb 2 using 1;rw [mul_pow,mul_pow,sq_sqrt pp.le];ring
  have er:|n^2/(p:ℝ)-t^2/((p:ℝ)-1)|≤4*A^2*L^6/sqrt p:=by
    have eq:n^2/(p:ℝ)-t^2/((p:ℝ)-1)=(n^2-t^2)/p-t^2/(p*((p:ℝ)-1)):=by field_simp;ring
    rw [eq]
    apply (abs_sub ..).trans
    rw [abs_div,abs_of_pos pp,abs_of_nonneg (by positivity : 0≤t^2/((p:ℝ)*(p-1)))]
    have first:(|n^2-t^2|)/(p:ℝ)≤2*A^2*L^6/sqrt p:=by
      apply (div_le_div_of_nonneg_right di pp.le).trans
      calc
        _=2*A^2*L^4/sqrt p:=by field_simp;ring_nf;rw [sq_sqrt pp.le]
        _≤_:=by gcongr;norm_num
    have second:t^2/((p:ℝ)*(p-1))≤2*A^2*L^6/sqrt p:=by
      apply (div_le_div_of_nonneg_right t2 (mul_nonneg pp.le pm.le)).trans
      have sqle:sqrt (p:ℝ)≤2*((p:ℝ)-1):=by
        have q:sqrt (p:ℝ)≤p:=(sqrt_le_iff).mpr ⟨pp.le,by nlinarith⟩
        linarith
      calc
        _=A^2*L^6/((p:ℝ)-1):=by field_simp
        _≤_:=by rw [div_le_div_iff₀ pm sp];nlinarith only [mul_le_mul_of_nonneg_left sqle (by positivity : 0≤A^2*L^6)]
    exact (add_le_add first second).trans_eq (by ring)
  change |n^2/(p:ℝ)-t^2/((p-1:ℕ):ℝ)|≤_
  rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  apply er.trans
  have powL:=hurwitz_log_six (by norm_num : 0<(1/4:ℝ)) p1
  calc
    _≤4*A^2*((1+6/(1/4:ℝ))^6*(p:ℝ)^(1/4:ℝ))/sqrt p:=by gcongr
    _=B*(p:ℝ)^(-(1/4):ℝ):=by rw [sqrt_eq_rpow,show -(1/4:ℝ)=1/4-1/2 by norm_num,rpow_sub pp];dsimp only [B];ring
    _≤_:=mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le p1 (by linarith)) (rpow_nonneg pp.le _) (by linarith)

end YoungWu
end

-- FullDirectionTransfer
section
open Real MeasureTheory Filter Finset
open scoped Classical ComplexConjugate Topology
namespace YoungWu
open private hz_prime_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

noncomputable def hurwitzFourSignMass (M:ℕ→Bool→Bool→ℂ) (p:ℕ):ℂ :=
  M p false false+M p true true+M p false true+M p true false

noncomputable def hurwitzAxialPairs (p:ℕ) :=
  ((hurwitzRayPairs p (p^2)).filter fun z=>z.1≠z.2).filter fun z=>z.1=(1,1) ∨ z.2=(1,1)

private theorem full_nonaxis (p:ℕ) [Fact p.Prime] :
    hurwitzFullDistinct p=hurwitzRayBucket p (p^2) (hurwitzAxialPairs p)+
    hurwitzRayBucket p (p^2) (((hurwitzNonsquareRays p)×ˢ(hurwitzNonsquareRays p)).filter fun z=>z.1≠z.2) :=by
  let D:=(hurwitzRayPairs p (p^2)).filter fun z=>z.1≠z.2
  let P (z:(ℕ×ℕ)×(ℕ×ℕ)):=z.1=(1,1) ∨ z.2=(1,1)
  have eq:D.filter (fun z=>¬P z)=((hurwitzNonsquareRays p)×ˢ(hurwitzNonsquareRays p)).filter (fun z=>z.1≠z.2):=by
    ext z
    simp only [D,P,hurwitzRayPairs,hurwitzNonsquareRays,mem_filter,mem_product,mem_erase,not_or];tauto
  change hurwitzRayBucket p (p^2) D=hurwitzRayBucket p (p^2) (D.filter P)+_
  rw [←eq]
  apply (hurwitz_ray_bucket_partition p (p^2) D P).symm.trans
  exact congrArg₂ (·+·) (congrArg (hurwitzRayBucket p (p^2)) (Finset.filter_congr_decidable D P _)) (congrArg (hurwitzRayBucket p (p^2)) (Finset.filter_congr_decidable D _ _))

private theorem axial_error : HurwitzPrimeError (fun p _=>(hurwitzRayBucket p (p^2) (hurwitzAxialPairs p)).re) :=by
  intro ε ep
  obtain ⟨C,c0,H⟩:=hurwitz_axial_distinct_collision ep
  refine ⟨C+1,by linarith,fun p _ hp=>?_⟩
  have x:=H p (hurwitzAxialPairs p) ((filter_subset ..).trans (filter_subset ..)) (fun z hz=>⟨(mem_filter.mp (mem_filter.mp hz).1).2,(mem_filter.mp hz).2⟩)
  apply (Complex.abs_re_le_norm _).trans ((hurwitz_ray_bucket_le_absolute ..).trans (x.trans ?_))
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  exact mul_le_mul (by linarith) (rpow_le_rpow_of_exponent_le p1 (by linarith)) (rpow_nonneg (zero_le_one.trans p1) _) (by linarith)

theorem hurwitz_centered_four_direction (p:ℕ) [Fact p.Prime] :
    hurwitzCenteredDistinct p=
      2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re+2*(hurwitzFourSignMass hurwitzTrueOppositeMass p).re+
      (hurwitzRayBucket p (p^2) (hurwitzAxialPairs p)).re+
      (hurwitzNonsquareDensity p-hurwitzRayPrincipalMass p (p^2)) :=by
  have h:=congrArg Complex.re (hurwitz_direction_rectangle_total p (hurwitzNonsquareRays p))
  simp_rw [hurwitz_nonsquare_direction_split] at h
  simp only [Fintype.sum_bool,Complex.add_re,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at h
  unfold hurwitzCenteredDistinct;rw [full_nonaxis,Complex.add_re]
  unfold hurwitzFourSignMass hurwitzNonsquareDensity
  simp only [Complex.add_re]
  linarith only [h]

theorem hurwitz_full_four_direction_transfer : HurwitzPrimeError (fun p _=>
    centralMoment p-hurwitzPolynomial hurwitzExactDiagonalCoefficients p-
      2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re-2*(hurwitzFourSignMass hurwitzTrueOppositeMass p).re) :=by
  have H:=hz_prime_add (hz_prime_add hurwitz_central_exact_affine_transfer axial_error) hurwitz_nonsquare_principal_error
  intro ε ep
  obtain ⟨C,cp,B⟩:=H ε ep
  refine ⟨C,cp,fun p _ hp=>?_⟩
  convert B p hp using 2
  dsimp only;rw [hurwitz_centered_four_direction];ring

end YoungWu
end

-- SquareRootCells
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private ray_data from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes

private theorem indices {X T:ℝ} (xp:0<X) (tp:1≤T) :
    ∃I:Finset ℕ,(I.card:ℝ)≤4+log T/log 2 ∧ ∀ {v:ℕ},X≤v→(v:ℝ)≤T*X→Nat.log 2 v∈I :=by
  let a:=max 0 (log X/log 2)
  let l:=⌊a⌋₊;let w:=⌈log T/log 2⌉₊+1
  have lp:=log_pos (by norm_num : (1:ℝ)<2)
  have a0:0≤a:=le_max_left ..;have fl:(l:ℝ)≤a:=Nat.floor_le a0
  have fu:a<(l:ℝ)+1:=Nat.lt_floor_add_one a
  have c0:0≤log T/log 2:=div_nonneg (log_nonneg tp) lp.le
  refine ⟨Icc l (l+w),?_,fun {v} vlo vhi=>?_⟩
  · rw [Nat.card_Icc,show l+w+1-l=w+1 by omega];dsimp only [w];push_cast
    linarith only [Nat.ceil_lt_add_one c0]
  · let n:=Nat.log 2 v
    have vp:0<(v:ℝ):=xp.trans_le vlo
    have vn:v≠0:=by exact_mod_cast vp.ne'
    have low:(2:ℝ)^n≤v:=by exact_mod_cast Nat.pow_log_le_self 2 vn
    have hi:(v:ℝ)<(2:ℝ)^(n+1):=by exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) v
    have q1:=log_lt_log xp (vlo.trans_lt hi)
    have q2:=log_le_log (by positivity : 0<(2:ℝ)^n) (low.trans vhi)
    rw [log_pow] at q1 q2
    rw [log_mul (zero_lt_one.trans_le tp).ne' xp.ne'] at q2
    push_cast at q1
    have left : l≤n:=by
      apply Nat.le_of_lt_succ
      have bound:a<(n:ℝ)+1:=max_lt (by positivity) ((div_lt_iff₀ lp).mpr q1)
      exact_mod_cast fl.trans_lt bound
    have nn:(n:ℝ)≤log T/log 2+log X/log 2:=by rw [←add_div,le_div_iff₀ lp];exact q2
    have right:n≤l+w:=by
      have j:log X/log 2≤a:=le_max_right ..
      have ceiling:=Nat.le_ceil (log T/log 2)
      dsimp only [w];exact_mod_cast (show (n:ℝ)≤(l:ℝ)+(⌈log T/log 2⌉₊+1:ℕ) by push_cast;linarith only [nn,j,fu,ceiling])
    exact mem_Icc.mpr ⟨left,right⟩

theorem hurwitz_critical_window_energy :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {T S:ℝ},1≤T→1≤S→
    ∀(E:Finset (ℕ×ℕ)),E⊆hurwitzForwardWindow p T →
    (∀v∈E,sqrt p/S≤(v.2:ℝ)) → ∀s:Bool,
    ‖hurwitzSignedPairDiscrepancy p (E×ˢE) s s (hurwitzSignedRayWeight p (p^2))‖≤
      C*(4+log (4*T*S^2)/log 2)^4*(1+log (4*T))^2 :=by
  obtain ⟨C,c0,P⟩:=hurwitz_window_occupied_cells
  refine ⟨C,c0,fun p _ {T S} t1 s1 E ew short s=>?_⟩
  let X:=sqrt p/S;let Z:=4*T*S^2
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have sp:=zero_lt_one.trans_le s1
  have tp:=zero_lt_one.trans_le t1
  have xp:0<X:=div_pos (sqrt_pos.mpr pp) sp
  have z1:1≤Z:=by dsimp [Z];calc
                              1≤1*S^2:=by simpa only [one_mul] using one_le_pow₀ s1 (n:=2)
                              _≤4*T*S^2:=by gcongr;linarith
  obtain ⟨I,ic,idx⟩:=indices xp z1
  have data (v:ℕ×ℕ) (hv:v∈E): v∈hurwitzUnitRays p (p^2) ∧ (p:ℝ)/(4*T)≤hurwitzRayArea v ∧
      Nat.log 2 v.1∈I ∧ Nat.log 2 v.2∈I:=by
    obtain ⟨vu,win⟩:=mem_filter.mp (ew hv)
    obtain ⟨lt,lo,hi⟩:=win
    have cap:=hurwitz_oriented_area (hurwitz_second_ray_facts (mem_filter.mp vu).1).2.1 lt
    have up:(v.1:ℝ)*v.2≤4*((p:ℝ)*T):=(by
      exact (show (v.1:ℝ)*v.2≤4*hurwitzLevelArea (hurwitzOrientedLevel v) by exact_mod_cast cap.2).trans (mul_le_mul_of_nonneg_left hi (by norm_num)))
    have q:(p:ℝ)/(4*T)≤hurwitzRayArea v:=(ray_data vu ⟨lt,lo,hi⟩).1.2.1
    have kl:X≤(v.2:ℝ):=short v hv
    have hk:(v.2:ℝ)≤v.1:=by exact_mod_cast lt.le
    have ux:(v.1:ℝ)≤Z*X:=by
      apply (le_of_mul_le_mul_right (a:=X) (by
        calc
          (v.1:ℝ)*X≤v.1*(v.2:ℝ):=mul_le_mul_of_nonneg_left kl (Nat.cast_nonneg _)
          _≤4*((p:ℝ)*T):=up
          _=Z*X*X:=by dsimp only [X,Z];field_simp;exact (sq_sqrt pp.le).symm) xp)
    exact ⟨vu,q,idx (kl.trans hk) ux,idx kl (hk.trans ux)⟩
  let A:=I×ˢI
  have raw:=P p (T:=4*T) (by linarith) (E×ˢE) (A×ˢA)
    (fun v hv=>mem_product.mpr ⟨(data _ (mem_product.mp hv).1).1,(data _ (mem_product.mp hv).2).1⟩)
    (fun v hv=>⟨(data _ (mem_product.mp hv).1).2.1,(data _ (mem_product.mp hv).2).2.1⟩)
    (fun v hv=>by
      obtain ⟨hx,hy⟩:=mem_product.mp hv
      exact mem_product.mpr ⟨mem_product.mpr (data _ hx).2.2,mem_product.mpr (data _ hy).2.2⟩) s s
  apply (hurwitz_discrepancy_le_absolute_cell ..).trans (raw.trans ?_)
  dsimp only [A];simp only [card_product,Nat.cast_mul]
  have q:(I.card:ℝ)*I.card*(I.card*I.card)≤(4+log Z/log 2)^4:=
    (show (I.card:ℝ)*I.card*(I.card*I.card)=(I.card:ℝ)^4 by ring).le.trans (pow_le_pow_left₀ (by positivity) ic 4)
  gcongr

end YoungWu
end

-- SquareRootMixing
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

private theorem enclosure {A B:ℝ} (a0:0≤A) (b0:0≤B):
    ∃C:ℝ,0≤C ∧ ∀ {L:ℝ},1≤L →
      (4+log (4*L^A*(L^B)^2)/log 2)^4*(1+log (4*L^A))^2 ≤ C*L^(1/4:ℝ) :=by
  let D:=4+log 4/log 2+(A+2*B)/log 2
  let E:=1+log 4+A
  have log2:=log_pos (by norm_num:(1:ℝ)<2)
  have log4:=log_nonneg (by norm_num:(1:ℝ)≤4)
  have d0:0≤D:=by dsimp [D];positivity
  have e0:0≤E:=by dsimp [E];positivity
  refine ⟨D^4*E^2*(1+6/(1/4:ℝ))^6,by positivity,fun {L} l1=>?_⟩
  have lp:=zero_lt_one.trans_le l1
  have ll:=log_nonneg l1
  have prod : log (4*L^A*(L^B)^2)=log 4+(A+2*B)*log L:=by
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_rpow lp,log_rpow lp];ring
  have m1:0≤(A+2*B)/log 2:=by positivity
  have m2:0≤4+log 4/log 2:=by positivity
  have h1:4+log (4*L^A*(L^B)^2)/log 2≤D*(1+log L):=by
    rw [prod,add_div,mul_div_right_comm];dsimp [D];nlinarith only [mul_nonneg m2 ll,m1]
  have h2:1+log (4*L^A)≤E*(1+log L):=by
    rw [log_mul (by norm_num) (by positivity),log_rpow lp];dsimp [E]
    nlinarith only [mul_nonneg (show 0≤1+log 4 by linarith) ll,a0]
  have four : 1≤4*L^A:=one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow l1 a0)
  have h0:0≤4+log (4*L^A*(L^B)^2)/log 2:=by
    rw [prod];positivity
  calc
    _ ≤ (D*(1+log L))^4*(E*(1+log L))^2:=
      mul_le_mul (pow_le_pow_left₀ h0 h1 4) (pow_le_pow_left₀ (by linarith [log_nonneg four]) h2 2) (sq_nonneg _) (by positivity)
    _ = D^4*E^2*(1+log L)^6:=by ring
    _ ≤ D^4*E^2*((1+6/(1/4:ℝ))^6*L^(1/4:ℝ)):=mul_le_mul_of_nonneg_left (hurwitz_log_six (by norm_num) l1) (by positivity)
    _ = _:=by ring

private theorem swap_energy (p:ℕ) [Fact p.Prime] (U:Finset (ℕ×ℕ)) (hu:U⊆hurwitzUnitRays p (p^2)) (s:Bool):
    let W:=hurwitzSignedRayWeight p (p^2)
    ‖hurwitzSignedPairDiscrepancy p (U.image Prod.swap×ˢU.image Prod.swap) s s W‖=
    ‖hurwitzSignedPairDiscrepancy p (U×ˢU) s s W‖:=by
  dsimp only
  rw [hurwitz_direction_self_energy,hurwitz_direction_self_energy]
  simp_rw [hurwitz_centered_profile_swap p (p^2) U hu]
  exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun a=>‖hurwitzCenteredRayProfile p U s (hurwitzSignedRayWeight p (p^2)) a‖^2)

private theorem geom {P Q L:ℝ} (pp:0≤P) (qp:0≤Q) (lp:0<L) :
    sqrt (P*L^(1/4:ℝ))*sqrt (Q*L^(5/4:ℝ))=(sqrt P*sqrt Q)*L^(3/4:ℝ):=by
  rw [sqrt_mul pp,sqrt_mul qp]
  have h {a:ℝ}:sqrt (L^a)=L^(a*(1/2:ℝ)):=by rw [sqrt_eq_rpow,←rpow_mul lp.le]
  rw [h,h,show sqrt P*L^((1/4:ℝ)*(1/2))*(sqrt Q*L^((5/4:ℝ)*(1/2)))=
    sqrt P*sqrt Q*(L^((1/4:ℝ)*(1/2))*L^((5/4:ℝ)*(1/2))) by ring,←rpow_add lp];norm_num

end YoungWu
end

-- OppositeAngularBoundary
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

open private difference_flat from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

theorem hurwitz_direction_union_energy (p:ℕ) [Fact p.Prime] (N:ℕ) {A B:Finset (ℕ×ℕ)}
    (dis:Disjoint A B) (s:Bool):
    let W:=hurwitzSignedRayWeight p N
    let e:=fun X=>‖hurwitzSignedPairDiscrepancy p (X×ˢX) s s W‖
    e (A∪B)≤2*(e A+e B):=by
  intro W e
  dsimp only [e]
  simp_rw [hurwitz_direction_self_energy]
  have add (a:ZMod p):hurwitzCenteredRayProfile p (A∪B) s W a=
      hurwitzCenteredRayProfile p A s W a+hurwitzCenteredRayProfile p B s W a:=sum_union dis
  simp_rw [add]
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum;intro a _
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (hurwitzCenteredRayProfile p A s W a) (hurwitzCenteredRayProfile p B s W a)) 2
  exact h.trans (by nlinarith only [sq_nonneg (‖hurwitzCenteredRayProfile p A s W a‖-‖hurwitzCenteredRayProfile p B s W a‖)])

private noncomputable def opp (p:ℕ) [Fact p.Prime] (s t:Bool) (X Y:Finset (ℕ×ℕ)):ℂ:=
  hurwitzDistinctPhysicalDiscrepancy p (X×ˢY.image Prod.swap) s t (hurwitzSignedRayWeight p (p^2))

private theorem opp_sum (p:ℕ) [Fact p.Prime] (s t:Bool) (X Y:Finset (ℕ×ℕ)):
    let W:=hurwitzSignedRayWeight p (p^2)
    opp p s t X Y=∑u∈X,∑v∈Y,
      (W (u,s)*conj (W (v.swap,t)))*(((if u≠v.swap ∧ hurwitzSignedRayResidue p (u,s)=hurwitzSignedRayResidue p (v.swap,t)
      then (1:ℝ) else 0)-1/p:ℝ):ℂ):=by
  intro W;unfold opp hurwitzDistinctPhysicalDiscrepancy
  rw [sum_product]
  apply sum_congr rfl;intro u _
  rw [sum_image Prod.swap_injective.injOn]

private theorem opp_by_energy (p:ℕ) [Fact p.Prime] (s t:Bool) {X Y:Finset (ℕ×ℕ)}
    (hx:X⊆hurwitzForwardRays p) (hy:Y⊆hurwitzForwardRays p) :
    let W:=hurwitzSignedRayWeight p (p^2)
    let en:=fun (U:Finset (ℕ×ℕ)) (b:Bool)=>‖hurwitzSignedPairDiscrepancy p (U×ˢU) b b W‖
    ‖opp p s t X Y‖≤ sqrt (en X s)*sqrt (en Y t):=by
  intro W en
  have eq:opp p s t X Y=hurwitzSignedPairDiscrepancy p (X×ˢY.image Prod.swap) s t W:=by
    unfold opp hurwitzDistinctPhysicalDiscrepancy
    rw [difference_flat]
    apply sum_congr rfl;intro z hz
    obtain ⟨a,b⟩:=mem_product.mp hz
    obtain ⟨v,hv,wh⟩:=mem_image.mp b
    have q:z∈hurwitzPhysicalOppositePairs p:=mem_product.mpr ⟨hx a,mem_image.mpr ⟨v,hy hv,wh⟩⟩
    have ne:z.1≠z.2:=(hurwitz_physical_opposite_facts q).2.2.2
    by_cases e:hurwitzSignedRayResidue p (z.1,s)=hurwitzSignedRayResidue p (z.2,t)
    · rw [ite_eq_left ⟨ne,e⟩,ite_eq_left e]
    · rw [ite_eq_right (fun h=>e h.2),ite_eq_right e]
  rw [eq]
  apply (hurwitz_direction_geometric_mean ..).trans_eq
  rw [swap_energy p Y (hy.trans (filter_subset ..))]

theorem hurwitz_opposite_difference_energy (p:ℕ) [Fact p.Prime] {A G:Finset (ℕ×ℕ)}
    (ag:A⊆G) (gf:G⊆hurwitzForwardRays p) {e g:ℝ} (eg:e≤g)
    (small:∀s:Bool,‖hurwitzSignedPairDiscrepancy p ((G \ A)×ˢ(G \ A)) s s (hurwitzSignedRayWeight p (p^2))‖≤e)
    (large:∀s:Bool,‖hurwitzSignedPairDiscrepancy p (G×ˢG) s s (hurwitzSignedRayWeight p (p^2))‖≤g) (s t:Bool):
    let F:=fun U=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzOppositeProduct U) s t (hurwitzSignedRayWeight p (p^2))
    ‖F G-F A‖≤3*(sqrt e*sqrt g):=by
  intro F
  let E:=G \ A
  let D:=opp p s t
  have es:E⊆hurwitzForwardRays p:=sdiff_subset.trans gf
  have difX (Y:Finset (ℕ×ℕ)): D E Y+D A Y=D G Y:=by
    dsimp only [D];simp_rw [opp_sum];exact sum_sdiff ag
  have difY (X:Finset (ℕ×ℕ)): D X E+D X A=D X G:=by
    dsimp only [D];simp_rw [opp_sum];rw [←sum_add_distrib];exact sum_congr rfl (fun _ _ =>sum_sdiff ag)
  have split:F G-F A=(D E G+D G E)-D E E:=by
    change D G G-D A A=_
    rw [←difX G,←difY A,←difX E];abel
  have fg:‖D E G‖≤ sqrt e*sqrt g:=(opp_by_energy p s t es gf).trans
    (mul_le_mul (sqrt_le_sqrt (small s)) (sqrt_le_sqrt (large t)) (sqrt_nonneg _) (sqrt_nonneg _))
  have gf':‖D G E‖≤ sqrt g*sqrt e:=(opp_by_energy p s t gf es).trans
    (mul_le_mul (sqrt_le_sqrt (large s)) (sqrt_le_sqrt (small t)) (sqrt_nonneg _) (sqrt_nonneg _))
  have ee:‖D E E‖≤ sqrt e*sqrt g:=(opp_by_energy p s t es es).trans
    (mul_le_mul (sqrt_le_sqrt (small s)) (sqrt_le_sqrt ((small t).trans eg)) (sqrt_nonneg _) (sqrt_nonneg _))
  rw [split]
  rw [mul_comm (sqrt g)] at gf'
  exact (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add fg gf')) ee).trans_eq (by ring))
end YoungWu
end

-- OppositeInteriorBoundaryRate
section
open Finset Real
open scoped Classical
namespace YoungWu


private theorem short_bracket {k:ℕ} (kp:0<k):
    2^hurwitzRightDyadicIndex k≤k ∧ k≤2*2^hurwitzRightDyadicIndex k:=by
  by_cases h:1<k
  · obtain ⟨a,b⟩:=mem_Ioc.mp ((hurwitz_right_dyadic_mem h).mpr rfl);exact ⟨a.le,b⟩
  · have e:k=1:=by omega
    simp [e,hurwitzRightDyadicIndex]

theorem hurwitz_opposite_interior_boundary_energy {F:ℝ} (f0:0≤F):
    ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],
    let L:=1+log (p:ℝ)
    let T:=L^F
    let E:=hurwitzForwardWindow p T \ hurwitzOppositeInteriorRays p T
    ∀s:Bool,‖hurwitzSignedPairDiscrepancy p (E×ˢE) s s (hurwitzSignedRayWeight p (p^2))‖≤C*L^(1/4:ℝ):=by
  let B:=F+12
  have b0:0≤B:=by dsimp [B];linarith
  obtain ⟨U,u0,small⟩:=hurwitz_short_coordinate_mass (show 0≤F+4 by linarith) b0
  obtain ⟨V,v0,large⟩:=hurwitz_critical_window_energy
  obtain ⟨A,a0,close⟩:=enclosure f0 b0
  let D:ℝ:=(1+6/(1/4:ℝ))^6
  have d0:0≤D:=by norm_num [D]
  refine ⟨2*(U*D+V*A),by positivity,?_⟩
  intro p _ L T E s
  let G:=hurwitzForwardWindow p T
  let K (v:ℕ×ℕ):ℝ:=((2^hurwitzRightDyadicIndex v.2:ℕ):ℝ)
  let X:=E.filter fun v=>K v≤16*T
  let Y:=E \ X
  have gx:X⊆G:=(filter_subset ..).trans sdiff_subset
  have gy:Y⊆G:=sdiff_subset.trans sdiff_subset
  have lp: (3/2:ℝ)≤L:=by
    have m:=log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ)≤p by exact_mod_cast (Fact.out:p.Prime).two_le)
    dsimp only [L];linarith only [m,Real.log_two_gt_d9]
  have l1 : 1≤L:=by linarith
  have t1:1≤T:=one_le_rpow l1 f0
  have b1:1≤L^B:=one_le_rpow l1 b0
  have margin:32*T≤L^B:=by
    have m:(32:ℝ)≤L^12:=(by norm_num : (32:ℝ)≤(3/2:ℝ)^12).trans (pow_le_pow_left₀ (by norm_num) lp 12)
    dsimp only [B];rw [rpow_add (by linarith),rpow_ofNat];exact (mul_le_mul_of_nonneg_right m (zero_le_one.trans t1)).trans_eq (mul_comm ..)
  have kb {v:ℕ×ℕ} (h:v∈G):K v≤(v.2:ℝ) ∧ (v.2:ℝ)≤2*K v:=by
    have kp:=(hurwitz_second_ray_facts (mem_filter.mp (mem_filter.mp h).1).1).2.1
    have z:=short_bracket kp
    dsimp only [K];exact ⟨by exact_mod_cast z.1,by exact_mod_cast z.2⟩
  have low {v:ℕ×ℕ} (x:v∈X):HurwitzShortCoordinateWindow p (F+4) B v:=by
    obtain ⟨_,a,b⟩:=hurwitz_full_window_actual_area f0 G (Or.inl rfl) (gx x)
    have q:= (mem_filter.mp x).2
    have z: (v.2:ℝ)≤32*T:=by linarith only [(kb (gx x)).2,q]
    exact ⟨a,b,(Nat.cast_le.mpr (min_le_right ..)).trans (z.trans margin)⟩
  have tall (v:ℕ×ℕ) (y:v∈Y):sqrt (p:ℝ)/L^B≤(v.2:ℝ):=by
    obtain ⟨e,nx⟩:=mem_sdiff.mp y
    have nlo:16*T<K v:=lt_of_not_ge (fun h=>nx (mem_filter.mpr ⟨e,h⟩))
    have nh: sqrt (p:ℝ)≤K v*(16*T):=le_of_not_gt (fun h=>(mem_sdiff.mp e).2 (mem_filter.mpr ⟨gy y,nlo,h⟩))
    apply (div_le_iff₀ (zero_lt_one.trans_le b1)).mpr
    apply nh.trans
    exact mul_le_mul (kb (gy y)).1 (by linarith only [margin,t1]) (by positivity) (Nat.cast_nonneg _)
  let W:=hurwitzSignedRayWeight p (p^2)
  let en (S:Finset (ℕ×ℕ)):=‖hurwitzSignedPairDiscrepancy p (S×ˢS) s s W‖
  have ex:en X≤(U*D)*L^(1/4:ℝ):=by
    have units:X⊆hurwitzUnitRays p (p^2):=gx.trans (filter_subset ..)
    have b:=small p (X×ˢX) (product_subset_product units units)
      (fun z hz=>⟨low (mem_product.mp hz).1,low (mem_product.mp hz).2⟩) s s
    exact (hurwitz_discrepancy_le_absolute_cell p _ s s).trans (b.trans
      ((mul_le_mul_of_nonneg_left (hurwitz_log_six (by norm_num : (0:ℝ)<1/4) l1) u0).trans_eq (by dsimp only [D];ring)))
  have ey:en Y≤(V*A)*L^(1/4:ℝ):=by
    have b:=large p t1 b1 Y gy tall s
    rw [mul_assoc V] at b
    exact b.trans ((mul_le_mul_of_nonneg_left (close l1) v0).trans_eq (mul_assoc ..).symm)
  have sub:X⊆E:=filter_subset ..
  have union:X∪Y=E:=union_sdiff_of_subset sub
  have dis:Disjoint X Y:=disjoint_left.mpr (fun _ x y=>(mem_sdiff.mp y).2 x)
  have mix:=hurwitz_direction_union_energy p (p^2) dis s
  rw [union] at mix
  change en E≤_
  change en E≤2*(en X+en Y) at mix
  exact mix.trans (by nlinarith only [ex,ey])
end YoungWu
end

-- OppositeDirectionReality
section
open Finset
open scoped Classical ComplexConjugate
namespace YoungWu


theorem hurwitz_opposite_mass_swap (p:ℕ) (s t:Bool) :
    conj (hurwitzTrueOppositeMass p s t)=hurwitzTrueOppositeMass p t s:=by
  by_cases hp:p.Prime
  · let _ : Fact p.Prime:=⟨hp⟩
    let A:=hurwitzForwardRays p
    have side (a:ℕ×ℕ) (ha:a∈A) (b:ℕ×ℕ) (hb:b∈A) :
        conj (point p s t a b.swap)=point p t s b a.swap:=by
      have ev:point p t s b.swap a=point p t s b a.swap:=by
        have bs:b∈hurwitzUnitRays p (p^2):=(mem_filter.mp hb).1
        have asw:a.swap∈hurwitzUnitRays p (p^2):=by
          have ins:a.swap∈hurwitzNonsquareRays p:=by rw [hurwitz_nonsquare_orientations];exact mem_union_right _ (mem_image_of_mem _ ha)
          exact (mem_erase.mp ins).2
        simpa only [Prod.swap_swap] using (swap_point p t s bs asw)
      rw [←ev];unfold point
      simp only [map_mul,Complex.conj_conj,Complex.conj_ofReal]
      have e: (a≠b.swap ∧ hurwitzSignedRayResidue p (a,s)=hurwitzSignedRayResidue p (b.swap,t)) ↔
          (b.swap≠a ∧ hurwitzSignedRayResidue p (b.swap,t)=hurwitzSignedRayResidue p (a,s)) :=and_congr ne_comm eq_comm
      rw [if_congr e rfl rfl];ring
    unfold hurwitzTrueOppositeMass;rw [dite_eq_left hp,dite_eq_left hp]
    simp only [product_discrepancy,map_sum]
    change (∑a∈A,∑v∈A.image Prod.swap,conj (point p s t a v))=∑b∈A,∑u∈A.image Prod.swap,point p t s b u
    simp_rw [sum_image (fun _ _ _ _ eq=>Prod.swap_injective eq)]
    rw [sum_comm];exact sum_congr rfl fun b hb=>sum_congr rfl fun a ha=>side a ha b hb
  · simp [hurwitzTrueOppositeMass,hp]

theorem hurwitz_opposite_sum_real (p:ℕ) :
    ((hurwitzFourSignMass hurwitzTrueOppositeMass p).re:ℂ)=hurwitzFourSignMass hurwitzTrueOppositeMass p:=by
  let x:=hurwitzFourSignMass hurwitzTrueOppositeMass p
  have eq:conj x=x:=by dsimp only [x,hurwitzFourSignMass];simp only [map_add,hurwitz_opposite_mass_swap];ring
  have im:=congrArg Complex.im eq
  simp only [Complex.conj_im] at im
  apply Complex.ext
  · rfl
  · change 0=x.im;linarith only [im]

end YoungWu
end

-- OppositeLinearCriterion
section
open Real MeasureTheory Filter
open scoped Topology
namespace YoungWu

noncomputable def hurwitzConductorMoment (p:ℕ):ℝ :=
  if hp:p.Prime then letI : Fact p.Prime:=⟨hp⟩; centralMoment p else 0

noncomputable def hurwitzUpperDiagonalPolynomial (p:ℕ):ℝ :=
  hurwitzPolynomial hurwitzExactDiagonalCoefficients p-
    hurwitzExactDiagonalCoefficients 1*log (p:ℝ)-hurwitzExactDiagonalCoefficients 0

theorem hurwitz_upper_diagonal_polynomial (p:ℕ) :
    hurwitzUpperDiagonalPolynomial p=hurwitzExactDiagonalCoefficients 2*(log (p:ℝ))^2+
      hurwitzExactDiagonalCoefficients 3*(log (p:ℝ))^3+hurwitzExactDiagonalCoefficients 4*(log (p:ℝ))^4:=by
  unfold hurwitzUpperDiagonalPolynomial hurwitzPolynomial;simp only [Fin.sum_univ_succ];norm_num;ring

private theorem prime_log : Tendsto (fun p:ℕ=>log (p:ℝ)) hurwitzPrimeConductorFilter atTop:=by
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

private theorem prime_event : ∀ᶠ p:ℕ in hurwitzPrimeConductorFilter,p.Prime∧3≤p:=
  ((eventually_principal.mpr (fun _ h=>h)).filter_mono (show hurwitzPrimeConductorFilter≤Filter.principal {p:ℕ|p.Prime} from inf_le_right)).and
    ((eventually_ge_atTop 3).filter_mono inf_le_left)

private theorem direction_error_limit :
    let F (p:ℕ):=2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re
    let O (p:ℕ):=2*(hurwitzFourSignMass hurwitzTrueOppositeMass p).re
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzPolynomial hurwitzExactDiagonalCoefficients p-F p-O p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 0) :=by
  intro F O
  obtain ⟨C,c0,B⟩:=hurwitz_full_four_direction_transfer (1/28) (by norm_num)
  have lim:=tendsto_inv_atTop_zero.comp (prime_log)
  have limC:Tendsto (fun p:ℕ=>C*(log (p:ℝ))⁻¹) hurwitzPrimeConductorFilter (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using lim.const_mul C
  apply squeeze_zero_norm' _ limC
  filter_upwards [prime_event] with p hp
  let _ : Fact p.Prime:=⟨hp.1⟩
  have p1:1≤(p:ℝ):=by exact_mod_cast hp.1.one_le
  have p2:1<(p:ℝ):=by exact_mod_cast hp.1.one_lt
  have b:=B p hp.2
  have c:(p:ℝ)^(-(1/14:ℝ)+1/28)≤1:=Real.rpow_le_one_of_one_le_of_nonpos p1 (by norm_num)
  have ub:=b.trans (mul_le_of_le_one_right c0.le c)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (log_pos p2),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (log_pos p2).le)
  simpa only [hurwitzConductorMoment,dite_eq_left hp.1,F,O] using ub

theorem hurwitz_linear_difference_limit :
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ)-
      2*(hurwitzFourSignMass hurwitzTrueOppositeMass p).re/log (p:ℝ)) hurwitzPrimeConductorFilter
      (𝓝 hurwitzWuCandidateLinear.re) := by
  have R:=direction_error_limit
  have fwd: Tendsto (fun p:ℕ=>2*(hurwitzFourSignMass hurwitzTrueForwardMass p).re/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 (hurwitzWuCandidateLinear.re-hurwitzExactDiagonalCoefficients 1)) :=by
    have h:=Complex.continuous_re.continuousAt.tendsto.comp hurwitz_true_forward_total_computed
    simpa only [Function.comp_def,hurwitzFourSignMass,Complex.sub_re,Complex.ofReal_re,div_eq_mul_inv,
      ←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,Complex.im_ofNat,Complex.re_ofNat,mul_zero,zero_mul,sub_zero] using h
  have constant:Tendsto (fun p:ℕ=>hurwitzExactDiagonalCoefficients 0/log (p:ℝ)) hurwitzPrimeConductorFilter (𝓝 0):=by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp prime_log).const_mul (hurwitzExactDiagonalCoefficients 0)
  have combined:=(((R.add fwd).add constant).add_const (hurwitzExactDiagonalCoefficients 1))
  rw [zero_add,add_zero,sub_add_cancel] at combined
  apply combined.congr'
  filter_upwards [prime_event] with p hp
  have lp : log (p:ℝ)≠0:=(log_pos (by exact_mod_cast hp.1.one_lt : 1<(p:ℝ))).ne'
  dsimp only [hurwitzUpperDiagonalPolynomial]
  field_simp;ring

theorem hurwitz_wu_linear_iff_opposite :
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re) ↔
    Tendsto (fun p:ℕ=>(hurwitzFourSignMass hurwitzTrueOppositeMass p).re/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 0) :=by
  let a(p:ℕ):=(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ)
  let b(p:ℕ):=(hurwitzFourSignMass hurwitzTrueOppositeMass p).re/log (p:ℝ)
  have lim:Tendsto (fun p=>a p-2*b p) hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re):=by
    simpa only [a,b,mul_div_assoc] using hurwitz_linear_difference_limit
  constructor
  · intro h
    have l:=((h.sub lim).const_mul (1/2:ℝ))
    rw [sub_self,mul_zero] at l
    apply l.congr;intro p;change (1/2:ℝ)*(a p-(a p-2*b p))=b p;ring
  · intro h
    have l:=lim.add (h.const_mul 2)
    rw [mul_zero,add_zero] at l
    apply l.congr;intro p;change (a p-2*b p)+2*b p=a p;ring

theorem hurwitz_wu_linear_iff_opposite_complex :
    Tendsto (fun p:ℕ=>(hurwitzConductorMoment p-hurwitzUpperDiagonalPolynomial p)/log (p:ℝ))
      hurwitzPrimeConductorFilter (𝓝 hurwitzWuCandidateLinear.re) ↔
    Tendsto (fun p:ℕ=>hurwitzFourSignMass hurwitzTrueOppositeMass p/(log (p:ℝ):ℂ))
      hurwitzPrimeConductorFilter (𝓝 0) :=by
  rw [hurwitz_wu_linear_iff_opposite]
  let f(p:ℕ):=(hurwitzFourSignMass hurwitzTrueOppositeMass p).re/log (p:ℝ)
  have eq (p:ℕ): (f p:ℂ)=hurwitzFourSignMass hurwitzTrueOppositeMass p/(log (p:ℝ):ℂ):=by
    dsimp only [f];rw [Complex.ofReal_div,hurwitz_opposite_sum_real]
  constructor
  · intro H
    have h:Tendsto (fun p:ℕ=>(f p:ℂ)) hurwitzPrimeConductorFilter (𝓝 0):=by
      simpa only [Function.comp_def,f,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp H
    exact h.congr eq
  · intro H
    change Tendsto f hurwitzPrimeConductorFilter (𝓝 0)
    have h:Tendsto (fun p:ℕ=>(f p:ℂ)) hurwitzPrimeConductorFilter (𝓝 0):=H.congr (fun p=>(eq p).symm)
    simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using (Complex.continuous_re.tendsto 0).comp h

end YoungWu
end

-- LowInteriorGrid
section
open Finset Real
open scoped Classical
namespace YoungWu
open private grid_card polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

abbrev hurwitzGridShort (a:ℕ×ℕ) : ℝ := ((2^a.2:ℕ):ℝ)

private theorem aperture (p:ℕ) [Fact p.Prime] (j:ℕ) :
    16*(1+log (p:ℝ))^j≤(1+log (p:ℝ))^(j+8) := by
  have two: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
  have l:=log_le_log (by norm_num : 0<(2:ℝ)) two
  have half:(3/2:ℝ)≤1+log p:=by linarith only [l,Real.log_two_gt_d9]
  have eight:16≤(1+log (p:ℝ))^8:=(show (16:ℝ)≤(3/2:ℝ)^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) half 8)
  rw [pow_add,mul_comm 16]
  exact mul_le_mul_of_nonneg_left eight (pow_nonneg (by linarith only [half]) _)

theorem hurwitz_low_interior_grid (j:ℕ) : ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],
    ∀ (S:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),
    S⊆hurwitzOppositeInteriorGrid p ((1+log (p:ℝ))^j) →
    (∀i∈S,max (hurwitzGridShort i.1) (hurwitzGridShort i.2)≤(p:ℝ)^(8/25:ℝ)) →
    (∑i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-(1/1200:ℝ)) := by
  obtain ⟨C,c0,est⟩:=hurwitz_low_regular_grid (j+8)
  refine ⟨C,c0,fun p _ S s t sub cap=>est p S s t (fun i hi=>?_)⟩
  let T:=(1+log (p:ℝ))^j
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have t1:1≤T:=one_le_pow₀ (by linarith [log_nonneg p1])
  obtain ⟨a,b⟩:=mem_product.mp (sub hi)
  obtain ⟨h,k,_,x,y⟩:=hurwitz_opposite_interior_geometry p t1 a
  obtain ⟨v,l,_,u,w⟩:=hurwitz_opposite_interior_geometry p t1 b
  have range:4*T*p≤16*T*p:=by nlinarith only [mul_nonneg (zero_le_one.trans t1) (Nat.cast_nonneg (α:=ℝ) p)]
  exact ⟨16*T,by linarith,aperture p j,⟨h,k,v,l,x,u,y.trans range,w.trans range,
    (le_max_left ..).trans (cap i hi),(le_max_right ..).trans (cap i hi)⟩⟩

private theorem box_separation {ε:ℝ} (ep:0<ε) :
    ∃ A:ℝ,0≤A ∧ ∀ {B:ℝ},1≤B → ∀ (p H K V L:ℕ) [Fact p.Prime],
    0<H → 0<K → 0<V → 0<L → 2*H<p → 2*K<p → 2*V<p → 2*L<p →
    (p:ℝ)≤B*((H:ℝ)*K) → (p:ℝ)≤B*((V:ℝ)*L) →
    (H:ℝ)*K≤B*p → (V:ℝ)*L≤B*p → K≤H → L≤V →
    min (K:ℝ) L*(p:ℝ)^(1/100:ℝ) ≤ max (K:ℝ) L → ∀s t:Bool,
    ‖hurwitzFiniteOppositeBox p H K V L s t‖≤(133*A)*B^4*(p:ℝ)^(ε-1/100) := by
  obtain ⟨A,a0,f⟩:=hurwitz_unequal_radial_uniform ep
  refine ⟨A,a0,fun {B} b1 p H K V L _ hp kp vp lp ph pk pv pl hl vl hu vu kh lv gap s t=>?_⟩
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have bk:=zero_le_one.trans b1
  have qeq:(16*B^2)^(3/2:ℝ)=64*B^3:=by
    rw [mul_rpow (by norm_num : (0:ℝ)≤16) (sq_nonneg B),←rpow_natCast_mul bk]
    have x:(16:ℝ)^(3/2:ℝ)=64:=by rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,←rpow_natCast_mul (by norm_num : 0≤(2:ℝ))];norm_num
    rw [x];norm_num
  have coeff:1+4*B+2*(16*B^2)^(3/2:ℝ)*B≤133*B^4:=by
    rw [qeq]
    have h:B≤B^4:=by simpa only [pow_one] using pow_le_pow_right₀ b1 (by decide:1≤4)
    nlinarith only [h,one_le_pow₀ b1 (n:=4)]
  have pay {k l:ℕ} (lp:0<l) (leq:(k:ℝ)*(p:ℝ)^(1/100:ℝ)≤l):
      A*(1+4*B+2*(16*B^2)^(3/2:ℝ)*B)*((p:ℝ)^ε*((k:ℝ)/l))≤133*A*B^4*(p:ℝ)^(ε-1/100) := by
    have lr:=Nat.cast_pos (α:=ℝ).mpr lp
    have rate:(k:ℝ)/l≤(p:ℝ)^(-(1/100:ℝ)):=by
      rw [rpow_neg pp.le,←one_div,div_le_div_iff₀ lr (rpow_pos_of_pos pp _)];simpa using leq
    calc
      _ ≤ A*(133*B^4)*((p:ℝ)^ε*(p:ℝ)^(-(1/100:ℝ))) := by gcongr
      _ = _ := by rw [←rpow_add pp];ring_nf
  rcases le_total K L with kl|lk
  · have r:(K:ℝ)≤L:=by exact_mod_cast kl
    rw [min_eq_left r,max_eq_right r] at gap
    exact (f b1 p H K V L hp kp vp lp ph pk pv pl hl vl hu vu lv s t).trans (pay lp gap)
  · have r:(L:ℝ)≤K:=by exact_mod_cast lk
    rw [min_eq_right r,max_eq_left r] at gap
    have e:=congrArg (fun z:ℂ=>‖z‖) (hurwitz_unequal_box_swap p H K V L ph pk pv pl s t)
    simp only [Complex.norm_conj] at e
    exact e.symm.le.trans ((f b1 p V L H K vp lp hp kp pv pl ph pk vl hl vu hu kh t s).trans (pay kp gap))

theorem hurwitz_separated_interior_grid (j:ℕ) : ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],
    ∀ (S:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),
    S⊆hurwitzOppositeInteriorGrid p ((1+log (p:ℝ))^j) →
    (∀i∈S,min (hurwitzGridShort i.1) (hurwitzGridShort i.2)*(p:ℝ)^(1/100:ℝ) ≤ max (hurwitzGridShort i.1) (hurwitzGridShort i.2)) →
    (∑i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-(1/1200:ℝ)) := by
  obtain ⟨C,c0,est⟩:=box_separation (show 0<(1/1000:ℝ) by norm_num)
  obtain ⟨U,u0,poly⟩:=polylog_loss (4+j*4) (show 0<(1/1000:ℝ) by norm_num)
  let D:ℝ:=(1+1/log 2)^4
  have d0:0≤D:=by dsimp [D];positivity
  refine ⟨D*(133*C)*16^4*U,by positivity,fun p _ S s t sub cap=>?_⟩
  let W:=1+log (p:ℝ)
  let T:=W^j
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have pp:=zero_lt_one.trans_le p1
  have t1:1≤T:=one_le_pow₀ (by dsimp only [W];linarith [log_nonneg p1])
  have range:4*T*p≤16*T*p:=by nlinarith only [mul_nonneg (zero_le_one.trans t1) pp.le]
  have card:(S.card:ℝ)≤D*W^4:=grid_card S (fun i hi=>by
    obtain ⟨a,b⟩:=mem_product.mp (sub hi)
    obtain ⟨h,k,_⟩:=hurwitz_opposite_interior_geometry p t1 a
    obtain ⟨v,l,_⟩:=hurwitz_opposite_interior_geometry p t1 b
    exact ⟨h,k,v,l⟩)
  have each (i:HurwitzFkmGridIndex) (hi:i∈S):‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖≤
      133*C*(16*T)^4*(p:ℝ)^((1/1000:ℝ)-1/100):=by
    obtain ⟨a,b⟩:=mem_product.mp (sub hi)
    obtain ⟨h,k,kh,x,y⟩:=hurwitz_opposite_interior_geometry p t1 a
    obtain ⟨v,l,lv,u,w⟩:=hurwitz_opposite_interior_geometry p t1 b
    exact est (B:=16*T) (by linarith) p _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
      h k v l x u (y.trans range) (w.trans range) (by omega) (by omega) (cap i hi) _ _
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right card (by positivity : 0≤133*C*(16*T)^4*(p:ℝ)^((1/1000:ℝ)-1/100))).trans
  calc
    _ = (D*(133*C)*16^4)*W^(4+j*4)*(p:ℝ)^((1/1000:ℝ)-1/100) := by dsimp only [T];rw [pow_add,pow_mul];ring
    _ ≤ (D*(133*C)*16^4)*(U*(p:ℝ)^(1/1000:ℝ))*(p:ℝ)^((1/1000:ℝ)-1/100) := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg pp.le _);apply mul_le_mul_of_nonneg_left (poly p1) (by positivity)
    _ = (D*(133*C)*16^4*U)*((p:ℝ)^(1/1000:ℝ)*(p:ℝ)^((1/1000:ℝ)-1/100)) := by ring
    _ ≤ _ := by rw [←rpow_add pp];gcongr;norm_num

def HurwitzHighCloseCell (p:ℕ) (i:HurwitzFkmGridIndex):Prop :=
  let K:=hurwitzGridShort i.1;let L:=hurwitzGridShort i.2
  (p:ℝ)^(8/25:ℝ) < max K L ∧ max K L < min K L*(p:ℝ)^(1/100:ℝ)

theorem hurwitz_high_close_minimum (p:ℕ) [Fact p.Prime] {i:HurwitzFkmGridIndex} (h:HurwitzHighCloseCell p i):
    (p:ℝ)^(31/100:ℝ) < min (hurwitzGridShort i.1) (hurwitzGridShort i.2) := by
  rcases hurwitz_low_or_separated_or_large (x:=hurwitzGridShort i.1) (y:=hurwitzGridShort i.2)
    (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le) with a|b|c
  · exact False.elim (h.1.not_ge a)
  · exact False.elim (h.2.not_ge b)
  · exact c

theorem hurwitz_interior_outside_high_close (j:ℕ) : ∃C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime],
    ∀ (S:Finset HurwitzFkmGridIndex) (s t:HurwitzFkmGridIndex→Bool),
    S⊆hurwitzOppositeInteriorGrid p ((1+log (p:ℝ))^j) →
    (∀i∈S,¬HurwitzHighCloseCell p i) →
    (∑i∈S,‖hurwitzFiniteOppositeGridValue p i (s i) (t i)‖)≤C*(p:ℝ)^(-(1/1200:ℝ)) := by
  obtain ⟨C,c0,low⟩:=hurwitz_low_interior_grid j
  obtain ⟨D,d0,sep⟩:=hurwitz_separated_interior_grid j
  refine ⟨D+C,by positivity,fun p _ S s t sub cap=>?_⟩
  let I:=S.filter (fun i=>max (hurwitzGridShort i.1) (hurwitzGridShort i.2)≤(p:ℝ)^(8/25:ℝ))
  have il:I⊆S:=filter_subset ..
  have lo:=low p I s t (il.trans sub) (fun i hi=>(mem_filter.mp hi).2)
  have hi:=sep p (S\I) s t ((sdiff_subset).trans sub) (fun i hi=>by
    obtain ⟨mem,out⟩:=mem_sdiff.mp hi
    have large:=lt_of_not_ge (fun x=>out (mem_filter.mpr ⟨mem,x⟩))
    exact le_of_not_gt (fun x=>cap i mem ⟨large,x⟩))
  rw [←sum_sdiff il]
  exact (add_le_add hi lo).trans_eq (by ring)

end YoungWu
end

-- NarrowInteriorCover
section
open Finset Real
open scoped Classical
namespace YoungWu

noncomputable def hurwitzCutRays (p:ℕ) [Fact p.Prime] (T:ℝ) (P:(ℕ×ℕ)→Prop):=
  (hurwitzOppositeInteriorRays p T).filter (fun v=>P (hurwitzOppositeRayIndex v))

noncomputable def hurwitzCutGrid (p:ℕ) [Fact p.Prime] (T:ℝ) (P:(ℕ×ℕ)→Prop):=
  (hurwitzOppositeInteriorGrid p T).filter (fun i=>P i.1 ∧ P i.2)

theorem hurwitz_cut_grid_cover {p:ℕ} [Fact p.Prime] {T:ℝ} (t1:1≤T) (P:(ℕ×ℕ)→Prop):
    let A:=hurwitzCutRays p T P
    let I:=hurwitzCutGrid p T P
    hurwitzOppositeProduct A⊆I.biUnion hurwitzPhysicalOppositeCell ∧
    I.biUnion hurwitzPhysicalOppositeCell⊆hurwitzPhysicalOppositePairs p ∧
    ∀z∈I.biUnion hurwitzPhysicalOppositeCell,z∉hurwitzOppositeProduct A→
      z∉hurwitzOppositeProduct (hurwitzForwardWindow p T):=by
  intro A I
  obtain ⟨inc,reg,miss⟩:=hurwitz_opposite_interior_grid_cover (p:=p) t1
  have proj {z:(ℕ×ℕ)×(ℕ×ℕ)} {i:HurwitzFkmGridIndex} (h:z∈hurwitzPhysicalOppositeCell i):
      hurwitzOppositeRayIndex z.1=i.1 ∧ hurwitzOppositeRayIndex z.2.swap=i.2:=by
    have e:=hurwitz_physical_opposite_cell_index h
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have sub:I.biUnion hurwitzPhysicalOppositeCell⊆(hurwitzOppositeInteriorGrid p T).biUnion hurwitzPhysicalOppositeCell:=by
    intro z h;obtain ⟨i,hi,c⟩:=mem_biUnion.mp h;exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,c⟩
  refine ⟨?_,sub.trans reg,?_⟩
  · intro z hz;obtain ⟨a,b⟩:=hurwitz_opposite_product_mem.mp hz
    obtain ⟨u,pu⟩:=mem_filter.mp a;obtain ⟨v,pv⟩:=mem_filter.mp b
    obtain ⟨i,hi,c⟩:=mem_biUnion.mp (inc (hurwitz_opposite_product_mem.mpr ⟨u,v⟩))
    obtain ⟨eq,es⟩:=proj c
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,eq ▸ pu,es ▸ pv⟩,c⟩
  · intro z hz no win
    have old:=not_not.mp (fun h=>miss z (sub hz) h win)
    obtain ⟨u,v⟩:=hurwitz_opposite_product_mem.mp old
    obtain ⟨i,hi,c⟩:=mem_biUnion.mp hz
    obtain ⟨eq,es⟩:=proj c
    obtain ⟨_,pu,pv⟩:=mem_filter.mp hi
    exact no (hurwitz_opposite_product_mem.mpr ⟨mem_filter.mpr ⟨u,eq.symm ▸ pu⟩,mem_filter.mpr ⟨v,es.symm ▸ pv⟩⟩)

def HurwitzNarrowShort (p:ℕ) (B:ℝ) (u:ℕ×ℕ):Prop:=
  hurwitzGridShort u*(1+log (p:ℝ))^B≤ sqrt (p:ℝ)

theorem hurwitz_narrow_flow_time {p:ℕ} [Fact p.Prime] {B:ℝ} {i:HurwitzFkmGridIndex}
    (x:HurwitzNarrowShort p B i.1) (y:HurwitzNarrowShort p B i.2):
    (1+log (p:ℝ))^(2*B)≤p/(hurwitzGridShort i.1*hurwitzGridShort i.2):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have Lp:0<1+log (p:ℝ):=by linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast (Fact.out:p.Prime).one_le)]
  apply (le_div_iff₀ (by positivity :0<hurwitzGridShort i.1*hurwitzGridShort i.2)).mpr
  rw [two_mul,rpow_add Lp]
  calc
    _=(hurwitzGridShort i.1*(1+log (p:ℝ))^B)*(hurwitzGridShort i.2*(1+log (p:ℝ))^B):=by ring
    _≤ sqrt (p:ℝ)*sqrt (p:ℝ):=mul_le_mul x y (by positivity) (sqrt_nonneg _)
    _= _:=Real.mul_self_sqrt pp.le

end YoungWu
end
