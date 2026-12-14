import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part042HeckeBoundaryMass
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox

-- HeckeRegularProfileWindow
section
open Real Matrix Finset MeasureTheory
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit
open private interval_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice

theorem hurwitz_hecke_fourier_enlarge (p q:ℕ) {S T:Finset (ℤ×ℤ)} (h:S⊆T) (w:ℤ×ℤ→ℂ)
    (van:∀z∈T,z∉S→w z=0):
    hurwitzHeckeAllModuliSlice p q S w=hurwitzHeckeAllModuliSlice p q T w:=by
  by_cases eq:q=0
  · simp [hurwitzHeckeAllModuliSlice,eq]
  let : NeZero q:=⟨eq⟩
  have e:hurwitzHeckeResidueWeight (q:=q) S w=hurwitzHeckeResidueWeight T w:=by
    funext x y;apply sum_subset h;intro z hz out;simp [van z hz out]
  simp only [hurwitzHeckeAllModuliSlice,dite_eq_right eq,e]

private theorem fourier_zero (p q:ℕ) (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ) (van:∀z∈S,w z=0):
    hurwitzHeckeAllModuliSlice p q S w=0:=by
  by_cases eq:q=0
  · simp [hurwitzHeckeAllModuliSlice,eq]
  let : NeZero q:=⟨eq⟩
  have e:hurwitzHeckeResidueWeight (q:=q) S w=0:=by
    funext x y;apply sum_eq_zero;intro z hz;simp [van z hz]
  simp [hurwitzHeckeAllModuliSlice,eq,e,hurwitzHeckeDoubleDft,ZMod.dft_apply]

private theorem window {p q:ℕ} [Fact p.Prime] (qp:0<q) {α β η:ℝ}
    (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/32) (ab:α*β≤η) (z:ℤ×ℤ)
    (h:hurwitzHeckeSliceWeight (fun g=>(hurwitzRealOverlap α β η g:ℂ)) p q z≠0):
    z∈hurwitzHeckeOffBox p α β ∧ (q:ℝ)≤(1+16*η)*p:=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have qq:0<(q:ℝ):=Nat.cast_pos.mpr qp
  have w:=hurwitz_overlap_support ap bp ep eh ab (Complex.ofReal_ne_zero.mp h)
  change HurwitzHeckeEntryWindow _ _ _ (hurwitzMatrixChart ((z.2:ℝ)/p,(q:ℝ)/p) ((z.1:ℝ)/p)) at w
  rw [hurwitz_matrix_chart_basic _ _ _ (div_pos qq pp).ne'] at w
  obtain ⟨_,x,y,d⟩:=w
  change |(z.1:ℝ)/p|≤4*α at x
  change |(z.2:ℝ)/p|≤4*β at y
  change |(q:ℝ)/p-1|≤16*η at d
  rw [abs_div,abs_of_pos pp] at x y
  have up:(q:ℝ)/p≤1+16*η:=by linarith only [(abs_le.mp d).2]
  exact ⟨mem_product.mpr ⟨(interval_mem ..).mpr ((div_le_iff₀ pp).mp x),(interval_mem ..).mpr ((div_le_iff₀ pp).mp y)⟩,(div_le_iff₀ pp).mp up⟩

theorem hurwitz_hecke_unrestricted_profile_window (p N:ℕ) [Fact p.Prime] (nn:2*p-1≤N)
    {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (ah:α≤1/8) (bh:β≤1/8) (eh:η≤1/32) (ab:α*β≤η)
    (T:Finset (ℤ×ℤ)) (sub:hurwitzHeckeOffBox p α β⊆T):
    let C:=fun g=>(hurwitzRealOverlap α β η g:ℂ)
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    (∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β (4*η),C (A i))=
      (∑j∈range N,hurwitzHeckeAllModuliSlice p (j+1) T (hurwitzHeckeSliceWeight C p (j+1)))+
      ∑y∈(hurwitzHeckeOffInterval p β).erase 0,hurwitzHeckeSliceWeight C p p (0,y):=by
  intro C A
  let W:=hurwitzHeckeSliceWeight C p
  let S:=hurwitzHeckeOffBox p α β
  have orig:=hurwitz_hecke_physical_all_moduli p ap.le bp.le ah bh (show 4*η≤1/8 by linarith)
    (show α*β≤4*η by linarith) (f:=hurwitzPositiveBump α β η) (fun x h=>hurwitz_bump_window ap bp ep (by linarith) ab h)
  apply orig.trans;apply congrArg (· + ∑y∈(hurwitzHeckeOffInterval p β).erase 0,W p (0,y))
  change (∑q∈Ico 1 (2*p),hurwitzHeckeAllModuliSlice p q S (W q))=_
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1]
  calc
    _ = ∑j∈range (2*p-1),hurwitzHeckeAllModuliSlice p (j+1) T (W (j+1)):=by
      apply sum_congr rfl;intro j _
      exact hurwitz_hecke_fourier_enlarge p _ sub _ (fun z _ out=>by by_contra nz;exact out ((window (Nat.succ_pos j) ap bp ep eh ab z nz).1))
    _ = _:=by
      apply sum_subset (range_mono nn);intro j _ out
      apply fourier_zero;intro z _
      by_contra nz
      have hi:((j+1:ℕ):ℝ)≤(1+16*η)*p:=(window (Nat.succ_pos j) ap bp ep eh ab z nz).2
      have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
      have ge:2*p≤j+1:=by have h:=mt mem_range.mpr out;omega
      have lo:2*(p:ℝ)≤((j+1:ℕ):ℝ):=by exact_mod_cast ge
      nlinarith only [hi,lo,mul_le_mul_of_nonneg_right eh pp.le,pp]

end YoungWu
end

-- HeckeRowDilation
section
open Matrix Real MeasureTheory Set
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeRowDilation (u:ℝ) (hu:0<u):HurwitzRealSL:=
  ⟨!![u⁻¹,0;0,u],by rw [Matrix.det_fin_two_of];simp [hu.ne']⟩

noncomputable def hurwitzHeckePlaneDilation (u:ℝ) (z:ℝ×ℝ):ℝ×ℝ:=(z.1*u,z.2/u)

theorem hurwitz_hecke_row_dilation (u:ℝ) (hu:0<u) (g:HurwitzRealSL) (v:ℤ×ℤ):
    hurwitzModularRow (g*hurwitzHeckeRowDilation u hu) v=
    hurwitzHeckePlaneDilation u (hurwitzModularRow g v):=by
  apply Prod.ext <;> simp only [hurwitzModularRow,hurwitzHeckePlaneDilation,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals dsimp [hurwitzHeckeRowDilation];ring

theorem hurwitz_hecke_siegel_dilation (f:ℝ×ℝ→ℂ) (u:ℝ) (hu:0<u) (g:HurwitzRealSL):
    hurwitzPrimitiveSiegel (f ∘ hurwitzHeckePlaneDilation u) g =
    hurwitzPrimitiveSiegel f (g*hurwitzHeckeRowDilation u hu):=by
  unfold hurwitzPrimitiveSiegel
  simp only [hurwitz_hecke_row_dilation,Function.comp_apply]

local instance : Countable HurwitzIntMatrix:=inferInstanceAs (Countable (Fin 2→Fin 2→ℤ))
local instance : Countable HurwitzIntSL:=Subtype.val_injective.countable
open private gamma_meas gamma_inv from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
local instance row_meas : MeasurableConstSMul HurwitzIntSL HurwitzRealSL := gamma_meas
local instance row_inv : SMulInvariantMeasure HurwitzIntSL HurwitzRealSL hurwitzProbabilityHaar := gamma_inv

theorem hurwitz_hecke_quotient_right_integral (A:HurwitzRealSL) (f:HurwitzRealSL→ℂ)
    (inv:∀ γ:HurwitzIntSL,∀g,f (γ • g)=f g):
    (∫g in hurwitzFrameDomain,f (g*A) ∂hurwitzProbabilityHaar)=
      ∫g in hurwitzFrameDomain,f g ∂hurwitzProbabilityHaar:=by
  let E:=Equiv.mulRight A
  have dom:IsFundamentalDomain HurwitzIntSL (E '' hurwitzFrameDomain) hurwitzProbabilityHaar:=by
    apply hurwitz_probability_fundamental.image_of_equiv E (hurwitz_probability_haar_right A⁻¹).quasiMeasurePreserving (Equiv.refl _)
    intro γ x;exact mul_assoc _ _ _
  exact ((hurwitz_probability_haar_right A).setIntegral_image_emb (measurableEmbedding_mulRight A) f hurwitzFrameDomain).symm.trans
    (dom.setIntegral_eq hurwitz_probability_fundamental inv)

theorem hurwitz_hecke_covariance_dilation (f h:(ℝ×ℝ)→ℂ) (u:ℝ) (hu:0<u):
    hurwitzPrimitiveCovariance (f ∘ hurwitzHeckePlaneDilation u) (h ∘ hurwitzHeckePlaneDilation u)=
    hurwitzPrimitiveCovariance f h:=by
  let A:=hurwitzHeckeRowDilation u hu
  have one (f:(ℝ×ℝ)→ℂ): (∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f (g*A) ∂hurwitzProbabilityHaar)=
    ∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g ∂hurwitzProbabilityHaar:=
    hurwitz_hecke_quotient_right_integral A _ (hurwitz_primitive_siegel_invariant f)
  have two:=hurwitz_hecke_quotient_right_integral A (fun g=>hurwitzPrimitiveSiegel f g*hurwitzPrimitiveSiegel h g)
    (fun γ g=>by rw [hurwitz_primitive_siegel_invariant,hurwitz_primitive_siegel_invariant])
  unfold hurwitzPrimitiveCovariance
  simp only [hurwitz_hecke_siegel_dilation _ _ hu]
  rw [one,one,two]

end YoungWu
end

-- PolynomialHaarCovariance
section
open Real MeasureTheory Set
open scoped Classical
namespace YoungWu

theorem hurwitz_signed_covariance_polynomial :
    ∃D:ℝ,0≤D ∧ ∀{K T a b M:ℝ},1≤K → 2*K^2≤T → 1/K≤a → a≤b → b≤K → 0≤M →
    ∀S:Set ℝ,MeasurableSet S → S⊆Set.Icc (1/K) K → ∀ω:ℝ→ℝ→ℂ,Measurable (Function.uncurry ω) →
    (∀d c,‖ω d c‖≤M) → (∀d c,ω d c≠0 → d∈Set.Icc (1/K) K ∧ |c|≤K) → ∀s neg:Bool,
    let B:=hurwitzOppositePlaneRow T a b S s
    ‖hurwitzPrimitiveCovariance (Function.uncurry ω) (if neg then B ∘ hurwitzReflectRow else B)‖≤
      D*M*K^8*(3+log (2*T*K^2))/T:=by
  obtain ⟨Z,z0,all⟩:=hurwitz_signed_opposite_covariance_uniform
  refine ⟨2*(6/π^2)*Z,by positivity,?_⟩
  intro K T a b M k1 big al ab bh m0 S sm sub ω om bound supp s neg
  obtain ⟨C,c0,cz,H⟩:=all K k1
  have kp:0<K:=zero_lt_one.trans_le k1
  have tp:0<T:=(by positivity:0<2*K^2).trans_le big
  have il:1/K≤K:=((div_le_one kp).mpr k1).trans k1
  have vA:volume.real (Icc (1/K) K)≤K:=by rw [Real.volume_real_Icc_of_le il];linarith [one_div_pos.mpr kp]
  have vS:volume.real S≤K:=(measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans vA
  have vJ:volume.real (Icc (-K) K)≤2*K:=by rw [Real.volume_real_Icc_of_le (by linarith)];linarith
  have t1:1≤T:=by nlinarith [sq_nonneg (K-1)]
  have l0:0≤3+log (2*T*K^2):=by
    have k2:1≤K^2:=one_le_pow₀ k1
    have arg:1≤2*T*K^2:=by nlinarith only [t1,k2,mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr k2)]
    linarith [log_nonneg arg]
  apply (H big al ab bh m0 S sm sub ω om bound supp s neg).trans
  calc
    _ ≤ M*((6/π^2)*((Z*K^5)*(3+log (2*T*K^2))/T)*K)*(2*K)*K:=by
      gcongr
    _ = _:=by ring

end YoungWu
end

-- HeckeFourEdges
section
open Real Finset
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

private def edges (l u r:ℕ):Finset ℕ:=Ioc l (l+r) ∪ Ioc (u-r) u
private theorem edges_card (l u r:ℕ):(edges l u r).card≤2*r:=by
  apply (Finset.card_union_le ..).trans;simp only [Nat.card_Ioc];omega

private theorem edge_or_inner {l u r n:ℕ} (h:n∈Ioc l u):
    n∈edges l u r ∨ (l+r≤n ∧ n+r≤u):=by
  by_cases a:n≤l+r
  · exact Or.inl (mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,a⟩)))
  by_cases b:n≤u-r
  · exact Or.inr ⟨by omega,by have k:=(mem_Ioc.mp h).1;omega⟩
  · exact Or.inl (mem_union.mpr (Or.inr (mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp h).2⟩)))

theorem hurwitz_four_edge_weight (L U J T r s:ℕ) (w:ℕ×ℕ→ℂ) {Z:ℝ} (z0:0≤Z)
    (bound:∀z∈hurwitzHeckePrimitiveBox L U J T,‖w z‖≤Z)
    (inner:∀z∈hurwitzHeckePrimitiveBox L U J T,L+r≤z.1→z.1+r≤U→J+s≤z.2→z.2+s≤T→w z=0):
    (∑z∈hurwitzHeckePrimitiveBox L U J T,‖w z‖)≤
        (2*(r:ℝ)*((T-J:ℕ):ℝ)+2*(s:ℝ)*((U-L:ℕ):ℝ))*Z:=by
  let S:=hurwitzHeckePrimitiveBox L U J T
  let I:=S.filter (fun z=>w z≠0)
  let H:=((edges L U r)×ˢ(Ioc J T))∪((Ioc L U)×ˢ(edges J T s))
  have inc:I⊆H:=by
    intro z hz
    obtain ⟨inS,nz⟩:=mem_filter.mp hz
    obtain ⟨m,n⟩:=mem_product.mp (mem_filter.mp inS).1
    rcases edge_or_inner (r:=r) m with l|l
    · exact mem_union.mpr (Or.inl (mem_product.mpr ⟨l,n⟩))
    rcases edge_or_inner (r:=s) n with v|v
    · exact mem_union.mpr (Or.inr (mem_product.mpr ⟨m,v⟩))
    exact False.elim (nz (inner z inS l.1 l.2 v.1 v.2))
  have card:I.card≤(2*r)*(T-J)+(U-L)*(2*s):=by
    apply (Finset.card_le_card inc).trans
    apply (Finset.card_union_le ..).trans
    rw [card_product,card_product,Nat.card_Ioc,Nat.card_Ioc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (edges_card ..)) (Nat.mul_le_mul_left _ (edges_card ..))
  have cardR:(I.card:ℝ)≤(2*(r:ℝ))*((T-J:ℕ):ℝ)+((U-L:ℕ):ℝ)*(2*(s:ℝ)):=by exact_mod_cast card
  have eq:(∑z∈S,‖w z‖)=∑z∈I,‖w z‖:=by
    symm;apply sum_subset (filter_subset ..);intro z inS exc
    have z0:w z=0:=Classical.byContradiction fun q=>exc (mem_filter.mpr ⟨inS,q⟩)
    rw [z0,norm_zero]
  rw [show (∑z∈hurwitzHeckePrimitiveBox L U J T,‖w z‖)=_ from eq]
  calc
    _≤∑_∈I,Z:=sum_le_sum fun z hz=>bound z (mem_filter.mp hz).1
    _=(I.card:ℝ)*Z:=by simp
    _≤_ := (mul_le_mul_of_nonneg_right cardR z0).trans_eq (by ring)

theorem hurwitz_hecke_four_edges (p:ℕ) [Fact p.Prime] (b:Bool) (L U J T r s:ℕ) (tp:T<p)
    (W:(ℝ×ℝ)→ℂ) (Ψ:HurwitzRealSL→ℂ) {M Z:ℝ} (bound:∀g,‖Ψ g‖≤M) (z0:0≤Z)
    (wbd:∀z∈hurwitzHeckePrimitiveBox L U J T,‖W ((z.1:ℝ),(z.2:ℝ))‖≤Z)
    (inner:∀z∈hurwitzHeckePrimitiveBox L U J T,L+r≤z.1→z.1+r≤U→J+s≤z.2→z.2+s≤T→W ((z.1:ℝ),z.2)=0):
    let F:=hurwitzHeckeSignedBoxTest p b L U J T W
    ‖hurwitzHeckeComplexAverage p (fun g=>hurwitzPrimitiveSiegel F g*Ψ g) 1‖≤
       M*((2*(r:ℝ)*((T-J:ℕ):ℝ)+2*(s:ℝ)*((U-L:ℕ):ℝ))*Z)/((p:ℝ)+1):=by
  intro F
  apply (hurwitz_hecke_boundary_mass p b L U J T tp W Ψ bound).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hurwitz_four_edge_weight L U J T r s (fun z=>W ((z.1:ℝ),z.2)) z0 wbd inner) ((norm_nonneg (Ψ 1)).trans (bound _))) (by positivity)

end YoungWu
end

-- HeckeSampleTaper
section
open Real Finset
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu
open private taper_bd from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial

noncomputable def hurwitzSampleTaper (A B ε:ℝ) (L U J T:ℕ) (z:ℝ×ℝ):ℝ:=
  hurwitzBoxTaper (L/A) (U/A) ε (z.1/A)*hurwitzBoxTaper (J/B) (T/B) ε (z.2/B)

theorem hurwitz_sample_taper_edges {A B ε:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε) (L U J T:ℕ):
    let χ:=hurwitzSampleTaper A B ε L U J T
    (∀z,0≤χ z ∧ χ z≤1) ∧ ∀z:ℕ×ℕ,
      L+⌈ε*A⌉₊≤z.1 → z.1+⌈ε*A⌉₊≤U → J+⌈ε*B⌉₊≤z.2 → z.2+⌈ε*B⌉₊≤T → χ ((z.1:ℝ),z.2)=1:=by
  intro χ
  constructor
  · intro z;exact ⟨mul_nonneg (taper_bd ..).1 (taper_bd ..).1,(mul_le_mul (taper_bd ..).2 (taper_bd ..).2 (taper_bd ..).1 zero_le_one).trans_eq (one_mul _)⟩
  · intro z h1 h2 h3 h4
    have ends (l u k:ℕ) (R:ℝ) (rp:0<R) (l1:l+⌈ε*R⌉₊≤k) (k1:k+⌈ε*R⌉₊≤u):
        (l:ℝ)/R+ε≤(k:ℝ)/R ∧ (k:ℝ)/R≤(u:ℝ)/R-ε:=by
      have l2:(l:ℝ)+(⌈ε*R⌉₊:ℝ)≤(k:ℝ):=by exact_mod_cast l1
      have k2:(k:ℝ)+(⌈ε*R⌉₊:ℝ)≤(u:ℝ):=by exact_mod_cast k1
      constructor
      · apply (le_div_iff₀ rp).mpr;rw [add_mul,div_mul_cancel₀ _ rp.ne'];linarith only [l2,Nat.le_ceil (ε*R)]
      · apply le_sub_iff_add_le.mpr;apply (le_div_iff₀ rp).mpr;rw [add_mul,div_mul_cancel₀ _ rp.ne'];linarith only [k2,Nat.le_ceil (ε*R)]
    have x:=ends L U z.1 A ap h1 h2;have y:=ends J T z.2 B bp h3 h4
    exact (congrArg₂ (·*·) (hurwitz_taper_interior ep x.1 x.2) (hurwitz_taper_interior ep y.1 y.2)).trans (one_mul _)

theorem hurwitz_sample_taper_cost (p:ℕ) [Fact p.Prime] (b:Bool) (L U J T:ℕ) (tp:T<p)
    {A B ε:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε)
    (W:(ℝ×ℝ)→ℂ) (Ψ:HurwitzRealSL→ℂ) {M Z:ℝ} (bound:∀g,‖Ψ g‖≤M) (z0:0≤Z)
    (wbd:∀z∈hurwitzHeckePrimitiveBox L U J T,‖W ((z.1:ℝ),(z.2:ℝ))‖≤Z):
    let χ:=hurwitzSampleTaper A B ε L U J T
    let F:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p b L U J T W)
    let G:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p b L U J T (fun z=>(χ z:ℂ)*W z))
    ‖hurwitzHeckeComplexAverage p (fun g=>F g*Ψ g) 1-hurwitzHeckeComplexAverage p (fun g=>G g*Ψ g) 1‖≤
      M*((2*(⌈ε*A⌉₊:ℝ)*((T-J:ℕ):ℝ)+2*(⌈ε*B⌉₊:ℝ)*((U-L:ℕ):ℝ))*Z)/((p:ℝ)+1):=by
  intro χ F G
  let D:=fun z:ℝ×ℝ=>(1-(χ z:ℂ))*W z
  let P:=fun V:(ℝ×ℝ)→ℂ=>hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p b L U J T V)
  let S:=hurwitzHeckePrimitiveBox L U J T
  have q (f:(ℝ×ℝ)→ℂ) (i:HurwitzHeckeLine p):P f (hurwitzHeckeRowRepresentative i)=
      hurwitzHeckePacket i (hurwitzHeckeSignedUnit p b) S (fun z=>f ((z.1:ℝ),z.2)):=
    hurwitz_hecke_signed_box_sample i b L U J T tp f
  have eq (i:HurwitzHeckeLine p):
      F (hurwitzHeckeRowRepresentative i)-G (hurwitzHeckeRowRepresentative i)=P D (hurwitzHeckeRowRepresentative i):=by
    change P W _-P (fun z=>(χ z:ℂ)*W z) _=_
    rw [q,q,q];unfold hurwitzHeckePacket;rw [←sum_sub_distrib]
    apply sum_congr rfl;intro z _;dsimp only [D];ring
  have samp:hurwitzHeckeComplexAverage p (fun g=>F g*Ψ g) 1-hurwitzHeckeComplexAverage p (fun g=>G g*Ψ g) 1=
      hurwitzHeckeComplexAverage p (fun g=>P D g*Ψ g) 1:=by
    simp only [hurwitzHeckeComplexAverage,mul_one,←smul_sub,←sum_sub_distrib]
    congr 1;apply sum_congr rfl;intro i _;rw [←sub_mul,eq]
  rw [samp]
  have bd:=hurwitz_sample_taper_edges ap bp ep L U J T
  apply hurwitz_hecke_four_edges p b L U J T ⌈ε*A⌉₊ ⌈ε*B⌉₊ tp D Ψ bound z0 _ _
  · intro z hz;let x:ℝ×ℝ:=((z.1:ℝ),z.2)
    change ‖(1-(χ x:ℂ))*W x‖≤_
    rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (bd.1 x).2)]
    exact (mul_le_mul (sub_le_self _ (bd.1 x).1) (wbd z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro z _ a c j n;dsimp only [D];rw [show χ ((z.1:ℝ),z.2)=1 from bd.2 z a c j n,Complex.ofReal_one,sub_self,zero_mul]

end YoungWu
end

-- HeckeActualTaper
section
open Real MeasureTheory Set
open scoped Classical ComplexConjugate
namespace YoungWu
open private taper_pos from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial

theorem hurwitz_tapered_physical_row (p:ℕ) [Fact p.Prime] (neg s:Bool) (L U J T:ℕ)
    {A B ε:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε):
    let r:=sqrt (p:ℝ)
    let χ:=hurwitzBoxCutoff neg A B ε (J/(A*r)) (T/(A*r)) (L/(B*r)) (U/(B*r))
    let f:=hurwitzHeckeSignedBoxTest p neg L U J T (fun z=>(hurwitzSampleTaper (B*r) (A*r) ε L U J T z:ℂ)*hurwitzHeckePhysicalAreaProfile p s z)
    f=fun v=>hurwitzSmoothSignedRow s χ v/(r:ℂ):=by
  intro r χ f
  have rp:0<r:=sqrt_pos.mpr (by exact_mod_cast (Fact.out:p.Prime).pos)
  have ar:=mul_pos ap rp;have br:=mul_pos bp rp
  funext v
  let y:=v.1*r
  let V:=if neg then -v.2 else v.2
  let x:=V*r
  let a:=hurwitzBoxTaper (J/(A*r)) (T/(A*r)) ε (v.1/A)
  let b:=hurwitzBoxTaper (L/(B*r)) (U/(B*r)) ε (V/B)
  have ex: x/(B*r)=V/B:=by dsimp only [x];field_simp
  have ey: y/(A*r)=v.1/A:=by dsimp only [y];field_simp
  have taper:hurwitzSampleTaper (B*r) (A*r) ε L U J T (x,y)=a*b:=by
    unfold hurwitzSampleTaper;rw [ex,ey];exact mul_comm _ _
  have ca:χ v=((a*b:ℝ):ℂ):=rfl
  have scale:x*y/(p:ℝ)=v.1*V:=by
    have rr:r*r=(p:ℝ):=Real.mul_self_sqrt (Nat.cast_nonneg p)
    dsimp only [x,y];apply (div_eq_iff (Nat.cast_pos.mpr (Fact.out:p.Prime).pos).ne').mpr
    rw [←rr];ring
  change (if (L:ℝ)<x ∧ x≤U ∧ (J:ℝ)<y ∧ y≤T then ((hurwitzSampleTaper (B*r) (A*r) ε L U J T (x,y):ℝ):ℂ)*hurwitzHeckePhysicalAreaProfile p s (x,y) else 0)=χ v*hurwitzNormalizedSignedProfile s (v.1*|v.2|)/(r:ℂ)
  rw [taper,ca]
  by_cases nz:a*b=0
  · simp only [nz,Complex.ofReal_zero,zero_mul,zero_div,ite_self]
  obtain ⟨na,nb⟩:=mul_ne_zero_iff.mp nz
  obtain ⟨yl,yu⟩:=taper_pos ep na;obtain ⟨xl,xu⟩:=taper_pos ep nb
  rw [←ey] at yl yu;rw [←ex] at xl xu
  have lo:(L:ℝ)<x:=(div_lt_div_iff_of_pos_right br).mp xl
  have up:x≤(U:ℝ):=((div_lt_div_iff_of_pos_right br).mp xu).le
  have low:(J:ℝ)<y:=(div_lt_div_iff_of_pos_right ar).mp yl
  have high:y≤(T:ℝ):=((div_lt_div_iff_of_pos_right ar).mp yu).le
  have vp:0<V:=(mul_pos_iff_of_pos_right rp).mp ((Nat.cast_nonneg L).trans_lt lo)
  have va:|v.2|=V:=by
    cases neg
    · exact abs_of_pos vp
    · exact abs_of_neg (neg_pos.mp vp)
  rw [ite_eq_left ⟨lo,up,low,high⟩]
  change ((a*b:ℝ):ℂ)*(hurwitzNormalizedSignedProfile s (x*y/p)/(r:ℂ))=_
  rw [scale,va];ring

end YoungWu
end

-- HeckeSignedTaper
section
open Real Finset MeasureTheory
open scoped Classical MatrixGroups ComplexConjugate YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeBranchWeight (p:ℕ) (s conjugate:Bool) (z:ℝ×ℝ):ℂ:=
  if conjugate then conj (hurwitzHeckeUnitArea p s z) else hurwitzHeckeUnitArea p s z

theorem hurwitz_hecke_branch_positive {p:ℕ} (pp:0<p) (s conjugate:Bool) {x y:ℝ} (xp:0<x) (yp:0<y):
    hurwitzHeckeBranchWeight p s conjugate (x,y)=hurwitzNormalizedSignedProfile s (x*y/(p:ℝ)):=by
  cases conjugate
  · rfl
  · exact hurwitz_signed_profile_conj s (div_pos (mul_pos xp yp) (Nat.cast_pos.mpr pp))

theorem hurwitz_tapered_unit_row (p:ℕ) [Fact p.Prime] (neg s conjugate:Bool) (L U J T:ℕ)
    {A B ε:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε):
    let r:=sqrt (p:ℝ)
    let χ:=hurwitzBoxCutoff neg A B ε (J/(A*r)) (T/(A*r)) (L/(B*r)) (U/(B*r))
    hurwitzHeckeSignedBoxTest p neg L U J T (fun z=>(hurwitzSampleTaper (B*r) (A*r) ε L U J T z:ℂ)*hurwitzHeckeBranchWeight p s conjugate z)
      =hurwitzSmoothSignedRow s χ:=by
  intro r χ
  have pp:0<p:=(Fact.out:p.Prime).pos
  have rn: (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr pp)).ne'
  funext v
  have eq:=congrFun (hurwitz_tapered_physical_row p neg s L U J T ap bp ep) v
  let x:=(if neg then -v.2 else v.2)*r
  let y:=v.1*r
  let w:ℂ:=hurwitzSampleTaper (B*r) (A*r) ε L U J T (x,y)
  let h:Prop:=(L:ℝ)<x ∧ x≤U ∧ (J:ℝ)<y ∧ y≤T
  change (if h then w*hurwitzHeckePhysicalAreaProfile p s (x,y) else 0)=hurwitzSmoothSignedRow s χ v/(r:ℂ) at eq
  change (if h then w*hurwitzHeckeBranchWeight p s conjugate (x,y) else 0)=_
  by_cases active:h
  · rw [ite_eq_left active] at eq ⊢
    have x0:0<x:=(Nat.cast_nonneg L).trans_lt active.1
    have y0:0<y:=(Nat.cast_nonneg J).trans_lt active.2.2.1
    rw [hurwitz_hecke_branch_positive pp s conjugate x0 y0]
    change w*(hurwitzNormalizedSignedProfile s (x*y/p)/(r:ℂ))=_ at eq
    rwa [←mul_div_assoc,div_left_inj₀ rn] at eq
  · rw [ite_eq_right active] at eq ⊢
    exact ((div_eq_zero_iff.mp eq.symm).resolve_right rn).symm

theorem hurwitz_true_sample_taper :
    ∃D:ℝ,0≤D ∧ ∀(p:ℕ) [Fact p.Prime] (neg s conjugate:Bool) (L U J T:ℕ),T<p →
    ∀{P ε A B M:ℝ},1≤P→0<ε→0<A→0<B→(p:ℝ)/P≤(L:ℝ)*J→∀Ψ:HurwitzRealSL→ℂ,(∀g,‖Ψ g‖≤M)→
    let W:=hurwitzHeckeBranchWeight p s conjugate
    let χ:=hurwitzSampleTaper A B ε L U J T
    let F:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg L U J T W)
    let G:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg L U J T (fun z=>(χ z:ℂ)*W z))
    ‖hurwitzHeckeComplexAverage p (fun g=>F g*Ψ g) 1-hurwitzHeckeComplexAverage p (fun g=>G g*Ψ g) 1‖≤
     M*((2*(⌈ε*A⌉₊:ℝ)*((T-J:ℕ):ℝ)+2*(⌈ε*B⌉₊:ℝ)*((U-L:ℕ):ℝ))*(D*P^2))/((p:ℝ)+1):=by
  obtain ⟨D,d0,H⟩:=hurwitz_signed_profile_polynomial
  refine ⟨D,d0,?_⟩
  intro p inst neg s conjugate L U J T tp P ε A B M p1 ep ap bp area Ψ bound
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  apply hurwitz_sample_taper_cost p neg L U J T tp ap bp ep _ Ψ bound (by positivity)
  intro z hz
  obtain ⟨left,right⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  have hl:(L:ℝ)<(z.1:ℝ):=by exact_mod_cast (Finset.mem_Ioc.mp left).1
  have hj:(J:ℝ)<(z.2:ℝ):=by exact_mod_cast (Finset.mem_Ioc.mp right).1
  rw [hurwitz_hecke_branch_positive pp s conjugate ((Nat.cast_nonneg L).trans_lt hl) ((Nat.cast_nonneg J).trans_lt hj)]
  apply (H p1 s).1
  apply (le_div_iff₀ pr).mpr
  rw [one_div,inv_mul_eq_div]
  exact area.trans
    (mul_le_mul hl.le hj.le (Nat.cast_nonneg J) (Nat.cast_nonneg _))

end YoungWu
end

-- HeckeDyadicSample
section
open Real Finset MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_dyadic_hecke_cap :
    ∃D:ℝ,0≤D ∧ ∀(p:ℕ) [Fact p.Prime] (H K:ℕ),0<H→0<K→∀{P:ℝ},1≤P→
    (p:ℝ)/P≤(H:ℝ)*K→(H:ℝ)*K≤p*P→∀(neg s conjugate:Bool) (χ:(ℝ×ℝ)→ℂ),(∀z,‖χ z‖≤1)→∀g,
    ‖hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K)
      (fun z=>χ z*hurwitzHeckeBranchWeight p s conjugate z)) g‖≤D*P^3:=by
  obtain ⟨Z,z0,F⟩:=hurwitz_signed_profile_polynomial
  refine ⟨19*Z,by positivity,?_⟩
  intro p inst H K hp kp P p1 lower upper neg s conjugate χ unit g
  have pn:0<p:=(Fact.out:p.Prime).pos
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr pn
  have hr:0<(H:ℝ):=Nat.cast_pos.mpr hp
  have kr:0<(K:ℝ):=Nat.cast_pos.mpr kp
  let r:=sqrt (p:ℝ)
  have rp:0<r:=sqrt_pos.mpr pp
  let A:=(K:ℝ)/r
  let B:=2*(H:ℝ)/r
  have ap:0<A:=div_pos kr rp
  have ab:A*B=2*((H:ℝ)*K)/(p:ℝ):=by
    have re:r*r=(p:ℝ):=Real.mul_self_sqrt pp.le
    unfold A B;rw [←re];ring
  have ba:A*B≤2*P:=by rw [ab];apply (div_le_iff₀ pp).mpr;linarith only [upper]
  have ba0:0≤A*B:=by dsimp [A,B];positivity
  have cb:((2*⌈4*A*B⌉₊+1:ℕ):ℝ)≤19*P:=by
    push_cast
    have c:=Nat.ceil_lt_add_one (show 0≤4*A*B by linarith only [ba0])
    linarith only [c,ba,p1]
  let f:=hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) (fun z=>χ z*hurwitzHeckeBranchWeight p s conjugate z)
  have row (v:ℝ×ℝ) (n:f v≠0):
      let x:=(if neg then -v.2 else v.2)*r
      let y:=v.1*r
      (H:ℝ)<x ∧ x≤2*H ∧ (K:ℝ)<y ∧ y≤2*K ∧ f v=χ (x,y)*hurwitzHeckeBranchWeight p s conjugate (x,y):=by
    intro x y
    by_cases h:(H:ℝ)<x ∧ x≤2*H ∧ (K:ℝ)<y ∧ y≤2*K
    · refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
      unfold f hurwitzHeckeSignedBoxTest;push_cast
      exact ite_eq_left h
    · exfalso;apply n;unfold f hurwitzHeckeSignedBoxTest;push_cast
      exact ite_eq_right h
  have bound (v:ℝ×ℝ):‖f v‖≤Z*P^2:=by
    by_cases n:f v=0
    · rw [n,norm_zero];positivity
    obtain ⟨x,_,y,_,eq⟩:=row v n
    rw [eq,norm_mul,hurwitz_hecke_branch_positive pn s conjugate (hr.trans x) (kr.trans y)]
    apply (mul_le_mul (unit _) ((F p1 s).1 _ ?_) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    apply (le_div_iff₀ pp).mpr
    rw [one_div,inv_mul_eq_div]
    exact lower.trans (mul_le_mul x.le y.le kr.le (hr.trans x).le)
  have support (v:ℝ×ℝ) (n:f v≠0):A≤v.1 ∧ v.1≤2*A ∧ |v.2|≤B:=by
    obtain ⟨xl,xu,yl,yu,_⟩:=row v n
    have xpos:=((mul_pos_iff_of_pos_right rp).mp (hr.trans xl))
    have ay:|v.2|=(if neg then -v.2 else v.2):=by
      cases neg
      · exact abs_of_pos xpos
      · exact abs_of_neg (neg_pos.mp xpos)
    refine ⟨(div_le_iff₀ rp).mpr yl.le,?_,?_⟩
    · change v.1≤2*((K:ℝ)/r)
      rw [←mul_div_assoc];exact (le_div_iff₀ rp).mpr yu
    · rw [ay];exact (le_div_iff₀ rp).mpr xu
  apply (hurwitz_primitive_siegel_norm ap (show 0≤Z*P^2 by positivity) f bound support g).trans
  exact (mul_le_mul_of_nonneg_right cb (by positivity:0≤Z*P^2)).trans_eq (by ring)

theorem hurwitz_dyadic_sample_edge :
    ∃D:ℝ,0≤D ∧ ∀(p:ℕ) [Fact p.Prime] (H K:ℕ),0<H→0<K→2*K<p→∀{P ε M:ℝ},1≤P→0<ε→
    (p:ℝ)/P≤(H:ℝ)*K→(H:ℝ)*K≤p*P→∀(neg s conjugate:Bool) (Ψ:HurwitzRealSL→ℂ),(∀g,‖Ψ g‖≤M)→
    let W:=hurwitzHeckeBranchWeight p s conjugate
    let χ:=hurwitzSampleTaper (2*H) K ε H (2*H) K (2*K)
    let F:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) W)
    let G:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) (fun z=>(χ z:ℂ)*W z))
    ‖hurwitzHeckeComplexAverage p (fun g=>F g*Ψ g) 1-hurwitzHeckeComplexAverage p (fun g=>G g*Ψ g) 1‖≤
      M*D*P^3*(ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹):=by
  obtain ⟨Z,z0,B⟩:=hurwitz_true_sample_taper
  refine ⟨6*Z,by positivity,?_⟩
  intro p inst H K hp kp kp' P ε M p1 ep lo hi neg s conjugate Ψ bound
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have hr:0<(H:ℝ):=Nat.cast_pos.mpr hp
  have kr:0<(K:ℝ):=Nat.cast_pos.mpr kp
  have m0:0≤M:=(norm_nonneg _).trans (bound 1)
  have pp:0<P:=zero_lt_one.trans_le p1
  have u:=B p neg s conjugate H (2*H) K (2*K) kp' p1 ep (show 0<2*(H:ℝ) by positivity) kr lo Ψ bound
  simp only [show 2*K-K=K by omega,show 2*H-H=H by omega] at u
  apply u.trans
  let w:=ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹
  have w0:0≤w:=by dsimp [w];positivity
  have ca:=Nat.ceil_lt_add_one (show 0≤ε*(2*(H:ℝ)) by positivity)
  have cb:=Nat.ceil_lt_add_one (show 0≤ε*(K:ℝ) by positivity)
  have bd:2*(⌈ε*(2*(H:ℝ))⌉₊:ℝ)*K+2*(⌈ε*(K:ℝ)⌉₊:ℝ)*H≤6*((H:ℝ)*K)*w:=by
    have m1:=mul_le_mul_of_nonneg_right ca.le kr.le
    have m2:=mul_le_mul_of_nonneg_right cb.le hr.le
    have id:6*((H:ℝ)*K)*w=6*((H:ℝ)*K)*ε+6*K+6*H:=by dsimp only [w];field_simp
    rw [id];linarith only [m1,m2,kr,hr]
  have hi':6*((H:ℝ)*K)*w≤6*((p:ℝ)*P)*w:=mul_le_mul_of_nonneg_right (by linarith only [hi]) w0
  have t:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bd.trans hi') (show 0≤Z*P^2 by positivity)) m0
  apply (div_le_iff₀ (by positivity:0<(p:ℝ)+1)).mpr
  apply t.trans
  change M*(6*((p:ℝ)*P)*w*(Z*P^2))≤M*(6*Z)*P^3*w*((p:ℝ)+1)
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg m0 z0) (pow_nonneg pp.le 3)) w0]

end YoungWu
end

-- HeckeDyadicRow
section
open Real MeasureTheory
open scoped Classical MatrixGroups
namespace YoungWu

noncomputable def hurwitzHeckeDyadicHard (p H K:ℕ) (neg s conjugate:Bool):(ℝ×ℝ)→ℂ:=
  hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) (hurwitzHeckeBranchWeight p s conjugate)

noncomputable def hurwitzHeckeDyadicSoft (p H K:ℕ) (neg s conjugate:Bool) (ε:ℝ):(ℝ×ℝ)→ℂ:=
  hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) (fun z=>
    (hurwitzSampleTaper (2*H) K ε H (2*H) K (2*K) z:ℂ)*hurwitzHeckeBranchWeight p s conjugate z)

theorem hurwitz_dyadic_smooth_parameters :
    ∃D:ℝ,0≤D ∧ ∀(p:ℕ) [Fact p.Prime] (H K:ℕ),0<H→0<K→∀{P ε:ℝ},1≤P→0<ε→ε≤1→
    (p:ℝ)/P≤(H:ℝ)*K→(H:ℝ)*K≤p*P→∀(neg s conjugate:Bool),
    ∃R:HurwitzSmoothRowBox (hurwitzHeckeDyadicSoft p H K neg s conjugate ε),
    R.A=(K:ℝ)/sqrt p ∧ R.B=2*(H:ℝ)/sqrt p ∧ R.cap≤D*P^3 ∧ R.rate≤D*P^4/ε:=by
  obtain ⟨Z,z0,D⟩:=hurwitz_tapered_box_parameters
  refine ⟨16*Z,by positivity,?_⟩
  intro p inst H K hp kp P ε p1 ep e1 lo hi neg s conjugate
  have hr:0<(H:ℝ):=Nat.cast_pos.mpr hp
  have kr:0<(K:ℝ):=Nat.cast_pos.mpr kp
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have pp:0<P:=zero_lt_one.trans_le p1
  let r:=sqrt (p:ℝ)
  have rp:0<r:=sqrt_pos.mpr pr
  let A:=(K:ℝ)/r
  let B:=2*(H:ℝ)/r
  have ap:0<A:=div_pos kr rp
  have bp:0<B:=div_pos (by positivity) rp
  have ar:A*r=(K:ℝ):=div_mul_cancel₀ _ rp.ne'
  have br:B*r=2*(H:ℝ):=div_mul_cancel₀ _ rp.ne'
  have ab:A*B=2*((H:ℝ)*K)/(p:ℝ):=by
    have re:r*r=(p:ℝ):=Real.mul_self_sqrt pr.le
    unfold A B;rw [←re];ring
  have ba:A*B≤2*P:=by rw [ab];apply (div_le_iff₀ pr).mpr;linarith only [hi]
  have low:2/(2*P)≤A*B:=by rw [ab,div_le_div_iff₀ (by positivity) pr];have h:=(div_le_iff₀ pp).mp lo;linarith only [h,pr]
  let f:=hurwitzHeckeDyadicSoft p H K neg s conjugate ε
  let χ:=hurwitzBoxCutoff neg A B ε ((K:ℝ)/(A*r)) ((2*K:ℕ)/(A*r)) ((H:ℝ)/(B*r)) ((2*H:ℕ)/(B*r))
  have eq:f=hurwitzSmoothSignedRow s χ:=by
    have e:=hurwitz_tapered_unit_row p neg s conjugate H (2*H) K (2*K) ap bp ep
    change hurwitzHeckeSignedBoxTest p neg H (2*H) K (2*K) (fun z=>(hurwitzSampleTaper (B*r) (A*r) ε H (2*H) K (2*K) z:ℂ)*hurwitzHeckeBranchWeight p s conjugate z)=hurwitzSmoothSignedRow s χ at e
    rw [br,ar] at e
    exact e
  have ll:1≤(K:ℝ)/(A*r):=by rw [ar,div_self kr.ne']
  have uh:((2*K:ℕ):ℝ)/(A*r)≤2:=by rw [ar];push_cast;apply (div_le_iff₀ kr).mpr;exact le_rfl
  have jl:1/2≤(H:ℝ)/(B*r):=by rw [br];apply (le_div_iff₀ (by positivity)).mpr;linarith
  have th:((2*H:ℕ):ℝ)/(B*r)≤1:=by rw [br];push_cast;rw [div_self (by positivity)]
  obtain ⟨R,ra,rb,cap,rate⟩:=D (show 1≤2*P by linarith) ap bp ep e1 low ba ll uh jl th s neg
  let goal:=fun (g:(ℝ×ℝ)→ℂ)=>∃R:HurwitzSmoothRowBox g,R.A=A ∧ R.B=B ∧ R.cap≤16*Z*P^3 ∧ R.rate≤16*Z*P^4/ε
  change goal f
  rw [eq]
  refine ⟨R,ra,rb,cap.trans ?_,rate.trans ?_⟩
  · nlinarith only [mul_nonneg z0 (pow_nonneg pp.le 3)]
  · exact (congrArg (fun z:ℝ=>z/ε) (show Z*(2*P)^4=16*Z*P^4 by ring)).le

end YoungWu
end

-- HeckeHaarEdges
section
open Real MeasureTheory Set Filter
open scoped Classical
namespace YoungWu

private theorem plane_cost (a b c d:Set ℝ) (ac:IsCompact a) (bc:IsCompact b) (cc:IsCompact c) (dc:IsCompact d)
    (f:ℝ×ℝ→ℂ) (fm:Measurable f) {Z:ℝ} (zp:0≤Z) (bd:∀u,‖f u‖≤Z)
    (sup:∀u,f u≠0→u∈(a ×ˢ b)∪(c ×ˢ d)):
    (∫x in Ioi (0:ℝ),∫y:ℝ,‖f (x,y)‖)≤Z*(volume.real a*volume.real b+volume.real c*volume.real d):=by
  let E:=(a ×ˢ b)∪(c ×ˢ d)
  have k:IsCompact E:=(ac.prod bc).union (cc.prod dc)
  let g:=fun z:ℝ×ℝ=>‖f z‖
  have fi:Integrable g:=by
    apply ((integrableOn_const k.measure_lt_top.ne (C:=Z)).integrable_indicator k.measurableSet).mono' fm.norm.aestronglyMeasurable
    apply Eventually.of_forall;intro z;change ‖‖f z‖‖≤_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h:z∈E
    · rw [indicator_of_mem h];exact bd z
    · rw [indicator_of_notMem h,show f z=0 from by by_contra n;exact h (sup z n),norm_zero]
  have fi':Integrable g (volume.prod volume):=fi
  apply (setIntegral_le_integral fi'.integral_prod_left (Eventually.of_forall (fun x=>integral_nonneg (fun y=>norm_nonneg (f (x,y)))))).trans
  rw [←integral_prod g fi',←Measure.volume_eq_prod,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=E) (f:=g) (fun z out=>by change ‖f z‖=0;rw [show f z=0 from by by_contra n;exact out (sup z n),norm_zero])]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const (f:=g) k.measure_lt_top (fun z _=>by simpa [g] using bd z)).trans
  have e:volume.real E≤volume.real a*volume.real b+volume.real c*volume.real d:=by
    simpa only [Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod] using (measureReal_union_le (μ:=(volume:Measure (ℝ×ℝ))) (a ×ˢ b) (c ×ˢ d))
  exact mul_le_mul_of_nonneg_left e zp

private def signedBand (neg:Bool) (a h:ℝ):Set ℝ:=
  if neg then Icc (-(a+h)) (-a) else Icc a (a+h)

private theorem band_mem (neg:Bool) (a h x:ℝ):x∈signedBand neg a h ↔
    a≤(if neg then -x else x) ∧ (if neg then -x else x)≤a+h:=by
  cases neg <;> simp [signedBand,mem_Icc,and_comm]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private theorem band_compact (neg:Bool) (a h:ℝ):IsCompact (signedBand neg a h):=by
  cases neg <;> exact isCompact_Icc

private theorem band_size (neg:Bool) (a h:ℝ) (hp:0≤h):volume.real (signedBand neg a h)=h:=by
  cases neg <;> simp only [signedBand,Bool.false_eq_true,ite_false,ite_true] <;> rw [Real.volume_real_Icc_of_le (by linarith)] <;> ring

theorem hurwitz_haar_four_edges (neg:Bool) {A B ε Z:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε) (zp:0≤Z)
    (l u j t:ℝ) (f:ℝ×ℝ→ℂ) (fm:Measurable f) (bd:∀x,‖f x‖≤Z)
    (support:∀x,f x≠0→A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B)
    (edge:∀x,f x≠0→
      x.1∈Icc l (l+ε*A) ∨ x.1∈Icc (u-ε*A) u ∨
      (if neg then -x.2 else x.2)∈Icc j (j+ε*B) ∨ (if neg then -x.2 else x.2)∈Icc (t-ε*B) t):
    (∫d in Ioi (0:ℝ),∫c:ℝ,‖f (d,c)‖)≤6*Z*ε*A*B:=by
  let a:=Icc l (l+ε*A)∪Icc (u-ε*A) u
  let b:=Icc (-B) B
  let c:=Icc A (2*A)
  let d:=signedBand neg j (ε*B)∪signedBand neg (t-ε*B) (ε*B)
  have ac:IsCompact a:=isCompact_Icc.union isCompact_Icc
  have dc:IsCompact d:=(band_compact ..).union (band_compact ..)
  have e:=plane_cost a b c d ac isCompact_Icc isCompact_Icc dc f fm zp bd (fun x h=>by
    obtain ⟨lo,up,abs⟩:=support x h
    rcases edge x h with hr|hr|hr|hr
    · exact Or.inl ⟨Or.inl hr,abs_le.mp abs⟩
    · exact Or.inl ⟨Or.inr hr,abs_le.mp abs⟩
    · exact Or.inr ⟨⟨lo,up⟩,Or.inl ((band_mem ..).mpr hr)⟩
    · exact Or.inr ⟨⟨lo,up⟩,Or.inr ((band_mem ..).mpr ⟨hr.1,by simpa using hr.2⟩)⟩)
  have a0:0≤ε*A:=by positivity
  have b0:0≤ε*B:=by positivity
  have sa:volume.real a≤2*(ε*A):=by
    apply (measureReal_union_le ..).trans
    rw [Real.volume_real_Icc_of_le (by linarith),Real.volume_real_Icc_of_le (by linarith)];linarith
  have sd:volume.real d≤2*(ε*B):=by
    apply (measureReal_union_le ..).trans;rw [band_size _ _ _ b0,band_size _ _ _ b0];linarith
  have sb:volume.real b=2*B:=by rw [show b=Icc (-B) B from rfl,Real.volume_real_Icc_of_le (by linarith)];ring
  have sc:volume.real c=A:=by rw [show c=Icc A (2*A) from rfl,Real.volume_real_Icc_of_le (by linarith)];ring
  rw [sb,sc] at e;apply e.trans
  calc
    _≤Z*((2*(ε*A))*(2*B)+A*(2*(ε*B))):=by gcongr
    _=_:=by ring
end YoungWu
end

-- HeckeHaarTaper
section
open Real Set MeasureTheory
open scoped Classical
namespace YoungWu

private theorem signed_meas (p:ℕ) (neg:Bool) (L U J T:ℕ) (w:ℝ×ℝ→ℂ) (wm:Measurable w):
    Measurable (hurwitzHeckeSignedBoxTest p neg L U J T w):=by
  let y:=fun v:ℝ×ℝ=>v.1*sqrt p
  let x:=fun v:ℝ×ℝ=>(if neg then -v.2 else v.2)*sqrt p
  have xm:Measurable x:=by cases neg <;> dsimp only [x,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have ym:Measurable y:=by dsimp only [y];fun_prop
  apply Measurable.ite _ (wm.comp (xm.prodMk ym)) measurable_const
  exact (measurableSet_lt (measurable_const (a:=(L:ℝ))) xm).inter ((measurableSet_le xm (measurable_const (a:=(U:ℝ)))).inter
    ((measurableSet_lt (measurable_const (a:=(J:ℝ))) ym).inter (measurableSet_le ym (measurable_const (a:=(T:ℝ))))))

theorem hurwitz_hecke_haar_taper (p:ℕ) [Fact p.Prime] (neg:Bool) (L U J T:ℕ)
    {A B ε Z M:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε) (z0:0≤Z)
    (lower:A*sqrt p≤J) (upper:(T:ℝ)≤2*A*sqrt p) (right:(U:ℝ)≤B*sqrt p)
    (W:ℝ×ℝ→ℂ) (wm:Measurable W)
    (cap:∀x∈Ioc (L:ℝ) U,∀y∈Ioc (J:ℝ) T,‖W (x,y)‖≤Z)
    (Φ:HurwitzRealSL→ℂ) (bd:∀g,‖Φ g‖≤M):
    let r:=sqrt (p:ℝ)
    let χ:=hurwitzSampleTaper (B*r) (A*r) ε L U J T
    let f:=hurwitzHeckeSignedBoxTest p neg L U J T (fun z=>(1-(χ z:ℂ))*W z)
    ‖∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g*Φ g ∂hurwitzProbabilityHaar‖≤
      M*(6/π^2)*(6*Z*ε*A*B):=by
  intro r χ f
  have rp:0<r:=sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out:p.Prime).pos)
  have br:=mul_pos bp rp
  have ar:=mul_pos ap rp
  let v:=fun z:ℝ×ℝ=>if neg then -z.2 else z.2
  have mag (z):|v z|=|z.2|:=by cases neg <;> simp [v]
  have cm:Measurable χ:=by
    change Measurable (fun z:ℝ×ℝ=>hurwitzSampleTaper (B*r) (A*r) ε L U J T z)
    unfold hurwitzSampleTaper hurwitzBoxTaper;fun_prop
  have fm:Measurable f:=signed_meas p neg L U J T _ ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp cm)).mul wm)
  have val (z:ℝ×ℝ):f z=if (L:ℝ)<v z*r ∧ v z*r≤U ∧ (J:ℝ)<z.1*r ∧ z.1*r≤T then
      (1-(χ (v z*r,z.1*r):ℂ))*W (v z*r,z.1*r) else 0:=rfl
  have hit (z:ℝ×ℝ) (nz:f z≠0):(v z*r∈Ioc (L:ℝ) U) ∧ (z.1*r∈Ioc (J:ℝ) T) ∧ χ (v z*r,z.1*r)≠1:=by
    rw [val] at nz;split at nz
    · rename_i h
      exact ⟨⟨h.1,h.2.1⟩,h.2.2,fun e=>nz (by simp [e])⟩
    · exact False.elim (nz rfl)
  have sup (z:ℝ×ℝ) (nz:f z≠0):A≤z.1 ∧ z.1≤2*A ∧ |z.2|≤B:=by
    obtain ⟨a,b,_⟩:=hit z nz
    have pos:0<v z:=pos_of_mul_pos_left ((Nat.cast_nonneg L).trans_lt a.1) rp.le
    rw [←mag,abs_of_pos pos]
    exact ⟨(le_of_mul_le_mul_right (lower.trans b.1.le) rp),(le_of_mul_le_mul_right (b.2.trans upper) rp),le_of_mul_le_mul_right (a.2.trans right) rp⟩
  have fc (z:ℝ×ℝ):‖f z‖≤Z:=by
    rw [val];split
    · rename_i h
      obtain ⟨a,b⟩:= (hurwitz_sample_taper_edges br ar ep L U J T).1 (v z*r,z.1*r)
      change 0≤χ _ at a
      change χ _≤1 at b
      rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr b)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [a])).trans (cap _ ⟨h.1,h.2.1⟩ _ h.2.2)
    · rwa [norm_zero]
  have edge (z:ℝ×ℝ) (nz:f z≠0):z.1∈Icc ((J:ℝ)/r) (J/r+ε*A) ∨ z.1∈Icc (T/r-ε*A) (T/r) ∨
      v z∈Icc (L/r) (L/r+ε*B) ∨ v z∈Icc (U/r-ε*B) (U/r):=by
    obtain ⟨x,y,missing⟩:=hit z nz
    have xl: (L:ℝ)/r≤v z:=(div_le_iff₀ rp).mpr x.1.le
    have xu: v z≤(U:ℝ)/r:=(le_div_iff₀ rp).mpr x.2
    have yl: (J:ℝ)/r≤z.1:=(div_le_iff₀ rp).mpr y.1.le
    have yu: z.1≤(T:ℝ)/r:=(le_div_iff₀ rp).mpr y.2
    by_contra no
    apply missing
    have no1:=not_or.mp no;have no2:=not_or.mp no1.2;have no3:=not_or.mp no2.2
    have lowY:(J:ℝ)/r+ε*A≤z.1:=le_of_not_ge (fun h=>no1.1 ⟨yl,h⟩)
    have highY:z.1≤(T:ℝ)/r-ε*A:=le_of_not_ge (fun h=>no2.1 ⟨h,yu⟩)
    have lowX:(L:ℝ)/r+ε*B≤v z:=le_of_not_ge (fun h=>no3.1 ⟨xl,h⟩)
    have highX:v z≤(U:ℝ)/r-ε*B:=le_of_not_ge (fun h=>no3.2 ⟨h,xu⟩)
    have done {a l u w:ℝ} (aw:0<a) (lo:l/r+ε*a≤w) (hi:w≤u/r-ε*a):
        hurwitzBoxTaper (l/(a*r)) (u/(a*r)) ε (w*r/(a*r))=1:=by
      rw [show w*r/(a*r)=w/a by field_simp,show l/(a*r)=l/r/a by ring,show u/(a*r)=u/r/a by ring]
      apply hurwitz_taper_interior ep
      · apply (le_div_iff₀ aw).mpr;rw [add_mul,div_mul_cancel₀ _ aw.ne'];exact lo
      · apply le_sub_iff_add_le.mpr;apply (le_div_iff₀ aw).mpr
        rw [add_mul,div_mul_cancel₀ _ aw.ne'];linarith only [hi]
    exact (congrArg₂ (·*·) (done bp lowX highX) (done ap lowY highY)).trans (one_mul _)
  have planar:=hurwitz_haar_four_edges neg ap bp ep z0 (J/r) (T/r) (L/r) (U/r) f fm fc sup edge
  exact (hurwitz_primitive_haar_boundary ap z0 f fm fc sup Φ bd).trans
    (mul_le_mul_of_nonneg_left planar (mul_nonneg ((norm_nonneg (Φ 1)).trans (bd 1)) (by positivity)))

end YoungWu
end

-- HeckeHaarTaperCost
section
open Real Set MeasureTheory Filter
open scoped Classical ComplexConjugate YoungWu.HurwitzOrbit MatrixGroups
namespace YoungWu

open private row_abs_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump

theorem hurwitz_hecke_hard_box_support (p:ℕ) [Fact p.Prime] (neg:Bool) (L U J T:ℕ)
    {A B:ℝ} (lower:A*sqrt p≤J) (upper:(T:ℝ)≤2*A*sqrt p) (right:(U:ℝ)≤B*sqrt p)
    (W:ℝ×ℝ→ℂ) (z:ℝ×ℝ) (nz:hurwitzHeckeSignedBoxTest p neg L U J T W z≠0):
    A≤z.1 ∧ z.1≤2*A ∧ |z.2|≤B:=by
  let v:=if neg then -z.2 else z.2
  have rp:0<sqrt (p:ℝ):=sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out:p.Prime).pos)
  have h:(L:ℝ)<v*sqrt p ∧ v*sqrt p≤U ∧ (J:ℝ)<z.1*sqrt p ∧ z.1*sqrt p≤T:=by
    by_contra n;exact nz (ite_eq_right n)
  have vp:0<v:=pos_of_mul_pos_left ((Nat.cast_nonneg L).trans_lt h.1) rp.le
  have w:|z.2|=v:=by
    cases neg <;> simp only [v,Bool.false_eq_true,ite_false,ite_true] at vp ⊢
    · exact abs_of_pos vp
    · exact abs_of_neg (neg_pos.mp vp)
  rw [w]
  exact ⟨le_of_mul_le_mul_right (lower.trans h.2.2.1.le) rp,le_of_mul_le_mul_right (h.2.2.2.trans upper) rp,le_of_mul_le_mul_right (h.2.1.trans right) rp⟩

theorem hurwitz_hecke_haar_taper_difference (p:ℕ) [Fact p.Prime] (neg:Bool) (L U J T:ℕ)
    {A B ε Z M:ℝ} (ap:0<A) (bp:0<B) (ep:0<ε) (z0:0≤Z)
    (lower:A*sqrt p≤J) (upper:(T:ℝ)≤2*A*sqrt p) (right:(U:ℝ)≤B*sqrt p)
    (W:ℝ×ℝ→ℂ) (wm:Measurable W)
    (cap:∀x∈Ioc (L:ℝ) U,∀y∈Ioc (J:ℝ) T,‖W (x,y)‖≤Z)
    (Φ:HurwitzRealSL→ℂ) (pm:Measurable Φ) (bd:∀g,‖Φ g‖≤M):
    let r:=sqrt (p:ℝ)
    let χ:=hurwitzSampleTaper (B*r) (A*r) ε L U J T
    let S:=fun V=>hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p neg L U J T V)
    ‖(∫g in hurwitzFrameDomain,S W g*Φ g ∂hurwitzProbabilityHaar)-
     (∫g in hurwitzFrameDomain,S (fun z=>(χ z:ℂ)*W z) g*Φ g ∂hurwitzProbabilityHaar)‖≤
      M*(6/π^2)*(6*Z*ε*A*B):=by
  intro r χ S
  let box:=hurwitzHeckeSignedBoxTest p neg L U J T
  let V:=fun z:ℝ×ℝ=>(χ z:ℂ)*W z
  let e:=fun z:ℝ×ℝ=>(1-(χ z:ℂ))*W z
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _:IsProbabilityMeasure μ:=⟨by simpa [μ, Set.univ_inter] using hurwitz_probability_domain⟩
  have eq (z):box (W:=e) z=box W z-box V z:=by
    dsimp only [box,hurwitzHeckeSignedBoxTest,e,V];split_ifs <;> ring
  have sup (G:ℝ×ℝ→ℂ):∀z,box G z≠0→A≤z.1 ∧ z.1≤2*A ∧ |z.2|≤B:=hurwitz_hecke_hard_box_support p neg L U J T lower upper right G
  let K:=max (2*A) B
  have kn:0≤K:=le_trans (by positivity:0≤2*A) (le_max_left ..)
  have summ (G:ℝ×ℝ→ℂ) (g:HurwitzRealSL):Summable (fun v:HurwitzPrimitiveVector=>box G (hurwitzModularRow g v.val)):=
    (row_abs_sum g _ kn (fun z nz=>by
      obtain ⟨lo,up,y⟩:=sup G z nz
      rw [abs_of_pos (ap.trans_le lo)];exact ⟨up.trans (le_max_left ..),y.trans (le_max_right ..)⟩)).of_norm
  have dif (g:HurwitzRealSL):S W g-S V g=S e g:=by
    change (∑'v:HurwitzPrimitiveVector,box W (hurwitzModularRow g v.val))-(∑'v:HurwitzPrimitiveVector,box V (hurwitzModularRow g v.val))=_
    rw [←(summ W g).tsum_sub (summ V g)];exact tsum_congr (fun _=>(eq _).symm)
  have rp:0<r:=sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out:p.Prime).pos)
  have cm:Measurable χ:=by
    change Measurable (fun z:ℝ×ℝ=>hurwitzSampleTaper (B*r) (A*r) ε L U J T z)
    unfold hurwitzSampleTaper hurwitzBoxTaper;fun_prop
  have vm:Measurable V:=(Complex.continuous_ofReal.measurable.comp cm).mul wm
  have capV (x:ℝ) (hx:x∈Ioc (L:ℝ) U) (y:ℝ) (hy:y∈Ioc (J:ℝ) T):‖V (x,y)‖≤Z:=by
    obtain ⟨a,b⟩:=(hurwitz_sample_taper_edges (mul_pos bp rp) (mul_pos ap rp) ep L U J T).1 (x,y)
    dsimp only [V];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (cap _ hx _ hy)
  have integ (G:ℝ×ℝ→ℂ) (gm:Measurable G) (gh:∀x∈Ioc (L:ℝ) U,∀y∈Ioc (J:ℝ) T,‖G (x,y)‖≤Z):
      Integrable (fun g=>S G g*Φ g) μ:=by
    let C:=((2*⌈4*A*B⌉₊+1:ℕ):ℝ)*Z
    have m0:0≤M:=(norm_nonneg (Φ 1)).trans (bd 1)
    apply (integrable_const (C*M)).mono' ((hurwitz_primitive_siegel_measurable (signed_meas p neg L U J T G gm)).mul pm).aestronglyMeasurable
    apply Eventually.of_forall;intro g;change ‖S G g*Φ g‖≤C*M;rw [norm_mul]
    apply mul_le_mul _ (bd _) (norm_nonneg _) (by dsimp [C];positivity)
    apply hurwitz_primitive_siegel_norm ap z0 _ _ (sup G) g
    intro z
    let x:=(if neg then -z.2 else z.2)*r
    let y:=z.1*r
    let h:Prop:=(L:ℝ)<x ∧ x≤U ∧ (J:ℝ)<y ∧ y≤T
    change ‖if h then G (x,y) else 0‖≤Z
    by_cases active:h
    · rw [ite_eq_left active];exact gh _ ⟨active.1,active.2.1⟩ _ active.2.2
    · rwa [ite_eq_right active,norm_zero]
  change ‖(∫g,S W g*Φ g ∂μ)-(∫g,S V g*Φ g ∂μ)‖≤_
  rw [←integral_sub (integ W wm cap) (integ V vm capV)]
  simp_rw [←sub_mul,dif]
  exact hurwitz_hecke_haar_taper p neg L U J T ap bp ep z0 lower upper right W wm cap Φ bd
end YoungWu
end

-- HeckeBranchCap
section
open Real Set MeasureTheory
open scoped Classical ComplexConjugate YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_hecke_branch_measurable (p:ℕ) (s b:Bool):Measurable (hurwitzHeckeBranchWeight p s b):=by
  have x:Measurable (hurwitzHeckeUnitArea p s):=(hurwitz_signed_profile_measurable s).comp ((measurable_fst.mul measurable_snd).div_const _)
  cases b
  · exact x
  · exact Complex.continuous_conj.measurable.comp x

theorem hurwitz_hecke_branch_rectangle:
    ∃Z:ℝ,0≤Z ∧ ∀(p:ℕ),0<p→∀(s b:Bool)(L U J T:ℕ){P:ℝ},1≤P→(p:ℝ)/P≤(L:ℝ)*J→
      ∀x∈Ioc (L:ℝ) U,∀y∈Ioc (J:ℝ) T,‖hurwitzHeckeBranchWeight p s b (x,y)‖≤Z*P^2:=by
  obtain ⟨Z,z0,cap⟩:=hurwitz_signed_profile_polynomial
  refine ⟨Z,z0,?_⟩
  intro p pn s b L U J T P p1 area x hx y hy
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr pn
  have xp:0<x:=(Nat.cast_nonneg L).trans_lt hx.1
  have yp:0<y:=(Nat.cast_nonneg J).trans_lt hy.1
  rw [hurwitz_hecke_branch_positive pn s b xp yp]
  apply (cap p1 s).1
  apply (le_div_iff₀ pp).mpr
  rw [one_div,inv_mul_eq_div]
  exact area.trans (mul_le_mul hx.1.le hy.1.le (Nat.cast_nonneg _) xp.le)
end YoungWu
end

-- HeckeDyadicComparison
section
open Real MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu


structure HurwitzDyadicComparison (p H K:ℕ) [Fact p.Prime] (neg s b:Bool) (P ε Z:ℝ) where
  row:HurwitzSmoothRowBox (hurwitzHeckeDyadicSoft p H K neg s b ε)
  axisA:row.A=(K:ℝ)/sqrt p
  axisB:row.B=2*(H:ℝ)/sqrt p
  cap:row.cap≤Z*P^3
  rate:row.rate≤Z*P^4/ε
  hardMeas:Measurable (hurwitzPrimitiveSiegel (hurwitzHeckeDyadicHard p H K neg s b))
  hardCap:∀g,‖hurwitzPrimitiveSiegel (hurwitzHeckeDyadicHard p H K neg s b) g‖≤Z*P^3
  finiteEdge:∀(Φ:HurwitzRealSL→ℂ) {M:ℝ},(∀g,‖Φ g‖≤M)→
    let X:=hurwitzPrimitiveSiegel (hurwitzHeckeDyadicHard p H K neg s b)
    let Y:=hurwitzPrimitiveSiegel (hurwitzHeckeDyadicSoft p H K neg s b ε)
    ‖hurwitzHeckeComplexAverage p (fun g=>X g*Φ g) 1-hurwitzHeckeComplexAverage p (fun g=>Y g*Φ g) 1‖≤
      M*(Z*P^3*(ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹))
  haarEdge:∀(Φ:HurwitzRealSL→ℂ) {M:ℝ},Measurable Φ→(∀g,‖Φ g‖≤M)→
    let X:=hurwitzPrimitiveSiegel (hurwitzHeckeDyadicHard p H K neg s b)
    let Y:=hurwitzPrimitiveSiegel (hurwitzHeckeDyadicSoft p H K neg s b ε)
    ‖(∫g in hurwitzFrameDomain,X g*Φ g ∂hurwitzProbabilityHaar)-
      (∫g in hurwitzFrameDomain,Y g*Φ g ∂hurwitzProbabilityHaar)‖≤M*(Z*P^3*ε)

theorem hurwitz_dyadic_comparison :
    ∃Z:ℝ,0≤Z ∧ ∀(p:ℕ) [Fact p.Prime] (H K:ℕ),0<H→0<K→2*K<p→∀{P ε:ℝ},1≤P→0<ε→ε≤1→
    (p:ℝ)/P≤(H:ℝ)*K→(H:ℝ)*K≤p*P→∀(neg s b:Bool),Nonempty (HurwitzDyadicComparison p H K neg s b P ε Z):=by
  obtain ⟨D,d0,sm⟩:=hurwitz_dyadic_smooth_parameters
  obtain ⟨E,e0,hard⟩:=hurwitz_dyadic_hecke_cap
  obtain ⟨N,n0,fin⟩:=hurwitz_dyadic_sample_edge
  obtain ⟨V,v0,rect⟩:=hurwitz_hecke_branch_rectangle
  let Z:=D+E+N+(6/π^2)*12*V
  have extra:0≤(6/π^2)*12*V:=by positivity
  have dz:D≤Z:=by dsimp only [Z];linarith
  have ez:E≤Z:=by dsimp only [Z];linarith
  have nz:N≤Z:=by dsimp only [Z];linarith
  have vz:(6/π^2)*12*V≤Z:=by dsimp only [Z];linarith
  refine ⟨Z,d0.trans dz,?_⟩
  intro p inst H K hp kp sub P ε p1 ep e1 lo hi neg s b
  have pp:0<P:=zero_lt_one.trans_le p1
  have pn:0<p:=(Fact.out:p.Prime).pos
  obtain ⟨R,ra,rb,cap,rate⟩:=sm p H K hp kp p1 ep e1 lo hi neg s b
  have rc:=cap.trans (mul_le_mul_of_nonneg_right dz (pow_nonneg pp.le 3))
  have rr:=rate.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dz (pow_nonneg pp.le 4)) ep.le)
  let W:=hurwitzHeckeBranchWeight p s b
  have wm:Measurable W:=hurwitz_hecke_branch_measurable p s b
  have hm:=hurwitz_primitive_siegel_measurable (signed_meas p neg H (2*H) K (2*K) W wm)
  refine ⟨⟨R,ra,rb,rc,rr,hm,?_,?_,?_⟩⟩
  · intro g
    have c:=hard p H K hp kp p1 lo hi neg s b (fun _=>1) (fun _=>(norm_one:‖(1:ℂ)‖=1).le) g
    simp only [one_mul] at c
    exact c.trans (mul_le_mul_of_nonneg_right ez (pow_nonneg pp.le 3))
  · intro Φ M bd
    have m0:0≤M:=(norm_nonneg _).trans (bd 1)
    apply (fin p H K hp kp sub p1 ep lo hi neg s b Φ bd).trans
    calc
      _ = M*(N*P^3*(ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹)):=by ring
      _ ≤ _:= by gcongr
  · intro Φ M pm bd X Y
    let r:=sqrt (p:ℝ)
    have pr:0<(p:ℝ):=Nat.cast_pos.mpr pn
    have rp:0<r:=sqrt_pos.mpr pr
    let A:=(K:ℝ)/r
    let B:=2*(H:ℝ)/r
    have hr:0<(H:ℝ):=Nat.cast_pos.mpr hp
    have kr:0<(K:ℝ):=Nat.cast_pos.mpr kp
    have ap:0<A:=div_pos kr rp
    have bp:0<B:=div_pos (by positivity) rp
    have ar:A*sqrt (p:ℝ)=(K:ℝ):=div_mul_cancel₀ _ rp.ne'
    have br:B*sqrt (p:ℝ)=2*(H:ℝ):=div_mul_cancel₀ _ rp.ne'
    have aa:((2*K:ℕ):ℝ)≤2*A*sqrt (p:ℝ):=by rw [mul_assoc,ar];push_cast;exact le_rfl
    have bb:((2*H:ℕ):ℝ)≤B*sqrt (p:ℝ):=by rw [br];push_cast;exact le_rfl
    have h:=hurwitz_hecke_haar_taper_difference p neg H (2*H) K (2*K) ap bp ep (show 0≤V*P^2 by positivity) ar.le aa bb W wm (rect p pn s b H (2*H) K (2*K) p1 lo) Φ pm bd
    dsimp only at h
    rw [br,ar] at h
    apply h.trans
    have ab:A*B=2*((H:ℝ)*K)/(p:ℝ):=by
      have e:r*r=(p:ℝ):=Real.mul_self_sqrt pr.le
      unfold A B;rw [←e];ring
    have dom:A*B≤2*P:=by rw [ab];apply (div_le_iff₀ pr).mpr;linarith only [hi]
    have m0:0≤M:=(norm_nonneg _).trans (bd 1)
    calc
      _ = M*((6/π^2)*6*(V*P^2)*ε)*(A*B):=by ring
      _ ≤ M*((6/π^2)*6*(V*P^2)*ε)*(2*P):=mul_le_mul_of_nonneg_left dom (by positivity)
      _ = M*(((6/π^2)*12*V)*P^3*ε):=by ring
      _ ≤ M*(Z*P^3*ε):=by gcongr

end YoungWu
end

-- HeckeCovarianceTaper
section
open Real
namespace YoungWu

theorem hurwitz_covariance_taper {ι:Type*} (Q:(ι→ℂ)→ℂ)
    (mean:∀(F:ι→ℂ) {M:ℝ},(∀x,‖F x‖≤M)→‖Q F‖≤M)
    (X x Y y:ι→ℂ) {C E D:ℝ} (c0:0≤C)
    (ok:(ι→ℂ)→Prop) (one:ok (fun _=>1)) (xm:ok x) (Ym:ok Y)
    (xb:∀g,‖x g‖≤C) (Yb:∀g,‖Y g‖≤C)
    (left:∀(ψ:ι→ℂ) {M:ℝ},ok ψ→(∀g,‖ψ g‖≤M)→‖Q (fun g=>X g*ψ g)-Q (fun g=>x g*ψ g)‖≤M*E)
    (right:∀(ψ:ι→ℂ) {M:ℝ},ok ψ→(∀g,‖ψ g‖≤M)→‖Q (fun g=>Y g*ψ g)-Q (fun g=>y g*ψ g)‖≤M*D):
    ‖(Q (fun g=>X g*Y g)-Q X*Q Y)-(Q (fun g=>x g*y g)-Q x*Q y)‖≤2*C*(E+D):=by
  have l:=left Y Ym Yb
  have r:=right x xm xb
  rw [show (fun g=>Y g*x g)=(fun g=>x g*Y g) from funext (fun _=>mul_comm ..),
    show (fun g=>y g*x g)=(fun g=>x g*y g) from funext (fun _=>mul_comm ..)] at r
  have dx:=left (fun _=>(1:ℂ)) one (fun _=>(norm_one:‖(1:ℂ)‖=1).le)
  have dy:=right (fun _=>(1:ℂ)) one (fun _=>(norm_one:‖(1:ℂ)‖=1).le)
  simp only [mul_one,one_mul] at dx dy
  have joint:‖Q (fun g=>X g*Y g)-Q (fun g=>x g*y g)‖≤C*E+C*D:=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q (fun g=>x g*Y g)) _).trans (add_le_add l r)
  have lhs:=mul_le_mul dx (mean Y Yb) (norm_nonneg _) ((norm_nonneg _).trans dx)
  have rhs:=mul_le_mul (mean x xb) dy (norm_nonneg _) c0
  rw [show (Q (fun g=>X g*Y g)-Q X*Q Y)-(Q (fun g=>x g*y g)-Q x*Q y)=
    (Q (fun g=>X g*Y g)-Q (fun g=>x g*y g))-((Q X-Q x)*Q Y+Q x*(Q Y-Q y)) by ring]
  apply (norm_sub_le ..).trans
  apply (add_le_add joint (norm_add_le ..)).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add_right (add_le_add lhs rhs) _).trans_eq (by ring)

end YoungWu
end

-- HeckeHardCovariance
section
open Real MeasureTheory
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu
open private mean_cap haar_cap from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part041HeckeSmoothRadial

theorem hurwitz_hecke_hard_covariance :
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (H K U V:ℕ),0<H→0<K→0<U→0<V→2*K<p→2*V<p→
    ∀{P ε δ:ℝ},1≤P→0<ε→ε≤1→0≤δ→(p:ℝ)/P≤(H:ℝ)*K→(H:ℝ)*K≤p*P→(p:ℝ)/P≤(U:ℝ)*V→(U:ℝ)*V≤p*P→
    ∀(b s t:Bool) (κ:HurwitzRealSL→ℝ≥0∞),Measurable κ→(∫⁻x,κ x ∂hurwitzProbabilityHaar)=1→
    (∀x,κ x≠0→HurwitzRowPerturbation ((K:ℝ)/sqrt p) (2*(H:ℝ)/sqrt p) δ x ∧
      HurwitzRowPerturbation ((V:ℝ)/sqrt p) (2*(U:ℝ)/sqrt p) δ x)→
    let h:=hurwitzHeckeDyadicHard p H K false s false
    let g:=hurwitzHeckeDyadicHard p U V b t true
    let F:=hurwitzPrimitiveSiegel h
    let G:=hurwitzPrimitiveSiegel g
    let Q:=fun ψ=>hurwitzHeckeComplexAverage p ψ 1
    let v:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod κ)
    (∫⁻x in hurwitzFrameDomain,v x*v x ∂hurwitzProbabilityHaar)≠⊤ →
    ‖(Q (fun x=>F x*G x)-Q F*Q G)-hurwitzPrimitiveCovariance h g‖≤
      C*(P^6*(ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹+(U:ℝ)⁻¹+(V:ℝ)⁻¹+
        sqrt (∫x in hurwitzFrameDomain,((v x).toReal-1)^2 ∂hurwitzProbabilityHaar))+P^7*(δ/ε)):=by
  obtain ⟨Z,z0,data⟩:=hurwitz_dyadic_comparison
  refine ⟨8*Z^2,by positivity,?_⟩
  intro p inst H K U V hp kp up vp ks vs P ε δ p1 ep e1 d0 hl hh ul uh b s t κ km one pert h g F G Q v v2
  obtain ⟨X⟩:=data p H K hp kp ks p1 ep e1 hl hh false s false
  obtain ⟨Y⟩:=data p U V up vp vs p1 ep e1 ul uh b t true
  let f:=hurwitzHeckeDyadicSoft p H K false s false ε
  let y:=hurwitzHeckeDyadicSoft p U V b t true ε
  let X':=hurwitzPrimitiveSiegel f
  let Y':=hurwitzPrimitiveSiegel y
  let A:=fun (ψ:HurwitzRealSL→ℂ)=>∫x in hurwitzFrameDomain,ψ x ∂hurwitzProbabilityHaar
  let centered:=fun (m:(HurwitzRealSL→ℂ)→ℂ) (a b:HurwitzRealSL→ℂ)=>m (fun g=>a g*b g)-m a*m b
  have pp:0<P:=zero_lt_one.trans_le p1
  have am:Measurable X':=hurwitz_primitive_siegel_measurable X.row.measurable
  have ac:∀g,‖X' g‖≤Z*P^3:=fun g=>(hurwitz_primitive_siegel_norm X.row.ap X.row.m0 f X.row.bound X.row.support g).trans X.cap
  let a:=ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹
  let c:=ε+(U:ℝ)⁻¹+(V:ℝ)⁻¹
  have finite:‖centered Q F G-centered Q X' Y'‖≤2*(Z*P^3)*(Z*P^3*a+Z*P^3*c):=
    hurwitz_covariance_taper Q (mean_cap p) F X' G Y' (by positivity) Measurable measurable_const am Y.hardMeas ac Y.hardCap
      (fun φ {_} _ bd=>X.finiteEdge φ bd) (fun φ {_} _ bd=>Y.finiteEdge φ bd)
  have real:‖centered A F G-centered A X' Y'‖≤2*(Z*P^3)*(Z*P^3*ε+Z*P^3*ε):=
    hurwitz_covariance_taper A haar_cap F X' G Y' (by positivity) Measurable measurable_const am Y.hardMeas ac Y.hardCap
      X.haarEdge Y.haarEdge
  let cost:=sqrt (∫x in hurwitzFrameDomain,((v x).toReal-1)^2 ∂hurwitzProbabilityHaar)
  have cs:0≤cost:=sqrt_nonneg _
  have smooth:‖centered Q X' Y'-centered A X' Y'‖≤4*Z^2*P^7*(δ/ε)+3*Z^2*P^6*cost:=by
    apply hurwitz_hecke_centered_smoothing p κ km one z0 p1 ep d0 f y X.row Y.row X.cap Y.cap X.rate Y.rate _ v2
    simpa only [X.axisA,X.axisB,Y.axisA,Y.axisB] using pert
  change ‖centered Q F G-centered A F G‖≤8*Z^2*(P^6*(ε+(H:ℝ)⁻¹+(K:ℝ)⁻¹+(U:ℝ)⁻¹+(V:ℝ)⁻¹+cost)+P^7*(δ/ε))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (centered Q X' Y') _).trans
  apply (add_le_add finite (norm_sub_le_norm_sub_add_norm_sub _ (centered A X' Y') _)).trans
  rw [norm_sub_rev (centered A X' Y') (centered A F G)]
  apply (add_le_add_right (add_le_add smooth real) _).trans
  dsimp only [a,c]
  have a0:0≤Z^2*P^6:=by positivity
  have pδ:0≤Z^2*P^7*(δ/ε):=by positivity
  nlinarith only [pδ,mul_nonneg a0 cs,mul_nonneg a0 (inv_nonneg.mpr (Nat.cast_nonneg H)),
    mul_nonneg a0 (inv_nonneg.mpr (Nat.cast_nonneg K)),mul_nonneg a0 (inv_nonneg.mpr (Nat.cast_nonneg U)),
    mul_nonneg a0 (inv_nonneg.mpr (Nat.cast_nonneg V))]

end YoungWu
end

-- CrossMeanPrefix
section
open Real MeasureTheory Finset
open scoped Classical
namespace YoungWu

namespace HurwitzCrossScale

variable {p U W V L:ℕ} {R T Z:ℝ} (sc:HurwitzCrossScale p R T Z U W V L)
include sc

private theorem perimeter_cap {b B:ℕ} (bu:b≤U) (bw:B≤W) (up:U<p) (wp:W<p):
    hurwitzCrossMeanPerimeter b B≤28*R*T^9:=by
  obtain ⟨tp,rp,pp,zp,_,_,u⟩:=sc.base
  have t1:=sc.t1
  have z0:=sc.z0
  have w:(W:ℝ)≤R*T^8:=by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (W:ℝ)^2 ≤ (V:ℝ)*W:=by rw [sq];exact mul_le_mul_of_nonneg_right sc.order (Nat.cast_nonneg _)
      _ ≤ Z*T:=sc.near
      _ ≤ R*p*T:=mul_le_mul_of_nonneg_right zp tp.le
      _ = R*T^15:=by rw [←sc.p14];ring
      _ ≤ (R*T^8)^2:=by
        rw [show (R*T^8)^2=R*T^15*(R*T) by ring]
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le sc.r1 t1)
  have bb:(b:ℝ)+B≤2*R*T^8:=by
    have u8:=u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by norm_num:7≤8)) rp.le)
    linarith only [(Nat.cast_le.mpr bu).trans u8,(Nat.cast_le.mpr bw).trans w]
  have ll:1+log (1+(b:ℝ)+B)≤14*T:=by
    have bound:1+(b:ℝ)+B≤3*p:=by
      exact_mod_cast (show 1+b+B≤3*p by omega)
    have lg:=log_le_log (by positivity) bound
    rw [log_mul (by norm_num) pp.ne',←sc.p14,log_pow] at lg
    push_cast at lg
    linarith only [lg,log_le_sub_one_of_pos tp,log_le_sub_one_of_pos (by norm_num:0<(3:ℝ))]
  unfold hurwitzCrossMeanPerimeter
  exact (mul_le_mul bb ll (add_nonneg zero_le_one (log_nonneg
    ((le_add_of_nonneg_right (Nat.cast_nonneg b)).trans (le_add_of_nonneg_right (Nat.cast_nonneg B)))))
    (by positivity)).trans_eq (by ring)

private theorem height_cap {b B X Y:ℕ} (bu:b≤U) (bw:B≤W) (xv:X≤V) (yl:Y≤L) (D:ℕ):
    let H:ℝ:=hurwitzCrossMeanHeight p b B X Y D
    H*T^13≤2*Z ∧ H≤2*R*T ∧ ((X:ℝ)*Y/p)*T^13≤Z:=by
  let H:ℝ:=hurwitzCrossMeanHeight p b B X Y D
  obtain ⟨tp,rp,pp,zp,ul,_,_⟩:=sc.base
  have t1:=sc.t1
  have z0:=sc.z0
  have xw:(X:ℝ)*B≤Z*T:=(mul_le_mul (Nat.cast_le.mpr xv) (Nat.cast_le.mpr bw)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans sc.near
  have xy:(X:ℝ)*Y≤Z*T:=(mul_le_mul (Nat.cast_le.mpr xv) ((Nat.cast_le.mpr yl).trans sc.yB)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans sc.near
  have yb:(Y:ℝ)*b≤Z:=(mul_le_mul (Nat.cast_le.mpr yl) (Nat.cast_le.mpr bu)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ((mul_comm ..).trans_le ul)
  have h:H*p≤(X:ℝ)*B+Y*b:=by
    have e:hurwitzCrossMeanHeight p b B X Y D*p≤X*B+Y*b:=
      (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
    dsimp only [H];exact_mod_cast e
  have k:H*p≤2*Z*T:=by linarith only [h,xw,yb,le_mul_of_one_le_right z0 t1]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ tp
    exact le_trans (by change H*T^13*T≤H*p;rw [←sc.p14];exact le_of_eq (by ring)) k
  · apply le_of_mul_le_mul_right _ pp
    exact k.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zp (by norm_num:0≤(2:ℝ))) tp.le).trans_eq (by ring))
  · apply le_of_mul_le_mul_right _ tp
    rw [show (X:ℝ)*Y/p*T^13*T=(X:ℝ)*Y/p*p by rw [←sc.p14];ring,div_mul_cancel₀ _ pp.ne']
    exact xy

theorem mean_scale {a b A B X Y:ℕ} (ab:a≤b) (AB:A≤B) (bu:b≤U) (bw:B≤W)
    (xv:X≤V) (yl:Y≤L) (up:U<p) (wp:W<p) (s:Bool) (x y D:ℕ) {K:ℝ} (k0:0≤K)
    (e:|hurwitzCrossDensityBox p s a b A B x X y Y D-hurwitzCrossRealBox p s a b A B x X y Y D|≤
      K*(hurwitzCrossMeanHeight p b B X Y D:ℝ)*(hurwitzCrossMeanHeight p b B X Y D:ℝ)*hurwitzCrossMeanPerimeter b B):
    |hurwitzCrossDensityBox p s a b A B x X y Y D-hurwitzCrossRealBox p s a b A B x X y Y D|+
    |hurwitzCrossTotientBox p a b A B x X y Y-hurwitzCrossIndependentBox p a b A B x X y Y|≤
      (112*K+224)*R^2*Z/T^3:=by
  let H:ℝ:=hurwitzCrossMeanHeight p b B X Y D
  let P:=hurwitzCrossMeanPerimeter b B
  have h0:0≤H:=Nat.cast_nonneg _
  have p0:0≤P:=hurwitz_cross_perimeter_nonneg ..
  obtain ⟨tp,rp,_,_,_,_,_⟩:=sc.base
  have z0:=sc.z0
  obtain ⟨hz,hr,iz⟩:=sc.height_cap bu bw xv yl D
  have peri:P≤28*R*T^9:=sc.perimeter_cap bu bw up wp
  have peri':P≤28*R*T^10:=peri.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ sc.t1 (by norm_num:9≤10)) (by positivity))
  apply (add_le_add e (hurwitz_cross_mean_independent ab AB p x X y Y)).trans
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = K*(H*T^13)*(H/T)*(P/T^9)+8*((X:ℝ)*Y/p*T^13)*(P/T^10):=by
      change (K*H*H*P+8*((X:ℝ)*Y/p)*P)*T^3=_
      field_simp
    _ ≤ K*(2*Z)*(2*R)*(28*R)+8*Z*(28*R):=by
      have m:P/T^9≤28*R:=(div_le_iff₀ (by positivity)).mpr peri
      have n:P/T^10≤28*R:=(div_le_iff₀ (by positivity)).mpr peri'
      change H*T^13≤2*Z at hz
      have o:H/T≤2*R:=(div_le_iff₀ tp).mpr hr
      gcongr
    _ ≤ K*(2*Z)*(2*R)*(28*R)+8*Z*(28*R)*R:= add_le_add le_rfl (le_mul_of_one_le_right (by positivity) sc.r1)
    _ = _:=by ring

end HurwitzCrossScale

theorem hurwitz_cross_mean_prefix:
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) (s:Bool) (a b A B x X y Y U W V L D:ℕ),
      a≤b → A≤B → b≤U → B≤W → X≤V → Y≤L → U<p → W<p → ∀{R Z:ℝ},
      HurwitzCrossScale p R ((p:ℝ)^(1/14:ℝ)) Z U W V L →
    |hurwitzCrossDensityBox p s a b A B x X y Y D-hurwitzCrossRealBox p s a b A B x X y Y D|+
    |hurwitzCrossTotientBox p a b A B x X y Y-hurwitzCrossIndependentBox p a b A B x X y Y|≤
      K*R^2*Z*(p:ℝ)^(-(1/7):ℝ):=by
  obtain ⟨K,k0,box⟩:=hurwitz_cross_mean_box (show 0<(1:ℝ) by norm_num)
  refine ⟨112*K+224,by positivity,?_⟩
  intro p s a b A B x X y Y U W V L D ab AB bu bw xv yl up wp R Z sc
  have pp:=Nat.zero_lt_of_lt up
  have e:=(box ab AB pp s x X y Y D).1
  rw [Real.rpow_one] at e
  apply (sc.mean_scale ab AB bu bw xv yl up wp s x y D k0 e).trans
  let T:ℝ:=(p:ℝ)^(1/14:ℝ)
  have t1:1≤T:=sc.t1
  have z0:=sc.z0
  rw [rpow_neg (Nat.cast_nonneg p),show (p:ℝ)^(1/7:ℝ)=T^2 by
    dsimp only [T];rw [←rpow_mul_natCast (Nat.cast_nonneg p)];norm_num,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by dsimp [T];positivity)
    (pow_le_pow_right₀ t1 (by norm_num:2≤3))

end YoungWu
end

-- OrbitFlexProfile
section
open Real MeasureTheory Set Filter
open scoped Classical ContDiff ComplexConjugate Topology
namespace YoungWu

private noncomputable def flex_parity (κ:ℕ) (a u y:ℝ):ℂ:=
  (y:ℂ)⁻¹*hurwitzFlexGlue a 1 (hurwitzFlexFourier κ) (u,Real.log y-a)/(Real.sqrt y:ℂ)

private noncomputable def flex_signed (s:Bool) (a u y:ℝ):ℂ:=
  (flex_parity 0 a u y+(if s then -(1:ℂ) else 1)*flex_parity 1 a u y)/2

private noncomputable def flex_packet (b s c:Bool) (a:ℝ) (w:ℝ×HurwitzOrbitPlane):ℂ:=
  let y:=w.2.1*hurwitzOrbitOrdinate b w.2
  let f:=flex_signed s a w.1 y
  (hurwitzOrbitWindowPair b w.2:ℂ)*(if c then conj f else f)

private theorem flex_scope (b s c:Bool) (a u:ℝ):
    HurwitzOrbitInside (1/8) (fun z=>flex_packet b s c a (u,z)):=by
  intro z nz
  have ne:hurwitzOrbitWindowPair b z≠0:=fun e=>nz (by simp [flex_packet,e])
  obtain ⟨xx,xy,yx,yy⟩:=hurwitz_orbit_pair_support b z ne
  refine ⟨by linarith,by linarith,?_⟩
  cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] at yx yy <;>
    apply abs_le.mpr <;> constructor <;> linarith

set_option maxHeartbeats 650000 in
private theorem flex_smooth (b s c:Bool) (a:ℝ):ContDiff ℝ ∞ (flex_packet b s c a):=by
  let Q:=fun w:ℝ×HurwitzOrbitPlane=>w.2.1*hurwitzOrbitOrdinate b w.2
  have q:ContDiff ℝ ∞ Q:=by
    cases b <;> simp only [Q,hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have wc:ContDiff ℝ ∞ (fun w:ℝ×HurwitzOrbitPlane=>(hurwitzOrbitWindowPair b w.2:ℂ)):=
    Complex.ofRealCLM.contDiff.comp ((hurwitz_orbit_pair_smooth b).comp contDiff_snd)
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hit:0<Q w
  · have pair:ContDiffAt ℝ ∞ (fun v:ℝ×HurwitzOrbitPlane=>(v.1,Real.log (Q v)-a)) w:=
      contDiffAt_fst.prodMk (((Real.contDiffAt_log.mpr hit.ne').comp w q.contDiffAt).sub contDiffAt_const)
    have qx:ContDiffAt ℝ ∞ (fun v=>(Q v:ℂ)) w:=Complex.ofRealCLM.contDiff.contDiffAt.comp w q.contDiffAt
    have rt:ContDiffAt ℝ ∞ (fun v=>(Real.sqrt (Q v):ℂ)) w:=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w ((Real.contDiffAt_sqrt hit.ne').comp w q.contDiffAt)
    have par (κ:ℕ):ContDiffAt ℝ ∞ (fun v=>flex_parity κ a v.1 (Q v)) w:=by
      unfold flex_parity
      simp only [div_eq_mul_inv]
      exact ((qx.inv (Complex.ofReal_ne_zero.mpr hit.ne')).mul
        ((hurwitz_flex_fourier_glue κ a).contDiffAt.comp w pair)).mul
        (rt.inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hit).ne'))
    have d:ContDiffAt ℝ ∞ (fun v=>flex_signed s a v.1 (Q v)) w:=
      ((par 0).add (contDiffAt_const.mul (par 1))).div_const _
    cases c
    · exact wc.contDiffAt.mul d
    · exact wc.contDiffAt.mul (Complex.conjCLE.contDiff.contDiffAt.comp w d)
  · have shape:w.2.1<9/8 ∨ hurwitzOrbitOrdinate b w.2<9/16:=by
      by_contra! hn
      exact hit (mul_pos (by linarith [hn.1]) (by linarith [hn.2]))
    have nh:∀ᶠ u:ℝ×HurwitzOrbitPlane in 𝓝 w,hurwitzOrbitWindowPair b u.2=0:=by
      rcases shape with h|h
      · have v:Continuous (fun u:ℝ×HurwitzOrbitPlane=>u.2.1):=by fun_prop
        filter_upwards [v.continuousAt.eventually (eventually_lt_nhds h)] with u hu
        by_contra nz
        exact lt_asymm hu (hurwitz_orbit_pair_support b u.2 nz).1
      · have v:Continuous (fun u:ℝ×HurwitzOrbitPlane=>hurwitzOrbitOrdinate b u.2):=by
          cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
        filter_upwards [v.continuousAt.eventually (eventually_lt_nhds h)] with u hu
        by_contra nz
        exact lt_asymm hu (hurwitz_orbit_pair_support b u.2 nz).2.2.1
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [nh] with u hu
    simp [flex_packet,hu]

noncomputable def hurwitzFlexCost (Q:ℝ):ℝ:=
  Real.exp (1+|Real.log Q|)/(Q*Real.sqrt Q)

private theorem flex_identity {Q a u y:ℝ} (qp:0<Q) (yp:0<y) (up:0<u)
    (step:u⁻¹=1+|Real.log Q|) (sgn:a*(u⁻¹-1)=Real.log Q) (s:Bool):
    hurwitzNormalizedSignedProfile s (Q*y)=hurwitzFlexCost Q • flex_signed s a u y:=by
  have par (κ:ℕ):hurwitzNormalizedParityProfile κ (Q*y)=hurwitzFlexCost Q • flex_parity κ a u y:=by
    have shift:a*u⁻¹+(Real.log y-a)=Real.log (Q*y):=by rw [Real.log_mul qp.ne' yp.ne'];linarith
    rw [step] at shift
    rw [hurwitzNormalizedParityProfile,hurwitz_flex_fourier_exact κ (mul_pos qp yp)]
    simp only [flex_parity,hurwitzFlexGlue,Polynomial.eval_one,one_mul,shift,
      expNegInvGlue,not_le.mpr up,ite_false,Real.exp_neg,step,hurwitzFlexCost,
      Real.sqrt_mul qp.le,Complex.real_smul]
    push_cast
    have f:=Complex.ofReal_ne_zero.mpr (Real.exp_pos (1+|Real.log Q|)).ne'
    field_simp
  rw [hurwitzNormalizedSignedProfile,par,par,flex_signed]
  simp only [Complex.real_smul];ring

private theorem flex_scale {A B a u:ℝ} (ap:0<A) (bp:0<B) (up:0<u)
    (step:u⁻¹=1+|Real.log (A*B)|) (sgn:a*(u⁻¹-1)=Real.log (A*B)) (b s c:Bool):
    hurwitzPrimitiveSiegel (hurwitzOrbitPacket A B b s c)=
      fun g=>hurwitzFlexCost (A*B) • hurwitzPrimitiveSiegel
        (hurwitzOrbitScaledTest A B (fun z=>flex_packet b s c a (u,z))) g:=by
  funext g
  unfold hurwitzPrimitiveSiegel
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro i
  let z:=hurwitzOrbitCoordinates A B (hurwitzModularRow g i.val)
  let r:=z.1*hurwitzOrbitOrdinate b z
  have pp:=mul_pos ap bp
  change hurwitzOrbitMellinPacket b s c (Real.log (A*B),z)=
    hurwitzFlexCost (A*B) • flex_packet b s c a (u,z)
  by_cases q:hurwitzOrbitWindowPair b z=0
  · simp [hurwitzOrbitMellinPacket,flex_packet,q]
  obtain ⟨xx,_,yy,_⟩:=hurwitz_orbit_pair_support b z q
  have rp:0<r:=mul_pos (by linarith) (by linarith)
  simp only [hurwitzOrbitMellinPacket,flex_packet,Real.exp_log pp,
    show A*B*z.1*hurwitzOrbitOrdinate b z=A*B*r by dsimp [r];ring,flex_identity pp rp up step sgn]
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,Complex.real_smul,map_mul,
    Complex.conj_ofReal,r] <;> ring

theorem hurwitz_flex_packet_differences (n:ℕ) (b s c:Bool):
    ∃C d:ℝ,0≤C ∧ 0<d ∧ ∀{A B δ:ℝ},0<A → 0<B → 0<δ → δ≤d →
    ∀Ω:Set HurwitzRealSL,(∀v∈Ω,HurwitzRowPerturbation A B δ v) →
    HurwitzOrbitDifferences Ω δ n
      (hurwitzFlexCost (A*B)*(hurwitzOrbitRowCount A B*C))
      (hurwitzPrimitiveSiegel (hurwitzOrbitPacket A B b s c)):=by
  have uniform (a:ℝ):=hurwitz_orbit_family_differences n (Icc (0:ℝ) 1) isCompact_Icc
    (flex_packet b s c a) (flex_smooth b s c a) (show 0<(1/8:ℝ) by norm_num)
  obtain ⟨C,d,c0,dp,h⟩:=uniform 1
  obtain ⟨D,e,d0,ep,k⟩:=uniform (-1)
  refine ⟨C+D,min d e,by positivity,by positivity,?_⟩
  intro A B δ ap bp del small Ω pert
  let u:=(1+|Real.log (A*B)|)⁻¹
  have up:0<u:=by unfold u;positivity
  have um:u∈Icc (0:ℝ) 1:=⟨up.le,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))⟩
  have step:u⁻¹=1+|Real.log (A*B)|:=inv_inv _
  have cost:0≤hurwitzFlexCost (A*B):=by unfold hurwitzFlexCost;positivity
  have count:0≤hurwitzOrbitRowCount A B:=by unfold hurwitzOrbitRowCount;positivity
  obtain ⟨u1,u2⟩:=le_min_iff.mp small
  rcases le_total 0 (Real.log (A*B)) with pos|neg
  · have sg:1*(u⁻¹-1)=Real.log (A*B):=by rw [step,abs_of_nonneg pos];ring
    rw [flex_scale ap bp up step sg]
    apply ((h u um (flex_scope b s c 1 u) ap bp del u1 Ω pert).smul cost).mono del.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right d0) count) cost
  · have sg:(-1)*(u⁻¹-1)=Real.log (A*B):=by rw [step,abs_of_nonpos neg];ring
    rw [flex_scale ap bp up step sg]
    apply ((k u um (flex_scope b s c (-1) u) ap bp del u2 Ω pert).smul cost).mono del.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left c0) count) cost

end YoungWu
end

-- OrbitFlexChart
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzFlexChord (T d c v:ℝ) (G:(ℝ×ℝ)→ℂ):ℂ:=
  (∑n∈Finset.Icc 1 ⌊5*T⌋₊,G (v,((n:ℝ)+c*v/T)/(T*d))*((n.totient:ℂ)/n))/((T*d:ℝ):ℂ)

noncomputable def hurwitzFlexPlane (T:ℝ) (F G:(ℝ×ℝ)→ℂ) (x y:ℝ×ℝ):ℂ:=
  F x*(G ∘ hurwitzHeckePlaneDilation T) y

theorem hurwitz_flex_chart {T a d M:ℝ} (tp:0<T) (ap:0<a) (dp:0<d) (c:ℝ)
    (F G:(ℝ×ℝ)→ℂ) (gm:Measurable G) (gb:∀x,‖G x‖≤M)
    (gs:∀x,G x≠0→x.1∈Set.Icc a (2*a)):
    let P:=hurwitzFlexPlane T F G
    ((6/π^2:ℝ):ℂ)*(d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest ⌊5*T⌋₊ P (hurwitzMatrixChart (c,d) z)))=
      F (d,c)*(((6/π^2:ℝ):ℂ)*(∫v in Set.Icc a (2*a),hurwitzFlexChord T d c v G)):=by
  intro P
  let N:=⌊5*T⌋₊
  let S:=Set.Icc a (2*a)
  let D:=fun (v w:ℝ)=>G (v,w)
  let U (n r:ℕ) (z:ℝ):=let q:=hurwitzOrbitRow T n r (hurwitzHaarRowChart z c d dp.ne');D q.1 q.2
  let J (n:ℕ):=(range n).filter (fun r:ℕ=>IsCoprime (r:ℤ) (n:ℤ))
  have ui (n:ℕ) (hn:n∈Finset.Icc 1 N) (r:ℕ):Integrable (U n r):=by
    have np:0<(n:ℝ):=Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    let z1:=fun z:ℝ=>T*((n:ℝ)*z+(r:ℝ)*d)
    let z2:=fun z:ℝ=>((n:ℝ)*((1+z*c)/d)+(r:ℝ)*c)/T
    have zm:Measurable z1:=by dsimp only [z1];fun_prop
    have wm:Measurable z2:=by dsimp only [z2];fun_prop
    have um:Measurable (U n r):=gm.comp (zm.prodMk wm)
    let V:=(2*a+|T*(r:ℝ)*d|)/(T*(n:ℝ))
    have box {z:ℝ} (h:U n r z≠0):z∈Set.Icc (-V) V:=by
      apply abs_le.mp;apply (le_div_iff₀ (mul_pos tp np)).mpr
      have v:z1 z∈S:=gs _ h
      have q:|z1 z|≤2*a:=by rw [abs_of_pos (ap.trans_le v.1)];exact v.2
      have y:z1 z-T*(r:ℝ)*d=z*(T*(n:ℝ)):=by dsimp only [z1];ring
      exact (show |z| *(T*(n:ℝ))=|z1 z-T*(r:ℝ)*d| by rw [y,abs_mul,abs_of_pos (mul_pos tp np)]).le.trans
        ((abs_sub ..).trans (add_le_add q le_rfl))
    have iq:IntegrableOn (U n r) (Set.Icc (-V) V):=by
      apply (integrableOn_const (C:=M) measure_Icc_lt_top.ne).mono' um.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun _=>gb _
    exact iq.integrable_of_forall_notMem_eq_zero (fun z h=>Classical.byContradiction (fun hz=>h (box hz)))
  have eq (z:ℝ):hurwitzFullUnfoldedTest N P (hurwitzMatrixChart (c,d) z)=
      ∑n∈Finset.Icc 1 N,∑r∈J n,F (d,c)*U n r z:=by
    rw [hurwitz_matrix_chart_basic z c d dp.ne'];apply sum_congr rfl;intro n _;apply sum_congr rfl;intro r _
    change F (1*d+0*z,1*c+0*((1+z*c)/d))*D (((r:ℝ)*d+(n:ℝ)*z)*T) (((r:ℝ)*c+(n:ℝ)*((1+z*c)/d))/T)=
      F (d,c)*D (T*((n:ℝ)*z+(r:ℝ)*d)) (((n:ℝ)*((1+z*c)/d)+(r:ℝ)*c)/T)
    simp only [one_mul,zero_mul,add_zero];rw [add_comm ((r:ℝ)*d),add_comm ((r:ℝ)*c),mul_comm _ T]
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let K (n:ℕ):ℂ:=η*((n.totient:ℂ)/n)/((T*d:ℝ):ℂ)
  let A (n:ℕ) (v:ℝ):=D v (((n:ℝ)+c*v/T)/(T*d))
  have ai (n:ℕ):IntegrableOn (A n) S:=by
    have am:Measurable (A n):=gm.comp (measurable_id.prodMk (by fun_prop))
    apply (integrableOn_const (C:=M) measure_Icc_lt_top.ne).mono' am.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun _=>gb _
  have line (n:ℕ) (hn:n∈Finset.Icc 1 N):
      η*(d⁻¹ • (∫z:ℝ,∑r∈J n,F (d,c)*U n r z))=
        F (d,c)*(∫v in S,K n*A n v):=by
    rw [integral_finsetSum _ (fun r _=>(ui n hn r).const_mul (F (d,c)))]
    simp_rw [MeasureTheory.integral_const_mul,←Finset.mul_sum]
    have e: (∫v in S,A n v)=(∫v:ℝ,A n v):=by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv;by_contra h;exact hv (gs _ h)
    rw [e]
    have z:=(hurwitz_haar_orbit_row_totient tp dp (show 0<n from (Finset.mem_Icc.mp hn).1) c D)
    change (6/π^2/d:ℝ) • (∑r∈J n,∫b:ℝ,U n r b)=_ • (∫v:ℝ,A n v) at z
    rw [show K n*(∫v:ℝ,A n v)=((6/π^2)*((n.totient:ℝ)/n)/(T*d):ℝ) • (∫v:ℝ,A n v) by
      dsimp only [K,η];rw [Complex.real_smul];push_cast;rfl,←z]
    dsimp only [η];simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_inv];ring
  change η*(d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest N P (hurwitzMatrixChart (c,d) z)))=_
  simp_rw [eq]
  rw [integral_finsetSum _ (fun n hn=>integrable_finsetSum _ (fun r _=>(ui n hn r).const_mul (F (d,c)))),
    Finset.smul_sum,Finset.mul_sum,sum_congr rfl line,←Finset.mul_sum,
    ←integral_finsetSum _ (fun n _=>(ai n).const_mul (K n)),←MeasureTheory.integral_const_mul (r:=η)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc;intro v _
  dsimp only [hurwitzFlexChord]
  rw [←mul_div_assoc,mul_sum,Finset.sum_div]
  apply sum_congr rfl;intro n _
  dsimp only [K,A,D,η];ring

end YoungWu
end

-- OrbitFlexCompare
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu
open private box_compare unfolded_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump

theorem hurwitz_flex_shear {a b c v T:ℝ} (tp:0<T) (ap:0<a) (gap:16*a*b≤T^2)
    (hc:|c|≤2*b) (hv:v∈Set.Icc a (2*a)): |c*v/T|≤T/4:=by
  rw [abs_div,abs_mul,abs_of_pos tp,abs_of_pos (ap.trans_le hv.1),div_le_iff₀ tp]
  have bv:=mul_le_mul hc hv.2 (ap.trans_le hv.1).le ((abs_nonneg c).trans hc)
  linarith only [gap,bv]

theorem hurwitz_flex_compare {T a b L M E:ℝ} (tp:0<T) (ap:0<a) (bp:0<b) (gap:16*a*b≤T^2)
    (F G:(ℝ×ℝ)→ℂ) (fm:Measurable F) (gm:Measurable G) (fb:∀x,‖F x‖≤L) (gb:∀x,‖G x‖≤M)
    (fs:∀x,F x≠0→x.1∈Set.Icc 1 2 ∧ |x.2|≤2*b)
    (gs:∀x,G x≠0→x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2)
    (C:ℂ) (approx:∀d∈Set.Icc (1:ℝ) 2,∀c:ℝ,|c|≤2*b→
      ‖(∫v in Set.Icc a (2*a),hurwitzFlexChord T d c v G)-C‖≤E):
    let X:=hurwitzPrimitiveSiegel F
    let Y:=hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation T)
    ‖(∫g in hurwitzFrameDomain,X g*Y g ∂hurwitzProbabilityHaar)-
      (∫d in Set.Icc (1:ℝ) 2,∫c in Set.Icc (-(2*b)) (2*b),F (d,c))*(((6/π^2:ℝ):ℂ)*C)‖≤
      L*((6/π^2)*E)*(4*b):=by
  intro X Y
  let A:=Set.Icc (1:ℝ) 2
  let J:=Set.Icc (-(2*b)) (2*b)
  let N:=⌊5*T⌋₊
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let P:=hurwitzFlexPlane T F G
  let Q (d c:ℝ):=η*(d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest N P (hurwitzMatrixChart (c,d) z)))
  let W (d c:ℝ):=F (d,c)*(η*C)
  let B:=G ∘ hurwitzHeckePlaneDilation T
  let K:=2+2*b+2*a/T+2*T
  have kp:0≤K:=by dsimp only [K];positivity
  have lm:0≤L:=(norm_nonneg _).trans (fb 0)
  have bm:Measurable B:=gm.comp (measurable_fst.mul_const _ |>.prodMk (measurable_snd.div_const _))
  have pm:Measurable (Function.uncurry P):=(fm.comp measurable_fst).mul (bm.comp measurable_snd)
  have bound (x y:ℝ×ℝ):‖P x y‖≤L*M:=by
    change ‖F x*B y‖≤_;rw [norm_mul]
    exact mul_le_mul (fb _) (gb _) (norm_nonneg _) lm
  have fbox (x:ℝ×ℝ) (nz:F x≠0):|x.1|≤K ∧ |x.2|≤K:=by
    obtain ⟨⟨l,h⟩,c⟩:=fs x nz
    rw [abs_of_pos (zero_lt_one.trans_le l)]
    dsimp only [K];constructor <;> linarith [show 0<2*a/T by positivity]
  have bbox (y:ℝ×ℝ) (nz:B y≠0):|y.1|≤K ∧ |y.2|≤K:=by
    obtain ⟨⟨l,h⟩,w,q⟩:=gs _ nz
    change a≤y.1*T at l
    change y.1*T≤2*a at h
    change 1<y.2/T at w
    change y.2/T≤2 at q
    have p1:0<y.1:=(mul_pos_iff_of_pos_right tp).mp (ap.trans_le l)
    have p2:0<y.2:=(div_pos_iff_of_pos_right tp).mp (zero_lt_one.trans w)
    rw [abs_of_pos p1,abs_of_pos p2]
    have u:= (le_div_iff₀ tp).mpr h
    have r:= (div_le_iff₀ tp).mp q
    dsimp only [K];constructor <;> linarith
  have sc (x y:ℝ×ℝ) (hz:P x y≠0):
       0<x.1 ∧ |x.1|≤K ∧ |x.2|≤K ∧ |y.1|≤K ∧ |y.2|≤K ∧
       0<x.1*y.2-x.2*y.1 ∧ x.1*y.2-x.2*y.1≤5*T:=by
    obtain ⟨xf,yg⟩:=mul_ne_zero_iff.mp (show F x*B y≠0 from hz)
    obtain ⟨⟨l,h⟩,c⟩:=fs _ xf
    obtain ⟨v,w,q⟩:=gs _ yg
    have sh:=hurwitz_flex_shear tp ap gap c v
    change |x.2*(y.1*T)/T|≤T/4 at sh
    rw [show x.2*(y.1*T)/T=x.2*y.1 by field_simp] at sh
    change 1<y.2/T at w
    change y.2/T≤2 at q
    have t2:T≤y.2:=by simpa only [one_mul] using ((lt_div_iff₀ tp).mp w).le
    have y2:=(div_le_iff₀ tp).mp q
    have p2:=tp.trans_le t2
    have lo:=mul_le_mul l t2 tp.le (zero_le_one.trans l)
    have hi:=mul_le_mul h y2 p2.le (by norm_num)
    exact ⟨zero_lt_one.trans_le l,(fbox x xf).1,(fbox x xf).2,(bbox y yg).1,(bbox y yg).2,
      by linarith [(abs_le.mp sh).2],by linarith [(abs_le.mp sh).1]⟩
  have prod (g:SL(2,ℝ)):X g*Y g=∑'z:HurwitzAllPrimitiveColumns,
      P (hurwitzModularRow g z.val.1) (hurwitzModularRow g z.val.2):=
    hurwitz_siegel_product_rows g F B kp kp fbox bbox
  have rm:=unfolded_meas N P pm
  have cm:Measurable (fun z:(ℝ×ℝ)×ℝ=>hurwitzMatrixChart (z.1.2,z.1.1) z.2):=
    hurwitz_matrix_chart_measurable.comp ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)
  have qm:Measurable (Function.uncurry Q):=
    ((measurable_fst.inv).smul ((rm.comp cm).stronglyMeasurable.integral_prod_right').measurable).const_mul η
  have wm:Measurable (Function.uncurry W):=fm.mul_const _
  have id (d c:ℝ) (dp:0<d):Q d c=F (d,c)*(η*(∫v in Set.Icc a (2*a),hurwitzFlexChord T d c v G)):=
    hurwitz_flex_chart tp ap dp c F G gm gb (fun _ h=>(gs _ h).1)
  have positive {d:ℝ} (h:d∈A):0<d:=zero_lt_one.trans_le h.1
  have away {d c:ℝ} (dp:0<d) (h:d∉A ∨ c∉J):Q d c=0:=by
    rw [id _ _ dp,mul_eq_zero];left;by_contra q
    exact h.elim (fun x=>x (fs _ q).1) (fun x=>x (abs_le.mp (fs _ q).2))
  simp_rw [prod]
  rw [hurwitz_probability_haar_set_integral,hurwitz_flex_haar_unfold hurwitz_frame_fundamental_domain kp P pm bound sc]
  have chop:(η*(∫d:ℝ in Ioi 0,∫c:ℝ,d⁻¹ • (∫z:ℝ,hurwitzFullUnfoldedTest N P (hurwitzMatrixChart (c,d) z))))=
      ∫d in A,∫c in J,Q d c:=by
    rw [←MeasureTheory.integral_const_mul]
    simp_rw [←MeasureTheory.integral_const_mul (r:=η)]
    change (∫d:ℝ in Ioi 0,∫c:ℝ,Q d c)=_
    have zero (d:ℝ) (h:d∈Set.Ioi 0 \ A):(∫c:ℝ,Q d c)=0:=by
      rw [show Q d=fun _=>0 from funext (fun c=>away (c:=c) h.1 (Or.inl h.2))];simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t:=Set.Ioi (0:ℝ)) measurableSet_Ioi (fun d h=>positive h) zero]
    apply setIntegral_congr_fun measurableSet_Icc;intro d hd
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun c hc=>away (positive hd) (Or.inr hc))).symm
  have center:(∫d in A,∫c in J,W d c)=(∫d in A,∫c in J,F (d,c))*(η*C):=by
    simp only [W,MeasureTheory.integral_mul_const]
  rw [chop,←center]
  have ja:volume.real J=4*b:=by
    dsimp only [J];rw [Real.volume_real_Icc_of_le (by linarith)];ring
  have aa:volume.real A=1:=by
    dsimp only [A];rw [Real.volume_real_Icc_of_le (by norm_num)];norm_num
  rw [←ja,←mul_one (L*((6/π^2)*E)*volume.real J),←aa]
  apply box_compare A J measure_Icc_lt_top measure_Icc_lt_top measurableSet_Icc measurableSet_Icc Q W qm wm (B:=L*‖η*C‖)
  · intro d _ c _;dsimp only [W];rw [norm_mul];exact mul_le_mul_of_nonneg_right (fb _) (norm_nonneg _)
  · intro d hd c hc;dsimp only [W];rw [id _ _ (positive hd),←mul_sub,←mul_sub,norm_mul,norm_mul]
    have he:‖η‖=6/π^2:=by dsimp only [η];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [he]
    exact mul_le_mul (fb _) (mul_le_mul_of_nonneg_left (approx _ hd _ (abs_le.mpr hc)) (by positivity)) (by positivity) lm

end YoungWu
end

-- OrbitFlexChord
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_flex_chord_norm {T d M:ℝ} (tp:0<T) (d1:1≤d)
    (G:(ℝ×ℝ)→ℂ) (gb:∀x,‖G x‖≤M) (c v:ℝ):
    ‖hurwitzFlexChord T d c v G‖≤5*M:=by
  have dp:=zero_lt_one.trans_le d1
  have m0:0≤M:=(norm_nonneg _).trans (gb 0)
  have bd (n:ℕ) (hn:n∈Finset.Icc 1 ⌊5*T⌋₊):
      ‖G (v,((n:ℝ)+c*v/T)/(T*d))*((n.totient:ℂ)/n)‖≤M:=by
    have np:0<(n:ℝ):=Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one np).mpr
      (Nat.cast_le.mpr (Nat.totient_le n)))).trans (gb _)
  unfold hurwitzFlexChord
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos tp dp)]
  apply (div_le_iff₀ (mul_pos tp dp)).mpr
  apply (norm_sum_le_of_le _ bd).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0≤5*T by positivity)) m0).trans
  linarith only [le_mul_of_one_le_right (show 0≤5*T*M by positivity) d1]

theorem hurwitz_flex_density_le_one : 6/π^2≤1:=by
  rw [div_le_iff₀ (by positivity : 0<π^2)]
  nlinarith only [Real.pi_gt_three]

private theorem flex_full {u v j c a b:ℝ} {N:ℕ} (jp:0<j) (ha:u=j*a+c) (hb:v=j*b+c)
    (u1:1≤u) (uv:u≤v) (vn:⌊v⌋₊≤N) (f:ℝ→ℂ):
    (∑n∈Finset.Icc 1 N,(if ((n:ℝ)-c)/j∈Set.Ioc a b then f (((n:ℝ)-c)/j) else 0)*((n.totient:ℂ)/n))=
    ∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,f (((n:ℝ)-c)/j)*((n.totient:ℂ)/n):=by
  let S:=Finset.Ioc ⌊u⌋₊ ⌊v⌋₊
  have mem (n:ℕ):n∈S ↔ ((n:ℝ)-c)/j∈Set.Ioc a b:=by
    dsimp only [S];rw [Finset.mem_Ioc,Set.mem_Ioc,Nat.floor_lt (zero_le_one.trans u1),Nat.le_floor_iff (zero_le_one.trans (u1.trans uv)),lt_div_iff₀ jp,div_le_iff₀ jp]
    rw [ha,hb];constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith only [h,g,mul_comm j a,mul_comm j b]
  have sub:S⊆Finset.Icc 1 N:=by
    intro n h;obtain ⟨l,r⟩:=Finset.mem_Ioc.mp h
    exact Finset.mem_Icc.mpr ⟨by omega,r.trans vn⟩
  let H:=fun n:ℕ=>(if ((n:ℝ)-c)/j∈Set.Ioc a b then f (((n:ℝ)-c)/j) else 0)*((n.totient:ℂ)/n)
  change (∑n∈Finset.Icc 1 N,H n)=_
  rw [←sum_subset sub (f:=H) (fun n _ hh=>by simp only [H,ite_eq_right (fun x=>hh ((mem n).mpr x)),zero_mul])]
  exact sum_congr rfl (fun n hn=>by simp only [H,ite_eq_left ((mem n).mp hn)])

private theorem flex_weighted {R T x h a b M:ℝ} (xp:0<x) (tp:0<T) (ab:a≤b)
    (low:1≤T*x*a+h) (high:T*x*b+h≤R)
    (g:ℝ→ℂ) (test:∀v∈Set.Icc a b,DifferentiableAt ℝ g v ∧ ‖g v‖≤M ∧ ‖deriv g v‖≤M):
    ‖hurwitzWeightedOrbitChord T x h a b g-((6/π^2:ℝ):ℂ)*(∫w in a..b,g w)‖≤
      (3+log R)*(2*M+M*(b-a))/(T*x):=by
  let k:=T*x
  let I:=fun y:ℝ=>(y-h)/k
  let F:=fun y:ℝ=>g (I y)
  let u:=k*a+h;let v:=k*b+h
  have k0:0<k:=mul_pos tp xp
  have ua:I u=a:=by dsimp only [I,u];field_simp;ring
  have vb:I v=b:=by dsimp only [I,v];field_simp;ring
  have uv:u≤v:=add_le_add (mul_le_mul_of_nonneg_left ab k0.le) le_rfl
  have m0:0≤M:=(norm_nonneg _).trans (test a ⟨le_rfl,ab⟩).2.1
  have inv (z:ℝ) (hz:z∈Set.Icc u v):I z∈Set.Icc a b:=by
    constructor
    · change a≤(z-h)/k;rw [le_div_iff₀ k0];dsimp only [u,v] at hz;linarith only [hz.1,mul_comm k a]
    · change (z-h)/k≤b;rw [div_le_iff₀ k0];dsimp only [u,v] at hz;linarith only [hz.2,mul_comm k b]
  have chain (z:ℝ) (hz:z∈Set.Icc u v):HasDerivAt F ((k⁻¹:ℝ) • deriv g (I z)) z:=by
    have id : HasDerivAt I k⁻¹ z:=by simpa only [I,one_div,sub_zero,id_eq] using! ((hasDerivAt_id z).sub_const h).div_const k
    exact (test _ (inv z hz)).1.hasDerivAt.scomp z id
  have reduced:=hurwitz_smooth_primitive_orbit low uv F (fun z hz=>(chain z hz).differentiableAt) (M:=M/k) (by
    intro z hz;rw [(chain z hz).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr k0),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (test _ (inv z hz)).2.2 (inv_pos.mpr k0).le)
  have integ:(∫y in u..v,F y)=((k:ℝ):ℂ)*(∫w in a..b,g w):=by
    rw [←Complex.real_smul]
    change (∫y in k*a+h..k*b+h,F y)=_
    rw [← intervalIntegral.smul_integral_comp_mul_add F k h]
    apply congrArg (fun z:ℂ=>k • z);apply intervalIntegral.integral_congr;intro w _
    change g ((k*w+h-h)/k)=g w
    congr 1;field_simp;ring
  have q:=test a ⟨le_rfl,ab⟩;have q':=test b ⟨ab,le_rfl⟩
  have vl:3+log v≤3+log R:=by linarith only [log_le_log (zero_lt_one.trans_le (low.trans uv)) high]
  have v0:0≤3+log R:=by linarith only [log_nonneg (low.trans (uv.trans high))]
  have factor:M/k*(v-u)=M*(b-a):=by dsimp only [u,v];field_simp;ring
  change ‖((∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,F n*((n.totient:ℂ)/n))/(k:ℂ))-((6/π^2:ℝ):ℂ)*_‖≤_ / k
  rw [show _/(k:ℂ)-((6/π^2:ℝ):ℂ)*(∫w in a..b,g w)=
    ((∑n∈Finset.Ioc ⌊u⌋₊ ⌊v⌋₊,F n*((n.totient:ℂ)/n))-((6/π^2:ℝ):ℂ)*(∫y in u..v,F y))/(k:ℂ) by
      rw [integ];field_simp [Complex.ofReal_ne_zero.mpr k0.ne']]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos k0]
  apply div_le_div_of_nonneg_right (reduced.trans _) k0.le
  dsimp only [F];rw [ua,vb,factor]
  exact mul_le_mul vl (by linarith only [q.2.1,q'.2.1]) (by positivity) v0

theorem hurwitz_flex_chord_error {T d c v M:ℝ} (tp:0<T) (hd:d∈Set.Icc (1:ℝ) 2)
    (sh:|c*v/T|≤T/4) (G:(ℝ×ℝ)→ℂ) (gb:∀x,‖G x‖≤M)
    (gs:∀x,G x≠0→x.2∈Set.Ioc 1 2)
    (gd:∀w∈Set.Icc (1:ℝ) 2,DifferentiableAt ℝ (fun u=>G (v,u)) w ∧ ‖deriv (fun u=>G (v,u)) w‖≤M):
    ‖hurwitzFlexChord T d c v G-((6/π^2:ℝ):ℂ)*(∫w in (1:ℝ)..2,G (v,w))‖≤
      (3+log (1+5*T))*(4*M)/T:=by
  have dp:=zero_lt_one.trans_le hd.1
  have m0:0≤M:=(norm_nonneg _).trans (gb 0)
  have lp:0≤log (1+5*T):=Real.log_nonneg (by linarith)
  by_cases big:2≤T
  · let h:=-(c*v/T)
    have low:1≤T*d*1+h:=by
      dsimp only [h];linarith only [big,(abs_le.mp sh).2,le_mul_of_one_le_right tp.le hd.1]
    have high:T*d*2+h≤5*T:=by
      dsimp only [h];linarith only [tp,(abs_le.mp sh).1,mul_le_mul_of_nonneg_left hd.2 tp.le]
    have e:hurwitzFlexChord T d c v G=hurwitzWeightedOrbitChord T d h 1 2 (fun u=>G (v,u)):=by
      have eq:=flex_full (j:=T*d) (c:=h) (a:=1) (b:=2) (mul_pos tp dp)
        rfl rfl low (by linarith only [mul_pos tp dp]) (Nat.floor_mono high) (fun u=>G (v,u))
      unfold hurwitzFlexChord hurwitzWeightedOrbitChord
      rw [←eq]
      congr 1
      apply sum_congr rfl;intro n _
      dsimp only [h];rw [sub_neg_eq_add]
      split_ifs with hn
      · rfl
      · rw [show G (v,((n:ℝ)+c*v/T)/(T*d))=0 from Classical.byContradiction (fun nz=>hn (gs _ nz))]
    rw [e]
    apply (flex_weighted dp tp (show (1:ℝ)≤2 by norm_num) low (high.trans (by linarith : 5*T≤1+5*T))
      (fun u=>G (v,u)) (M:=M) (fun w hw=>⟨(gd _ hw).1,gb _,(gd _ hw).2⟩)).trans
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith : 2*M+M*(2-1)≤4*M) (by positivity))
      tp (le_mul_of_one_le_right tp.le hd.1)
  · have h:‖∫w in (1:ℝ)..2,G (v,w)‖≤M:=by
      rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
      apply (norm_setIntegral_le_of_norm_le_const (f:=fun w:ℝ=>G (v,w)) (C:=M) (s:=Set.Ioc 1 2) (μ:=volume) measure_Ioc_lt_top (fun _ _=>gb _)).trans
      rw [Real.volume_real_Ioc_of_le (by norm_num)];linarith
    apply (norm_sub_le ..).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<6/π^2)]
    apply (add_le_add (hurwitz_flex_chord_norm tp hd.1 G gb c v)
      ((mul_le_of_le_one_left (norm_nonneg _) hurwitz_flex_density_le_one).trans h)).trans
    rw [le_div_iff₀ tp]
    nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge big) m0,mul_nonneg lp m0]

end YoungWu
end

-- OrbitFlexMass
section
open Matrix Real Set Finset MeasureTheory
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_flex_rectangle_mean {u v R S M:ℝ} (up:0<u)
    (F:(ℝ×ℝ)→ℂ) (fm:Measurable F) (fb:∀x,‖F x‖≤M)
    (fs:∀x,F x≠0→x.1∈Set.Icc u v ∧ x.2∈Set.Icc R S):
    (∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel F g ∂hurwitzProbabilityHaar)=
      ((6/π^2:ℝ):ℂ)*(∫d in Set.Icc u v,∫c in Set.Icc R S,F (d,c)):=by
  let K:=1+1/u+|v|+|R|+|S|
  have k1:1≤K:=by dsimp only [K];linarith [abs_nonneg v,abs_nonneg R,abs_nonneg S,one_div_pos.mpr up]
  have le:1/K≤u:=by
    rw [one_div,inv_le_comm₀ (zero_lt_one.trans_le k1) up,←one_div]
    dsimp only [K];linarith [abs_nonneg v,abs_nonneg R,abs_nonneg S]
  have scope (x:ℝ×ℝ) (nz:F x≠0):x.1∈Set.Icc (1/K) K ∧ |x.2|≤K:=by
    obtain ⟨⟨l,h⟩,r,s⟩:=fs _ nz
    have a:=one_div_pos.mpr up
    refine ⟨⟨le.trans l,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp only [K] <;>
      linarith [abs_nonneg v,abs_nonneg R,abs_nonneg S,le_abs_self v,neg_le_abs R,le_abs_self S]
  rw [hurwitz_primitive_siegel_mean k1 F fm fb scope]
  congr 1
  have zero (d:ℝ) (q:d∈Set.Ioi 0 \ Set.Icc u v):(∫c:ℝ,F (d,c))=0:=by
    have van (c:ℝ):F (d,c)=0:=Classical.byContradiction fun nz=>q.2 (fs _ nz).1
    simp only [van,integral_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t:=Set.Ioi (0:ℝ)) (s:=Set.Icc u v) measurableSet_Ioi (fun d h=>up.trans_le h.1) zero]
  apply setIntegral_congr_fun measurableSet_Icc;intro d _
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun c hc=>Classical.byContradiction fun nz=>hc (fs _ nz).2)).symm

theorem hurwitz_flex_pair_mass {T a b L M:ℝ} (tp:0<T) (ap:0<a) (bp:0<b) (gap:16*a*b≤T^2)
    (F G:(ℝ×ℝ)→ℂ) (fm:Measurable F) (gm:Measurable G) (fb:∀x,‖F x‖≤L) (gb:∀x,‖G x‖≤M)
    (fs:∀x,F x≠0→x.1∈Set.Icc 1 2 ∧ |x.2|≤2*b)
    (gs:∀x,G x≠0→x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2):
    let X:=hurwitzPrimitiveSiegel F
    let Y:=hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation T)
    ‖∫g in hurwitzFrameDomain,X g*Y g ∂hurwitzProbabilityHaar‖≤20*L*M*a*b:=by
  intro X Y
  have lm:0≤L:=(norm_nonneg _).trans (fb 0)
  have mm:0≤M:=(norm_nonneg _).trans (gb 0)
  have approx (d:ℝ) (hd:d∈Set.Icc (1:ℝ) 2) (c:ℝ) (_:|c|≤2*b):
      ‖(∫v in Set.Icc a (2*a),hurwitzFlexChord T d c v G)-(0:ℂ)‖≤5*M*a:=by
    rw [sub_zero]
    apply (norm_setIntegral_le_of_norm_le_const (f:=fun v=>hurwitzFlexChord T d c v G)
      (s:=Set.Icc a (2*a)) (μ:=volume) measure_Icc_lt_top (fun v _=>hurwitz_flex_chord_norm tp hd.1 G gb c v)).trans
    rw [Real.volume_real_Icc_of_le (by linarith)];exact le_of_eq (by ring)
  have q:=hurwitz_flex_compare tp ap bp gap F G fm gm fb gb fs gs 0 approx
  simp only [mul_zero,sub_zero] at q
  apply q.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity : 0≤5*M*a) hurwitz_flex_density_le_one) lm) (by positivity:0≤4*b)).trans_eq
  ring

theorem hurwitz_flex_covariance_mass {T a b L M:ℝ} (tp:0<T) (ap:0<a) (bp:0<b) (gap:16*a*b≤T^2)
    (F G:(ℝ×ℝ)→ℂ) (fm:Measurable F) (gm:Measurable G) (fb:∀x,‖F x‖≤L) (gb:∀x,‖G x‖≤M)
    (fs:∀x,F x≠0→x.1∈Set.Icc 1 2 ∧ |x.2|≤2*b)
    (gs:∀x,G x≠0→x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2)
    (gd:∀v∈Set.Icc a (2*a),∀w∈Set.Icc (1:ℝ) 2,
      DifferentiableAt ℝ (fun u=>G (v,u)) w ∧ ‖deriv (fun u=>G (v,u)) w‖≤M):
    ‖hurwitzPrimitiveCovariance F (G ∘ hurwitzHeckePlaneDilation T)‖≤
      16*L*M*a*b*(3+log (1+5*T))/T:=by
  let η:ℂ:=((6/π^2:ℝ):ℂ)
  let S:=Set.Icc a (2*a)
  let W:=Set.Icc (1:ℝ) 2
  let V (v:ℝ):=η*(∫w in W,G (v,w))
  let E:=(3+log (1+5*T))*(4*M)/T
  have l0:0≤L:=(norm_nonneg _).trans (fb 0)
  have m0:0≤M:=(norm_nonneg _).trans (gb 0)
  have lp:0≤log (1+5*T):=Real.log_nonneg (by linarith)
  have e0:0≤E:=by dsimp only [E];positivity
  have first:=hurwitz_flex_rectangle_mean (u:=1) (v:=2) (R:=-(2*b)) (S:=2*b) zero_lt_one F fm fb
    (fun x nz=>⟨(fs _ nz).1,abs_le.mp (fs _ nz).2⟩)
  have second:(∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel (G ∘ hurwitzHeckePlaneDilation T) g ∂hurwitzProbabilityHaar)=
      ∫v in S,V v:=by
    simp_rw [hurwitz_hecke_siegel_dilation G T tp]
    rw [hurwitz_hecke_quotient_right_integral _ _ (hurwitz_primitive_siegel_invariant G),
      hurwitz_flex_rectangle_mean (u:=a) (v:=2*a) (R:=1) (S:=2) ap G gm gb
        (fun x nz=>⟨(gs _ nz).1,Set.Ioc_subset_Icc_self (gs _ nz).2⟩)]
    dsimp only [V];rw [MeasureTheory.integral_const_mul]
  have int (f:ℝ→ℂ) (me:Measurable f) (B:ℝ) (bd:∀v∈S,‖f v‖≤B):IntegrableOn f S:=by
    apply (integrableOn_const (C:=B) measure_Icc_lt_top.ne).mono' me.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with v hv using bd v hv
  have vi:IntegrableOn V S:=by
    have vm:Measurable V:=(gm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict W)).measurable.const_mul η
    apply int V vm (‖η‖*(M*volume.real W))
    intro v _;dsimp only [V];rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top (fun _ _=>gb _)) (norm_nonneg _)
  have approx (d:ℝ) (hd:d∈Set.Icc (1:ℝ) 2) (c:ℝ) (hc:|c|≤2*b):
      ‖(∫v in S,hurwitzFlexChord T d c v G)-(∫v in S,V v)‖≤E*a:=by
    let A:=fun v=>hurwitzFlexChord T d c v G
    have am:Measurable A:=by
      unfold A hurwitzFlexChord
      apply Measurable.div_const;apply Finset.measurable_fun_sum;intro n _
      exact (gm.comp (measurable_id.prodMk (by fun_prop))).mul_const _
    have ai:=int A am (5*M) (fun v _=>hurwitz_flex_chord_norm tp hd.1 G gb c v)
    rw [←integral_sub ai vi]
    rw [show E*a=E*volume.real S by dsimp only [S];rw [Real.volume_real_Icc_of_le (by linarith)];ring]
    apply norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    intro v hv
    have h:=hurwitz_flex_chord_error tp hd (hurwitz_flex_shear tp ap gap hc hv) G gb (fun x z=>(gs _ z).2) (gd v hv)
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2),←integral_Icc_eq_integral_Ioc] at h
    exact h
  have q:=hurwitz_flex_compare tp ap bp gap F G fm gm fb gb fs gs (∫v in S,V v) approx
  unfold hurwitzPrimitiveCovariance
  rw [first,second,mul_assoc,mul_left_comm ((6/π^2:ℝ):ℂ)]
  apply q.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity : 0≤E*a) hurwitz_flex_density_le_one) l0) (by positivity:0≤4*b)).trans_eq
  dsimp only [E];ring

end YoungWu
end
