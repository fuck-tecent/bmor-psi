import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Mathlib.Analysis.Convolution
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

-- IndependentProfileProduct
section
open Real Finset MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

theorem hurwitz_uniform_box_factorization {p : ℕ} (pp : 0 < p) (K L x X y Y : ℕ) (w z : Bool) :
    hurwitzUniformBoxMass p K L x X y Y w z=((6/π^2:ℝ):ℂ)^2*
      (hurwitzIndependentGridRay p K x X w*conj (hurwitzIndependentGridRay p L y Y z)) := by
  have pr : (p:ℂ)≠0:=by exact_mod_cast pp.ne'
  let f (k h : ℕ):=hurwitzNormalizedSignedProfile w ((k:ℝ)*h/p)
  let g (l j : ℕ):=conj (hurwitzNormalizedSignedProfile z ((l:ℝ)*j/p))
  have id (k l h j : ℕ) : hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))=
      (f k h*g l j)/(p:ℂ) := by
    apply (eq_div_iff pr).mpr
    rw [mul_comm _ (p:ℂ)];exact hurwitz_layer_grid_weight pp w z ((k,l),(h,j))
  let U:=∑k∈Ioc K (2*K),∑h∈Ioc x X,f k h
  let V:=∑l∈Ioc L (2*L),∑j∈Ioc y Y,g l j
  have grid : hurwitzLayerWeightSum p K L x X y Y w z (fun _ _ _ _=>1)=U*V/p := by
    unfold hurwitzLayerWeightSum
    simp only [Complex.ofReal_one,one_mul,id,←sum_div]
    apply congrArg (fun y : ℂ=>y/(p:ℂ))
    dsimp only [U,V];simp_rw [←mul_sum,←sum_mul,←mul_sum,←sum_mul]
  have gc : conj (hurwitzIndependentGridRay p L y Y z)=V/p := by
    unfold hurwitzIndependentGridRay;rw [map_div₀];simp only [map_sum,map_natCast];rfl
  unfold hurwitzUniformBoxMass;rw [grid,gc]
  change _*((U*V)/p)=_*((U/p)*(V/p))
  ring

theorem hurwitz_independent_grid_ray_bound {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧
    ∀{p K x X : ℕ},0 < p → x ≤ X → a ≤ (K:ℝ)*x/p → ∀(w : Bool),
    let α:ℝ:=(K:ℝ)*x/p
    let β:ℝ:=(K:ℝ)*X/p
    ‖hurwitzIndependentGridRay p K x X w‖ ≤ C*β ∧ ‖hurwitzIndependentProfile α β w‖ ≤ C*β := by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨C,c0,?_⟩
  intro p K x X pp xX ax w α β
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have a0:=ap.le.trans ax
  have eq : β-α=(K:ℝ)*((X:ℝ)-x)/p := by dsimp only [β,α];ring
  have d0 : 0 ≤ β-α := by rw [eq];positivity [sub_nonneg.mpr (Nat.cast_le.mpr xX : (x:ℝ) ≤ X)]
  constructor
  · unfold hurwitzIndependentGridRay;rw [norm_div,Complex.norm_natCast]
    apply (div_le_div_of_nonneg_right (norm_sum_le ..) pr.le).trans
    apply (div_le_div_of_nonneg_right (sum_le_sum (fun k hk=>(norm_sum_le ..).trans (sum_le_sum (fun h hh=>
      (H w).1 _ (ax.trans (div_le_div_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr (mem_Ioc.mp hk).1.le) (Nat.cast_le.mpr (mem_Ioc.mp hh).1.le) (Nat.cast_nonneg x) (Nat.cast_nonneg k)) pr.le)))))) pr.le).trans
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub xX,show 2*K-K=K by omega]
    dsimp only [β];apply div_le_iff₀ pr |>.mpr
    field_simp;nlinarith [mul_nonneg (mul_nonneg c0 (Nat.cast_nonneg (α:=ℝ) K)) (Nat.cast_nonneg (α:=ℝ) x)]
  · unfold hurwitzIndependentProfile
    rw [←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d0]
    have ub (u : ℝ) (hu:u∈Set.uIoc (1:ℝ) 2) (v : ℝ) (hv:v∈Set.uIoc (1:ℝ) 2) :
        ‖hurwitzNormalizedSignedProfile w (u*(α+(β-α)*(v-1)))‖ ≤ C := by
      rw [Set.uIoc_of_le (by norm_num : (1:ℝ)≤2)] at hu hv
      have pos:=mul_nonneg d0 (sub_nonneg.mpr hv.1.le)
      apply (H w).1
      exact ax.trans ((le_add_of_nonneg_right pos).trans (le_mul_of_one_le_left (add_nonneg a0 pos) hu.1.le))
    have g:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=2) (C:=C) (fun u hu=>
      (intervalIntegral.norm_integral_le_of_norm_le_const (ub u hu)).trans_eq (by norm_num))
    norm_num at g
    have h:=mul_le_mul_of_nonneg_left g d0
    exact h.trans (by nlinarith [mul_nonneg c0 a0])

theorem hurwitz_independent_product_quadrature {a : ℝ} (ap : 0 < a) : ∃ C : ℝ,0 ≤ C ∧
    ∀{p K L x X y Y : ℕ},0 < p → 0 < K → 0 < L → x < X → y < Y → a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p →
    ∀ (w z : Bool),
    let A:ℝ:=(K:ℝ)*x/p
    let B:ℝ:=(K:ℝ)*X/p
    let D:ℝ:=(L:ℝ)*y/p
    let E:ℝ:=(L:ℝ)*Y/p
    ‖hurwitzUniformBoxMass p K L x X y Y w z-((6/π^2:ℝ):ℂ)^2*
      (hurwitzIndependentProfile A B w*conj (hurwitzIndependentProfile D E z))‖ ≤
    C*B*E*(((K:ℝ)+L+X+Y)/p) := by
  obtain ⟨F,f0,Q⟩:=hurwitz_independent_ray_quadrature ap
  obtain ⟨G,g0,M⟩:=hurwitz_independent_grid_ray_bound ap
  let Z : ℂ:=((6/π^2:ℝ):ℂ)^2
  refine ⟨‖Z‖*(2*F*G),by positivity,?_⟩
  intro p K L x X y Y pp kp lp xX yY ax ay w z A B D E
  rw [hurwitz_uniform_box_factorization pp,←mul_sub,norm_mul]
  let u:=hurwitzIndependentGridRay p K x X w
  let v:=hurwitzIndependentGridRay p L y Y z
  let g:=hurwitzIndependentProfile A B w
  let h:=hurwitzIndependentProfile D E z
  have tri:=norm_add_le ((u-g)*conj v) (g*conj (v-h))
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj] at tri
  have eq : (u-g)*conj v+g*conj (v-h)=u*conj v-g*conj h := by rw [map_sub];ring
  rw [eq] at tri
  have mb:=(M pp xX.le ax w).2;have me:=(M pp yY.le ay z).1
  have eb:=Q pp kp xX ax w;have ee:=Q pp lp yY ay z
  have b0 : 0 ≤ B := by dsimp [B];positivity
  have e0 : 0 ≤ E := by dsimp [E];positivity
  have sum:=tri.trans (add_le_add (mul_le_mul eb me (norm_nonneg _) (by positivity [sub_nonneg.mpr (Nat.cast_le.mpr xX.le : (x:ℝ) ≤ X)]))
    (mul_le_mul mb ee (norm_nonneg _) (mul_nonneg g0 b0)))
  apply (mul_le_mul_of_nonneg_left sum (norm_nonneg Z)).trans
  have ec : 0 ≤ (2*F*G)*B*E := by positivity
  have den:=Nat.cast_pos (α:=ℝ).mpr pp
  apply le_trans (le_of_eq (by dsimp only [B,E];ring)) (show ‖Z‖*((2*F*G)*B*E*(((K:ℝ)+L+X+Y-x-y)/p)) ≤ _ from ?_)
  have l:=div_le_div_of_nonneg_right (show (K:ℝ)+L+X+Y-x-y ≤ K+L+X+Y by linarith [Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y]) den.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l ec) (norm_nonneg Z)).trans_eq (by ring)

end YoungWu
end

-- WholeRadialBox
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzNormalizedBoxMain (ρ x X y Y : ℝ) (N : ℕ) (s w z : Bool) : ℂ :=
  (∑m∈hurwitzCompactLevels N,(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzNormalizedLayerIntegral ρ x X y Y m s w z)-
    ((6/π^2:ℝ):ℂ)^2*(hurwitzIndependentProfile (ρ*x) (ρ*X) w*conj (hurwitzIndependentProfile (ρ⁻¹*y) (ρ⁻¹*Y) z))

theorem hurwitz_whole_radial_box {ε a B R : ℝ} (ep : 0 < ε) (ap : 0 < a) (B0 : 0 ≤ B) (R2 : 2 ≤ R) :
    ∃ C A Q D F : ℝ,0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ Q ∧ 0 ≤ D ∧ 0 ≤ F ∧
    ∀{p K L N x X y Y : ℕ} [Fact p.Prime],p≠2 → 0 < K → 0 < L → 2*K < p → 2*L < p →
    X < p → X*(2*L)+Y*(2*K) ≤ p*N → 0 < x → 0 < y → x < X → y < Y →
    a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p → (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y →
    (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B → ∀(s w z : Bool),
    let H:ℝ:=(p:ℝ)/L;let G:ℝ:=(p:ℝ)/K;let ρ:ℝ:=(K:ℝ)/L
    ‖hurwitzCenteredRadialBox p K L x X y Y s w z-hurwitzNormalizedBoxMain ρ (x/H) (X/H) (y/G) (Y/G) N s w z‖ ≤
      Q*(∑m∈hurwitzCompactLevels N,(hurwitzConductorPrefixBudget C A ε p K L m B+(K:ℝ)*L/p+(1/(K:ℝ)+1/(L:ℝ))))+
      D*(p:ℝ)*(4*R)^4*((K:ℝ)*L*x*y)^(-(3/2:ℝ))*
        (4*(2*(K:ℝ)+X)*(2+log (1+2*(K:ℝ)+X))*L*Y+4*(2*(L:ℝ)+Y)*(2+log (1+2*(L:ℝ)+Y))*K*X)+
      F*((K:ℝ)*X/p)*((L:ℝ)*Y/p)*(((K:ℝ)+L+X+Y)/p) := by
  obtain ⟨C,A,Q,c0,a0,q0,phy⟩:=hurwitz_compact_radial_error ep ap B0 R2
  obtain ⟨D,d0,sieve⟩:=hurwitz_independent_uniform_grid
  obtain ⟨F,f0,quad⟩:=hurwitz_independent_product_quadrature ap
  refine ⟨C,A,Q,D,F,c0,a0,q0,d0,f0,?_⟩
  intro p K L N x X y Y hp odd kp lp below belowL xu cap xp yp xX yY ax ay XR YR XB YB s w z H G ρ
  have pp:=(Fact.out:p.Prime).pos
  have pr:=(Nat.cast_pos (α:=ℝ).mpr pp).ne'
  have kr:=(Nat.cast_pos (α:=ℝ).mpr kp).ne'
  have lr:=(Nat.cast_pos (α:=ℝ).mpr lp).ne'
  have first:=phy odd kp lp below belowL xu cap xp yp xX.le yY.le ax ay XR YR XB YB s w z
  have second:=sieve pp kp lp xp yp xX.le yY.le R2 XR YR w z
  have third:=quad pp kp lp xX yY ax ay w z
  let v:=∑m∈hurwitzCompactLevels N,(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzLayerProfileIntegral p K L x X y Y m s w z
  let u:=hurwitzCompactIndependentMass p K L x X y Y w z
  let i:=hurwitzUniformBoxMass p K L x X y Y w z
  let t:=((6/π^2:ℝ):ℂ)^2*(hurwitzIndependentProfile ((K:ℝ)*x/p) ((K:ℝ)*X/p) w*
      conj (hurwitzIndependentProfile ((L:ℝ)*y/p) ((L:ℝ)*Y/p) z))
  have eq : hurwitzNormalizedBoxMain ρ (x/H) (X/H) (y/G) (Y/G) N s w z=v-t := by
    unfold hurwitzNormalizedBoxMain v t
    have n₁ (j : ℕ):ρ*(j/H)=(K:ℝ)*j/p := by dsimp only [ρ,H];field_simp
    have n₂ (j : ℕ):ρ⁻¹*(j/G)=(L:ℝ)*j/p := by dsimp only [ρ,G];field_simp
    rw [n₁,n₁,n₂,n₂]
    apply congrArg (fun e : ℂ=>e-_)
    apply sum_congr rfl;intro m _;rw [hurwitz_layer_shape_exact pp kp lp]
  rw [eq]
  have tri:=norm_sub_le_norm_sub_add_norm_sub (hurwitzCenteredRadialBox p K L x X y Y s w z) (v-u) (v-t)
  have id : (v-u)-(v-t)=t-u := by abel
  rw [id,norm_sub_rev t u] at tri
  have q:=norm_sub_le_norm_sub_add_norm_sub u i t
  exact (tri.trans (add_le_add first (q.trans (add_le_add second third)))).trans_eq (by ring)

end YoungWu
end

-- IndependentEndpoints
section
open Real MeasureTheory
open scoped ComplexConjugate
namespace YoungWu
open private profile_extended from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

theorem hurwitz_independent_profile_integral (a b : ℝ) (w : Bool) :
    hurwitzIndependentProfile a b w=(∫u in (1:ℝ)..2,∫t in a..b,hurwitzNormalizedSignedProfile w (u*t)) := by
  unfold hurwitzIndependentProfile
  rw [←Complex.ofReal_sub,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro u _
  have eq:=intervalIntegral.smul_integral_comp_mul_add (a:=(1:ℝ)) (b:=2)
    (fun t=>hurwitzNormalizedSignedProfile w (u*t)) (b-a) (a-(b-a))
  rw [show (b-a)*1+(a-(b-a))=a by ring,show (b-a)*2+(a-(b-a))=b by ring] at eq
  dsimp only
  rw [←eq,Complex.real_smul]
  apply congrArg (fun i : ℂ=>((b-a:ℝ):ℂ)*i)
  apply intervalIntegral.integral_congr;intro v _
  dsimp only
  rw [show a+(b-a)*(v-1)=(b-a)*v+(a-(b-a)) by ring]

private theorem interval_profile_endpoints (g : ℝ→ℝ→ℂ) (cont : Continuous g.uncurry) {C : ℝ}
    (glob : ∀u t,‖g u t‖ ≤ C) {x' X' x X : ℝ} (xx : x' ≤ x) (XX : X' ≤ X) (xX' : x' ≤ X') (xX : x ≤ X) :
    let I:=fun c d=>∫u in (1:ℝ)..2,∫t in c..d,g u t
    ‖I x' X'-I x X‖ ≤ C*((x-x')+(X-X')) ∧ ‖I x' X'‖ ≤ C*(X'-x') ∧ ‖I x X‖ ≤ C*(X-x) := by
  intro I
  have inner (u : ℝ) : Continuous (g u) := cont.comp (continuous_const.prodMk continuous_id)
  have outer (c d : ℝ) : Continuous (fun u=>∫t in c..d,g u t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cont continuous_const
  have bound (u c d : ℝ) (cd : c ≤ d) : ‖∫t in c..d,g u t‖ ≤ C*(d-c) := by
    have q:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d) (C:=C) (fun t _=>glob u t)
    simpa only [abs_of_nonneg (sub_nonneg.mpr cd)] using q
  have total (c d : ℝ) (cd : c ≤ d) : ‖I c d‖ ≤ C*(d-c) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _=>bound u c d cd)).trans_eq (by norm_num)
  refine ⟨?_,total _ _ xX',total _ _ xX⟩
  dsimp only [I];rw [←intervalIntegral.integral_sub ((outer x' X').intervalIntegrable 1 2) ((outer x X).intervalIntegrable 1 2)]
  have one (u : ℝ) : ‖(∫t in x'..X',g u t)-(∫t in x..X,g u t)‖ ≤ C*((x-x')+(X-X')) := by
    rw [intervalIntegral.integral_interval_sub_interval_comm ((inner u).intervalIntegrable x' X') ((inner u).intervalIntegrable x X) ((inner u).intervalIntegrable x' x)]
    exact ((norm_sub_le ..).trans (add_le_add (bound u x' x xx) (bound u X' X XX))).trans_eq (by ring)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _=>one u)).trans_eq (by norm_num)

theorem hurwitz_independent_profile_endpoints {a : ℝ} (ap : 0 < a) :
    ∃ C : ℝ,0 ≤ C ∧ ∀{x' X' x X : ℝ},a ≤ x' → x' ≤ x → X' ≤ X → x' ≤ X' → x ≤ X → ∀w : Bool,
    ‖hurwitzIndependentProfile x' X' w-hurwitzIndependentProfile x X w‖ ≤ C*((x-x')+(X-X')) ∧
    ‖hurwitzIndependentProfile x' X' w‖ ≤ C*(X'-x') ∧ ‖hurwitzIndependentProfile x X w‖ ≤ C*(X-x) := by
  obtain ⟨C,c0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨C,c0,?_⟩
  intro x' X' x X ax xx XX xX' xX w
  let g (u t : ℝ):=hurwitzNormalizedSignedProfile w (max a (u*t))
  have cont : Continuous g.uncurry := (profile_extended ap w).comp (continuous_fst.mul continuous_snd)
  have id {c d : ℝ} (ac : a ≤ c) (cd : c ≤ d) :
      hurwitzIndependentProfile c d w=(∫u in (1:ℝ)..2,∫t in c..d,g u t) := by
    rw [hurwitz_independent_profile_integral]
    apply intervalIntegral.integral_congr;intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
    apply intervalIntegral.integral_congr;intro t ht
    rw [Set.uIcc_of_le cd] at ht
    exact congrArg (hurwitzNormalizedSignedProfile w) (max_eq_right (ac.trans (ht.1.trans (le_mul_of_one_le_left ((ap.le.trans ac).trans ht.1) hu.1)))).symm
  rw [id ax xX',id (ax.trans xx) xX]
  exact interval_profile_endpoints g cont (fun u t=>(H w).1 _ (le_max_left ..)) xx XX xX' xX

end YoungWu
end

-- FixedBoxFloor
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

theorem hurwitz_whole_box_fixed_floor (N : ℕ) {a ρ x X y Y : ℝ} (ap : 0 < a) (rp : 0 < ρ)
    (x0 : 0 ≤ x) (xX : x ≤ X) (y0 : 0 ≤ y) (yY : y ≤ Y) :
    ∃ M : ℝ,0 ≤ M ∧ ∀{H G : ℝ},0 < H → 0 < G → a ≤ ρ*((⌊x*H⌋₊:ℝ)/H) → a ≤ ρ⁻¹*((⌊y*G⌋₊:ℝ)/G) →
    ∀(s w z : Bool),
    ‖hurwitzNormalizedBoxMain ρ ((⌊x*H⌋₊:ℝ)/H) ((⌊X*H⌋₊:ℝ)/H)
       ((⌊y*G⌋₊:ℝ)/G) ((⌊Y*G⌋₊:ℝ)/G) N s w z-hurwitzNormalizedBoxMain ρ x X y Y N s w z‖ ≤ M*(1/H+1/G) := by
  obtain ⟨C,c0,det⟩:=hurwitz_layer_fixed_floor ap
  obtain ⟨F,f0,profile⟩:=hurwitz_independent_profile_endpoints ap
  let Z : ℂ:=((6/π^2:ℝ):ℂ)^2
  let D:=2*F^2*(X+Y)
  let S:=hurwitzCompactLevels N
  have d0 : 0 ≤ D:=by dsimp only [D];positivity [x0.trans xX,y0.trans yY]
  refine ⟨(S.card:ℝ)*C+‖Z‖*D,by positivity,?_⟩
  intro H G hp gp ax ay s w z
  let r (h : ℝ):=(⌊h*H⌋₊:ℝ)/H
  let t (h : ℝ):=(⌊h*G⌋₊:ℝ)/G
  let I:=1/H+1/G
  have i0 : 0 ≤ I:=by dsimp [I];positivity
  have dr (b : ℝ) (b0 : 0 ≤ b): r b ≤ b ∧ b-r b ≤ 1/H:=hurwitz_layer_floor_width hp b0
  have dt (b : ℝ) (b0 : 0 ≤ b): t b ≤ b ∧ b-t b ≤ 1/G:=hurwitz_layer_floor_width gp b0
  have rm : Monotone r:=fun _ _ ab=>div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right ab hp.le))) hp.le
  have tm : Monotone t:=fun _ _ ab=>div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right ab gp.le))) gp.le
  have rin:=inv_pos.mpr rp
  have end₁:=profile ax (mul_le_mul_of_nonneg_left (dr x x0).1 rp.le) (mul_le_mul_of_nonneg_left (dr X (x0.trans xX)).1 rp.le)
    (mul_le_mul_of_nonneg_left (rm xX) rp.le) (mul_le_mul_of_nonneg_left xX rp.le) w
  have end₂:=profile ay (mul_le_mul_of_nonneg_left (dt y y0).1 rin.le) (mul_le_mul_of_nonneg_left (dt Y (y0.trans yY)).1 rin.le)
    (mul_le_mul_of_nonneg_left (tm yY) rin.le) (mul_le_mul_of_nonneg_left yY rin.le) z
  let P (a b : ℝ):=hurwitzIndependentProfile (ρ*a) (ρ*b) w
  let T (a b : ℝ):=hurwitzIndependentProfile (ρ⁻¹*a) (ρ⁻¹*b) z
  have e₁ : ‖P (r x) (r X)-P x X‖ ≤ F*(2*ρ/H) := by
    apply end₁.1.trans;apply mul_le_mul_of_nonneg_left _ f0
    have h:=mul_le_mul_of_nonneg_left (add_le_add (dr x x0).2 (dr X (x0.trans xX)).2) rp.le
    change ρ*x-ρ*r x+(ρ*X-ρ*r X) ≤ 2*ρ/H
    calc _=ρ*((x-r x)+(X-r X)) := by ring
         _≤ρ*(1/H+1/H) := h
         _=_ := by ring
  have e₂ : ‖T (t y) (t Y)-T y Y‖ ≤ F*(2*ρ⁻¹/G) := by
    apply end₂.1.trans;apply mul_le_mul_of_nonneg_left _ f0
    have h:=mul_le_mul_of_nonneg_left (add_le_add (dt y y0).2 (dt Y (y0.trans yY)).2) rin.le
    change ρ⁻¹*y-ρ⁻¹*t y+(ρ⁻¹*Y-ρ⁻¹*t Y) ≤ 2*ρ⁻¹/G
    calc _=ρ⁻¹*((y-t y)+(Y-t Y)) := by ring
         _≤ρ⁻¹*(1/G+1/G) := h
         _=_ := by ring
  have ub₁ : ‖P x X‖ ≤ F*(ρ*X):=end₁.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg rp.le x0)) f0)
  have ub₂ : ‖T (t y) (t Y)‖ ≤ F*(ρ⁻¹*Y):=end₂.2.1.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (mul_nonneg rin.le (div_nonneg (Nat.cast_nonneg _) gp.le))).trans (mul_le_mul_of_nonneg_left (dt Y (y0.trans yY)).1 rin.le)) f0)
  have tri:=norm_add_le ((P (r x) (r X)-P x X)*conj (T (t y) (t Y))) (P x X*conj (T (t y) (t Y)-T y Y))
  rw [show _+_=P (r x) (r X)*conj (T (t y) (t Y))-P x X*conj (T y Y) by rw [map_sub];ring,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj] at tri
  have e:=tri.trans (add_le_add (mul_le_mul e₁ ub₂ (norm_nonneg _) (by positivity)) (mul_le_mul ub₁ e₂ (norm_nonneg _) (by positivity [x0.trans xX])))
  have ep : ‖P (r x) (r X)*conj (T (t y) (t Y))-P x X*conj (T y Y)‖ ≤ D*I := by
    apply e.trans
    have simplify : F*(2*ρ/H)*(F*(ρ⁻¹*Y))+F*(ρ*X)*(F*(2*ρ⁻¹/G))=2*F^2*(Y/H+X/G) := by field_simp
    rw [simplify];dsimp only [D,I]
    have h1:=div_nonneg (x0.trans xX) hp.le;have h2:=div_nonneg (y0.trans yY) gp.le
    have z:=mul_le_mul_of_nonneg_left (show Y/H+X/G ≤ (X+Y)*(1/H+1/G) by simp only [div_eq_mul_inv,one_mul] at h1 h2 ⊢;nlinarith only [h1,h2]) (show 0≤2*F^2 by positivity)
    linarith only [z]
  let V (i : ℤ) (j k l m' : ℝ):=(hurwitzMeanDeterminant i.natAbs:ℂ)*hurwitzNormalizedLayerIntegral ρ j k l m' i s w z
  have layer (i : ℤ) : ‖V i (r x) (r X) (t y) (t Y)-V i x X y Y‖ ≤ C*I := by
    dsimp only [V];rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hurwitz_mean_determinant_bounds _).1]
    exact (mul_le_mul_of_nonneg_right (hurwitz_mean_determinant_bounds _).2 (norm_nonneg _)).trans ((one_mul _).le.trans (det rp hp gp x0 xX y0 yY ax ay i s w z))
  have ld:= (norm_sum_le S (fun i=>V i (r x) (r X) (t y) (t Y)-V i x X y Y)).trans (sum_le_sum (fun i _=>layer i))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ld
  change ‖((∑i∈S,V i (r x) (r X) (t y) (t Y))-Z*(P (r x) (r X)*conj (T (t y) (t Y))))-
    ((∑i∈S,V i x X y Y)-Z*(P x X*conj (T y Y)))‖ ≤ _
  rw [show ∀a b c d : ℂ,(a-Z*b)-(c-Z*d)=(a-c)-Z*(b-d) by intros;ring]
  apply (norm_sub_le ..).trans;rw [norm_mul]
  exact (add_le_add ld (mul_le_mul_of_nonneg_left ep (norm_nonneg Z))).trans_eq (by ring)

end YoungWu
end

-- FixedFloorGeometry
section
open Real
namespace YoungWu

theorem hurwitz_fixed_floor_geometry {a b : ℝ} (ap : 0 < a) (ab : a < b) :
    ∃ T R : ℝ,1 ≤ T ∧ 2 ≤ R ∧ ∀{H : ℝ},T ≤ H →
    let x:=⌊a*H⌋₊;let X:=⌊b*H⌋₊
    0 < x ∧ x < X ∧ (X:ℝ) ≤ R*x ∧ a/2 ≤ (x:ℝ)/H ∧ (X:ℝ)/H ≤ b := by
  let T:=max 1 (max (2/a) (2/(b-a)))
  let R:=max 2 (2*b/a)
  refine ⟨T,R,le_max_left ..,le_max_left ..,?_⟩
  intro H h x X
  have h1 : 1 ≤ H:=(le_max_left ..).trans h
  have hp:=zero_lt_one.trans_le h1
  have ha : 2/a ≤ H:=(le_max_left ..).trans ((le_max_right ..).trans h)
  have hb : 2/(b-a) ≤ H:=(le_max_right ..).trans ((le_max_right ..).trans h)
  have small : 1/H ≤ a/2 := (div_le_div_iff₀ hp (by norm_num)).mpr (by nlinarith only [(div_le_iff₀ ap).mp ha])
  have gap : 1/H ≤ (b-a)/2 := (div_le_div_iff₀ hp (by norm_num)).mpr (by nlinarith only [(div_le_iff₀ (sub_pos.mpr ab)).mp hb])
  have lo:=hurwitz_layer_floor_width hp ap.le;have hi:=hurwitz_layer_floor_width hp (ap.le.trans ab.le)
  have lower : a/2 ≤ (x:ℝ)/H := by linarith only [lo.2,small]
  have upper : (x:ℝ)/H < (X:ℝ)/H := by linarith only [lo.1,hi.2,gap,ab]
  have gx : 0 < (x:ℝ)/H := (half_pos ap).trans_le lower
  have xr : 0 < (x:ℝ) := (div_pos_iff_of_pos_right hp).mp gx
  have rat : b ≤ (2*b/a)*(a/2) := by field_simp;exact le_rfl
  have rb:=rat.trans (mul_le_mul (le_max_right ..) lower (half_pos ap).le (show 0 ≤ R from (by dsimp [R];positivity)))
  exact ⟨Nat.cast_pos.mp xr,Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hp).mp upper),
    (div_le_div_iff_of_pos_right hp).mp (show (X:ℝ)/H ≤ R*x/H by rw [mul_div_assoc];exact hi.1.trans rb),lower,hi.1⟩

end YoungWu
end

-- CompactRates
section
open Real Finset
namespace YoungWu

private theorem window_bounds {p K L X Y B : ℝ} (pp : 0<p) (k1 : 1≤K) (l1 : 1≤L) (b0 : 0≤B)
    (x0 : 0≤X) (_y0 : 0≤Y) (xp : X/(p/L)≤B) (yp : Y/(p/K)≤B) :
    (2*K+X)*L*Y/p^2 ≤ (2*B+B^2)*(K*L/p+1/K+1/L) := by
  have kp:=zero_lt_one.trans_le k1;have lp:=zero_lt_one.trans_le l1
  have u : X*L/p≤B := by simpa only [div_div_eq_mul_div] using xp
  have w:= (div_le_iff₀ (div_pos pp kp)).mp yp
  have t : (2*K+X)*L*Y/p^2 ≤ 2*B*L/p+B*(X*L/p)/K := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w (by positivity : 0≤(2*K+X)*L)) (sq_nonneg p)).trans_eq
    field_simp
  have kL : L/p≤K*L/p:=div_le_div_of_nonneg_right (le_mul_of_one_le_left lp.le k1) pp.le
  have e1:=mul_le_mul_of_nonneg_left kL (show 0≤2*B by positivity)
  have e2:=mul_le_mul_of_nonneg_left u (div_nonneg b0 kp.le)
  have v1:=div_nonneg (mul_nonneg kp.le lp.le) pp.le
  have v2:=one_div_nonneg.mpr kp.le
  have v3:=one_div_nonneg.mpr lp.le
  let Q:=2*B+B^2
  have q0 : 0≤Q:=by dsimp [Q];positivity
  have e3 : 2*B*(K*L/p)≤Q*(K*L/p):=mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) v1
  have e4 : B^2*(1/K)≤Q*(1/K):=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) v2
  calc
    _ ≤ _ := t
    _ = 2*B*(L/p)+(B/K)*(X*L/p) := by ring
    _ ≤ 2*B*(K*L/p)+(B/K)*B := add_le_add e1 e2
    _ = 2*B*(K*L/p)+B^2*(1/K) := by ring
    _ ≤ Q*(K*L/p)+Q*(1/K) := add_le_add e3 e4
    _ ≤ Q*(K*L/p)+Q*(1/K)+Q*(1/L) := le_add_of_nonneg_right (mul_nonneg q0 v3)
    _ = _ := by dsimp [Q];ring

end YoungWu
end

-- WholeRadialRate
section
open Real Finset
namespace YoungWu

open private scale from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

set_option maxHeartbeats 650000 in

theorem hurwitz_whole_radial_rate (N : ℕ) {a B R : ℝ} (apos : 0 < a) (b0 : 0 ≤ B) (R2 : 2 ≤ R) :
    ∃ q : ℝ,0 ≤ q ∧ ∀{p K L x X y Y : ℕ} [Fact p.Prime],p≠2 → 0 < K → 0 < L →
    2*K < p → 2*L < p → X < p → Y < p → (4:ℝ)*B ≤ N → 0 < x → 0 < y → x < X → y < Y →
    a ≤ (K:ℝ)*x/p → a ≤ (L:ℝ)*y/p → (X:ℝ) ≤ R*x → (Y:ℝ) ≤ R*y →
    (X:ℝ)/((p:ℝ)/L) ≤ B → (Y:ℝ)/((p:ℝ)/K) ≤ B → ∀(s w z : Bool),
    let H:ℝ:=(p:ℝ)/L;let G:ℝ:=(p:ℝ)/K;let ρ:ℝ:=(K:ℝ)/L
    ‖hurwitzCenteredRadialBox p K L x X y Y s w z-hurwitzNormalizedBoxMain ρ (x/H) (X/H) (y/G) (Y/G) N s w z‖ ≤
    q*(3+log (9*p:ℝ))^4*((K:ℝ)*L/p+1/(K:ℝ)+1/(L:ℝ)) := by
  obtain ⟨C,A,Q,D,G,cp,ap,qp,dp,gp,main⟩:=hurwitz_whole_radial_box (by norm_num : (0:ℝ)<1) apos b0 R2
  let T:=((hurwitzCompactLevels N).card:ℝ)
  let F:=C*N*((N:ℝ)+2*B)+4*(1+(N:ℝ)+B)
  let E:=D*(4*R)^4*(a^3)⁻¹
  have ep : 0 ≤ E := by dsimp [E];positivity
  refine ⟨Q*T*(A+F+1)+E*(8*(2*B+B^2))+G*B^2*(2+B),by dsimp only [T,F,E];positivity,?_⟩
  intro p K L x X y Y _ odd kp lp kP lP xu yu cap xpos ypos xx yy ax ay XR YR XB YB s w z Hlong Glong ratio
  have hp:p.Prime:=Fact.out
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have k1 : (1:ℝ)≤K:=by exact_mod_cast kp
  have l1 : (1:ℝ)≤L:=by exact_mod_cast lp
  have x0:=Nat.cast_nonneg (α:=ℝ) X;have y0:=Nat.cast_nonneg (α:=ℝ) Y
  have xp : (X:ℝ)*L≤B*p := (div_le_iff₀ pr).mp (by simpa only [div_div_eq_mul_div] using XB)
  have yp : (Y:ℝ)*K≤B*p := (div_le_iff₀ pr).mp (by simpa only [div_div_eq_mul_div] using YB)
  have capN : X*(2*L)+Y*(2*K)≤p*N := by
    exact_mod_cast (show (X:ℝ)*(2*L)+(Y:ℝ)*(2*K)≤p*N by nlinarith only [xp,yp,mul_le_mul_of_nonneg_right cap pr.le])
  let Z:=3+log (9*p:ℝ)
  let M:=(K:ℝ)*L/p+1/(K:ℝ)+1/(L:ℝ)
  have nm:=Nat.cast_nonneg (α:=ℝ) N
  have k2 : (2:ℝ)*K≤p:=by exact_mod_cast kP.le
  have l2 : (2:ℝ)*L≤p:=by exact_mod_cast lP.le
  have pp1 : (1:ℝ)≤p:=by exact_mod_cast hp.one_le
  have xP : (X:ℝ)≤p:=Nat.cast_le.mpr xu.le
  have yP : (Y:ℝ)≤p:=Nat.cast_le.mpr yu.le
  have z1 : 1≤Z:=by dsimp only [Z];linarith only [log_nonneg (by linarith : (1:ℝ)≤9*p)]
  have z0:=zero_le_one.trans z1
  have m0 : 0≤M:=by dsimp only [M];positivity
  have z4 : Z≤Z^4:=by calc Z=Z^1:=by ring
                               _≤_:=pow_le_pow_right₀ z1 (by decide)
  have lk:=log_le_log (by positivity : 0<4*(K:ℝ)) (by linarith : 4*(K:ℝ)≤9*p)
  have ll:=log_le_log (by positivity : 0<4*(L:ℝ)) (by linarith : 4*(L:ℝ)≤9*p)
  have Klog:=log_nonneg (by linarith : 1≤4*(K:ℝ))
  have Llog:=log_nonneg (by linarith : 1≤4*(L:ℝ))
  have logprod : (log (4*K:ℝ))^2*(log (4*L:ℝ))^2≤Z^4 := by
    have t:=mul_le_mul (pow_le_pow_left₀ Klog (show log (4*K:ℝ)≤Z by dsimp [Z];linarith only [lk]) 2)
      (pow_le_pow_left₀ Llog (show log (4*L:ℝ)≤Z by dsimp [Z];linarith only [ll]) 2) (sq_nonneg _) (sq_nonneg Z)
    exact t.trans_eq (by ring)
  have geom : 2+6/π^2+log (1+4*((K:ℝ)+L))≤Z := by
    have l:=log_le_log (by positivity : 0<1+4*((K:ℝ)+L)) (by linarith : 1+4*((K:ℝ)+L)≤9*p)
    have h : (6:ℝ)/π^2≤1 := (div_le_one (sq_pos_of_pos pi_pos)).mpr (by nlinarith [pi_gt_three])
    dsimp only [Z];linarith only [h,l]
  have frac : (K:ℝ)*L/p≤M:=by dsimp only [M];linarith only [one_div_nonneg.mpr kr.le,one_div_nonneg.mpr lr.le]
  have invs : 1/(K:ℝ)+1/(L:ℝ)≤M:=by dsimp only [M];linarith only [div_nonneg (mul_nonneg kr.le lr.le) pr.le]
  have d : A*(K:ℝ)*L*(log (4*K:ℝ))^2*(log (4*L:ℝ))^2/p≤A*(Z^4*M) := by
    have v:=mul_le_mul_of_nonneg_left (mul_le_mul logprod frac (by positivity) (by positivity)) ap
    convert v using 1; ring
  let c:=C*N*((N:ℝ)+2*B)
  let f:=4*(1+(N:ℝ)+B)
  have c0 : 0≤c:=by dsimp [c];positivity
  have f0 : 0≤f:=by dsimp [f];positivity
  have inner : (c*(2+6/π^2+log (1+4*((K:ℝ)+L)))+f)*(1/(K:ℝ)+1/(L:ℝ))≤F*(Z^4*M) := by
    have e : c*(2+6/π^2+log (1+4*((K:ℝ)+L)))+f≤F*Z^4 := by
      have v:=mul_le_mul_of_nonneg_left (geom.trans z4) c0
      have w:=le_mul_of_one_le_right f0 (z1.trans z4)
      dsimp only [F,c,f] at *;nlinarith only [v,w]
    exact (mul_le_mul e invs (by positivity) (by dsimp only [F];positivity)).trans_eq (by ring)
  have r1:=window_bounds pr k1 l1 b0 x0 y0 XB YB
  have r2:=window_bounds pr l1 k1 b0 y0 x0 YB XB
  have mflip : (L:ℝ)*K/p+1/(L:ℝ)+1/(K:ℝ)=M := by dsimp [M];ring
  rw [mflip] at r2
  have price (k z : ℕ) (kk : (2:ℝ)*k≤p) (zz : (z:ℝ)≤p) : 2+log (1+2*k+z:ℝ)≤Z^4 := by
    apply le_trans _ z4
    have l:=log_le_log (by positivity : 0<1+2*(k:ℝ)+z) (by linarith : 1+2*(k:ℝ)+z≤9*p)
    dsimp only [Z];linarith only [l]
  have term (K L x X y Y : ℕ) (q : (2:ℝ)*K≤p) (xx : x≤X) (yy : y≤Y) (xb : (X:ℝ)≤p)
      (g : (2*K+X:ℝ)*L*Y/p^2≤(2*B+B^2)*M) :
      4*(2*K+X:ℝ)*(2+log (1+2*K+X:ℝ))*L*((Y:ℝ)-y)/p^2≤4*(2*B+B^2)*(Z^4*M) := by
    have z:=log_nonneg (show (1:ℝ)≤1+2*K+X by linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) X])
    have a : (2*K+X:ℝ)*L*((Y:ℝ)-y)/p^2≤(2*B+B^2)*M :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self (Y:ℝ) (Nat.cast_nonneg (α:=ℝ) y)) (by positivity)) (sq_nonneg (p:ℝ))).trans g
    have v:=mul_le_mul_of_nonneg_left (mul_le_mul (price K X q xb) a
      (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr yy))) (sq_nonneg (p:ℝ))) (by positivity)) (by norm_num : (0:ℝ)≤4)
    convert v using 1 <;> ring
  have t1:=term K L 0 X 0 Y k2 (Nat.zero_le X) (Nat.zero_le Y) xP r1
  have t2:=term L K 0 Y 0 X l2 (Nat.zero_le Y) (Nat.zero_le X) yP r2
  simp only [Nat.cast_zero,sub_zero] at t1 t2
  have z41 : 1 ≤ Z^4:=z1.trans z4
  have gain : M ≤ Z^4*M:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right z41 m0
  have layer (n : ℤ) (hn : n∈hurwitzCompactLevels N) :
      hurwitzConductorPrefixBudget C A 1 p K L n B+(K:ℝ)*L/p+(1/(K:ℝ)+1/(L:ℝ)) ≤
      (A+F+1)*(Z^4*M) := by
    have hn':=(mem_Icc.mp (mem_erase.mp hn).2)
    have nle : n.natAbs ≤ N := by exact_mod_cast (show (n.natAbs:ℤ) ≤ (N:ℤ) by rw [Int.natCast_natAbs];exact abs_le.mpr hn')
    have nr : (n.natAbs:ℝ) ≤ N:=Nat.cast_le.mpr nle
    have ab : |(n:ℝ)| ≤ N := by exact_mod_cast (show |n| ≤ (N:ℤ) from abs_le.mpr hn')
    have s0 : 0 ≤ 2+6/π^2+log (1+4*((K:ℝ)+L)) := by
      have h:=log_nonneg (show 1 ≤ 1+4*((K:ℝ)+L) by linarith);positivity
    have e:=mul_le_mul (mul_le_mul_of_nonneg_left nr cp) ((show |(n:ℝ)|+2*B≤(N:ℝ)+2*B by linarith only [ab])) (by positivity) (by positivity)
    have g := add_le_add (mul_le_mul_of_nonneg_right e s0) (mul_le_mul_of_nonneg_left ((show 1+|(n:ℝ)|+B≤1+(N:ℝ)+B by linarith only [ab])) (by norm_num : (0:ℝ)≤4))
    have fbound:=mul_le_mul_of_nonneg_right g (show 0 ≤ 1/(K:ℝ)+1/(L:ℝ) by positivity)
    change _ ≤ _
    unfold hurwitzConductorPrefixBudget;rw [rpow_one]
    have tt:=add_le_add d (fbound.trans inner)
    dsimp only [M] at gain
    linarith only [tt,gain]
  have ls:=sum_le_sum layer
  rw [sum_const,nsmul_eq_mul] at ls
  have charge:=mul_le_mul_of_nonneg_left ls qp
  have sc:=scale apos pr kr.le lr.le (Nat.cast_nonneg x) (Nat.cast_nonneg y) ax ay
  let V:=4*(2*(K:ℝ)+X)*(2+log (1+2*(K:ℝ)+X))*L*Y+4*(2*(L:ℝ)+Y)*(2+log (1+2*(L:ℝ)+Y))*K*X
  have v0 : 0 ≤ V := by
    have g1:=log_nonneg (show 1 ≤ 1+2*(K:ℝ)+X by linarith);have g2:=log_nonneg (show 1 ≤ 1+2*(L:ℝ)+Y by linarith)
    dsimp [V];positivity
  have sv : V/p^2 ≤ 8*(2*B+B^2)*(Z^4*M) := by
    dsimp only [V];rw [add_div];linarith only [t1,t2]
  have independent : D*(p:ℝ)*(4*R)^4*((K:ℝ)*L*x*y)^(-(3/2:ℝ))*V ≤ E*(8*(2*B+B^2)*(Z^4*M)) := by
    have sc':=mul_le_mul (mul_le_mul_of_nonneg_left sc (show 0 ≤ D*(4*R)^4 by positivity)) sv (div_nonneg v0 (sq_nonneg _)) ep
    apply le_trans (le_of_eq ?_) sc'
    field_simp
  have br : ((K:ℝ)*X/p)*((L:ℝ)*Y/p) ≤ B^2 := by
    have h:=mul_le_mul (show (X:ℝ)*L/p ≤ B by simpa [div_div_eq_mul_div] using XB)
      (show (Y:ℝ)*K/p ≤ B by simpa [div_div_eq_mul_div] using YB) (by positivity) b0
    convert h using 1 <;> ring
  have width : ((K:ℝ)+L+X+Y)/p ≤ (2+B)*M := by
    have kl : (K:ℝ)/p ≤ (K:ℝ)*L/p:=div_le_div_of_nonneg_right (le_mul_of_one_le_right kr.le l1) pr.le
    have lk : (L:ℝ)/p ≤ (K:ℝ)*L/p:=div_le_div_of_nonneg_right (le_mul_of_one_le_left lr.le k1) pr.le
    have x' : (X:ℝ)/p ≤ B/L := (div_le_div_iff₀ pr lr).mpr xp
    have y' : (Y:ℝ)/p ≤ B/K := (div_le_div_iff₀ pr kr).mpr yp
    rw [add_div,add_div,add_div];dsimp only [M]
    have h:=mul_nonneg b0 (show 0 ≤ (K:ℝ)*L/p by positivity)
    have ii:=add_le_add (add_le_add (add_le_add kl lk) x') y'
    apply ii.trans
    simp only [div_eq_mul_inv,one_mul] at h ⊢
    nlinarith only [h,inv_nonneg.mpr kr.le,inv_nonneg.mpr lr.le]
  have wz:=width.trans (mul_le_mul_of_nonneg_left gain (by positivity))
  have quad:=mul_le_mul_of_nonneg_left (mul_le_mul br wz (by positivity) (sq_nonneg B)) gp
  have finalquad : G*((K:ℝ)*X/p)*((L:ℝ)*Y/p)*(((K:ℝ)+L+X+Y)/p) ≤ G*(B^2*((2+B)*(Z^4*M))) := by
    convert quad using 1;ring
  have main':=main odd kp lp kP lP xu capN xpos ypos xx yy ax ay XR YR XB YB s w z
  apply main'.trans
  change _≤(Q*T*(A+F+1)+E*(8*(2*B+B^2))+G*B^2*(2+B))*Z^4*M
  dsimp only [V] at independent
  apply (add_le_add (add_le_add charge independent) finalquad).trans_eq
  dsimp only [T];ring
end YoungWu
end

-- FixedAspectBox
section
open Real Finset
namespace YoungWu

noncomputable def hurwitzFixedConductorBox (p K L : ℕ) (x X y Y : ℝ) (s w z : Bool) : ℂ :=
  let H:ℝ:=(p:ℝ)/L;let G:ℝ:=(p:ℝ)/K
  hurwitzCenteredRadialBox p K L ⌊x*H⌋₊ ⌊X*H⌋₊ ⌊y*G⌋₊ ⌊Y*G⌋₊ s w z

theorem hurwitz_fixed_aspect_box (D : ℕ) (dp : 0 < D) {x X y Y : ℝ}
    (xp : 0 < x) (xX : x < X) (yp : 0 < y) (yY : y < Y) :
    ∃ T Q : ℝ,1 ≤ T ∧ 0 ≤ Q ∧ ∀{p K : ℕ} [Fact p.Prime],p≠2 → 0 < K →
    let L:=D*K;let H:ℝ:=(p:ℝ)/L;let G:ℝ:=(p:ℝ)/K
    T ≤ K → T ≤ H → T ≤ G → ∀(s w z : Bool),
    ‖hurwitzFixedConductorBox p K L x X y Y s w z-
       hurwitzNormalizedBoxMain (D:ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z‖ ≤
    Q*(3+log (9*p:ℝ))^4*((K:ℝ)*L/p+1/(K:ℝ)+1/(L:ℝ)) := by
  let ρ:ℝ:=(D:ℝ)⁻¹
  have dr:=Nat.cast_pos (α:=ℝ).mpr dp
  have rp : 0 < ρ:=inv_pos.mpr dr
  have rin:=inv_pos.mpr rp
  let a:=min (ρ*(x/2)) (ρ⁻¹*(y/2))
  have ap : 0 < a:=lt_min (mul_pos rp (half_pos xp)) (mul_pos rin (half_pos yp))
  let B:=max X Y
  have b0 : 0 ≤ B:=(xp.le.trans xX.le).trans (le_max_left ..)
  let N:=⌈4*B⌉₊
  obtain ⟨Tx,Rx,tx,rx,dx⟩:=hurwitz_fixed_floor_geometry xp xX
  obtain ⟨Ty,Ry,ty,ry,dy⟩:=hurwitz_fixed_floor_geometry yp yY
  let R:=max Rx Ry
  let T:=max (max Tx Ty) (3+B)
  have t1 : 1 ≤ T:=tx.trans ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨C,c0,box⟩:=hurwitz_whole_radial_rate N ap b0 (rx.trans (le_max_left ..) : 2 ≤ R)
  obtain ⟨F,f0,floor⟩:=hurwitz_whole_box_fixed_floor N ap rp xp.le xX.le yp.le yY.le
  refine ⟨T,C+2*F,t1,by positivity,?_⟩
  intro p K _ odd kp L H G tk th tg s w z
  have hp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lp : 0 < L:=Nat.mul_pos dp kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have k1 : 1 ≤ (K:ℝ):=by exact_mod_cast kp
  have l1 : 1 ≤ (L:ℝ):=by exact_mod_cast lp
  have kl : K ≤ L:=le_mul_of_one_le_left (Nat.zero_le K) (Nat.one_le_iff_ne_zero.mpr dp.ne')
  have hh : 0 < H:=div_pos pr lr
  have gg : 0 < G:=div_pos pr kr
  have tB : 3+B ≤ T:=le_max_right ..
  have hl : 2*(L:ℝ) < p:=(lt_div_iff₀ lr).mp (show 2 < H by linarith only [tB,th,b0])
  have hk : 2*(K:ℝ) < p:=(lt_div_iff₀ kr).mp (show 2 < G by linarith only [tB,tg,b0])
  have xg:=dx (H:=H) ((le_max_left ..).trans ((le_max_left ..).trans th))
  have yg:=dy (H:=G) ((le_max_right ..).trans ((le_max_left ..).trans tg))
  let u:=⌊x*H⌋₊;let U:=⌊X*H⌋₊;let v:=⌊y*G⌋₊;let V:=⌊Y*G⌋₊
  obtain ⟨up,uU,uR,au,UB⟩:=xg
  obtain ⟨vp,vV,vR,av,VB⟩:=yg
  have ratio : (K:ℝ)/L=ρ := by dsimp only [L,ρ];push_cast;field_simp
  have ca (k : ℕ) : ρ*(k/H)=(K:ℝ)*k/p := by rw [←ratio];dsimp only [H];field_simp
  have cb (k : ℕ) : ρ⁻¹*(k/G)=(L:ℝ)*k/p := by rw [←ratio];dsimp only [G];field_simp
  have lower₁ : a ≤ ρ*((u:ℝ)/H):=(min_le_left ..).trans (mul_le_mul_of_nonneg_left au rp.le)
  have lower₂ : a ≤ ρ⁻¹*((v:ℝ)/G):=(min_le_right ..).trans (mul_le_mul_of_nonneg_left av rin.le)
  have capU : U < p := by
    have e:=((UB.trans (le_max_left ..)).trans_lt (show B < (L:ℝ) by linarith only [tB,tk,(Nat.cast_le.mpr kl : (K:ℝ) ≤ L)]))
    have v:=(div_lt_iff₀ hh).mp e
    have h : (L:ℝ)*H=p:=by dsimp only [H];field_simp
    exact Nat.cast_lt.mp (v.trans_eq h)
  have capV : V < p := by
    have e:=((VB.trans (le_max_right ..)).trans_lt (show B < (K:ℝ) by linarith only [tB,tk]))
    have v:=(div_lt_iff₀ gg).mp e
    have h : (K:ℝ)*G=p:=by dsimp only [G];field_simp
    exact Nat.cast_lt.mp (v.trans_eq h)
  have physical:=box odd kp lp (by exact_mod_cast hk) (by exact_mod_cast hl) capU capV (Nat.le_ceil _)
    up vp uU vV (lower₁.trans_eq (ca _)) (lower₂.trans_eq (cb _))
    (uR.trans (mul_le_mul_of_nonneg_right (le_max_left Rx Ry) (Nat.cast_nonneg _)))
    (vR.trans (mul_le_mul_of_nonneg_right (le_max_right Rx Ry) (Nat.cast_nonneg _)))
    (UB.trans (le_max_left ..)) (VB.trans (le_max_right ..)) s w z
  have continuous:=floor hh gg lower₁ lower₂ s w z
  rw [ratio] at physical
  let Z:=3+log (9*(p:ℝ))
  let M:ℝ:=(K:ℝ)*L/p+1/K+1/L
  have z1 : 1 ≤ Z := by
    have lg:=log_nonneg (show (1:ℝ) ≤ 9*p by linarith only [show (1:ℝ) ≤ p by exact_mod_cast hp])
    dsimp only [Z];linarith
  have m0 : 0 ≤ M:=by dsimp [M];positivity
  have inv (k : ℕ) (kp : 0 < k) : 1/((p:ℝ)/k)=(k:ℝ)/p := by field_simp
  have price : 1/H+1/G ≤ 2*M := by
    dsimp only [H,G,M];rw [inv L lp,inv K kp]
    have e:=div_le_div_of_nonneg_right (le_mul_of_one_le_left lr.le k1) pr.le
    have b:=div_le_div_of_nonneg_right (le_mul_of_one_le_right kr.le l1) pr.le
    linarith only [e,b,one_div_nonneg.mpr kr.le,one_div_nonneg.mpr lr.le]
  have z4 : 1 ≤ Z^4:=one_le_pow₀ z1
  have span:=((mul_le_mul_of_nonneg_left price f0).trans (by
    have b:=mul_le_mul_of_nonneg_right z4 (show 0 ≤ F*(2*M) by positivity)
    calc F*(2*M)=1*(F*(2*M)) := by ring
         _ ≤ Z^4*(F*(2*M)) := b))
  have t:=norm_sub_le_norm_sub_add_norm_sub (hurwitzFixedConductorBox p K L x X y Y s w z)
    (hurwitzNormalizedBoxMain ρ (u/H) (U/H) (v/G) (V/G) N s w z) (hurwitzNormalizedBoxMain ρ x X y Y N s w z)
  exact (t.trans (add_le_add physical (continuous.trans span))).trans_eq (by dsimp only [Z,M];ring)

end YoungWu
end

-- AngularInterior
section
open Finset Real Filter Asymptotics
open scoped Topology
namespace YoungWu

noncomputable def hurwitzAngularInterior (p : ℕ) (δ : ℝ) :=
  (range (Nat.log 2 p+1)).filter (fun j=>(p:ℝ)^δ ≤ (2^j:ℕ) ∧ ((2^j:ℕ):ℝ) ≤ (p:ℝ)^(1/2-δ))

theorem hurwitz_angular_interior_card (p : ℕ) (δ : ℝ) :
    ((hurwitzAngularInterior p δ).card:ℝ) ≤ 1+log p/log 2 := by
  have sub:=card_le_card (filter_subset (fun j=>(p:ℝ)^δ ≤ (2^j:ℕ) ∧ ((2^j:ℕ):ℝ) ≤ (p:ℝ)^(1/2-δ)) (range (Nat.log 2 p+1)))
  rw [card_range] at sub
  exact (Nat.cast_le.mpr sub).trans (by rw [Nat.cast_add,Nat.cast_one,add_comm];exact add_le_add_right (natLog_le_logb p 2) 1)

theorem hurwitz_angular_interior_geometry {p D : ℕ} (p1 : 1 ≤ p) (dp : 0 < D) {δ : ℝ} (d0 : 0 < δ) (_d1 : δ ≤ 1/2)
    {j : ℕ} (mem : j∈hurwitzAngularInterior p δ) :
    let k:ℝ:=(2^j:ℕ);let l:ℝ:=D*k
    (p:ℝ)^δ ≤ k ∧ (p:ℝ)^δ ≤ (p:ℝ)/k ∧ (p:ℝ)^δ/D ≤ (p:ℝ)/l ∧
    k*l/p+1/k+1/l ≤ ((D:ℝ)+2)/(p:ℝ)^δ := by
  intro k l
  have pp : (1:ℝ) ≤ p:=by exact_mod_cast p1
  have pr:=zero_lt_one.trans_le pp
  have dr:=Nat.cast_pos (α:=ℝ).mpr dp
  have D1 : (1:ℝ) ≤ D:=by exact_mod_cast dp
  have kp : 0 < k:=by dsimp [k];positivity
  have lp : 0 < l:=by dsimp [l];positivity
  obtain ⟨lo,hi⟩:= (mem_filter.mp mem).2
  change (p:ℝ)^δ ≤ k at lo
  change k ≤ (p:ℝ)^(1/2-δ) at hi
  have powpos:=rpow_pos_of_pos pr δ
  have kg := mul_le_mul_of_nonneg_right hi powpos.le
  rw [←rpow_add pr,sub_add_cancel] at kg
  have half : (p:ℝ)^(1/2:ℝ) ≤ p:=by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le pp (by norm_num : (1/2:ℝ) ≤ 1)
  have hk : (p:ℝ)^δ ≤ (p:ℝ)/k := (le_div_iff₀ kp).mpr (by linarith only [mul_comm k ((p:ℝ)^δ) ▸ kg.trans half])
  have h2:k*k ≤ (p:ℝ)^(1-2*δ) := by
    have q:=mul_le_mul hi hi kp.le (rpow_pos_of_pos pr _).le
    rwa [←rpow_add pr,show (1/2-δ)+(1/2-δ)=1-2*δ by ring] at q
  have gain : k*l/p ≤ (D:ℝ)/(p:ℝ)^δ := by
    apply (div_le_div_iff₀ pr powpos).mpr
    have hi':=(mul_le_mul_of_nonneg_right h2 powpos.le)
    rw [←rpow_add pr,show 1-2*δ+δ=1-δ by ring] at hi'
    have hi'':=(hi'.trans (show (p:ℝ)^(1-δ) ≤ p by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le pp (show 1-δ ≤ 1 by linarith)))
    dsimp only [l];nlinarith only [mul_le_mul_of_nonneg_left hi'' dr.le]
  have invk:=one_div_le_one_div_of_le powpos lo
  have invl:=one_div_le_one_div_of_le powpos (lo.trans (le_mul_of_one_le_left kp.le D1))
  refine ⟨lo,hk,?_,(add_le_add (add_le_add gain invk) invl).trans_eq (by ring)⟩
  dsimp only [l];apply (div_le_div_iff₀ dr (mul_pos dr kp)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ kp).mp hk) dr.le]

theorem hurwitz_angular_log_price {δ : ℝ} (d0 : 0 < δ) :
    Tendsto (fun p : ℕ=>(1+log (p:ℝ)/log 2)*(3+log (9*p:ℝ))^4/(p:ℝ)^δ) atTop (𝓝 0) := by
  have h:=((isLittleO_log_rpow_rpow_atTop (5:ℝ) d0).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have pow5 (x : ℝ) : x^(5:ℝ)=x^5:=rpow_natCast _ 5
  have limit : Tendsto (fun p : ℕ=>log (p:ℝ)^5/(p:ℝ)^δ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow5] using h
  let D:ℝ:=(1+1/log 2)*(3+log 9+1)^4
  have q := limit.const_mul D
  rw [mul_zero] at q
  apply squeeze_zero' _ _ q
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with p pp
    have p1 : (1:ℝ) ≤ p:=by exact_mod_cast pp
    have h:=log_nonneg p1;positivity [log_nonneg (by norm_num : (1:ℝ)≤2)]
  · filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with p hp
    change 1 ≤ log (p:ℝ) at hp
    have pn : p≠0:=by rintro rfl;norm_num at hp
    have r:=(Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero pn))
    have lg:=log_pos (by norm_num : (1:ℝ)<2)
    have ln:=log_nonneg (by norm_num : (1:ℝ)≤9)
    have a : 1+log (p:ℝ)/log 2 ≤ (1+1/log 2)*log p := by linarith only [hp,show (1+1/log 2)*log (p:ℝ)=log p+log (p:ℝ)/log 2 by ring]
    have b : 3+log (9*p:ℝ) ≤ (3+log 9+1)*log p := by
      rw [log_mul (by norm_num) r.ne'];nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3+log 9 by linarith),hp]
    have z : 0 ≤ 3+log (9*p:ℝ) := by rw [log_mul (by norm_num) r.ne'];linarith
    have q₁:=mul_le_mul a (pow_le_pow_left₀ z b 4) (pow_nonneg z 4) (by positivity)
    exact (div_le_div_of_nonneg_right q₁ (rpow_pos_of_pos r _).le).trans_eq (by dsimp only [D];ring)

end YoungWu
end

-- FixedAspectSum
section
open Real Finset Filter Asymptotics
open scoped Topology
namespace YoungWu

noncomputable def hurwitzFixedAspectSum (p d : ℕ) (S : Finset ℕ) (x X y Y : ℝ) (s w z : Bool) : ℂ :=
  ∑j∈S,hurwitzFixedConductorBox p (2^j) (2^(j+d)) x X y Y s w z

theorem hurwitz_fixed_aspect_sum_bound (d : ℕ) {δ x X y Y : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1/2)
    (xp : 0 < x) (xX : x < X) (yp : 0 < y) (yY : y < Y) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ p : ℕ in atTop,p.Prime → ∀S⊆hurwitzAngularInterior p δ,∀(s w z : Bool),
    ‖hurwitzFixedAspectSum p d S x X y Y s w z-(S.card:ℂ)*
        hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z‖ ≤
    C*((1+log (p:ℝ)/log 2)*(3+log (9*p:ℝ))^4/(p:ℝ)^δ) := by
  let D:ℕ:=2^d
  have dp : 0 < D:=Nat.two_pow_pos d
  have dr:=Nat.cast_pos (α:=ℝ).mpr dp
  have D1 : 1 ≤ (D:ℝ):=by exact_mod_cast dp
  obtain ⟨T,Q,t1,q0,box⟩:=hurwitz_fixed_aspect_box D dp xp xX yp yY
  let C:=Q*((D:ℝ)+2)
  have c0 : 0 ≤ C := by dsimp [C];positivity
  refine ⟨C,c0,?_⟩
  filter_upwards [(tendsto_rpow_atTop d0 |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (T*D),
    eventually_ge_atTop (3:ℕ)] with p hT hp
  intro prime S sub s w z
  let _ : Fact p.Prime:=⟨prime⟩
  change T*D ≤ (p:ℝ)^δ at hT
  have pp:=Nat.cast_pos (α:=ℝ).mpr prime.pos
  have pp1 : (1:ℝ) ≤ p:=by exact_mod_cast prime.one_le
  have T0:=zero_le_one.trans t1
  have th:= (le_mul_of_one_le_right T0 D1).trans hT
  let Z:=3+log (9*(p:ℝ))
  have z0 : 0 ≤ Z := by
    have h:=log_nonneg (show 1 ≤ 9*(p:ℝ) by linarith only [pp1]);dsimp only [Z];linarith
  let main:=hurwitzNormalizedBoxMain (D:ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z
  let c (j : ℕ):=hurwitzFixedConductorBox p (2^j) (2^(j+d)) x X y Y s w z
  have each (j : ℕ) (hj : j∈S) : ‖c j-main‖ ≤ Q*Z^4*(((D:ℝ)+2)/(p:ℝ)^δ) := by
    obtain ⟨lo,gk,gl,gain⟩:=hurwitz_angular_interior_geometry prime.one_le dp d0 d1 (sub hj)
    have gs : T ≤ (p:ℝ)^δ/D := (le_div_iff₀ dr).mpr hT
    have eq : 2^(j+d)=D*2^j := by rw [pow_add,mul_comm]
    dsimp only [c];rw [eq]
    have level:=box (K:=2^j) (p:=p) (by omega) (Nat.two_pow_pos _) (th.trans lo)
      (show T ≤ (p:ℝ)/((D*2^j:ℕ):ℝ) by exact_mod_cast gs.trans gl) (th.trans gk) s w z
    apply level.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg q0 (pow_nonneg z0 _))
    exact_mod_cast gain
  have total:=(norm_sum_le S (fun j=>c j-main)).trans (sum_le_sum each)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at total
  have sz:=(Nat.cast_le.mpr (card_le_card sub) : (S.card:ℝ) ≤ _).trans (hurwitz_angular_interior_card p δ)
  have nonneg : 0 ≤ Q*Z^4*(((D:ℝ)+2)/(p:ℝ)^δ):=by positivity
  exact (total.trans (mul_le_mul_of_nonneg_right sz nonneg)).trans_eq (by dsimp only [Z,C];ring)

theorem hurwitz_fixed_aspect_sum_vanish (d : ℕ) {δ x X y Y : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1/2)
    (xp : 0 < x) (xX : x < X) (yp : 0 < y) (yY : y < Y) (s w z : Bool) :
    let F:=fun p : ℕ=>hurwitzFixedAspectSum p d (hurwitzAngularInterior p δ) x X y Y s w z-
      ((hurwitzAngularInterior p δ).card:ℂ)*hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z
    Tendsto F (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 0) ∧
      Tendsto (fun p=>F p/(log (p:ℝ):ℂ)) (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 0) := by
  intro F
  obtain ⟨C,_,bound⟩:=hurwitz_fixed_aspect_sum_bound d d0 d1 xp xX yp yY
  let L:Filter ℕ:=atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have tend := (hurwitz_angular_log_price d0).const_mul C
  rw [mul_zero] at tend
  have prime : ∀ᶠ p : ℕ in L,p.Prime := (eventually_principal.mpr (fun _ h=>h)).filter_mono inf_le_right
  have ebound:=bound.filter_mono (show L ≤ atTop from inf_le_left)
  have bn : ∀ᶠ p : ℕ in L,‖F p‖ ≤ C*((1+log (p:ℝ)/log 2)*(3+log (9*p:ℝ))^4/(p:ℝ)^δ) := by
    filter_upwards [prime,ebound] with p hp h
    exact h hp _ Subset.rfl s w z
  have q : Tendsto F L (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) bn (tend.mono_left inf_le_left))
  have lg:=(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have lc : Tendsto (fun p : ℕ=>((log (p:ℝ):ℂ)⁻¹)) L (𝓝 0) := by
    simpa only [Pi.inv_apply,Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto 0).comp (lg.mono_left (show L ≤ atTop from inf_le_left)))
  exact ⟨q,by simpa only [div_eq_mul_inv,zero_mul] using q.mul lc⟩

end YoungWu
end

-- AngularInteriorCount
section
open Real Finset Filter
open scoped Topology
namespace YoungWu

theorem hurwitz_angular_interior_interval {p : ℕ} (pp : 1 < p) {δ : ℝ} (dp : 0 < δ) (du : δ ≤ 1/4) :
    hurwitzAngularInterior p δ=Icc ⌈δ*log (p:ℝ)/log 2⌉₊ ⌊(1/2-δ)*log (p:ℝ)/log 2⌋₊ := by
  let x:ℝ:=p
  have x1 : 1 < x:=by dsimp [x];exact_mod_cast pp
  have xp:=zero_lt_one.trans x1
  have lg:=log_pos x1
  have g2:=log_pos (by norm_num : (1:ℝ)<2)
  have u0 : 0 ≤ (1/2-δ)*log x/log 2:=div_nonneg (mul_nonneg (by linarith) lg.le) g2.le
  ext j
  have powj : (0:ℝ)<((2^j:ℕ):ℝ):=Nat.cast_pos.mpr (Nat.two_pow_pos j)
  have lp : log ((2^j:ℕ):ℝ)=(j:ℝ)*log 2:=by push_cast;rw [log_pow]
  have eq1 : x^δ ≤ ((2^j:ℕ):ℝ) ↔ δ*log x/log 2 ≤ j := by
    rw [←log_le_log_iff (rpow_pos_of_pos xp _) powj,log_rpow xp,lp,div_le_iff₀ g2]
  have eq2 : ((2^j:ℕ):ℝ) ≤ x^(1/2-δ) ↔ (j:ℝ) ≤ (1/2-δ)*log x/log 2 := by
    rw [←log_le_log_iff powj (rpow_pos_of_pos xp _),log_rpow xp,lp,le_div_iff₀ g2]
  rw [hurwitzAngularInterior,mem_filter,mem_range,mem_Icc,Nat.ceil_le,Nat.le_floor_iff u0]
  change (j<Nat.log 2 p+1 ∧ x^δ ≤ ((2^j:ℕ):ℝ) ∧ ((2^j:ℕ):ℝ) ≤ x^(1/2-δ)) ↔ _
  rw [eq1,eq2]
  constructor
  · exact And.right
  · intro h;refine ⟨?_,h⟩
    apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le (by decide)
    have e:=(eq2.mpr h.2).trans (show x^(1/2-δ) ≤ x by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le x1.le (show 1/2-δ ≤ 1 by linarith))
    dsimp only [x] at e;exact_mod_cast e

theorem hurwitz_angular_interior_count {p : ℕ} (pp : 1 < p) {δ : ℝ} (dp : 0 < δ) (du : δ ≤ 1/4) :
    |((hurwitzAngularInterior p δ).card:ℝ)-((1/2-2*δ)/log 2)*log p| ≤ 1 := by
  rw [hurwitz_angular_interior_interval pp dp du,Nat.card_Icc]
  let lo:=δ*log (p:ℝ)/log 2
  let hi:=(1/2-δ)*log (p:ℝ)/log 2
  have r : (1:ℝ)<p:=by exact_mod_cast pp
  have lg:=log_pos r
  have g2:=log_pos (by norm_num : (1:ℝ)<2)
  have lo0 : 0 ≤ lo:=div_nonneg (mul_nonneg dp.le lg.le) g2.le
  have le : lo ≤ hi:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1/2-δ) lg.le) g2.le
  have low:=Nat.le_ceil lo;have big:=Nat.ceil_lt_add_one lo0
  have hi0:=lo0.trans le
  have top:=Nat.floor_le hi0;have next:=Nat.lt_floor_add_one hi
  have nonempty : ⌈lo⌉₊ ≤ ⌊hi⌋₊+1:=Nat.ceil_le.mpr (by push_cast;exact (le.trans_lt next).le)
  change |((⌊hi⌋₊+1-⌈lo⌉₊:ℕ):ℝ)-_| ≤ 1
  rw [Nat.cast_sub nonempty,Nat.cast_add,Nat.cast_one,show ((1/2-2*δ)/log 2)*log (p:ℝ)=hi-lo by dsimp [hi,lo];ring]
  rw [abs_le];constructor <;> linarith only [low,big,top,next]

theorem hurwitz_fixed_aspect_linear_limit (d : ℕ) {δ x X y Y : ℝ} (dp : 0 < δ) (du : δ ≤ 1/4)
    (xp : 0 < x) (xX : x < X) (yp : 0 < y) (yY : y < Y) (s w z : Bool) :
    Tendsto (fun p : ℕ=>hurwitzFixedAspectSum p d (hurwitzAngularInterior p δ) x X y Y s w z/(log (p:ℝ):ℂ))
      (atTop ⊓ Filter.principal {p : ℕ | p.Prime})
      (𝓝 ((((1/2-2*δ)/log 2:ℝ):ℂ)*hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z)) := by
  let coeff:ℝ:=(1/2-2*δ)/log 2
  let main:=hurwitzNormalizedBoxMain ((2^d:ℕ):ℝ)⁻¹ x X y Y ⌈4*max X Y⌉₊ s w z
  let L:Filter ℕ:=atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have lg : Tendsto (fun p : ℕ=>log (p:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun p : ℕ=>((hurwitzAngularInterior p δ).card:ℝ)/log p-coeff) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have g:=lg.inv_tendsto_atTop
    apply squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) _ g
    filter_upwards [eventually_gt_atTop (1:ℕ)] with p pp
    have lp:=log_pos (show (1:ℝ)<p by exact_mod_cast pp)
    have n:=hurwitz_angular_interior_count pp dp du
    change ‖((hurwitzAngularInterior p δ).card:ℝ)/log p-coeff‖ ≤ (log (p:ℝ))⁻¹
    rw [Real.norm_eq_abs,div_sub' lp.ne',abs_div,abs_of_pos lp,←one_div]
    rw [mul_comm (log (p:ℝ)) coeff];exact div_le_div_of_nonneg_right n lp.le
  have cc : Tendsto (fun p : ℕ=>((hurwitzAngularInterior p δ).card:ℝ)/log p) atTop (𝓝 coeff) := by
    simpa only [sub_add_cancel,zero_add] using lim.add_const coeff
  have lc:=((cc.ofReal.mono_left (show L ≤ atTop from inf_le_left)).mul_const main)
  have err:=(hurwitz_fixed_aspect_sum_vanish d dp (by linarith : δ ≤ 1/2) xp xX yp yY s w z).2
  have e:=err.add lc
  rw [zero_add] at e
  apply e.congr;intro p
  change (_-((hurwitzAngularInterior p δ).card:ℂ)*main)/(log (p:ℝ):ℂ)+
      ((((hurwitzAngularInterior p δ).card:ℝ)/log p:ℝ):ℂ)*main=_
  push_cast;ring

end YoungWu
end

-- OwnRadialWindow
section
open Real Finset Filter
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzOwnWindowMain (ρ α β γ η : ℝ) (s w z : Bool) : ℂ :=
  let top:=⌈4*max (β/ρ) (ρ*η)⌉₊
  (∑m∈hurwitzCompactLevels top,(hurwitzMeanDeterminant m.natAbs:ℂ)*
    hurwitzNormalizedLayerIntegral ρ (α/ρ) (β/ρ) (ρ*γ) (ρ*η) m s w z)-
      ((6/π^2:ℝ):ℂ)^2*(hurwitzIndependentProfile α β w*conj (hurwitzIndependentProfile γ η z))

theorem hurwitz_own_window_main {ρ : ℝ} (rp : 0 < ρ) (α β γ η : ℝ) (s w z : Bool) :
    hurwitzNormalizedBoxMain ρ (α/ρ) (β/ρ) (ρ*γ) (ρ*η) ⌈4*max (β/ρ) (ρ*η)⌉₊ s w z=
      hurwitzOwnWindowMain ρ α β γ η s w z := by
  unfold hurwitzNormalizedBoxMain hurwitzOwnWindowMain
  simp only [mul_div_cancel₀ _ rp.ne',inv_mul_cancel_left₀ rp.ne' ]

end YoungWu
end

-- CrossChordBox
section
open Real Finset Set MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzCrossPartner (m : ℝ) (s : Bool) (a : ℝ) := if s then m-a else a-m

noncomputable def hurwitzCrossInterval (ρ u v α β γ η m : ℝ) (s : Bool) : Set ℝ :=
  {a | ρ*(a/v)∈Set.Ioc α β ∧ ρ⁻¹*(hurwitzCrossPartner m s a/u)∈Set.Ioc γ η}

noncomputable def hurwitzCrossChordTest (R m a : ℝ) (s w z : Bool) : ℂ :=
  hurwitzNormalizedSignedProfile w (a/R)*conj (hurwitzNormalizedSignedProfile z (hurwitzCrossPartner m s a*R))

private theorem cross_meas (ρ u v α β γ η m : ℝ) (s : Bool) : MeasurableSet (hurwitzCrossInterval ρ u v α β γ η m s) := by
  have g : Measurable (fun a:ℝ=>ρ⁻¹*(hurwitzCrossPartner m s a/u)) := by
    unfold hurwitzCrossPartner;cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  exact ((show Measurable (fun a:ℝ=>ρ*(a/v)) by fun_prop) measurableSet_Ioc).inter (g measurableSet_Ioc)

theorem hurwitz_cross_chord_box {ρ α β γ η : ℝ} (rp : 0 < ρ) (ap : 0 < α) (gp : 0 < γ)
    (m : ℤ) (s w z : Bool) :
    hurwitzNormalizedLayerIntegral ρ (α/ρ) (β/ρ) (ρ*γ) (ρ*η) m s w z=
    ∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,((u*v:ℝ):ℂ)⁻¹*
      (∫a in hurwitzCrossInterval ρ u v α β γ η m s,hurwitzCrossChordTest (v/(ρ*u)) m a s w z) := by
  classical
  let D:=hurwitzLayerRegion 1 2 1 2 (α/ρ) (β/ρ) (ρ*γ) (ρ*η) m s
  let j (r:HurwitzLayerPoint):=hurwitzChordPartner r.1.1 r.1.2 m s r.2
  let f (r:HurwitzLayerPoint):=((r.1.1⁻¹:ℝ):ℂ)*(hurwitzNormalizedSignedProfile w (ρ*r.1.1*r.2)*
    conj (hurwitzNormalizedSignedProfile z (ρ⁻¹*r.1.2*j r)))
  let g (u v:ℝ):=((u*v:ℝ):ℂ)⁻¹*(∫a in hurwitzCrossInterval ρ u v α β γ η m s,hurwitzCrossChordTest (v/(ρ*u)) m a s w z)
  have jm : Measurable j := by dsimp only [j,hurwitzChordPartner];cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have fm : Measurable f := by
    unfold f
    apply (Complex.continuous_ofReal.measurable.comp ((measurable_fst.comp measurable_fst).inv)).mul
    apply ((hurwitz_signed_profile_measurable w).comp (by fun_prop)).mul
    exact Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp (by fun_prop))
  have dm : MeasurableSet D:=hurwitz_layer_region_meas ..
  obtain ⟨C,c0,P⟩:=hurwitz_signed_profile_lipschitz (lt_min ap gp)
  have fi : Integrable (D.indicator f) := by
    apply (integrable_indicator_iff dm).mpr
    apply IntegrableOn.of_bound (hurwitz_layer_region_finite ..) fm.aestronglyMeasurable (C^2)
    filter_upwards [ae_restrict_mem dm] with r hr
    have u:=hr.1.1.le;have v:=hr.2.1.1.le
    have a:= (div_lt_iff₀ rp).mp hr.2.2.1.1
    have b:= hr.2.2.2.1
    have y : γ ≤ ρ⁻¹*j r :=by change γ ≤ ρ⁻¹*hurwitzChordPartner r.1.1 r.1.2 m s r.2;rw [←div_eq_inv_mul];exact (le_div_iff₀ rp).mpr (by linarith only [b,mul_comm ρ γ])
    have x : α ≤ ρ*r.2 := by linarith only [a,mul_comm ρ r.2]
    have lo₁ : min α γ ≤ ρ*r.1.1*r.2:=by rw [mul_right_comm];exact (min_le_left ..).trans (x.trans (le_mul_of_one_le_right (ap.le.trans x) u))
    have lo₂ : min α γ ≤ ρ⁻¹*r.1.2*j r:=by rw [mul_right_comm];exact (min_le_right ..).trans (y.trans (le_mul_of_one_le_right (gp.le.trans y) v))
    dsimp only [f];rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans u)),Complex.norm_conj]
    apply (mul_le_mul_of_nonneg_right (show r.1.1⁻¹ ≤ 1 by simpa using inv_anti₀ zero_lt_one u) (by positivity)).trans
    rw [one_mul,pow_two];exact mul_le_mul ((P w).1 _ lo₁) ((P z).1 _ lo₂) (norm_nonneg _) c0
  change (∫r in D,f r)=∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,g u v
  rw [←integral_indicator dm,Measure.volume_eq_prod (ℝ×ℝ) ℝ] at ⊢
  rw [Measure.volume_eq_prod (ℝ×ℝ) ℝ] at fi
  rw [integral_prod _ fi]
  let S:=Set.Ioc (1:ℝ) 2×ˢSet.Ioc (1:ℝ) 2
  have eq (i : ℝ×ℝ) : (∫r:ℝ,D.indicator f (i,r))=S.indicator g.uncurry i := by
    by_cases hi:i∈S
    · rw [Set.indicator_of_mem hi]
      let u:=i.1;let v:=i.2
      have up : 0 < u:=zero_lt_one.trans hi.1.1
      have vp : 0 < v:=zero_lt_one.trans hi.2.1
      let A:=hurwitzCrossInterval ρ u v α β γ η m s
      let F (a:ℝ):=hurwitzCrossChordTest (v/(ρ*u)) m a s w z
      have rel (r:ℝ): hurwitzChordPartner u v m s r=hurwitzCrossPartner m s (v*r)/u := by cases s <;> rfl
      have equival (r:ℝ) : (i,r)∈D ↔ v*r∈A := by
        change (_ ∧ _ ∧ (r∈Set.Ioc (α/ρ) (β/ρ) ∧ hurwitzChordPartner u v m s r∈Set.Ioc (ρ*γ) (ρ*η))) ↔
          ρ*(v*r/v)∈Set.Ioc α β ∧ ρ⁻¹*(hurwitzCrossPartner m s (v*r)/u)∈Set.Ioc γ η
        rw [mul_div_cancel_left₀ r vp.ne',←rel,←div_eq_inv_mul]
        simp only [hi.1,hi.2,true_and,Set.mem_Ioc,div_lt_iff₀ rp,le_div_iff₀ rp,lt_div_iff₀ rp,div_le_iff₀ rp]
        simp only [mul_comm ρ]
      have pt (r:ℝ) : D.indicator f (i,r)=(u⁻¹:ℝ)*(A.indicator F (v*r)):=(by
        by_cases ha : v*r∈A
        · rw [Set.indicator_of_mem ha,Set.indicator_of_mem ((equival r).mpr ha)]
          dsimp only [F,f,hurwitzCrossChordTest,j]
          change ((u⁻¹:ℝ):ℂ)*_=_
          rw [rel,show v*r/(v/(ρ*u))=ρ*u*r by field_simp,show hurwitzCrossPartner m s (v*r)*(v/(ρ*u))=ρ⁻¹*v*(hurwitzCrossPartner m s (v*r)/u) by field_simp]
        · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (fun h=>(ha ((equival r).mp h))),mul_zero])
      simp_rw [pt];rw [integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr vp),integral_indicator (cross_meas ..)]
      change _=((u*v:ℝ):ℂ)⁻¹*_
      simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,mul_inv_rev];ring
    · rw [Set.indicator_of_notMem hi]
      have e (r:ℝ) : D.indicator f (i,r)=0 := Set.indicator_of_notMem (fun h : (i,r)∈D=>hi ⟨h.1,h.2.1⟩) _
      simp_rw [e];exact integral_zero ..
  simp_rw [eq]
  have sm : MeasurableSet S:=measurableSet_Ioc.prod measurableSet_Ioc
  rw [integral_indicator sm,Measure.volume_eq_prod ℝ ℝ]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  apply setIntegral_prod
  have ii:=fi.integral_prod_left;simp_rw [eq] at ii
  rwa [Measure.volume_eq_prod ℝ ℝ,integrable_indicator_iff sm] at ii

end YoungWu
end

-- CompactAspectMajorant
section
open Real MeasureTheory Set
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzCompactAreaEnvelope (x : ℝ) : ℝ :=
  if 0<x then min (x^(-(3/4):ℝ)) (x^(-2:ℝ)) else 0

theorem hurwitz_compact_area_envelope_nonneg (x : ℝ) : 0 ≤ hurwitzCompactAreaEnvelope x := by
  unfold hurwitzCompactAreaEnvelope;split_ifs with h
  · exact le_min (Real.rpow_nonneg h.le _) (Real.rpow_nonneg h.le _)
  · rfl

theorem hurwitz_compact_area_envelope_integrable : Integrable hurwitzCompactAreaEnvelope := by
  let f (x:ℝ):=min (x^(-(3/4):ℝ)) (x^(-2:ℝ))
  have fm : Measurable f:=by dsimp only [f];fun_prop
  have near : IntegrableOn f (Set.Ioc 0 1) := by
    have hi : IntervalIntegrable (fun x:ℝ=>x^(-(3/4):ℝ)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).mono' fm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _))]
    exact min_le_left ..
  have far : IntegrableOn f (Set.Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one).mono' fm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have xp:0<x:=zero_lt_one.trans (show 1<x from hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Real.rpow_nonneg xp.le _) (Real.rpow_nonneg xp.le _))]
    exact min_le_right ..
  have eq : Set.Ioc (0:ℝ) 1 ∪ Set.Ioi 1=Set.Ioi 0 :=by ext x;simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi];constructor <;> intro h <;> grind
  have I :=(integrable_indicator_iff measurableSet_Ioi).mpr (show IntegrableOn f (Set.Ioi 0) by rw [←eq];exact near.union far)
  exact I.congr (Filter.Eventually.of_forall (fun x=>by
    by_cases xp:0<x
    · rw [Set.indicator_of_mem (s:=Set.Ioi 0) xp];exact (ite_eq_left xp).symm
    · rw [Set.indicator_of_notMem (s:=Set.Ioi 0) xp];exact (ite_eq_right xp).symm))

theorem hurwitz_signed_chord_envelope : ∃C:ℝ,0 ≤ C ∧ ∀ (s:Bool) {x : ℝ},0<x →
    ‖hurwitzNormalizedSignedProfile s x‖≤C*hurwitzCompactAreaEnvelope x := by
  obtain ⟨A,a0,P⟩:=hurwitz_signed_profile_derivative (by norm_num : (1/2:ℝ)<3/4) (by norm_num : (3/4:ℝ)<1)
  have bound (κ:ℕ):∃B:ℝ,0 ≤ B ∧ ∀{x:ℝ},1≤x→‖hurwitzNormalizedParityProfile κ x‖≤B*x^(-2:ℝ):=by
    obtain ⟨B,b0,Q⟩:=hurwitz_radial_far_derivative κ 2
    refine ⟨B,b0,fun {x} hx=>?_⟩
    unfold hurwitzNormalizedParityProfile
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_self (norm_nonneg _) (by simpa using Real.sqrt_le_sqrt hx)).trans ((Q hx).2.1)
  obtain ⟨B,b0,Bb⟩:=bound 0
  obtain ⟨D,d0,Dd⟩:=bound 1
  let C:=A+B+D
  have ac:A≤C:=by dsimp [C];linarith
  have ec:B+D≤C:=by dsimp [C];linarith
  have c0:=a0.trans ac
  refine ⟨C,c0,fun s {x} xp=>?_⟩
  have sm:‖hurwitzNormalizedSignedProfile s x‖≤C*x^(-(3/4):ℝ):=((P s xp).2.1).trans (mul_le_mul_of_nonneg_right ac (Real.rpow_nonneg xp.le _))
  have lg:‖hurwitzNormalizedSignedProfile s x‖≤C*x^(-2:ℝ):=by
    by_cases hx:1≤x
    · unfold hurwitzNormalizedSignedProfile
      have n:‖(if s then -(1:ℂ) else 1)‖=1:=by cases s <;> simp
      rw [norm_div,Complex.norm_ofNat]
      apply (div_le_self (norm_nonneg _) (by norm_num)).trans
      apply (norm_add_le ..).trans
      rw [norm_mul,n,one_mul]
      exact (add_le_add (Bb hx) (Dd hx)).trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_right ec (Real.rpow_nonneg xp.le _))
    · exact sm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge xp (le_of_not_ge hx) (by norm_num)) c0)
  rw [hurwitzCompactAreaEnvelope,ite_eq_left xp,mul_min_of_nonneg _ _ c0]
  exact le_min sm lg

theorem hurwitz_compact_chord_majorant {c:ℝ} (cp:0<c) :
    ∃C:ℝ,0 ≤ C ∧ ∀ {R a b n:ℝ},c≤R → c≤R⁻¹ → 0<a → 0<b → 0<n → n≤a+b →
    ∀ w z:Bool,‖hurwitzNormalizedSignedProfile w (a/R)*conj (hurwitzNormalizedSignedProfile z (b*R))‖
       ≤ C/n^2*(hurwitzCompactAreaEnvelope (c*a)+hurwitzCompactAreaEnvelope (c*b)) := by
  obtain ⟨M,m0,B⟩:=hurwitz_signed_chord_envelope
  have ant {x y:ℝ} (xp:0<x) (xy:x≤y) : hurwitzCompactAreaEnvelope y≤hurwitzCompactAreaEnvelope x := by
    have yp:=xp.trans_le xy
    simp only [hurwitzCompactAreaEnvelope,ite_eq_left xp,ite_eq_left yp]
    exact min_le_min (Real.rpow_le_rpow_of_nonpos xp xy (by norm_num)) (Real.rpow_le_rpow_of_nonpos xp xy (by norm_num))
  have big {x y n:ℝ} (np:0<n) (nx:n≤2*x) (xy:c*x≤y) :
      hurwitzCompactAreaEnvelope y ≤ (4/c^2)/n^2 := by
    have xp:0<x:=by linarith
    have e: c*(n/2)≤y :=(mul_le_mul_of_nonneg_left (by linarith) cp.le).trans xy
    have pos:=mul_pos cp (half_pos np)
    apply (ant pos e).trans
    rw [hurwitzCompactAreaEnvelope,ite_eq_left pos]
    apply (min_le_right ..).trans
    rw [Real.rpow_neg pos.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    exact le_of_eq (by field_simp;ring)
  refine ⟨M^2*(4/c^2),by positivity,fun {R a b n} r1 r2 ap bp np nsum w z=>?_⟩
  have rp:=cp.trans_le r1
  have aeq:c*a≤a/R:=by rw [div_eq_inv_mul];exact mul_le_mul_of_nonneg_right r2 ap.le
  have beq:c*b≤b*R:=by rw [mul_comm b];exact mul_le_mul_of_nonneg_right r1 bp.le
  rw [norm_mul,Complex.norm_conj]
  apply (mul_le_mul (B w (div_pos ap rp)) (B z (mul_pos bp rp)) (norm_nonneg _) (mul_nonneg m0 (hurwitz_compact_area_envelope_nonneg _))).trans
  have est : 0≤M^2*(4/c^2)/n^2:=by positivity
  have ne (x:ℝ):0≤M*hurwitzCompactAreaEnvelope x:=mul_nonneg m0 (hurwitz_compact_area_envelope_nonneg _)
  by_cases h:n≤2*a
  · have f:=big np h aeq
    have g:=ant (mul_pos cp bp) beq
    calc
      _≤(M*(4/c^2/n^2))*(M*hurwitzCompactAreaEnvelope (c*b)):=mul_le_mul (mul_le_mul_of_nonneg_left f m0) (mul_le_mul_of_nonneg_left g m0) (ne _) (by positivity)
      _=M^2*(4/c^2)/n^2*hurwitzCompactAreaEnvelope (c*b):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hurwitz_compact_area_envelope_nonneg _)) est
  · have f:=ant (mul_pos cp ap) aeq
    have g:=big np (show n≤2*b by linarith) beq
    calc
      _≤(M*hurwitzCompactAreaEnvelope (c*a))*(M*(4/c^2/n^2)):=mul_le_mul (mul_le_mul_of_nonneg_left f m0) (mul_le_mul_of_nonneg_left g m0) (ne _) (ne _)
      _=M^2*(4/c^2)/n^2*hurwitzCompactAreaEnvelope (c*a):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hurwitz_compact_area_envelope_nonneg _)) est

end YoungWu
end

-- CrossRadialLimit
section
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu


def hurwitzCrossDomain (m : ℝ) (s : Bool) : Set ℝ := {a | 0<a ∧ 0<hurwitzCrossPartner m s a}

theorem hurwitz_cross_domain_meas (m:ℝ) (s:Bool) : MeasurableSet (hurwitzCrossDomain m s) := by
  change MeasurableSet ((Ioi (0:ℝ)) ∩ (hurwitzCrossPartner m s) ⁻¹' (Ioi 0))
  apply measurableSet_Ioi.inter
  apply MeasurableSet.preimage measurableSet_Ioi
  cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem hurwitz_cross_test_meas (R m : ℝ) (s w z : Bool) : Measurable (fun a:ℝ=>hurwitzCrossChordTest R m a s w z) := by
  have bm:Measurable (hurwitzCrossPartner m s):=by cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  exact ((hurwitz_signed_profile_measurable w).comp (measurable_id.div measurable_const)).mul
    (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp (bm.mul measurable_const)))

theorem hurwitz_cross_box_subset {ρ u v α γ : ℝ} (rp:0<ρ) (up:0<u) (vp:0<v) (ap:0<α) (gp:0<γ)
    (β η m:ℝ) (s:Bool) : hurwitzCrossInterval ρ u v α β γ η m s⊆hurwitzCrossDomain m s := by
  intro a ha
  have x := ap.trans ha.1.1
  have y := gp.trans ha.2.1
  exact ⟨(div_pos_iff_of_pos_right vp).mp ((mul_pos_iff_of_pos_left rp).mp x),
    (div_pos_iff_of_pos_right up).mp ((mul_pos_iff_of_pos_left (inv_pos.mpr rp)).mp y)⟩

private theorem chord_partner_means (c m : ℝ) (s:Bool) (cp:0<c) :
    let f:=fun a:ℝ=>hurwitzCompactAreaEnvelope (c*a)
    Integrable f ∧ Integrable (fun a:ℝ=>f (hurwitzCrossPartner m s a)) ∧
    (∫a:ℝ,f (hurwitzCrossPartner m s a))=∫a:ℝ,f a := by
  intro f
  have fi : Integrable f:=(integrable_comp_mul_left_iff hurwitzCompactAreaEnvelope cp.ne').mpr hurwitz_compact_area_envelope_integrable
  refine ⟨fi,?_⟩
  cases s
  · exact ⟨fi.comp_sub_right m,integral_sub_right_eq_self f m⟩
  · exact ⟨fi.comp_sub_left m,integral_sub_left_eq_self f volume m⟩

theorem hurwitz_cross_section_L1 {c:ℝ} (cp:0<c) :
    ∃C:ℝ,0≤C ∧ ∀ {R m : ℝ},c≤R → c≤R⁻¹ → m≠0 → ∀(s w z:Bool) (A:Set ℝ),
    MeasurableSet A → A⊆hurwitzCrossDomain m s →
    IntegrableOn (fun a:ℝ=>hurwitzCrossChordTest R m a s w z) A ∧
    (∫a in A,‖hurwitzCrossChordTest R m a s w z‖)≤C/|m|^2 := by
  obtain ⟨K,k0,H⟩:=hurwitz_compact_chord_majorant cp
  let f:=fun a:ℝ=>hurwitzCompactAreaEnvelope (c*a)
  have f0 (a:ℝ):0≤f a:=hurwitz_compact_area_envelope_nonneg _
  have ip:0≤∫a:ℝ,f a:=integral_nonneg f0
  refine ⟨K*(2*∫a:ℝ,f a),by positivity,fun {R m} cr ci mn s w z A am sub=>?_⟩
  have h:=chord_partner_means c m s cp
  let G:=fun a:ℝ=>K/|m|^2*(f a+f (hurwitzCrossPartner m s a))
  have gi : Integrable G:=(h.1.add h.2.1).const_mul _
  have g0 (a:ℝ):0≤G a:=mul_nonneg (div_nonneg k0 (sq_nonneg _)) (add_nonneg (f0 _) (f0 _))
  have point (a:ℝ) (ha:a∈A) : ‖hurwitzCrossChordTest R m a s w z‖≤G a:=by
    obtain ⟨ap,bp⟩:=sub ha
    apply H cr ci ap bp (abs_pos.mpr mn) _ w z
    cases s <;> simp only [hurwitzCrossPartner,Bool.false_eq_true,ite_false,ite_true] at bp ⊢ <;>
      exact abs_le.mpr (by constructor <;> linarith)
  have fi:IntegrableOn (fun a:ℝ=>hurwitzCrossChordTest R m a s w z) A :=
    gi.integrableOn.mono' (hurwitz_cross_test_meas ..).aestronglyMeasurable ((ae_restrict_mem am).mono point)
  refine ⟨fi,?_⟩
  calc
    _≤∫a in A,G a:=integral_mono_ae fi.norm gi.integrableOn ((ae_restrict_mem am).mono point)
    _≤∫a:ℝ,G a:=setIntegral_le_integral gi (Filter.Eventually.of_forall g0)
    _=_:=by dsimp only [G];rw [integral_const_mul,integral_add h.1 h.2.1,h.2.2];ring

theorem hurwitz_cross_chord_radial_limit {ρ u v R m : ℝ} (rp:0<ρ) (up:0<u) (vp:0<v)
    (Rp:0<R) (mn:m≠0) (s w z:Bool) :
    Tendsto (fun t:ℕ=>∫a in hurwitzCrossInterval ρ u v ((t:ℝ)+1)⁻¹ (2*(t+1)) ((t:ℝ)+1)⁻¹ (2*(t+1)) m s,
      hurwitzCrossChordTest R m a s w z) atTop (𝓝 (∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z)) := by
  let D:=hurwitzCrossDomain m s
  let f:=fun a:ℝ=>hurwitzCrossChordTest R m a s w z
  let A (t:ℕ):=hurwitzCrossInterval ρ u v ((t:ℝ)+1)⁻¹ (2*(t+1)) ((t:ℝ)+1)⁻¹ (2*(t+1)) m s
  have dm:MeasurableSet D:=hurwitz_cross_domain_meas m s
  have am (t:ℕ):MeasurableSet (A t):=cross_meas ..
  have sub (t:ℕ):A t⊆D:=hurwitz_cross_box_subset rp up vp (by positivity) (by positivity) ..
  obtain ⟨_,_,I⟩:=hurwitz_cross_section_L1 (lt_min Rp (inv_pos.mpr Rp))
  have fi:Integrable (D.indicator f):=(integrable_indicator_iff dm).mpr ((I (min_le_left ..) (min_le_right ..) mn s w z D dm Subset.rfl).1)
  change Tendsto (fun t:ℕ=>∫a in A t,f a) atTop (𝓝 (∫a in D,f a))
  have ea (t:ℕ):(∫a in A t,f a)=∫a,(A t).indicator f a:=(integral_indicator (am t)).symm
  simp_rw [ea];rw [←integral_indicator dm]
  apply tendsto_integral_of_dominated_convergence (fun a:ℝ=>‖D.indicator f a‖)
  · intro t;exact ((hurwitz_cross_test_meas ..).indicator (am t)).aestronglyMeasurable
  · exact fi.norm
  · intro t;filter_upwards with a
    by_cases ha:a∈A t
    · rw [Set.indicator_of_mem ha,Set.indicator_of_mem (sub t ha)]
    · rw [Set.indicator_of_notMem ha,norm_zero];exact norm_nonneg _
  · filter_upwards with a
    apply tendsto_const_nhds.congr'
    by_cases ha:a∈D
    · obtain ⟨ap,bp⟩:=ha
      let x:=ρ*(a/v)
      let y:=ρ⁻¹*(hurwitzCrossPartner m s a/u)
      have xp:0<x:=mul_pos rp (div_pos ap vp)
      have yp:0<y:=mul_pos (inv_pos.mpr rp) (div_pos bp up)
      have big:Tendsto (fun t:ℕ=>(t:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:= (1:ℝ)))
      have small:Tendsto (fun t:ℕ=>((t:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp big
      filter_upwards [small.eventually_lt_const xp,small.eventually_lt_const yp,big.eventually_ge_atTop x,big.eventually_ge_atTop y] with t a1 a2 a3 a4
      exact (Set.indicator_of_mem (s:=D) ⟨ap,bp⟩ f).trans (Set.indicator_of_mem (s:=A t) ⟨⟨a1,by linarith [Nat.cast_nonneg (α:=ℝ) t]⟩,⟨a2,by linarith [Nat.cast_nonneg (α:=ℝ) t]⟩⟩ f).symm
    · exact Filter.Eventually.of_forall (fun t=>(Set.indicator_of_notMem ha f).trans (Set.indicator_of_notMem (fun q=>ha (sub t q)) f).symm)

end YoungWu
end

-- CrossCellLimit
section
open Real MeasureTheory Set Filter
open scoped Topology ComplexConjugate
namespace YoungWu


private theorem unit_bound {f:ℝ→ℂ} {C:ℝ} (P:∀x∈Ioc (1:ℝ) 2,‖f x‖≤C) :
    ‖∫x in (1:ℝ)..2,f x‖≤C:= by
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(1:ℝ)) (b:=2) (f:=f) (C:=C)
  simpa only [show |(2:ℝ)-1|=1 by norm_num,mul_one] using h (by simpa only [Set.uIoc_of_le (by norm_num : (1:ℝ)≤2)] using P)

private theorem unit_dct {f:ℕ→ℝ→ℂ} {g:ℝ→ℂ} {C:ℝ} (fm:∀t,Measurable (f t))
    (ub:∀t x,x∈Ioc (1:ℝ) 2→‖f t x‖≤C)
    (hl:∀x∈Ioc (1:ℝ) 2,Tendsto (fun t=>f t x) atTop (𝓝 (g x))) :
    Tendsto (fun t=>∫x in (1:ℝ)..2,f t x) atTop (𝓝 (∫x in (1:ℝ)..2,g x)) := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
  apply tendsto_integral_of_dominated_convergence (fun _=>C) (fun t=>(fm t).aestronglyMeasurable)
  · exact integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  · intro t;exact (ae_restrict_mem measurableSet_Ioc).mono (ub t)
  · exact (ae_restrict_mem measurableSet_Ioc).mono hl

private theorem rectangle_dct {f:ℕ→ℝ×ℝ→ℂ} {g:ℝ×ℝ→ℂ} {C:ℝ} (fm:∀t,Measurable (f t))
    (ub:∀t,∀u∈Ioc (1:ℝ) 2,∀v∈Ioc (1:ℝ) 2,‖f t (u,v)‖≤C)
    (hl:∀u∈Ioc (1:ℝ) 2,∀v∈Ioc (1:ℝ) 2,Tendsto (fun t=>f t (u,v)) atTop (𝓝 (g (u,v)))) :
    Tendsto (fun t=>∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,f t (u,v)) atTop (𝓝 (∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,g (u,v))) := by
  apply unit_dct
  · intro t;simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
    exact ((fm t).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (1:ℝ) 2))).measurable
  · intro t u hu;exact unit_bound (ub t u hu)
  · intro u hu;exact unit_dct (fun t=>(fm t).comp (measurable_const.prodMk measurable_id)) (fun t=>ub t u hu) (hl u hu)

noncomputable def hurwitzCrossLayerCell (ρ m:ℝ) (s w z:Bool) : ℂ :=
  hurwitzHaarAspectCell ρ⁻¹ (fun R=>∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z)

noncomputable def hurwitzCrossCutLayer (ρ:ℝ) (t:ℕ) (m:ℤ) (s w z:Bool) : ℂ :=
  let b:ℝ:=t+1
  hurwitzNormalizedLayerIntegral ρ (b⁻¹/ρ) ((2*b)/ρ) (ρ*b⁻¹) (ρ*(2*b)) m s w z

theorem hurwitz_cross_cell_limit {ρ:ℝ} (rp:0<ρ) :
    ∃C:ℝ,0≤C ∧ ∀(m:ℤ),m≠0→∀(s w z:Bool),
    (∀t,‖hurwitzCrossCutLayer ρ t m s w z‖≤C/(m:ℝ)^2) ∧
    Tendsto (fun t=>hurwitzCrossCutLayer ρ t m s w z) atTop (𝓝 (hurwitzCrossLayerCell ρ m s w z)) := by
  let c:=min (1/(2*ρ)) (ρ/2)
  have cp:0<c:=lt_min (by positivity) (by positivity)
  obtain ⟨C,c0,P⟩:=hurwitz_cross_section_L1 cp
  refine ⟨C,c0,fun m mn s w z=>?_⟩
  have mr:(m:ℝ)≠0:=by exact_mod_cast mn
  let b (t:ℕ):ℝ:=t+1
  let R (i:ℝ×ℝ):=i.2/(ρ*i.1)
  let A (t:ℕ) (i:ℝ×ℝ):=hurwitzCrossInterval ρ i.1 i.2 (b t)⁻¹ (2*b t) (b t)⁻¹ (2*b t) m s
  let F (i:ℝ×ℝ) (a:ℝ):=hurwitzCrossChordTest (R i) m a s w z
  let I (t:ℕ) (i:ℝ×ℝ):=((i.1*i.2:ℝ):ℂ)⁻¹*∫a in A t i,F i a
  let G (i:ℝ×ℝ):=((i.1*i.2:ℝ):ℂ)⁻¹*∫a in hurwitzCrossDomain m s,F i a
  have id (t:ℕ) : hurwitzCrossCutLayer ρ t m s w z=∫u in (1:ℝ)..2,∫v in (1:ℝ)..2,I t (u,v):=
    hurwitz_cross_chord_box rp (by positivity) (by positivity) m s w z
  have rim : Measurable R :=measurable_snd.div (measurable_const.mul measurable_fst)
  have cm : Measurable (hurwitzCrossPartner m s):=by cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have fm : Measurable (Function.uncurry F) := by
    apply ((hurwitz_signed_profile_measurable w).comp (measurable_snd.div (rim.comp measurable_fst))).mul
    exact Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp ((cm.comp measurable_snd).mul (rim.comp measurable_fst)))
  have fmI (t:ℕ):Measurable (I t):=by
    let E:Set ((ℝ×ℝ)×ℝ):={y|y.2∈A t y.1}
    have em:MeasurableSet E:=((measurable_const.mul (measurable_snd.div (measurable_snd.comp measurable_fst))) measurableSet_Ioc).inter
      ((measurable_const.mul ((cm.comp measurable_snd).div (measurable_fst.comp measurable_fst))) measurableSet_Ioc)
    have z:=((fm.indicator em).stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure ℝ))).measurable
    have ie (i:ℝ×ℝ):(∫a,(E.indicator (Function.uncurry F)) (i,a))=∫a in A t i,F i a:=by
      rw [←integral_indicator (show MeasurableSet (A t i) from
        (measurable_const.prodMk measurable_id) em)]
      apply integral_congr_ae;filter_upwards with a
      by_cases h:a∈A t i
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show (i,a)∈E from h)];rfl
      · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (show (i,a)∉E from h)]
    simp_rw [ie] at z
    exact (Complex.continuous_ofReal.measurable.comp (measurable_fst.mul measurable_snd)).inv.mul z
  have major (t:ℕ) (u:ℝ) (hu:u∈Ioc (1:ℝ) 2) (v:ℝ) (hv:v∈Ioc (1:ℝ) 2):‖I t (u,v)‖≤C/(m:ℝ)^2:=by
    have up:=zero_lt_one.trans hu.1;have vp:=zero_lt_one.trans hv.1
    have lo:c≤R (u,v):=by apply (min_le_left ..).trans;dsimp only [R];rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only [mul_le_mul_of_nonneg_left hu.2 rp.le,mul_le_mul_of_nonneg_left hv.1.le (by positivity : 0≤2*ρ)]
    have hi:c≤(R (u,v))⁻¹:=by apply (min_le_right ..).trans;dsimp only [R];rw [inv_div,div_le_div_iff₀ (by norm_num) vp];nlinarith only [mul_le_mul_of_nonneg_left hu.1.le (by positivity : 0≤2*ρ),mul_le_mul_of_nonneg_left hv.2 rp.le]
    have trim:=P lo hi mr s w z (A t (u,v)) (cross_meas ..)
        (hurwitz_cross_box_subset rp up vp (by dsimp [b];positivity) (by dsimp [b];positivity) ..)
    dsimp only [I];rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos up vp)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_anti₀ zero_lt_one (one_le_mul_of_one_le_of_one_le hu.1.le hv.1.le))).trans
    simpa only [sq_abs] using (norm_integral_le_integral_norm _).trans trim.2
  refine ⟨fun t=>by rw [id];exact unit_bound fun u hu=>unit_bound (major t u hu),?_⟩
  have H:=rectangle_dct fmI major (g:=G) (by
    intro u hu v hv;have up:=zero_lt_one.trans hu.1;have vp:=zero_lt_one.trans hv.1
    exact (hurwitz_cross_chord_radial_limit rp up vp (div_pos vp (mul_pos rp up)) mr s w z).const_mul _)
  simp_rw [id]
  convert H using 2
  unfold hurwitzCrossLayerCell hurwitzHaarAspectCell
  apply intervalIntegral.integral_congr;intro u hu
  dsimp only
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr;intro v hv
  dsimp only [G,F,R]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,mul_inv_rev]
  rw [show ρ⁻¹*v/u=v/(ρ*u) by ring];ring

end YoungWu
end

-- OwnWindowBackground
section
open Real MeasureTheory Set Filter Finset
open scoped ComplexConjugate Topology
namespace YoungWu

theorem hurwitz_signed_profile_positive_L1 (w:Bool) :
    IntegrableOn (hurwitzNormalizedSignedProfile w) (Ioi 0) := by
  obtain ⟨C,_,H⟩:=hurwitz_signed_chord_envelope
  apply (hurwitz_compact_area_envelope_integrable.const_mul C).integrableOn.mono' (hurwitz_signed_profile_measurable w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  exact H w hy

theorem hurwitz_own_background_limit (w:Bool) :
    Tendsto (fun t:ℕ=>hurwitzIndependentProfile ((t:ℝ)+1)⁻¹ (2*(t+1)) w) atTop
      (𝓝 (log 2 • (∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x))) := by
  let F:=hurwitzNormalizedSignedProfile w
  let g:ℝ→ℂ:=(Ioi (0:ℝ)).indicator F
  have Gf: Integrable g :=(integrable_indicator_iff measurableSet_Ioi).mpr (hurwitz_signed_profile_positive_L1 w)
  let B (t:ℕ):=(t:ℝ)+1
  have bp (t:ℕ):0<B t:=by dsimp only [B];positivity
  have ab (t:ℕ): (B t)⁻¹ ≤ 2*B t:=by
    have h:1≤B t:=by dsimp only [B];linarith [Nat.cast_nonneg (α:=ℝ) t]
    exact (show (B t)⁻¹ ≤ 1 by simpa only [inv_one] using inv_anti₀ zero_lt_one h).trans (by linarith only [h])
  let G (x:ℝ):=∫r in (0:ℝ)..x,g r
  have gc:Continuous G:=Gf.continuous_primitive 0
  let T (t:ℕ) (u:ℝ):=u⁻¹ • (G (u*(2*B t))-G (u*(B t)⁻¹))
  have eg (t:ℕ) (u:ℝ):(G (u*(2*B t))-G (u*(B t)⁻¹))=∫r in u*(B t)⁻¹..u*(2*B t),g r:=
    intervalIntegral.integral_interval_sub_left Gf.intervalIntegrable Gf.intervalIntegrable
  have Tm (t:ℕ):Measurable (T t):=measurable_id.inv.smul ((gc.measurable.comp (measurable_id.mul measurable_const)).sub
    (gc.measurable.comp (measurable_id.mul measurable_const)))
  have big:Tendsto B atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have small:Tendsto (fun t:ℕ=>(B t)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp big
  have inside (u:ℝ) (up:0<u):Tendsto (fun t=>T t u) atTop (𝓝 (u⁻¹ • ∫r in Ioi (0:ℝ),g r)):=by
    have l:=intervalIntegral_tendsto_integral_Ioi 0 Gf.integrableOn ((big.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_mul_atTop up)
    have r:=gc.continuousAt.tendsto.comp (small.const_mul u)
    change Tendsto (fun t:ℕ=>G (u*(B t)⁻¹)) atTop (𝓝 (G (u*0))) at r
    have rg:Tendsto (fun t=>G (u*(B t)⁻¹)) atTop (𝓝 0):=by
      rw [mul_zero,show G 0=0 from intervalIntegral.integral_same] at r
      exact r
    simpa only [sub_zero] using (l.sub rg).const_smul (u⁻¹)
  let C:=∫r:ℝ,‖g r‖
  have major (t:ℕ) {u:ℝ} (uh:u∈Ioc (1:ℝ) 2):‖T t u‖≤C:=by
    have up:=zero_lt_one.trans uh.1
    unfold T;rw [eg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr up.le)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_anti₀ zero_lt_one uh.1.le)).trans
    rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (ab t) up.le)]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral Gf.norm (Filter.Eventually.of_forall (fun x=>norm_nonneg _)))
  have lim:Tendsto (fun t=>∫u in Ioc (1:ℝ) 2,T t u) atTop (𝓝 (∫u in Ioc (1:ℝ) 2,u⁻¹ • ∫r in Ioi (0:ℝ),g r)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>C) (fun t=>(Tm t).aestronglyMeasurable)
    · exact integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    · intro t;filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu;exact major t hu
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu;exact inside u (zero_lt_one.trans hu.1)
  have val:(∫u in Ioc (1:ℝ) 2,u⁻¹ • ∫r in Ioi (0:ℝ),g r)=log 2 • ∫x in Ioi (0:ℝ),F x:=by
    rw [←intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2),intervalIntegral.integral_smul_const]
    congr 1
    · simpa only [div_one] using integral_inv (a:=(1:ℝ)) (b:=2) (by norm_num [Set.uIcc_of_le])
    · exact setIntegral_congr_fun measurableSet_Ioi fun r hr=>Set.indicator_of_mem hr F
  rw [val] at lim
  apply lim.congr;intro t
  rw [hurwitz_independent_profile_integral,←intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
  apply intervalIntegral.integral_congr;intro u hu
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
  have up:=zero_lt_one.trans_le hu.1
  dsimp only [T];rw [eg,intervalIntegral.integral_comp_mul_left _ up.ne']
  apply congrArg (u⁻¹ • ·)
  apply intervalIntegral.integral_congr;intro r hr
  rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_left (ab t) up.le)] at hr
  exact Set.indicator_of_mem ((mul_pos up (inv_pos.mpr (bp t))).trans_le hr.1) F

end YoungWu
end

-- OwnInfiniteMain
section
open Real MeasureTheory Filter Finset Set
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzOwnInfiniteMain (ρ:ℝ) (s w z:Bool) : ℂ :=
  (∑' m:ℤ,(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzCrossLayerCell ρ m s w z)-
    ((6/π^2:ℝ):ℂ)^2*((log 2 • ∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)*
      conj (log 2 • ∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile z x))

theorem hurwitz_own_radial_limit {ρ:ℝ} (rp:0<ρ) (s w z:Bool) :
    Tendsto (fun t:ℕ=>hurwitzOwnWindowMain ρ ((t:ℝ)+1)⁻¹ (2*(t+1)) ((t:ℝ)+1)⁻¹ (2*(t+1)) s w z) atTop
      (𝓝 (hurwitzOwnInfiniteMain ρ s w z)) := by
  let b (t:ℕ):ℝ:=t+1
  let top (t:ℕ):=⌈4*max (2*b t/ρ) (ρ*(2*b t))⌉₊
  let a (m:ℤ):ℂ:=(hurwitzMeanDeterminant m.natAbs:ℂ)
  let f (t:ℕ) (m:ℤ):=if m∈hurwitzCompactLevels (top t) then a m*hurwitzCrossCutLayer ρ t m s w z else 0
  let g (m:ℤ):=a m*hurwitzCrossLayerCell ρ m s w z
  have az:a 0=0:=by simp [a,hurwitzMeanDeterminant]
  obtain ⟨C,c0,H⟩:=hurwitz_cross_cell_limit rp
  have incl (m:ℤ) (mn:m≠0):∀ᶠ t:ℕ in atTop,m∈hurwitzCompactLevels (top t):=by
    have big:Tendsto b atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    filter_upwards [big.eventually_ge_atTop (ρ*(m.natAbs:ℝ))] with t ht
    have le:(m.natAbs:ℝ)≤2*b t/ρ:=(le_div_iff₀ rp).mpr (by linarith only [ht,mul_comm ρ (m.natAbs:ℝ),show 0≤b t by dsimp [b];positivity])
    have bb:0≤2*b t/ρ:=by dsimp only [b];positivity
    have hh:(m.natAbs:ℝ)≤4*max (2*b t/ρ) (ρ*(2*b t)):=by linarith only [le,le_max_left (2*b t/ρ) (ρ*(2*b t)),bb]
    have n:m.natAbs≤top t:=by exact_mod_cast hh.trans (Nat.le_ceil _)
    have ab:|m|≤(top t:ℤ):=by simpa only [Int.natCast_natAbs] using (show (m.natAbs:ℤ)≤top t by exact_mod_cast n)
    exact Finset.mem_erase.mpr ⟨mn,Finset.mem_Icc.mpr (abs_le.mp ab)⟩
  have lim (m:ℤ):Tendsto (fun t=>f t m) atTop (𝓝 (g m)):=by
    by_cases mn:m=0
    · subst m;simp only [f,g,az,zero_mul,ite_self];exact tendsto_const_nhds
    · apply ((H m mn s w z).2.const_mul (a m)).congr'
      filter_upwards [incl m mn] with t h
      dsimp only [f];rw [ite_eq_left h]
  have bounds:∀ᶠ t:ℕ in atTop,∀m:ℤ,‖f t m‖≤C*(1/(m:ℝ)^2):=Filter.Eventually.of_forall (fun t m=>by
    unfold f;split_ifs with hm
    · have mn:m≠0:=(Finset.mem_erase.mp hm).1
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
      · simpa only [mul_one_div] using (H m mn s w z).1 t
      · change ‖((hurwitzMeanDeterminant m.natAbs:ℝ):ℂ)‖≤1
        obtain ⟨lo,hi⟩:=hurwitz_mean_determinant_bounds m.natAbs
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lo] using hi
    · rw [norm_zero];positivity)
  have total:=tendsto_tsum_of_dominated_convergence ((Real.summable_one_div_int_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left C) lim bounds
  have sumid (t:ℕ):(∑'m:ℤ,f t m)=∑m∈hurwitzCompactLevels (top t),a m*hurwitzCrossCutLayer ρ t m s w z:=by
    rw [tsum_eq_sum (s:=hurwitzCompactLevels (top t)) (fun m hm=>ite_eq_right hm)]
    exact Finset.sum_congr rfl fun m hm=>ite_eq_left hm
  change Tendsto (fun t=>∑'m:ℤ,f t m) atTop (𝓝 (∑'m:ℤ,g m)) at total
  simp_rw [sumid] at total
  have main:=total.sub (((hurwitz_own_background_limit w).mul (Complex.continuous_conj.continuousAt.tendsto.comp (hurwitz_own_background_limit z))).const_mul (((6/π^2:ℝ):ℂ)^2))
  exact main

end YoungWu
end

-- AspectSeriesCell
section
open Real MeasureTheory Filter Finset Set
open scoped Topology ComplexConjugate
namespace YoungWu


noncomputable def hurwitzAspectIntegerTerm (s w z : Bool) (m:ℤ) (R:ℝ) : ℂ :=
  (hurwitzMeanDeterminant m.natAbs:ℂ)*∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z

theorem hurwitz_aspect_integer_meas (s w z:Bool) (m:ℤ) : Measurable (hurwitzAspectIntegerTerm s w z m) := by
  have bm:Measurable (hurwitzCrossPartner m s):=by cases s <;> unfold hurwitzCrossPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  let f (i:ℝ×ℝ):=hurwitzCrossChordTest i.1 m i.2 s w z
  have M:Measurable f:=((hurwitz_signed_profile_measurable w).comp (measurable_snd.div measurable_fst)).mul
    (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp ((bm.comp measurable_snd).mul measurable_fst)))
  exact measurable_const.mul (M.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (hurwitzCrossDomain m s))).measurable

theorem hurwitz_aspect_integer_bound {c:ℝ} (cp:0<c) :
    ∃C:ℝ,0≤C ∧ ∀(s w z:Bool) (m:ℤ) {R:ℝ},c≤R → c≤R⁻¹ → ‖hurwitzAspectIntegerTerm s w z m R‖≤C*(1/(m:ℝ)^2) := by
  obtain ⟨C,c0,P⟩:=hurwitz_cross_section_L1 cp
  refine ⟨C,c0,fun s w z m {R} cr ci=>?_⟩
  by_cases mn:m=0
  · subst m;simp [hurwitzAspectIntegerTerm,hurwitzMeanDeterminant]
  · have b:=P cr ci (by exact_mod_cast mn : (m:ℝ)≠0) s w z _ (hurwitz_cross_domain_meas ..) Subset.rfl
    unfold hurwitzAspectIntegerTerm
    obtain ⟨lo,hi⟩:=hurwitz_mean_determinant_bounds m.natAbs
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lo]
    apply (mul_le_of_le_one_left (norm_nonneg _) hi).trans
    simpa only [sq_abs,mul_one_div] using (norm_integral_le_integral_norm _).trans b.2

theorem hurwitz_aspect_integer_summable {R:ℝ} (rp:0<R) (s w z:Bool) :
    Summable (fun m:ℤ=>hurwitzAspectIntegerTerm s w z m R) := by
  obtain ⟨C,_,P⟩:=hurwitz_aspect_integer_bound (lt_min rp (inv_pos.mpr rp))
  exact ((Real.summable_one_div_int_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left C).of_norm_bounded
    (fun m=>P s w z m (min_le_left ..) (min_le_right ..))

private theorem unit_series {f:ℤ→ℝ→ℂ} {B:ℤ→ℝ} (bs:Summable B) (fm:∀m,Measurable (f m))
    (bd:∀m x,x∈Ioc (1:ℝ) 2→‖f m x‖≤B m) :
    HasSum (fun m=>∫x in (1:ℝ)..2,f m x) (∫x in (1:ℝ)..2,∑'m:ℤ,f m x) := by
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  apply hasSum_integral_of_dominated_convergence (fun m (_:ℝ)=>B m) (fun m=>(fm m).aestronglyMeasurable)
    (fun m=>(ae_restrict_mem measurableSet_Ioc).mono (bd m)) (Filter.Eventually.of_forall fun _=>bs)
  · exact integrableOn_const (by rw [Real.volume_Ioc];finiteness)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact (bs.of_norm_bounded (fun m=>bd m x hx)).hasSum

theorem hurwitz_integer_series_cell {ρ:ℝ} (rp:0<ρ) (s w z:Bool) :
    (∑'m:ℤ,(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzCrossLayerCell ρ m s w z)=
      hurwitzHaarAspectCell ρ⁻¹ (fun R=>∑'m:ℤ,hurwitzAspectIntegerTerm s w z m R) := by
  let c:=min (1/(2*ρ)) (ρ/2)
  obtain ⟨C,c0,P⟩:=hurwitz_aspect_integer_bound (show 0<c from lt_min (by positivity) (by positivity))
  let B (m:ℤ):=C*(1/(m:ℝ)^2)
  have bs:Summable B:=(Real.summable_one_div_int_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left C
  let R (u v:ℝ):=ρ⁻¹*v/u
  let f (m:ℤ) (u v:ℝ):=u⁻¹ • (v⁻¹ • hurwitzAspectIntegerTerm s w z m (R u v))
  have Fm (m:ℤ):Measurable (Function.uncurry (f m)):=measurable_fst.inv.smul (measurable_snd.inv.smul
    ((hurwitz_aspect_integer_meas s w z m).comp ((measurable_const.mul measurable_snd).div measurable_fst)))
  have bd (m:ℤ) (u:ℝ) (hu:u∈Icc (1:ℝ) 2) (v:ℝ) (hv:v∈Ioc (1:ℝ) 2):‖f m u v‖≤B m:=by
    have up:=zero_lt_one.trans_le hu.1;have vp:=zero_lt_one.trans hv.1
    have rel:R u v=v/(ρ*u):=by dsimp only [R];ring
    have lo:c≤R u v:=by apply (min_le_left ..).trans;rw [rel,div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only [mul_le_mul_of_nonneg_left hu.2 rp.le,mul_le_mul_of_nonneg_left hv.1.le (by positivity : 0≤2*ρ)]
    have hi:c≤(R u v)⁻¹:=by apply (min_le_right ..).trans;rw [rel,inv_div,div_le_div_iff₀ (by norm_num) vp];nlinarith only [mul_le_mul_of_nonneg_left hu.1 (by positivity : 0≤2*ρ),mul_le_mul_of_nonneg_left hv.2 rp.le]
    dsimp only [f];rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr up),abs_of_pos (inv_pos.mpr vp)]
    exact (mul_le_of_le_one_left (by positivity) (by simpa using inv_anti₀ zero_lt_one hu.1)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (by simpa using inv_anti₀ zero_lt_one hv.1.le)).trans (P s w z m lo hi))
  let g (m:ℤ) (u:ℝ):=∫v in (1:ℝ)..2,f m u v
  have gm (m:ℤ):Measurable (g m):=by
    unfold g;simp_rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
    exact ((Fm m).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (1:ℝ) 2))).measurable
  have outer:=unit_series bs gm (fun m u hu=>unit_bound (bd m u ⟨hu.1.le,hu.2⟩))
  have e (m:ℤ): (∫u in (1:ℝ)..2,g m u)=(hurwitzMeanDeterminant m.natAbs:ℂ)*hurwitzCrossLayerCell ρ m s w z:=by
    unfold g f hurwitzCrossLayerCell hurwitzHaarAspectCell
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro u _
    dsimp only;rw [←intervalIntegral.integral_smul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro v _
    dsimp only [hurwitzAspectIntegerTerm,R];simp only [Complex.real_smul];ring
  simp_rw [e] at outer
  rw [outer.tsum_eq];unfold hurwitzHaarAspectCell
  apply intervalIntegral.integral_congr;intro u hu
  dsimp only
  rw [←intervalIntegral.integral_smul]
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hu
  have inn:=unit_series bs (fun m=>(Fm m).comp (measurable_const.prodMk measurable_id)) (fun m=>bd m u hu)
  rw [show (∑'m:ℤ,g m u)=∫v in (1:ℝ)..2,∑'m:ℤ,f m u v from inn.tsum_eq]
  apply intervalIntegral.integral_congr;intro v hv
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hv
  have hp:0<R u v:=div_pos (mul_pos (inv_pos.mpr rp) (zero_lt_one.trans_le hv.1)) (zero_lt_one.trans_le hu.1)
  have j:=hurwitz_aspect_integer_summable hp s w z
  dsimp only [f]
  exact ((j.hasSum.const_smul v⁻¹).const_smul u⁻¹).tsum_eq

end YoungWu
end

-- CrossBranchCoordinates
section
open Real Set MeasureTheory
open scoped ComplexConjugate
namespace YoungWu

private theorem affine_integral {D E : Set ℝ} (dm:MeasurableSet D) (em:MeasurableSet E)
    (f g:ℝ→ℂ) {y:ℝ} (yp:0<y) (j:ℝ) (sets:∀x:ℝ,x∈E ↔ y*x+j∈D)
    (pt:∀x∈E,g x=f (y*x+j)) :
    (∫a in D,f a)=(y:ℂ)*∫x in E,g x := by
  rw [←integral_indicator dm,←integral_indicator em]
  have ind (x:ℝ):E.indicator g x=D.indicator f (y*x+j):=by
    by_cases hx:x∈E
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem ((sets x).mp hx),pt x hx]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (fun h=>hx ((sets x).mpr h))]
  simp_rw [ind]
  rw [show (∫x:ℝ,D.indicator f (y*x+j))=y⁻¹ • ∫a:ℝ,D.indicator f a from
    (Measure.integral_comp_mul_left (fun a=>D.indicator f (a+j)) y).trans (by rw [abs_of_pos (inv_pos.mpr yp),integral_add_right_eq_self])]
  simp only [Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr yp.ne')]

theorem hurwitz_cross_chord_branches {R y:ℝ} (rp:0<R) (yp:0<y) (w z:Bool) :
    let I (m:ℝ) (s:Bool):=∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z
    I (-y) true=0 ∧ I y true=hurwitzAspectSlice false w z R y ∧
      I (-y) false=hurwitzAspectSlice true w z R y ∧ I y false=hurwitzAspectSlice true z w R⁻¹ y := by
  intro I
  have zero:hurwitzCrossDomain (-y) true=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr;intro a ha
    obtain ⟨ap,bp⟩:=ha
    change 0< -y-a at bp;linarith
  refine ⟨by dsimp only [I];rw [zero,setIntegral_empty],?_,?_,?_⟩
  · unfold I hurwitzAspectSlice
    apply affine_integral (hurwitz_cross_domain_meas ..) measurableSet_Ioo _ _ yp 0
    · intro x
      change (0<x ∧ x<1) ↔ (0<y*x+0 ∧ 0<y-(y*x+0))
      rw [add_zero,sub_pos,mul_pos_iff_of_pos_left yp]
      apply and_congr_right;intro _;constructor
      · intro h;nlinarith only [mul_pos yp (sub_pos.mpr h)]
      · intro h;by_contra! hn;nlinarith only [h,mul_nonneg yp.le (sub_nonneg.mpr hn)]
    · intro x hx
      change _=hurwitzNormalizedSignedProfile w ((y*x+0)/R)*conj (hurwitzNormalizedSignedProfile z ((y-(y*x+0))*R))
      rw [add_zero,hurwitz_signed_profile_conj _ (mul_pos (by nlinarith only [mul_pos yp (sub_pos.mpr hx.2)]) rp)]
      simp only [Bool.false_eq_true,ite_false];ring_nf
  · unfold I hurwitzAspectSlice
    apply affine_integral (hurwitz_cross_domain_meas ..) measurableSet_Ioi _ _ yp 0
    · intro x
      change 0<x ↔ (0<y*x+0 ∧ 0<y*x+0- -y)
      rw [add_zero,mul_pos_iff_of_pos_left yp];constructor
      · intro xp;exact ⟨xp,by linarith [mul_pos yp xp]⟩
      · exact And.left
    · intro x (xp:0<x)
      change _=hurwitzNormalizedSignedProfile w ((y*x+0)/R)*conj (hurwitzNormalizedSignedProfile z ((y*x+0- -y)*R))
      rw [add_zero,hurwitz_signed_profile_conj _ (mul_pos (by linarith [mul_pos yp xp]) rp)]
      simp only [ite_true];ring_nf
  · unfold I hurwitzAspectSlice
    apply affine_integral (hurwitz_cross_domain_meas ..) measurableSet_Ioi _ _ yp y
    · intro x
      change 0<x ↔ (0<y*x+y ∧ 0<y*x+y-y)
      rw [add_sub_cancel_right,mul_pos_iff_of_pos_left yp]
      constructor
      · intro xp;exact ⟨add_pos (mul_pos yp xp) yp,xp⟩
      · exact And.right
    · intro x (xp:0<x)
      change _=hurwitzNormalizedSignedProfile w ((y*x+y)/R)*conj (hurwitzNormalizedSignedProfile z ((y*x+y-y)*R))
      rw [add_sub_cancel_right,hurwitz_signed_profile_conj _ (mul_pos (mul_pos yp xp) rp),mul_comm (hurwitzNormalizedSignedProfile w _)]
      simp only [ite_true,inv_inv,div_eq_mul_inv];ring_nf

end YoungWu
end

-- SliceBackground
section
open Real MeasureTheory Set
open scoped Topology ComplexConjugate
namespace YoungWu

noncomputable def hurwitzSignedAspectSlice (s w z:Bool) (R y:ℝ) : ℂ :=
  if s then hurwitzAspectSlice false w z R y else
    hurwitzAspectSlice true w z R y+hurwitzAspectSlice true z w R⁻¹ y

theorem hurwitz_slice_background {R:ℝ} (rp:0<R) (s w z:Bool) :
    IntegrableOn (hurwitzSignedAspectSlice s w z R) (Ioi 0) ∧
    (∫y in Ioi (0:ℝ),hurwitzSignedAspectSlice s w z R y)=
      (∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile w x)*(∫x in Ioi (0:ℝ),hurwitzNormalizedSignedProfile z x) := by
  let f:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun x=>hurwitzNormalizedSignedProfile w (x/R))
  let g:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun x=>hurwitzNormalizedSignedProfile z (x*R))
  let g' (x:ℝ):=g (if s then x else -x)
  have ip:=inv_pos.mpr rp
  have fi:Integrable f:=by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    simp only [div_eq_mul_inv]
    exact (integrableOn_Ioi_comp_mul_right_iff _ 0 ip).mpr (by simpa using hurwitz_signed_profile_positive_L1 w)
  have gi:Integrable g:=by
    apply (integrable_indicator_iff measurableSet_Ioi).mpr
    exact (integrableOn_Ioi_comp_mul_right_iff _ 0 rp).mpr (by simpa using hurwitz_signed_profile_positive_L1 z)
  have gi':Integrable g':=by cases s
                             · exact gi.comp_neg
                             · exact gi
  let K:=convolution f g' (ContinuousLinearMap.mul ℝ ℂ) volume
  have ki:Integrable K:=fi.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) gi'
  have ke (m:ℝ):K m=∫a in hurwitzCrossDomain m s,hurwitzCrossChordTest R m a s w z :=by
    unfold K convolution
    rw [←integral_indicator (hurwitz_cross_domain_meas ..)]
    apply integral_congr_ae;filter_upwards with a
    let b:=hurwitzCrossPartner m s a
    have e:(if s then m-a else -(m-a))=b:=by cases s <;> simp [b,hurwitzCrossPartner]
    change f a*g (if s then m-a else -(m-a))=_
    rw [e]
    by_cases ap:0<a <;> by_cases bp:0<b
    · rw [Set.indicator_of_mem (s:=hurwitzCrossDomain m s) ⟨ap,bp⟩]
      dsimp only [f,g];rw [Set.indicator_of_mem (s:=Ioi 0) ap,Set.indicator_of_mem (s:=Ioi 0) bp]
      exact congrArg (_*·) (hurwitz_signed_profile_conj _ (mul_pos bp rp)).symm
    · rw [Set.indicator_of_notMem (fun h:a∈hurwitzCrossDomain m s=>bp h.2)]
      dsimp only [g];rw [Set.indicator_of_notMem (s:=Ioi 0) bp,mul_zero]
    · rw [Set.indicator_of_notMem (fun h:a∈hurwitzCrossDomain m s=>ap h.1)]
      dsimp only [f];rw [Set.indicator_of_notMem (s:=Ioi 0) ap,zero_mul]
    · rw [Set.indicator_of_notMem (fun h:a∈hurwitzCrossDomain m s=>ap h.1)]
      dsimp only [f];rw [Set.indicator_of_notMem (s:=Ioi 0) ap,zero_mul]
  have eq (y:ℝ) (yp:0<y) : K (-y)+K y=hurwitzSignedAspectSlice s w z R y:=by
    have t:=hurwitz_cross_chord_branches rp yp w z
    rw [ke,ke]
    cases s
    · exact congrArg₂ (·+·) t.2.2.1 t.2.2.2
    · change _=hurwitzAspectSlice false w z R y
      simp only [t.1,t.2.1,zero_add]
  have ae:(fun y:ℝ=>K (-y)+K y)=ᵐ[volume.restrict (Ioi 0)] hurwitzSignedAspectSlice s w z R:=(ae_restrict_mem measurableSet_Ioi).mono eq
  have total : (∫y in Ioi (0:ℝ),hurwitzSignedAspectSlice s w z R y)=∫m,K m :=by
    rw [←integral_congr_ae ae,integral_add ki.comp_neg.integrableOn ki.integrableOn,integral_comp_neg_Ioi,neg_zero,←compl_Ioi,add_comm,integral_add_compl measurableSet_Ioi ki]
  refine ⟨(ki.comp_neg.add ki).integrableOn.congr ae,?_⟩
  rw [total,show (∫m,K m)=(∫a,f a)*(∫a,g' a) from integral_convolution (ContinuousLinearMap.mul ℝ ℂ) fi gi']
  have gp:(∫a,g' a)=∫a,g a:=by
    cases s
    · exact integral_neg_eq_self g volume
    · rfl
  rw [gp,show (∫a,f a)=R • ∫x in Ioi 0,hurwitzNormalizedSignedProfile w x by
    unfold f;rw [integral_indicator measurableSet_Ioi];simp only [div_eq_mul_inv]
    rw [integral_comp_mul_right_Ioi _ _ ip,inv_inv,zero_mul],
    show (∫a,g a)=R⁻¹ • ∫x in Ioi 0,hurwitzNormalizedSignedProfile z x by
      unfold g;rw [integral_indicator measurableSet_Ioi,integral_comp_mul_right_Ioi _ _ rp,zero_mul]]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne']

end YoungWu
end

-- RatioMajorant
section
open Real Complex Set MeasureTheory Filter
namespace YoungWu
open private chord_beta from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

noncomputable def hurwitzChordPartnerUnit (d:Bool) (a:ℝ) := if d then 1+a else 1-a
noncomputable def hurwitzRatioDecay (R:ℝ) := if R≤1 then R^(-(3/4):ℝ) else R^(-(5/4):ℝ)
noncomputable def hurwitzChordEnvelope (d:Bool) (a:ℝ) :=
  if d then (if a≤1 then a^(-(7/8):ℝ) else a^(-(3/2):ℝ))
  else (a*(1-a))^(-(7/8):ℝ)

theorem hurwitz_chord_partner_pos (d:Bool) {a:ℝ} (ha:a∈hurwitzUnitChordDomain d) :
    0<a ∧ 0<hurwitzChordPartnerUnit d a :=by
  cases d
  · change a∈Ioo (0:ℝ) 1 at ha;exact ⟨ha.1,sub_pos.mpr ha.2⟩
  · change 0<a at ha;exact ⟨ha,by dsimp [hurwitzChordPartnerUnit];linarith⟩

private theorem split_power_integrable {u v:ℝ} (hu: -1<u) (hv:v< -1) :
    IntegrableOn (fun R:ℝ=>if R≤1 then R^u else R^v) (Ioi 0) :=by
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have i:IntegrableOn (fun R:ℝ=>R^u) (Ioc 0 1):=by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one];exact hu
    exact i.congr_fun (fun R h=>by simp [h.2]) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt hv zero_lt_one).congr_fun (fun R (hp:1<R)=>by simp [hp.not_ge]) measurableSet_Ioi

theorem hurwitz_ratio_decay_integrable : IntegrableOn hurwitzRatioDecay (Ioi 0) :=
  split_power_integrable (by norm_num) (by norm_num)

theorem hurwitz_chord_envelope_integrable (d:Bool) :
    IntegrableOn (hurwitzChordEnvelope d) (hurwitzUnitChordDomain d) :=by
  cases d
  · have eq:hurwitzChordEnvelope false=(fun a:ℝ=>(a*(1-a))^(-(7/8):ℝ)):=funext (fun a=>by simp [hurwitzChordEnvelope])
    rw [eq];simp only [hurwitzUnitChordDomain,Bool.false_eq_true,ite_false]
    have h:=(chord_beta false (z:=((7/8:ℝ):ℂ)) (by change (1/2:ℝ)<7/8;norm_num) (by change (7/8:ℝ)<1;norm_num)).1.norm
    simp only [hurwitzUnitChordDomain,hurwitzUnitChordProduct,Bool.false_eq_true,ite_false] at h
    apply IntegrableOn.congr_fun h _ measurableSet_Ioo
    intro a ha
    have pp:0<a*(1-a):=mul_pos ha.1 (sub_pos.mpr ha.2)
    dsimp only
    rw [Complex.norm_cpow_eq_rpow_re_of_pos pp,Complex.neg_re,Complex.ofReal_re]
  · have eq:hurwitzChordEnvelope true=(fun a:ℝ=>if a≤1 then a^(-(7/8):ℝ) else a^(-(3/2):ℝ)):=funext (fun a=>by simp [hurwitzChordEnvelope])
    rw [eq];simp only [hurwitzUnitChordDomain,ite_true]
    exact split_power_integrable (u:=-(7/8)) (v:=-(3/2)) (by norm_num) (by norm_num)

theorem hurwitz_chord_mixed_bound (d:Bool) {a σ τ:ℝ} (ha:a∈hurwitzUnitChordDomain d)
    (s0:0<σ) (t0:0<τ) (s1:σ≤7/8) (t1:τ≤7/8) (sum:σ+τ=3/2) :
    a^(-σ)*(hurwitzChordPartnerUnit d a)^(-τ)≤hurwitzChordEnvelope d a :=by
  cases d
  · simp only [hurwitzUnitChordDomain,hurwitzChordEnvelope,hurwitzChordPartnerUnit,Bool.false_eq_true,ite_false] at ha ⊢
    have p:0<a ∧ 0<1-a:=⟨ha.1,sub_pos.mpr ha.2⟩
    rw [Real.mul_rpow p.1.le (sub_nonneg.mpr ha.2.le)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge p.1 ha.2.le (neg_le_neg s1))
      (Real.rpow_le_rpow_of_exponent_ge p.2 (by linarith [ha.1]) (neg_le_neg t1))
      (Real.rpow_nonneg p.2.le _) (Real.rpow_nonneg p.1.le _)
  · simp only [hurwitzUnitChordDomain,hurwitzChordEnvelope,hurwitzChordPartnerUnit,ite_true,mem_Ioi] at ha ⊢
    have p:0<a ∧ 0<1+a:=⟨ha,by linarith⟩
    by_cases h:a≤1
    · simp only [h,ite_true]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg p.1.le _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [p.1]) (neg_nonpos.mpr t0.le))).trans
        (Real.rpow_le_rpow_of_exponent_ge p.1 h (neg_le_neg s1))
    · simp only [h,ite_false]
      apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p.1 (by linarith : a≤1+a) (neg_nonpos.mpr t0.le)) (Real.rpow_nonneg p.1.le _)).trans_eq
      rw [←Real.rpow_add p.1];congr 1;linarith

theorem hurwitz_ratio_majorant_integrable (d:Bool) :
    let μ:=((volume.restrict (hurwitzUnitChordDomain d)).prod (volume.restrict (Ioi (0:ℝ))))
    let g (v:ℝ×(ℝ×ℝ)):= (|hurwitzTotientDiscrepancy v.1| *v.1^(-(3/2):ℝ))*
      (hurwitzChordEnvelope d v.2.1*hurwitzRatioDecay v.2.2)
    Integrable g ((volume.restrict (Ioi (0:ℝ))).prod μ) :=by
  intro μ g
  have h:=(hurwitz_totient_discrepancy_mellin (z:=1/2) (by norm_num) (by norm_num)).1.norm
  have i:IntegrableOn (fun y:ℝ=>|hurwitzTotientDiscrepancy y| *y^(-(3/2):ℝ)) (Ioi 0):=by
    apply IntegrableOn.congr_fun h _ measurableSet_Ioi
    intro y (yp:0<y)
    dsimp only;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_cpow_eq_rpow_re_of_pos yp];norm_num
  exact i.mul_prod ((hurwitz_chord_envelope_integrable d).mul_prod hurwitz_ratio_decay_integrable)

end YoungWu
end

-- FarShortBands
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzNearbyShortLevels (U : Finset (ℕ×ℕ)) (n:ℕ) :=
  (U×ˢU).filter (fun q=>q.1.2≤q.2.2+n ∧ q.2.2≤q.1.2+n)

theorem hurwitz_radial_parts_difference (p:ℕ) [Fact p.Prime] (D:ℝ) {Q T:Finset HurwitzRayLevelPair} (sub:Q⊆T)
    (i j:HurwitzRadialPart) (s t:Bool) (W:HurwitzSignedRay→ℂ) :
    let F:=fun E=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzRadialPartPairs p D E i j) s t W
    F T-F Q=F (T\Q) := by
  intro F
  dsimp only [F,hurwitzRadialPartPairs]
  simp_rw [hurwitz_clipped_level_pairs_sum]
  exact sub_eq_iff_eq_add.mpr (sum_sdiff sub).symm

theorem hurwitz_distant_short_bands {J:ℝ} (jp:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D R δ:ℝ) (n:ℕ),
    (n:ℝ)*log 2≤2*δ*log (p:ℝ)-R → ∀ s t:Bool,
    let U:=hurwitzInteriorLevels p R δ
    let M:=fun T=>hurwitzDistinctPhysicalDiscrepancy p (hurwitzRadialPartPairs p D T .central .central) s t (hurwitzSignedRayWeight p (p^2))
    ‖M (U×ˢU)-M (hurwitzNearbyShortLevels U n)‖≤C*(exp (-((n:ℝ)*log 2)/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨C,c0,F⟩:=hurwitz_clipped_finite_forward_tail jp
  refine ⟨C,c0,?_⟩
  intro p _ D R δ n hi s t U M
  let T:=(U×ˢU)\hurwitzNearbyShortLevels U n
  have sub:hurwitzNearbyShortLevels U n⊆U×ˢU:=filter_subset ..
  have supp : U⊆hurwitzLevelSupport p := (filter_subset ..).trans (filter_subset ..)
  have far (e:HurwitzRayLevelPair) (he:e∈T) : HurwitzFarLevelPair p ((n:ℝ)*log 2) e.1 e.2 := by
    obtain ⟨m,away⟩:=mem_sdiff.mp he
    obtain ⟨a,b⟩:=mem_product.mp m
    apply hurwitz_short_angle_uniform_far a b hi
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    have q:¬(e.1.2≤e.2.2+n ∧ e.2.2≤e.1.2+n):=fun z=>away (mem_filter.mpr ⟨m,z⟩)
    by_cases h:e.1.2≤e.2.2+n
    · have g:e.1.2+n<e.2.2:=lt_of_not_ge (fun z=>q ⟨h,z⟩)
      have r:(e.1.2:ℝ)+n<e.2.2:=by exact_mod_cast g
      apply le_trans _ (neg_le_abs _);linarith only [r]
    · have r:(e.2.2:ℝ)+n<e.1.2:=by exact_mod_cast lt_of_not_ge h
      apply le_trans _ (le_abs_self _);linarith only [r]
  dsimp only [M];rw [hurwitz_radial_parts_difference p D sub]
  exact F p _ T (sdiff_subset.trans (product_subset_product supp supp)) far s t _ _ _ _

end YoungWu
end

-- AnnularSelectionTail
section
open Real Finset
open scoped Classical
namespace YoungWu
open private selected_pairs_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow

theorem hurwitz_level_difference (p : ℕ) [Fact p.Prime] {Q T : Finset HurwitzRayLevelPair} (sub:Q⊆T)
    (s t:Bool) (W:HurwitzSignedRay→ℂ) :
    hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p T) s t W-
      hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p Q) s t W=
      hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardLevelPairs p (T\Q)) s t W := by
  simp_rw [selected_pairs_sum]
  exact sub_eq_iff_eq_add.mpr (sum_sdiff sub).symm

theorem hurwitz_annular_selection_tail {J:ℝ} (jp:0≤J) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (D:ℝ) (s t:Bool),
    let A:=hurwitzSelectedRays p (hurwitzLogAnnulus p D)
    let W:=hurwitzSignedRayWeight p (p^2)
    ‖hurwitzDistinctPhysicalDiscrepancy p (hurwitzForwardRays p ×ˢ hurwitzForwardRays p) s t W-
      hurwitzDistinctPhysicalDiscrepancy p (A×ˢA) s t W‖≤C*(exp (-D/32)*(1+log p)+(p:ℝ)^(-J)) := by
  obtain ⟨C,c0,F⟩:=hurwitz_forward_finite_tail jp
  refine ⟨C,c0,?_⟩;intro p _ D s t A W
  let S:=hurwitzLevelSupport p
  let U:=hurwitzLogAnnulus p D
  let T:=(S×ˢS)\(U×ˢU)
  have sub:U⊆S:=filter_subset ..
  have far (e:HurwitzRayLevelPair) (he:e∈T) : HurwitzFarLevelPair p D e.1 e.2:=by
    obtain ⟨ins,out⟩:=mem_sdiff.mp he
    obtain ⟨ha,hb⟩:=mem_product.mp ins
    apply Or.inl
    by_contra! h
    exact out (mem_product.mpr ⟨mem_filter.mpr ⟨ha,by linarith only [h,abs_nonneg (hurwitzLevelLogArea p e.2)]⟩,
      mem_filter.mpr ⟨hb,by linarith only [h,abs_nonneg (hurwitzLevelLogArea p e.1)]⟩⟩)
  have result:=F p D T sdiff_subset far s t
  rw [←hurwitz_level_difference p (product_subset_product sub sub),hurwitz_selected_level_product,hurwitz_selected_level_product] at result
  dsimp only [S] at result
  rw [hurwitz_level_support_selected] at result
  exact result

end YoungWu
end
