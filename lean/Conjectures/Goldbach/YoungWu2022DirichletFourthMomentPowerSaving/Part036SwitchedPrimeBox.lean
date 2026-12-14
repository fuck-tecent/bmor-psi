import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part029FkmDivisorTail
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

-- SwitchedPrimeBox
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzSwitchedPrimeKernel (p : ℕ) [Fact p.Prime] (s : Bool) (h v k u : ℕ) : ℂ :=
  if h.Coprime k then hurwitzFkmKernel (hurwitzFkmPhase p s) k h u v else 0

private theorem close {p : ℕ} [Fact p.Prime] (s : Bool) (h v k u : ℕ) :
    ‖hurwitzSwitchedPrimeKernel p s h v k u-hurwitzSwitchedKernel p (!s) h v k u‖ ≤ 2/(p:ℝ)^2 := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out:p.Prime).two_le
  have pp : 0<(p:ℝ) := by linarith
  have pos : 0<(p:ℝ)-1 := by linarith
  have eq : (hurwitzFkmPhase p s:ZMod p)*(k:ZMod p)*u=(hurwitzSwitchedShortProduct (!s) k u:ZMod p) := by
    cases s <;> simp [hurwitzFkmPhase,hurwitzSwitchedShortProduct]
  by_cases cop:h.Coprime k
  · simp only [hurwitzSwitchedPrimeKernel,hurwitzSwitchedKernel,hurwitzFkmKernel,ite_eq_left cop,ite_eq_left cop.symm,eq]
    rw [show ∀ z : ℂ,(z-((p:ℂ)-1)⁻¹)-(z-(p:ℂ)⁻¹)=(((p:ℝ)⁻¹-((p:ℝ)-1)⁻¹:ℝ):ℂ) by intro z;push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,show (p:ℝ)⁻¹-((p:ℝ)-1)⁻¹= -(1/((p:ℝ)*((p:ℝ)-1))) by field_simp [pp.ne',pos.ne'];ring,
      abs_neg,abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (mul_pos pp pos) (sq_pos_of_pos pp)]
    nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr p2)]
  · have ne:¬k.Coprime h:=fun z=>cop z.symm
    simp only [hurwitzSwitchedPrimeKernel,hurwitzSwitchedKernel,ite_eq_right cop,ite_eq_right ne,sub_zero,norm_zero];positivity

end YoungWu
end

-- SwitchedRadialBox
section
open Real Finset
open scoped ComplexConjugate Classical
namespace YoungWu

def hurwitzSwitchedGrid (H B V E K M L U : ℕ) :=
  (Ioc H B×ˢIoc V E)×ˢ(Ioc K M×ˢIoc L U)

end YoungWu
end

-- UnequalPhysicalBridge
section
open Finset Real
open scoped Classical ComplexConjugate
namespace YoungWu

theorem hurwitz_unequal_four_abel {ε:ℝ} (raw:HurwitzUnequalRectangleBound ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ),B<p → E<p → M<p → U<p →
    ∀ h v k u : ℕ→ℂ,
    ‖∑i∈Ioc H B,∑j∈Ioc V E,∑m∈Ioc K M,∑n∈Ioc L U,((h i*v j)*(k m*u n))*hurwitzUnequalPrimitiveKernel a i j m n‖≤
    (C*(p:ℝ)^ε*M*((U:ℝ)+E)*(1+log p)^2)*hurwitzWindowVariation K M k*hurwitzWindowVariation L U u*
      hurwitzWindowVariation H B h*hurwitzWindowVariation V E v := by
  obtain ⟨C,c0,F⟩:=hurwitz_unequal_coprime raw
  refine ⟨C,c0,?_⟩;intro p _ a H B V E K M L U bp ep mp up h v k u
  apply hurwitz_switched_four_abel _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity)
  intro i ai j aj n an m am
  obtain ⟨_,ib⟩:=mem_Ioc.mp ai;obtain ⟨_,je⟩:=mem_Ioc.mp aj
  obtain ⟨_,nm⟩:=mem_Ioc.mp an;obtain ⟨_,mu⟩:=mem_Ioc.mp am
  apply (F p a H i V j K n L m (ib.trans_lt bp) (je.trans_lt ep) (nm.trans_lt mp) (mu.trans_lt up)).trans
  gcongr

theorem hurwitz_unequal_radial {ε:ℝ} (raw:HurwitzUnequalRectangleBound ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) (H B V E K M L U:ℕ),
    0<H → H≤B → B≤3*H → B<p → 0<V → V≤E → E≤3*V → E<p →
    0<K → K≤M → M≤3*K → M<p → 0<L → L≤U → U≤3*L → U<p → ∀ s t:Bool,
    ‖hurwitzFkmPrimitiveCell a s t H B V E K M L U‖≤C*(p:ℝ)^2*
      ((p:ℝ)^ε*M*((U:ℝ)+E)*(1+log p)^2)*
      ((H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))) := by
  obtain ⟨A,a0,weighted⟩:=hurwitz_unequal_four_abel raw
  obtain ⟨D,d0,integ⟩:=hurwitz_switched_physical_integrator
  refine ⟨256*D*A,by positivity,?_⟩
  intro p _ a H B V E K M L U hp hb bh bP vp ve ev eP kp km mk mP lp lu ul uP s t
  let S:=hurwitzSwitchedGrid H B V E K M L U
  let c (b:HurwitzFkmIndex):=hurwitzUnequalPrimitiveKernel a b.1.1 b.1.2 b.2.1 b.2.2
  let Q:=(p:ℝ)^ε*M*((U:ℝ)+E)*(1+log p)^2
  let X:=(H:ℝ)^(-(3/2:ℝ))*(K:ℝ)^(-(3/2:ℝ))*(V:ℝ)^(-(3/2:ℝ))*(L:ℝ)^(-(3/2:ℝ))
  have facts {b:HurwitzFkmIndex} (z:b∈S) : 0<b.1.1 ∧ 0<b.1.2 ∧ 0<b.2.1 ∧ 0<b.2.2 := by
    obtain ⟨v,w⟩:=mem_product.mp z;obtain ⟨h,v⟩:=mem_product.mp v;obtain ⟨k,u⟩:=mem_product.mp w
    exact ⟨hp.trans (mem_Ioc.mp h).1,vp.trans (mem_Ioc.mp v).1,kp.trans (mem_Ioc.mp k).1,lp.trans (mem_Ioc.mp u).1⟩
  have h:=integ (p:=p) (Fact.out:p.Prime).pos S (fun b=>b.1.1*b.2.1) (fun b=>b.1.2*b.2.2) c s t
    (B:=256*A*Q*X) (by dsimp only [X,Q];positivity)
    (fun b z=>by obtain ⟨h,v,k,u⟩:=facts z;exact ⟨Nat.mul_pos h k,Nat.mul_pos v u⟩) (fun x y=>?_ )
  · rw [hurwitzFkmPrimitiveCell,←hurwitz_unequal_primitive_sum a]
    apply le_trans _ (h.trans_eq (by dsimp only [Q,X];ring))
    simp only [S,hurwitzSwitchedGrid,c,sum_product,le_refl]
  · let f (n:ℕ):=hurwitzAreaMonomial n (vertical 1 x)
    let g (n:ℕ):=conj (hurwitzAreaMonomial n (vertical 1 y))
    let F (b:HurwitzFkmIndex):=((f b.1.1*g b.1.2)*(f b.2.1*g b.2.2))*c b
    have eq : (∑b∈S,c b*(f (b.1.1*b.2.1)*g (b.1.2*b.2.2)))=∑b∈S,F b:=by
      apply sum_congr rfl;intro b z;obtain ⟨h,v,k,u⟩:=facts z
      dsimp only [f,g,F];rw [hurwitz_fkm_monomial_mul h k,hurwitz_fkm_monomial_mul v u,map_mul];ring
    change ‖∑ b∈S,c b*(f (b.1.1*b.2.1)*g (b.1.2*b.2.2))‖≤_
    rw [eq]
    have w:=weighted p a H B V E K M L U bP eP mP uP f g f g
    have chi:‖∑b∈S,F b‖≤(A*Q)*hurwitzWindowVariation K M f*hurwitzWindowVariation L U g*hurwitzWindowVariation H B f*hurwitzWindowVariation V E g := by
      convert w using 1
      · simp only [S,hurwitzSwitchedGrid,F,c,sum_product]
      · dsimp only [Q];ring
    have hk:=hurwitz_fkm_monomial_variation kp km mk x
    have hh:=hurwitz_fkm_monomial_variation hp hb bh x
    have uu:=hurwitz_fkm_monomial_variation lp lu ul y
    have vv:=hurwitz_fkm_monomial_variation vp ve ev y
    have ub : hurwitzWindowVariation L U g ≤ _ := (hurwitz_window_variation_conj ..).le.trans uu
    have vb : hurwitzWindowVariation V E g ≤ _ := (hurwitz_window_variation_conj ..).le.trans vv
    have q0:0≤Q:=by dsimp only [Q];positivity
    apply chi.trans
    calc
      _ ≤ (A*Q)*(4*(1+|x|)*(K:ℝ)^(-(3/2:ℝ)))*(4*(1+|y|)*(L:ℝ)^(-(3/2:ℝ)))*
        (4*(1+|x|)*(H:ℝ)^(-(3/2:ℝ)))*(4*(1+|y|)*(V:ℝ)^(-(3/2:ℝ))) := by
          gcongr <;> exact hurwitz_window_variation_nonneg ..
      _ = _ := by dsimp only [X];ring
end YoungWu
end

-- ShortCoordinateWindow
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private span from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part027SameVariableBoxes
open private rayLevel ray_box_level from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part022SignedRayDecay

def HurwitzShortCoordinateWindow (p:ℕ) (A B:ℝ) (v:ℕ×ℕ) : Prop :=
  let L:=1+log (p:ℝ)
  (p:ℝ)/L^A≤hurwitzRayArea v ∧ hurwitzRayArea v≤(p:ℝ)*L^A ∧ ((min v.1 v.2:ℕ):ℝ)≤L^B

private theorem level_cover (u w v:ℕ) :
    ∃ I:Finset (ℕ×ℕ),I.card≤2*(w+1)*(v+1) ∧
      ∀ {i j:ℕ},i+j∈Icc u (u+w) → (i≤v ∨ j≤v) → (i,j)∈I := by
  let S:=Icc u (u+w)×ˢrange (v+1)
  let l (z:ℕ×ℕ):=(z.2,z.1-z.2)
  let r (z:ℕ×ℕ):=(z.1-z.2,z.2)
  refine ⟨S.image l∪S.image r,?_,?_⟩
  · apply (card_union_le ..).trans
    have c:S.card=(w+1)*(v+1):=by simp [S,Nat.card_Icc];omega
    have hl:=(card_image_le (f:=l) (s:=S))
    have hr:=(card_image_le (f:=r) (s:=S))
    rw [c] at hl hr;exact (add_le_add hl hr).trans_eq (by ring)
  · intro i j sum small;rcases small with h|h
    · apply mem_union_left;exact mem_image.mpr ⟨(i+j,i),mem_product.mpr ⟨sum,mem_range.mpr (by omega)⟩,by simp [l]⟩
    · apply mem_union_right;exact mem_image.mpr ⟨(i+j,j),mem_product.mpr ⟨sum,mem_range.mpr (by omega)⟩,by simp [r]⟩

theorem hurwitz_short_coordinate_mass {A B:ℝ} (a0:0≤A) (b0:0≤B) :
    ∃ C:ℝ,0≤C ∧ ∀ (p:ℕ) [Fact p.Prime] (S:Finset ((ℕ×ℕ)×(ℕ×ℕ))),
    S⊆hurwitzRayPairs p (p^2) →
    (∀z∈S,HurwitzShortCoordinateWindow p A B z.1 ∧ HurwitzShortCoordinateWindow p A B z.2) →
    ∀ s t:Bool,(∑z∈S,hurwitzPairAbsoluteWeight p s t z)≤C*(1+log (1+log (p:ℝ)))^6 := by
  obtain ⟨C,c0,cell⟩:=hurwitz_window_occupied_cells
  have l2:0<log (2:ℝ):=log_pos (by norm_num)
  let X:=(5+2/log 2)*(1+A)
  let Y:=1+B/log 2
  have x0:0≤X:=by dsimp [X];positivity
  have y0:0≤Y:=by dsimp [Y];positivity
  refine ⟨C*(2*X*Y)^2*(1+A)^2,by positivity,fun p _ S sub win s t=>?_⟩
  let L:=1+log (p:ℝ)
  let W:=1+log L
  let T:=L^A
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have l1:1≤L:=by dsimp [L];linarith [log_nonneg p1]
  have lp:=zero_lt_one.trans_le l1
  have ll:=log_nonneg l1
  have w1:1≤W:=by dsimp [W];linarith
  have w0:=zero_le_one.trans w1
  have t1:1≤T:=one_le_rpow l1 a0
  have tp:=zero_lt_one.trans_le t1
  have logT:log T=A*log L:=log_rpow lp A
  have tb : 1+log T≤(1+A)*W:=by rw [logT];dsimp only [W];nlinarith only [a0,ll]
  obtain ⟨u,w,wbd,ws⟩:=span pp t1
  let v:=⌊B*log L/log 2⌋₊
  have wb:(w:ℝ)+1≤X*W:=(wbd.trans (mul_le_mul_of_nonneg_left tb (by positivity))).trans_eq (by dsimp only [X];ring)
  have vb:(v:ℝ)+1≤Y*W:=by
    have f:=Nat.floor_le (by positivity : 0≤B*log L/log 2)
    dsimp only [v,Y,W]
    nlinarith only [f,ll,div_nonneg b0 l2.le,show B*log L/log 2=(B/log 2)*log L by ring]
  obtain ⟨I,ic,cover⟩:=level_cover u w v
  have size:(I.card:ℝ)≤(2*X*Y)*W^2:=by
    apply (Nat.cast_le.mpr ic).trans
    push_cast
    simpa only [show 2*(X*W)*(Y*W)=2*X*Y*W^2 by ring] using
      (mul_le_mul (mul_le_mul_of_nonneg_left wb (by norm_num : (0:ℝ)≤2)) vb (by positivity) (by positivity))
  have into {z:ℕ×ℕ} (mem:z∈hurwitzUnitRays p (p^2)) (ok:HurwitzShortCoordinateWindow p A B z) : rayLevel z∈I := by
    obtain ⟨lo,hi,sh⟩:=ok
    obtain ⟨h0,k0,_,_⟩:=hurwitz_second_ray_facts (mem_filter.mp mem).1
    obtain ⟨hl,hu,kl,ku,_,_⟩:=ray_box_level mem
    let i:=Nat.log 2 z.1;let j:=Nat.log 2 z.2
    have elo : (2^(i+j):ℕ)≤z.1*z.2:=by rw [pow_add];exact Nat.mul_le_mul hl kl
    have ehi : z.1*z.2≤4*2^(i+j):=by
      rw [pow_add];apply (Nat.mul_le_mul hu ku).trans_eq;change 2*2^i*(2*2^j)=_;ring
    have low:(p:ℝ)/(4*T)≤hurwitzLevelArea (i,j) := by
      have z : hurwitzRayArea z≤4*(2:ℝ)^(i+j):=by dsimp [hurwitzRayArea];exact_mod_cast ehi
      change (p:ℝ)/T≤_ at lo
      have step:=lo.trans z
      apply (div_le_iff₀ (by positivity : 0<4*T)).mpr
      dsimp only [hurwitzLevelArea];push_cast
      have :=(div_le_iff₀ tp).mp step;linarith only [this]
    have hi':(hurwitzLevelArea (i,j):ℝ)≤p*T:=(show (hurwitzLevelArea (i,j):ℝ)≤hurwitzRayArea z by
      dsimp only [hurwitzLevelArea,hurwitzRayArea];exact_mod_cast elo).trans hi
    have short {n:ℕ} (n0:0<n) (h:(n:ℝ)≤L^B) : Nat.log 2 n≤v:=by
      have powr:(2:ℝ)^(Nat.log 2 n)≤(n:ℝ):=by exact_mod_cast Nat.pow_log_le_self 2 n0.ne'
      have logs:=log_le_log (by positivity) (powr.trans h)
      rw [log_pow,log_rpow lp] at logs
      exact Nat.le_floor ((le_div_iff₀ l2).mpr logs)
    apply cover (ws _ low hi')
    rcases le_total z.1 z.2 with a|b
    · left;rw [min_eq_left a] at sh;exact short h0 sh
    · right;rw [min_eq_right b] at sh;exact short k0 sh
  have raw:=cell p t1 S (I×ˢI) sub (fun z h=>⟨(win z h).1.1,(win z h).2.1⟩) (fun z h=>by
    obtain ⟨m,n⟩:=mem_product.mp (sub h)
    exact mem_product.mpr ⟨into m (win z h).1,into n (win z h).2⟩) s t
  rw [card_product,Nat.cast_mul,←sq] at raw
  apply raw.trans
  change C*(I.card:ℝ)^2*(1+log T)^2≤C*(2*X*Y)^2*(1+A)^2*W^6
  calc
    _ ≤ C*((2*X*Y)*W^2)^2*((1+A)*W)^2 := by gcongr;positivity [log_nonneg t1]
    _ = _ := by ring

end YoungWu
end

-- ModularUnequal
section
open Finset Real
open scoped Classical
namespace YoungWu

private theorem kernel_scale {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ) {d e:ℕ}
    (dp:0<d) (dq:d<p) (ep:0<e) (eq:e<p) (k h u v:ℕ) :
    hurwitzUnequalKernel a (d*k) (d*h) (e*u) (e*v)=hurwitzUnequalKernel a k h u v := by
  have nz {j:ℕ} (lo:0<j) (hi:j<p) : (j:ZMod p)≠0:=fun g=>Nat.not_dvd_of_pos_of_lt lo hi ((ZMod.natCast_eq_zero_iff ..).mp g)
  have de:=mul_ne_zero (nz dp dq) (nz ep eq)
  have c : ((d*h:ℕ):ZMod p)*((e*v:ℕ):ZMod p)=(a:ZMod p)*((d*k:ℕ):ZMod p)*((e*u:ℕ):ZMod p) ↔
      (h:ZMod p)*v=(a:ZMod p)*(k:ZMod p)*u := by
    push_cast
    rw [show (d:ZMod p)*h*((e:ZMod p)*v)=((d:ZMod p)*e)*((h:ZMod p)*v) by ring,
      show (a:ZMod p)*((d:ZMod p)*k)*((e:ZMod p)*u)=((d:ZMod p)*e)*((a:ZMod p)*k*u) by ring,mul_right_inj' de]
  simp only [hurwitzUnequalKernel,c]

end YoungWu
end

-- ModularMellin
section
open Real Finset MeasureTheory
open scoped ComplexConjugate Classical
namespace YoungWu
open private positive_line from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

set_option maxHeartbeats 950000 in
def HurwitzModularContour (σ:ℝ):Prop:=0<σ ∧ (σ<1/2 ∨ 1≤σ)

set_option maxHeartbeats 950000 in
private theorem line_estimate (κ:ℕ) {σ:ℝ} (hs:HurwitzModularContour σ):
    ∃D:ℝ,0≤D ∧ ∀{y:ℝ},0<y →
    (∀t:ℝ,‖hurwitzRadialKernel κ y (vertical σ t)‖≤D*y^(-σ)*exp (-(1/2)*t^2)) ∧
    hurwitzRadialIntegral κ y=(2*(Real.pi:ℂ))⁻¹*∫ t:ℝ,hurwitzRadialKernel κ y (vertical σ t):=by
  rcases hs with ⟨sp,small|large⟩
  · obtain ⟨D,d0,bd⟩:=hurwitz_radial_strip_bound κ sp small
    refine ⟨D,d0,fun {y} yp=>⟨?_,?_⟩⟩
    · intro t;exact bd yp σ t (by linarith) (by linarith)
        (by simpa only [vertical_re] using Complex.re_le_norm (vertical σ t))
    · exact (positive_line κ sp small yp).trans (hurwitz_radial_line_integral κ σ y)
  · obtain ⟨D,d0,bd⟩:=hurwitz_radial_right_bound κ large
    refine ⟨D,d0,fun {y} yp=>⟨fun t=>(bd yp σ t large le_rfl).trans ?_,hurwitz_radial_right_shift κ large yp⟩⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg t])

set_option maxHeartbeats 950000 in
private theorem gaussian_moment :
    Integrable (fun t:ℝ=>exp (-(1/2)*t^2)*(1+|t|)^2):=by
  have sp:0<(1/2:ℝ):=by norm_num
  have g:Integrable (fun t:ℝ=>exp (-(1/2)*t^2)):=integrable_exp_neg_mul_sq sp
  have z:Integrable (fun t:ℝ=>|t| * exp (-(1/2)*t^2)):=by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)] using (integrable_mul_exp_neg_mul_sq sp).norm
  have sq:Integrable (fun t:ℝ=>t^2*exp (-(1/2)*t^2)):=by
    simpa only [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=2) sp (by norm_num)
  apply ((g.add (z.const_mul 2)).add sq).congr
  exact .of_forall fun x=>by dsimp only [Pi.add_apply];ring_nf;rw [sq_abs];ring

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularExponent (σ t:ℝ):ℂ:=-vertical σ t-1/2

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularLineKernel (κ p:ℕ) (σ t:ℝ):ℂ:=
  (2*(Real.pi:ℂ))⁻¹*hurwitzRadialKernel κ 1 (vertical σ t)*(p:ℂ)^(vertical σ t)

set_option maxHeartbeats 950000 in
private theorem contour_power {p n:ℕ} (pp:0<p) (np:0<n) (κ:ℕ) {σ:ℝ}
    (hs:HurwitzModularContour σ):
    let f:=fun t:ℝ=>hurwitzModularLineKernel κ p σ t*(n:ℂ)^(hurwitzModularExponent σ t)
    Integrable f ∧ (∫ t:ℝ,f t)=hurwitzRadialIntegral κ ((n:ℝ)/p)/(Real.sqrt n:ℂ):=by
  intro f
  let y:ℝ:=(n:ℝ)/p
  have yp:0<y:=div_pos (Nat.cast_pos.mpr np) (Nat.cast_pos.mpr pp)
  obtain ⟨D,_,bd⟩:=line_estimate κ hs
  have v:Continuous (vertical σ):=by unfold vertical;fun_prop
  have sp:=hs.1
  have vn (u:ℝ):vertical σ u≠0:=by
    intro e;have h:=congrArg Complex.re e;rw [vertical_re,Complex.zero_re] at h;linarith
  have c:Continuous (fun u:ℝ=>hurwitzRadialKernel κ y (vertical σ u)):=by
    apply continuous_iff_continuousAt.mpr;intro u
    have a:=(hurwitz_radial_numerator_analytic (κ:=κ) yp (z:=vertical σ u) (by rw [vertical_re];linarith)).continuousAt
    have d:=(a.div (continuousAt_id.pow 2) (pow_ne_zero _ (vn u))).comp v.continuousAt
    exact d.congr (Filter.Eventually.of_forall fun x=>hurwitz_radial_kernel_regular (vn x))
  have g:Integrable (fun t:ℝ=>exp (-(1/2)*t^2)):=integrable_exp_neg_mul_sq (by norm_num)
  have gi:Integrable (fun t:ℝ=>hurwitzRadialKernel κ y (vertical σ t)):=
    (g.const_mul (D*y^(-σ))).mono' c.aestronglyMeasurable (.of_forall (bd yp).1)
  let c₀:=(2*(Real.pi:ℂ))⁻¹/(Real.sqrt n:ℂ)
  have eq (t:ℝ):f t=c₀*hurwitzRadialKernel κ y (vertical σ t):=by
    let z:=vertical σ t
    have py:(y:ℂ)^(-z)=(n:ℂ)^(-z)*(p:ℂ)^z:=by
      dsimp only [y];rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p)]
      simp only [Complex.ofReal_natCast,div_eq_mul_inv,Complex.cpow_neg,inv_inv]
    have sq:(n:ℂ)^(1/2:ℂ)=(Real.sqrt (n:ℝ):ℂ):=by rw [sqrt_eq_rpow,Complex.ofReal_cpow (Nat.cast_nonneg n)];norm_num
    have kn:hurwitzRadialKernel κ y z=hurwitzRadialKernel κ 1 z*((n:ℂ)^(-z)*(p:ℂ)^z):=by
      rw [←py];exact (hurwitz_radial_kernel_scale κ y z).symm
    dsimp only [f,hurwitzModularLineKernel,hurwitzModularExponent,c₀]
    rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr np.ne'),sq,kn]
    dsimp only [z];ring
  have fe:f=fun t=>c₀*hurwitzRadialKernel κ y (vertical σ t):=funext eq
  rw [fe]
  refine ⟨gi.const_mul _,?_⟩
  change _=hurwitzRadialIntegral κ y/(Real.sqrt n:ℂ)
  rw [integral_const_mul,(bd yp).2];dsimp only [c₀];ring

set_option maxHeartbeats 950000 in
private theorem power_window {a b:ℕ} (ab:a<b) (dy:b≤2*(a+1)) {u:ℂ} (sr:u.re<0):
    hurwitzWindowVariation a b (fun n=>(n:ℂ)^u)≤(1+2*‖u‖)*((a:ℝ)+1)^u.re:=by
  have sn:u≠0:=fun z=>by simp [z] at sr
  have ar:0<(a:ℝ)+1:=by positivity
  have br:0<(b:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt ab)
  have endb:‖(b:ℂ)^u‖≤((a:ℝ)+1)^u.re:=by
    rw [show (b:ℂ)=((b:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos br]
    exact rpow_le_rpow_of_nonpos ar (by exact_mod_cast ab) sr.le
  have step (i:ℕ) (hi:i∈Ioc a (b-1)):‖((i+1:ℕ):ℂ)^u-(i:ℂ)^u‖≤‖u‖*((a:ℝ)+1)^(u.re-1):=by
    have ai:(a:ℝ)+1≤(i:ℝ):=by exact_mod_cast (mem_Ioc.mp hi).1
    let f (x:ℝ):=(x:ℂ)^u
    have e:=norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (a:=(i:ℝ)) (b:=(i:ℝ)+1)
      (f':=fun x:ℝ=>u*(x:ℂ)^(u-1)) (fun x hx=>(hasDerivAt_ofReal_cpow_const
        (ar.trans_le (ai.trans hx.1)).ne' sn).hasDerivWithinAt)
      (C:=‖u‖*((a:ℝ)+1)^(u.re-1)) (fun x hx=>?_ ) ((i:ℝ)+1) ⟨by linarith,le_rfl⟩
    · dsimp only [f] at e;simpa using e
    · have ax:=ai.trans hx.1
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (ar.trans_le ax),Complex.sub_re,Complex.one_re]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ar ax (by linarith)) (norm_nonneg _)
  have card:((Ioc a (b-1)).card:ℝ)≤2*((a:ℝ)+1):=by
    rw [Nat.card_Ioc];exact_mod_cast (show b-1-a≤2*(a+1) by omega)
  have mass:=(sum_le_sum step).trans_eq (by simp only [sum_const,nsmul_eq_mul] :
     _=((Ioc a (b-1)).card:ℝ)*(‖u‖*((a:ℝ)+1)^(u.re-1)))
  have ht:((a:ℝ)+1)^(u.re-1)*((a:ℝ)+1)=((a:ℝ)+1)^u.re:=by rw [←rpow_add_one ar.ne'];congr 1;ring
  unfold hurwitzWindowVariation
  apply (add_le_add endb (mass.trans (mul_le_mul_of_nonneg_right card (by positivity)))).trans_eq
  linear_combination 2*‖u‖*ht

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularVariationCost (σ:ℝ):ℝ:=(4+2*σ)*2^(σ+1/2)

set_option maxHeartbeats 950000 in
private theorem variation {a b:ℕ} (ab:a<b) (dy:b≤2*(a+1)) {σ:ℝ} (sp:0<σ) (t:ℝ):
    hurwitzWindowVariation a b (fun n=>(n:ℂ)^hurwitzModularExponent σ t)≤
    hurwitzModularVariationCost σ*(1+|t|)*(b:ℝ)^(-(σ+1/2)):=by
  let u:=hurwitzModularExponent σ t
  let r:=σ+1/2
  have rp:0<r:=by dsimp only [r];positivity
  have ur:u.re= -r:=by simp [u,r,hurwitzModularExponent];ring
  have ub:‖u‖≤σ+|t|+1/2:=by
    have h:=norm_sub_le (-vertical σ t) (1/2:ℂ)
    have v:=Complex.norm_le_abs_re_add_abs_im (vertical σ t)
    rw [vertical_re,vertical_im,abs_of_pos sp] at v
    rw [norm_neg,norm_div,norm_one,Complex.norm_ofNat] at h
    dsimp only [u,hurwitzModularExponent];linarith only [h,v]
  have b0:0<(b:ℝ):=Nat.cast_pos.mpr (Nat.zero_lt_of_lt ab)
  have power:( (a:ℝ)+1)^(-r)≤2^r*(b:ℝ)^(-r):=by
    have e:(b:ℝ)/2≤(a:ℝ)+1:=by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm];exact_mod_cast dy
    apply (rpow_le_rpow_of_nonpos (by positivity) e (neg_nonpos.mpr rp.le)).trans_eq
    rw [Real.div_rpow b0.le (by norm_num),rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,mul_comm]
  have f:1+2*‖u‖≤(4+2*σ)*(1+|t|):=by linarith only [ub,mul_nonneg sp.le (abs_nonneg t),abs_nonneg t]
  have v:=power_window ab dy (u:=u) (by rw [ur];linarith)
  rw [ur] at v
  apply v.trans
  apply (mul_le_mul f power (by positivity) (by positivity)).trans_eq
  dsimp only [hurwitzModularVariationCost,r]
  ring

set_option maxHeartbeats 950000 in
private theorem kernel_bound (κ:ℕ) {σ:ℝ} (hs:HurwitzModularContour σ):
    ∃D:ℝ,0≤D ∧ ∀{p:ℕ},0<p → ∀t:ℝ,
      ‖hurwitzModularLineKernel κ p σ t‖≤D*(p:ℝ)^σ*exp (-(1/2)*t^2):=by
  obtain ⟨E,e0,h⟩:=line_estimate κ hs
  refine ⟨‖(2*(Real.pi:ℂ))⁻¹‖*E,by positivity,fun {p} pp t=>?_⟩
  have kp:0<(p:ℝ):=by exact_mod_cast pp
  have r:= (h (y:=1) zero_lt_one).1 t
  rw [one_rpow,mul_one] at r
  rw [hurwitzModularLineKernel,norm_mul,norm_mul,show (p:ℂ)=((p:ℝ):ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos kp,vertical_re]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (norm_nonneg _)) (by positivity)).trans_eq
  ring

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularParityWeight (p κ n:ℕ):ℂ:=
  hurwitzRadialIntegral κ ((n:ℝ)/p)/(Real.sqrt n:ℂ)

set_option maxHeartbeats 950000 in
private theorem parity_abel (κ:ℕ) {σ:ℝ} (hs:HurwitzModularContour σ):
    ∃C:ℝ,0≤C ∧ ∀{p a b x X:ℕ},0<p → a<b → b≤2*(a+1) → x<X → X≤2*(x+1) →
    ∀(c:ℕ→ℕ→ℂ) {D:ℝ},0≤D →
    (∀i∈Ioc a b,∀j∈Ioc x X,‖∑k∈Ioc a i,∑h∈Ioc x j,c k h‖≤D) →
    ‖∑k∈Ioc a b,∑h∈Ioc x X,hurwitzModularParityWeight p κ (h*k)*c k h‖≤
      C*D*(p:ℝ)^σ*((X:ℝ)*b)^(-(σ+1/2)):=by
  obtain ⟨E,e0,h⟩:=kernel_bound κ hs
  let G:=fun t:ℝ=>exp (-(1/2)*t^2)*(1+|t|)^2
  let J:=∫t:ℝ,G t
  have j0:0≤J:=integral_nonneg (fun _=>by dsimp only [G];positivity)
  let V:=hurwitzModularVariationCost σ
  have sp:=hs.1
  have v0:0≤V:=by dsimp only [V,hurwitzModularVariationCost];positivity
  refine ⟨E*V^2*J,by positivity,?_⟩
  intro p a b x X pp ab da xX dx c D d0 bound
  let P (t:ℝ) (m:ℕ):=(m:ℂ)^hurwitzModularExponent σ t
  let K:=hurwitzModularLineKernel κ p σ
  let F (k j:ℕ) (t:ℝ):=K t*P t (j*k)*c k j
  have line (k:ℕ) (hk:k∈Ioc a b) (j:ℕ) (hj:j∈Ioc x X):
      Integrable (F k j) ∧ (∫t:ℝ,F k j t)=hurwitzModularParityWeight p κ (j*k)*c k j:=by
    have np:=Nat.mul_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1) (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1)
    obtain ⟨ki,ke⟩:=contour_power pp np κ hs
    refine ⟨ki.mul_const _,?_⟩
    dsimp only [F]
    rw [integral_mul_const];exact congrArg (fun z:ℂ=>z*c k j) ke
  have eq:(∫t:ℝ,∑k∈Ioc a b,∑j∈Ioc x X,F k j t)=∑k∈Ioc a b,∑j∈Ioc x X,
      hurwitzModularParityWeight p κ (j*k)*c k j:=by
    rw [integral_finsetSum _ (fun k hk=>integrable_finsetSum _ (fun j hj=>(line k hk j hj).1))]
    apply sum_congr rfl;intro k hk
    rw [integral_finsetSum _ (fun j hj=>(line k hk j hj).1)]
    exact sum_congr rfl (fun j hj=>(line k hk j hj).2)
  let L:=E*V^2*D*(p:ℝ)^σ*((X:ℝ)*b)^(-(σ+1/2))
  have point (t:ℝ):‖∑k∈Ioc a b,∑j∈Ioc x X,F k j t‖≤L*G t:=by
    have mul (k j:ℕ):P t (j*k)=P t k*P t j:=by
      dsimp only [P];rw [Nat.mul_comm,Nat.cast_mul]
      simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) j)
        (hurwitzModularExponent σ t)
    have q:(∑k∈Ioc a b,∑j∈Ioc x X,F k j t)=K t*(∑k∈Ioc a b,∑j∈Ioc x X,(P t k*P t j)*c k j):=by
      simp only [F,mul,mul_sum,mul_assoc]
    have main:=hurwitz_rectangle_abel a b x X (P t) (P t) c d0 bound
    have ub:=(variation ab da sp t)
    have uj:=(variation xX dx sp t)
    have bnd:=(mul_le_mul (mul_le_mul_of_nonneg_left ub d0) uj (hurwitz_window_variation_nonneg ..)
      (by change 0≤D*(V*(1+|t|)*(b:ℝ)^(-(σ+1/2)));positivity))
    rw [q,norm_mul]
    apply (mul_le_mul (h pp t) (main.trans bnd) (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [L,G,V]
    rw [mul_rpow (Nat.cast_nonneg X) (Nat.cast_nonneg b)];ring
  rw [←eq]
  have u:=norm_integral_le_of_norm_le (gaussian_moment.const_mul L) (.of_forall point)
  apply u.trans_eq
  rw [integral_const_mul];dsimp only [J,G,L];ring

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_contour_abel {σ:ℝ} (hs:HurwitzModularContour σ):
    ∃C:ℝ,0≤C ∧ ∀{p a b x X:ℕ},0<p → a<b → b≤2*(a+1) → x<X → X≤2*(x+1) →
    ∀(c:ℕ→ℕ→ℂ) {D:ℝ},0≤D →
    (∀i∈Ioc a b,∀j∈Ioc x X,‖∑k∈Ioc a i,∑h∈Ioc x j,c k h‖≤D) →
    ∀w:Bool,‖∑k∈Ioc a b,∑h∈Ioc x X,hurwitzMellinAreaWeight p w (h*k)*c k h‖≤
      C*D*(p:ℝ)^σ*((X:ℝ)*b)^(-(σ+1/2)):=by
  obtain ⟨C,c0,F⟩:=parity_abel 0 hs
  obtain ⟨E,e0,G⟩:=parity_abel 1 hs
  refine ⟨(C+E)/2,by positivity,?_⟩
  intro p a b x X pp ab da xX dx c D d0 pref w
  let U (κ:ℕ):=∑k∈Ioc a b,∑h∈Ioc x X,hurwitzModularParityWeight p κ (h*k)*c k h
  have eq:(∑k∈Ioc a b,∑h∈Ioc x X,hurwitzMellinAreaWeight p w (h*k)*c k h)=
      (if w then U 0-U 1 else U 0+U 1)/2:=by
    cases w <;> simp only [U,hurwitzMellinAreaWeight,hurwitzModularParityWeight,Bool.false_eq_true,ite_false,ite_true,
      div_mul_eq_mul_div,sub_mul,add_mul,←sum_div,sum_sub_distrib,sum_add_distrib]
  have t:‖if w then U 0-U 1 else U 0+U 1‖≤‖U 0‖+‖U 1‖:=by
    split
    · exact norm_sub_le ..
    · exact norm_add_le ..
  rw [eq,norm_div,Complex.norm_ofNat]
  apply (div_le_div_of_nonneg_right (t.trans (add_le_add (F pp ab da xX dx c d0 pref) (G pp ab da xX dx c d0 pref)))
    (by norm_num : (0:ℝ)≤2)).trans_eq
  ring

set_option maxHeartbeats 950000 in
noncomputable def hurwitzModularRadius (p U:ℝ):ℝ:=max 1 (U/p)

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_radius {p U:ℝ} (pp:0<p):
    1≤hurwitzModularRadius p U ∧ U≤hurwitzModularRadius p U*p:=
  ⟨le_max_left ..,(div_le_iff₀ pp).mp (le_max_right ..)⟩

set_option maxHeartbeats 950000 in
private theorem radial_small {U p σ:ℝ} (u1:1≤U) (up:U≤p) (sp:0<σ):
    p^σ*U^(-(σ+1/2))≤p^σ/(sqrt U*hurwitzModularRadius p U^4):=by
  have u:0<U:=zero_lt_one.trans_le u1
  have pp:=u.trans_le up
  rw [hurwitzModularRadius,max_eq_left ((div_le_one pp).mpr up),one_pow,mul_one,
    rpow_neg u.le,rpow_add u,←sqrt_eq_rpow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr u)
    (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_rpow u1 sp.le))

set_option maxHeartbeats 950000 in
private theorem radial_large {U p σ:ℝ} (p1:1≤p) (pu:p≤U) (sp:0<σ):
    p^(4:ℝ)*U^(-((4:ℝ)+1/2))≤p^σ/(sqrt U*hurwitzModularRadius p U^4):=by
  have pp:0<p:=zero_lt_one.trans_le p1
  have up:=pp.trans_le pu
  rw [hurwitzModularRadius,max_eq_right ((le_div_iff₀ pp).mpr (by simpa using pu)),
    rpow_neg up.le,rpow_add up,←sqrt_eq_rpow]
  have four (a:ℝ):a^(4:ℝ)=a^4:=by simpa using Real.rpow_natCast a 4
  rw [four,four]
  trans 1/(sqrt U*(U/p)^4)
  · apply le_of_eq;field_simp
  exact div_le_div_of_nonneg_right (one_le_rpow p1 sp.le) (by positivity)

set_option maxHeartbeats 950000 in
theorem hurwitz_modular_radial_abel {η:ℝ} (ep:0<η) (es:η<1/2):
    ∃C:ℝ,0≤C ∧ ∀{p a b x X:ℕ},0<p → a<b → b≤2*(a+1) → x<X → X≤2*(x+1) →
    ∀(c:ℕ→ℕ→ℂ) {D:ℝ},0≤D →
    (∀i∈Ioc a b,∀j∈Ioc x X,‖∑k∈Ioc a i,∑h∈Ioc x j,c k h‖≤D) →
    ∀w:Bool,‖∑k∈Ioc a b,∑h∈Ioc x X,hurwitzMellinAreaWeight p w (h*k)*c k h‖≤
      C*D*((p:ℝ)^η/(sqrt ((X:ℝ)*b)*hurwitzModularRadius p ((X:ℝ)*b)^4)):=by
  obtain ⟨C,c0,F⟩:=hurwitz_modular_contour_abel (σ:=η) ⟨ep,Or.inl es⟩
  obtain ⟨E,e0,G⟩:=hurwitz_modular_contour_abel (σ:=4) ⟨by norm_num,Or.inr (by norm_num)⟩
  refine ⟨C+E,by positivity,?_⟩
  intro p a b x X pp ab da xX dx c D d0 pref w
  have u1:1≤(X:ℝ)*b:=by exact_mod_cast Nat.mul_pos (Nat.zero_lt_of_lt xX) (Nat.zero_lt_of_lt ab)
  rcases le_total ((X:ℝ)*b) (p:ℝ) with lo|hi
  · apply (F pp ab da xX dx c d0 pref w).trans
    rw [mul_assoc (C*D)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right e0) d0)
      (radial_small u1 lo ep) (by positivity) (by positivity)
  · apply (G pp ab da xX dx c d0 pref w).trans
    rw [mul_assoc (E*D)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left c0) d0)
      (radial_large (by exact_mod_cast pp) hi ep) (by positivity) (by positivity)

end YoungWu

namespace YoungWu

theorem hurwitz_modular_weighted_axes {η:ℝ} (ep:0<η) (es:η<1/2):
    ∃C:ℝ,0≤C ∧ ∀{p a b A B x X y Y:ℕ},0<p →
    a<b → b≤2*(a+1) → x<X → X≤2*(x+1) → A<B → B≤2*(A+1) → y<Y → Y≤2*(y+1) →
    ∀(c:ℕ→ℕ→ℕ→ℕ→ℂ) {D:ℝ},0≤D →
    let U:ℝ:=(X:ℝ)*b
    let V:ℝ:=(Y:ℝ)*B
    let R:=hurwitzModularRadius p U*hurwitzModularRadius p V
    (∀i∈Ioc a b,∀m∈Ioc A B,∀j∈Ioc x X,∀n∈Ioc y Y,
      ‖∑k∈Ioc a i,∑l∈Ioc A m,∑h∈Ioc x j,∑u∈Ioc y n,c k l h u‖≤D*R^4*sqrt (U*V)) →
    ∀w z:Bool,‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*c k l h j‖≤
      C*D*(p:ℝ)^(2*η):=by
  obtain ⟨W,w0,F⟩:=hurwitz_modular_radial_abel ep es
  refine ⟨W^2,by positivity,?_⟩
  intro p a b A B x X y Y pp ab da xX dx AB dA yY dy c D d0 U V R bound w z
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have bx:0<U:=mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt xX)) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt ab))
  have by':0<V:=mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt yY)) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt AB))
  have ru:0<hurwitzModularRadius p U:=zero_lt_one.trans_le (hurwitz_modular_radius (U:=U) pr).1
  have rv:0<hurwitzModularRadius p V:=zero_lt_one.trans_le (hurwitz_modular_radius (U:=V) pr).1
  let E:=D*R^4*sqrt (U*V)
  let M:=W*E*((p:ℝ)^η/(sqrt V*hurwitzModularRadius p V^4))
  have e0:0≤E:=by dsimp only [E];positivity
  have m0:0≤M:=by dsimp only [M];positivity
  let L (k h:ℕ):=∑l∈Ioc A B,∑j∈Ioc y Y,conj (hurwitzMellinAreaWeight p z (j*l))*c k l h j
  have row (i:ℕ) (hi:i∈Ioc a b) (r:ℕ) (hr:r∈Ioc x X):
      ‖∑k∈Ioc a i,∑h∈Ioc x r,L k h‖≤M:=by
    let g (l j:ℕ):=conj (∑k∈Ioc a i,∑h∈Ioc x r,c k l h j)
    have pref (m:ℕ) (hm:m∈Ioc A B) (n:ℕ) (hn:n∈Ioc y Y):‖∑l∈Ioc A m,∑j∈Ioc y n,g l j‖≤E:=by
      dsimp only [g]
      simp_rw [←map_sum]
      rw [RCLike.norm_conj]
      simp_rw [sum_comm (s:=Ioc y n) (t:=Ioc a i)]
      rw [sum_comm (s:=Ioc A m) (t:=Ioc a i)]
      simp_rw [sum_comm (s:=Ioc y n) (t:=Ioc x r)]
      exact bound i hi m hm r hr n hn
    apply le_trans _ (F pp AB dA yY dy g e0 pref z)
    apply le_of_eq
    rw [←RCLike.norm_conj (∑l∈Ioc A B,∑j∈Ioc y Y,hurwitzMellinAreaWeight p z (j*l)*g l j)]
    congr 1
    simp only [g,L,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
    simp_rw [sum_comm (s:=Ioc x r) (t:=Ioc A B)]
    rw [sum_comm (s:=Ioc a i) (t:=Ioc A B)]
    simp_rw [sum_comm (s:=Ioc x r) (t:=Ioc y Y),sum_comm (s:=Ioc a i) (t:=Ioc y Y)]
  have eq:(∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*c k l h j)=
      ∑k∈Ioc a b,∑h∈Ioc x X,hurwitzMellinAreaWeight p w (h*k)*L k h:=by
    apply sum_congr rfl;intro k _
    rw [sum_comm]
    simp only [L,mul_sum,mul_assoc]
  rw [eq]
  apply (F pp ab da xX dx L m0 row w).trans_eq
  have pow:(p:ℝ)^(2*η)=(p:ℝ)^η*(p:ℝ)^η:=by rw [←rpow_add pr,two_mul]
  change W*M*((p:ℝ)^η/(sqrt U*hurwitzModularRadius p U^4))=_
  dsimp only [M,E,R]
  rw [pow,sqrt_mul bx.le,mul_pow (hurwitzModularRadius p U)]
  have su:=sqrt_pos.mpr bx;have sv:=sqrt_pos.mpr by'
  field_simp

end YoungWu
end

-- FullProfileMellin
section
open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace YoungWu

private theorem data (κ:ℕ) {z:ℂ} (zp:0<z.re) :
    MellinConvergent (hurwitzRadialIntegral κ) z ∧
    DifferentiableAt ℂ (mellin (hurwitzRadialIntegral κ)) z := by
  let b:=min (z.re/2) (1/4)
  let a:=z.re+1
  have bp:0<b:=lt_min (by linarith) (by norm_num)
  have bl:b<1/2:=(min_le_right ..).trans_lt (by norm_num)
  have bz:b<z.re:=(min_le_left ..).trans_lt (by linarith)
  have za:z.re<a:=by dsimp [a];linarith
  obtain ⟨C,_,high⟩:=hurwitz_radial_far_derivative κ a
  obtain ⟨D,_,low⟩:=hurwitz_radial_positive_envelope κ bp bl
  obtain ⟨_,_,smooth⟩:=hurwitz_radial_near_derivative κ (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have localI : LocallyIntegrableOn (hurwitzRadialIntegral κ) (Ioi (0:ℝ)) := (continuousOn_of_forall_continuousAt (s:=Ioi (0:ℝ)) (fun y (h:0<y)=>(smooth h).1.continuousAt)).locallyIntegrableOn measurableSet_Ioi
  have hi : hurwitzRadialIntegral κ=O[atTop] (fun y:ℝ=>y^(-a)):=by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hy) _)] using (high hy).2.1
  have lo : hurwitzRadialIntegral κ=O[𝓝[>] 0] (fun y:ℝ=>y^(-b)):=by
    apply IsBigO.of_bound D
    filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hy.le _)] using (low hy).1
  exact ⟨mellinConvergent_of_isBigO_rpow localI hi za lo bz,
    (mellin_hasDerivAt_of_isBigO_rpow localI hi za lo bz).2.differentiableAt⟩

theorem hurwitz_full_positive_radial_mellin (κ:ℕ) {z:ℂ} (zp:0<z.re) :
    HasMellin (hurwitzRadialIntegral κ) z (hurwitzRadialKernel κ 1 z) := by
  let U:Set ℂ:={u|0<u.re}
  let F:=mellin (hurwitzRadialIntegral κ)
  let G:=hurwitzRadialKernel κ 1
  have op:IsOpen U:=isOpen_lt continuous_const continuous_re
  have hf:AnalyticOnNhd ℂ F U:=by
    apply DifferentiableOn.analyticOnNhd _ op
    intro u h;exact (data κ h).2.differentiableWithinAt
  have hg:AnalyticOnNhd ℂ G U:=by
    intro u (up:0<u.re)
    have nz:u≠0:=by intro e;simp [e] at up
    apply (((hurwitz_radial_numerator_analytic (κ:=κ) one_pos (by linarith : -(1/2)<u.re)).div
      (analyticAt_id.pow 2) (pow_ne_zero _ nz))).congr
    filter_upwards [eventually_ne_nhds nz] with v ne using (hurwitz_radial_kernel_regular ne)
  have eq:F=ᶠ[𝓝 (1/4:ℂ)] G:=by
    have r:ContinuousAt Complex.re (1/4:ℂ):=continuous_re.continuousAt
    filter_upwards [r.eventually (lt_mem_nhds (by norm_num : 0<(1/4:ℂ).re)),
      r.eventually (gt_mem_nhds (by norm_num : (1/4:ℂ).re<1/2))] with u h k using (hurwitz_positive_radial_mellin κ h k).2
  exact ⟨(data κ zp).1,hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1/4:ℂ)∈U by change 0<(1/4:ℂ).re;norm_num) eq zp⟩

theorem hurwitz_full_signed_profile_mellin (s:Bool) {z:ℂ} (zp:1/2<z.re) :
    HasMellin (hurwitzNormalizedSignedProfile s) z (hurwitzProfileTransform s z) := by
  have parity (κ:ℕ) : HasMellin (hurwitzNormalizedParityProfile κ) z (hurwitzRadialKernel κ 1 (z-1/2)):=by
    let a:ℂ:= -(1/2)
    have e:=hurwitz_full_positive_radial_mellin κ (z:=z+a) (by dsimp [a];norm_num;linarith)
    have cp {y:ℝ} (yp:0<y) : (y:ℂ)^a=(Real.sqrt y:ℂ)⁻¹ := by
      dsimp only [a];rw [Complex.cpow_neg];congr 1
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow yp.le];norm_num
    have eq {y:ℝ} (yp:0<y) : hurwitzNormalizedParityProfile κ y=(y:ℂ)^a • hurwitzRadialIntegral κ y := by
      rw [cp yp,smul_eq_mul,hurwitzNormalizedParityProfile,div_eq_mul_inv,mul_comm]
    have c:=MellinConvergent.cpow_smul (f:=hurwitzRadialIntegral κ) (s:=z) (a:=a) |>.2 e.1
    constructor
    · apply IntegrableOn.congr_fun c _ measurableSet_Ioi
      intro y hy;dsimp only;rw [eq hy]
    · have m:=mellin_cpow_smul (hurwitzRadialIntegral κ) z a
      rw [←show z+a=z-1/2 by rfl,←e.2,←m]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy;dsimp only;rw [eq hy]
  let k:ℂ:=if s then -1 else 1
  have b:=hasMellin_const_smul (parity 1).1 k
  have h:=hasMellin_add (parity 0).1 b.1
  refine ⟨h.1.div_const 2,?_⟩
  change mellin (fun x=>(hurwitzNormalizedParityProfile 0 x+k • hurwitzNormalizedParityProfile 1 x)/2) z=_
  rw [mellin_div_const,h.2,b.2,(parity 0).2,(parity 1).2];rfl

end YoungWu
end

-- HeckeZeroFrequency
section
open Real Finset MeasureTheory Set
open scoped Topology Classical
namespace YoungWu

private theorem totient_bound {N:ℕ} (np:0<N) {t:ℝ} (ht:t∈Set.Ioc 0 (N:ℝ)):
    |hurwitzTotientDiscrepancy t|≤3+log (N:ℝ):=by
  have n1:(1:ℝ)≤N:=by exact_mod_cast np
  by_cases one:1≤t
  · exact (hurwitz_totient_large one).trans (by linarith only [log_le_log ht.1 ht.2])
  · rw [hurwitz_totient_small (lt_of_not_ge one),abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤6/π^2),abs_of_nonneg ht.1.le]
    have c:6/π^2≤1:=(div_le_one (by positivity)).mpr (by nlinarith only [Real.pi_gt_three])
    nlinarith only [mul_le_mul c (lt_of_not_ge one).le ht.1.le zero_le_one,log_nonneg n1]

theorem hurwitz_hecke_zero_profile (N:ℕ) (np:0<N) (f:ℝ→ℂ) (smooth:ContDiff ℝ 1 f) :
    ‖hurwitzCenteredLayerPrefix f N‖ ≤ (3+log (N:ℝ))*(‖f N‖+
      ∫y in Set.Ioc (0:ℝ) N,‖deriv f y‖):=by
  let J:=Set.Ioc (0:ℝ) N
  let V:=fun t:ℝ=>(t:ℂ)*deriv f t
  let D:=fun t:ℝ=>(hurwitzTotientDiscrepancy t:ℂ)*deriv f t
  let A:=3+log (N:ℝ)
  have n1:(1:ℝ)≤N:=by exact_mod_cast np
  have a0:0≤A:=by dsimp only [A];linarith [log_nonneg n1]
  have dc:Continuous (deriv f):=smooth.continuous_deriv (by norm_num)
  have ci {g:ℝ→ℂ} (h:Continuous g):IntegrableOn g J:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mp (h.intervalIntegrable ..)
  have vi:IntegrableOn V J:=ci (Complex.continuous_ofReal.mul dc)
  have df:=smooth.differentiable (by norm_num)
  have fi:=ci smooth.continuous
  have diBound : ∀ᵐ y ∂volume.restrict J, ‖D y‖≤A*‖deriv f y‖:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y yy
    dsimp only [D]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (totient_bound np yy) (norm_nonneg _)
  have major := (ci dc).norm.const_mul A
  have di:IntegrableOn D J:=major.mono'
    ((Complex.continuous_ofReal.measurable.comp hurwitz_totient_discrepancy_measurable).aestronglyMeasurable.mul dc.aestronglyMeasurable) diBound
  let F := fun y:ℝ=>(y:ℂ)*f y
  have der (y:ℝ):HasDerivAt F (f y+V y) y:=by
    have cast:HasDerivAt (fun z:ℝ=>(z:ℂ)) 1 y:=by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=y))
    simpa only [F,V,one_mul,Pi.mul_apply] using! cast.fun_mul (df y).hasDerivAt
  have ftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg N)
      (Complex.continuous_ofReal.mul smooth.continuous).continuousOn (fun y _=>der y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).mpr (fi.add vi))
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)] at ftc
  have prim:(∫y in J,f y)+(∫y in J,V y)=(N:ℂ)*f N:=by
    rw [←integral_add fi vi]
    simpa [F,Pi.add_apply,J] using ftc
  rw [hurwitz_centered_layer_abel f np (fun y _=>df y) vi di prim]
  have small:‖∫y in J,D y‖≤A*∫y in J,‖deriv f y‖:=
    (norm_integral_le_integral_norm _).trans ((integral_mono_ae di.norm major diBound).trans_eq (integral_const_mul ..))
  have h:‖f N*(hurwitzTotientDiscrepancy N:ℂ)‖≤A*‖f N‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm A]
    exact mul_le_mul_of_nonneg_left (totient_bound np ⟨Nat.cast_pos.mpr np,le_rfl⟩) (norm_nonneg _)
  exact (norm_sub_le ..).trans ((add_le_add h small).trans_eq (mul_add ..).symm)

end YoungWu
end

-- HeckeZeroRescaled
section
open Real Finset MeasureTheory Set
open scoped Topology Classical
namespace YoungWu

theorem hurwitz_hecke_zero_rescaled (p N:ℕ) (pp:0<p) (np:0<N) (f:ℝ→ℂ) (smooth:ContDiff ℝ 1 f):
    ‖(∑q∈Finset.Icc 1 N,f (q/(p:ℝ))*((q.totient:ℂ)/q))/(p:ℂ)-
      ((6/π^2:ℝ):ℂ)*(∫y in Set.Ioc (0:ℝ) (N/(p:ℝ)), f y)‖
    ≤((3+log (N:ℝ))/(p:ℝ))*(‖f (N/(p:ℝ))‖+∫y in Set.Ioc (0:ℝ) (N/(p:ℝ)),‖deriv f y‖):=by
  let P:ℝ:=p
  have pos:0<P:=Nat.cast_pos.mpr pp
  let g:=fun y:ℝ=>f (y/P)
  have gs:ContDiff ℝ 1 g:=smooth.comp (contDiff_id.div_const P)
  have ig:(∫y in Set.Ioc (0:ℝ) N,g y)=(P:ℂ)*(∫y in Set.Ioc (0:ℝ) (N/P),f y):=by
    have h:=intervalIntegral.integral_comp_div (a:=0) (b:=(N:ℝ)) f pos.ne'
    rw [zero_div,intervalIntegral.integral_of_le (Nat.cast_nonneg N),
      intervalIntegral.integral_of_le (div_nonneg (Nat.cast_nonneg N) pos.le)] at h
    simpa only [Complex.real_smul] using h
  have d (y:ℝ):deriv g y=P⁻¹ • deriv f (y/P):=by
    have a:=((smooth.differentiable (by norm_num) (y/P)).hasDerivAt).scomp y ((hasDerivAt_id y).div_const P)
    simpa only [g,Function.comp_def,one_div,id_eq] using a.deriv
  have idg:(∫y in Set.Ioc (0:ℝ) N,‖deriv g y‖)=(∫y in Set.Ioc (0:ℝ) (N/P),‖deriv f y‖):=by
    simp_rw [d,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le)]
    rw [MeasureTheory.integral_const_mul]
    have h:=intervalIntegral.integral_comp_div (a:=0) (b:=(N:ℝ)) (fun y=>‖deriv f y‖) pos.ne'
    rw [zero_div,intervalIntegral.integral_of_le (Nat.cast_nonneg N),
      intervalIntegral.integral_of_le (div_nonneg (Nat.cast_nonneg N) pos.le)] at h
    rw [h,smul_eq_mul,inv_mul_cancel_left₀ pos.ne']
  have h:=hurwitz_hecke_zero_profile N np g gs
  rw [idg] at h
  let Z:=∑q∈Finset.Icc 1 N,f (q/P)*((q.totient:ℂ)/q)
  let H:=((6/π^2:ℝ):ℂ)*(∫y in Set.Ioc (0:ℝ) (N/P),f y)
  have eq:Z/(P:ℂ)-H=hurwitzCenteredLayerPrefix g N/(P:ℂ):=by
    unfold hurwitzCenteredLayerPrefix
    rw [ig]
    dsimp only [Z,H,g];field_simp [Complex.ofReal_ne_zero.mpr pos.ne']
  change ‖Z/(P:ℂ)-H‖≤_
  rw [eq,norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le]
  exact (div_le_div_of_nonneg_right h pos.le).trans_eq (by dsimp only [P,g];ring)
end YoungWu
end

-- HeckeZeroShell
section
open Real Finset MeasureTheory
open scoped Topology Classical
namespace YoungWu

theorem hurwitz_hecke_zero_shell (p N:ℕ) (pp:0<p) (pn:p≤N) (f h:ℝ→ℂ)
    (smooth:ContDiff ℝ 1 f) (chart:∀d:ℝ,0<d→ h d=(d:ℂ)*f d):
    let A:ℝ:=(p:ℝ)^2/((p:ℝ)+1)^2
    let Z:=∑q∈(Finset.Icc 1 N).erase p,h (q/(p:ℝ))*((q.totient:ℂ)/(q:ℂ)^2)
    let H:=((6/π^2:ℝ):ℂ)*(∫d in Set.Ioc (0:ℝ) (N/(p:ℝ)),f d)
    ‖(A:ℂ)*Z-H‖ ≤ ((3+log (N:ℝ))/(p:ℝ))*(‖f (N/(p:ℝ))‖+∫y in Set.Ioc (0:ℝ) (N/(p:ℝ)),‖deriv f y‖)
      + ‖f 1‖/p + (1-A)*‖H‖:=by
  intro A Z H
  let S:=Finset.Icc 1 N
  let g (q:ℕ):=f (q/(p:ℝ))*((q.totient:ℂ)/q)/(p:ℂ)
  let E:=((3+log (N:ℝ))/(p:ℝ))*(‖f (N/(p:ℝ))‖+∫y in Set.Ioc (0:ℝ) (N/(p:ℝ)),‖deriv f y‖)
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have pc:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr pp.ne'
  have a0:0≤A:=by dsimp [A];positivity
  have a1:A≤1:=by
    dsimp only [A];apply (div_le_one (by positivity)).mpr;nlinarith
  have total:‖(∑q∈S,g q)-H‖≤E:=by
    dsimp only [g];rw [←sum_div];exact hurwitz_hecke_zero_rescaled p N pp (pp.trans_le pn) f smooth
  have zp:p∈S:=mem_Icc.mpr ⟨pp,pn⟩
  have id:Z+g p=∑q∈S,g q:=by
    rw [←sum_erase_add _ _ zp];apply congrArg (·+g p);apply sum_congr rfl
    intro q hq
    have qp:0<q:=(mem_Icc.mp (mem_of_mem_erase hq)).1
    rw [chart _ (div_pos (Nat.cast_pos.mpr qp) pr)]
    dsimp only [g];push_cast;field_simp [pc,Nat.cast_ne_zero.mpr qp.ne']
  have term:‖g p‖≤‖f 1‖/p:=by
    dsimp only [g];rw [div_self pr.ne',norm_div,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ pr.le
    exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one pr).mpr (by exact_mod_cast Nat.totient_le p))
  have z:‖Z-H‖≤E+‖f 1‖/p:=by
    rw [←id] at total
    rw [show Z-H=(Z+g p-H)-g p by abel]
    exact (norm_sub_le ..).trans (add_le_add total term)
  have er:‖((A:ℂ)-1)*H‖=(1-A)*‖H‖:=by
    rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr a1)]
    ring
  rw [show (A:ℂ)*Z-H=(A:ℂ)*(Z-H)+((A:ℂ)-1)*H by ring]
  apply (norm_add_le ..).trans
  rw [er,norm_mul,Complex.norm_real,Real.norm_of_nonneg a0]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) a1).trans z) le_rfl
end YoungWu
end

-- HeckeZeroHaarGrid
section
open Real Finset MeasureTheory
open scoped Interval Classical
namespace YoungWu

noncomputable def hurwitzBilinearGrid (p K L:ℕ) (F:ℝ→ℝ→ℝ→ℂ) (d:ℝ):ℂ:=
  ((p:ℝ)^2)⁻¹ • (∑b∈Ioc (-(K:ℤ)) (K:ℤ),∑c∈Ioc (-(L:ℤ)) (L:ℤ),F d (b/p) (c/p))
noncomputable def hurwitzBilinearSlice (p K L:ℕ) (F:ℝ→ℝ→ℝ→ℂ) (d:ℝ):ℂ:=
  ∫b in -(K:ℝ)/p..(K:ℝ)/p,∫c in -(L:ℝ)/p..(L:ℝ)/p,F d b c

theorem hurwitz_square_zero_haar_grid (p N K L:ℕ) (pp:0<p) (pn:p≤N) (kp:0<K) (lp:0<L)
    (F:ℝ→ℝ→ℝ→ℂ) (f:ℝ→ℂ) (smooth:ContDiff ℝ 1 f)
    (eqn:∀d:ℝ,0<d→hurwitzBilinearGrid p K L F d=(d:ℂ)*f d)
    {a b D:ℝ} (ap:0<a) (ab:a≤b) (d0:0≤D)
    (outside:∀d:ℝ,d∉Set.Ioc a b→∀x y,F d x y=0)
    (lip:∀d∈Set.Ioc a b,∀x∈Set.Icc (1:ℝ) 2,∀y∈Set.Icc (1:ℝ) 2,∀u∈Set.Icc (1:ℝ) 2,∀v∈Set.Icc (1:ℝ) 2,
      ‖F d ((2*x-3)*K/p) ((2*y-3)*L/p)-F d ((2*u-3)*K/p) ((2*v-3)*L/p)‖≤D*(|x-u|+|y-v|))
    (hi:IntegrableOn (fun d:ℝ=>d⁻¹ • hurwitzBilinearSlice p K L F d) (Set.Ioc 0 (N/(p:ℝ)))):
    let A:ℝ:=(p:ℝ)^2/((p:ℝ)+1)^2
    let Z:=∑q∈(Finset.Icc 1 N).erase p,hurwitzBilinearGrid p K L F (q/(p:ℝ))*((q.totient:ℂ)/(q:ℂ)^2)
    let J:=Set.Ioc (0:ℝ) (N/(p:ℝ))
    let C:ℝ:=6/π^2
    let E:ℝ:=(4*(K:ℝ)*L/p^2)*(D/(2*L)+D/(2*K))
    ‖(A:ℂ)*Z-(C:ℂ)*(∫d in J,d⁻¹ • hurwitzBilinearSlice p K L F d)‖ ≤
      ((3+log (N:ℝ))/(p:ℝ))*(‖f (N/(p:ℝ))‖+∫d in J,‖deriv f d‖) + ‖f 1‖/p+
      (1-A)*‖(C:ℂ)*(∫d in J,f d)‖ + C*(b-a)/a*E:=by
  intro A Z J C E
  have ppos:(0:ℝ)<p:=by exact_mod_cast pp
  have c0:0≤C:=by dsimp only [C];positivity
  have e0:0≤E:=by dsimp only [E];positivity
  let G:=hurwitzBilinearSlice p K L F
  let g:=fun d:ℝ=>d⁻¹ • G d
  have h:‖(A:ℂ)*Z-(C:ℂ)*(∫d in J,f d)‖≤_:=hurwitz_hecke_zero_shell p N pp pn f _ smooth eqn
  have fi:IntegrableOn f J:=(smooth.continuous.continuousOn.integrableOn_compact (K:=Set.Icc (0:ℝ) (N/(p:ℝ))) isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have diff (d:ℝ) (hd:d∈J): ‖f d-g d‖≤(Set.Ioc a b).indicator (fun _:ℝ=>E/a) d:=by
    have dp:0<d:=hd.1
    have val:f d=d⁻¹ • hurwitzBilinearGrid p K L F d:=by
      rw [eqn d dp,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr dp.ne')]
    rw [val,show g d=d⁻¹ • G d from rfl,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le)]
    by_cases dz:d∈Set.Ioc a b
    · rw [Set.indicator_of_mem dz,div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ ap dz.1.le) (hurwitz_det_square_riemann p K L pp kp lp (F d) d0 (lip d dz)) (norm_nonneg _) (inv_nonneg.mpr ap.le)
    · rw [Set.indicator_of_notMem dz]
      simp [hurwitzBilinearGrid,G,hurwitzBilinearSlice,outside d dz]
  have cont:‖(∫d in J,f d)-(∫d in J,g d)‖≤(b-a)*(E/a):=by
    rw [←integral_sub fi hi]
    let w:ℝ→ℝ:=(Set.Ioc a b).indicator (fun _=>E/a)
    have wi:Integrable w:= (integrableOn_const (measure_Ioc_lt_top (μ:=(volume:Measure ℝ))).ne).integrable_indicator measurableSet_Ioc
    have wn (d:ℝ):0≤w d:=Set.indicator_nonneg (fun _ _=>div_nonneg e0 ap.le) _
    calc
      _≤∫d in J,w d:=norm_integral_le_of_norm_le wi.integrableOn ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall diff))
      _≤∫d,w d:=setIntegral_le_integral wi (Filter.Eventually.of_forall wn)
      _=_:=by rw [show w=(Set.Ioc a b).indicator (fun _:ℝ=>E/a) from rfl,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le ab,smul_eq_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((C:ℂ)*(∫d in J,f d)) _).trans
  apply add_le_add h
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg c0]
  exact (mul_le_mul_of_nonneg_left cont c0).trans_eq (by ring)

end YoungWu
end

-- ReciprocityGainWindow
section
open Real Finset
open scoped ComplexConjugate
namespace YoungWu

open private mellin_envelope from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass
open private inverse_root_step radial_log_derivative from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part024PrimitiveCrossMass

private theorem parity_window (κ : ℕ) : ∃ E : ℝ,0<E ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B →
    let f := fun i => hurwitzMellinParityWeight κ p (i,k)
    let Z := E*(1+log (p:ℝ))/sqrt ((H:ℝ)*k)
    ‖f B‖≤ Z ∧ ∀ i∈Ioc H (B-1),‖f (i+1)-f i‖≤Z/H := by
  obtain ⟨A,ap,F⟩ := mellin_envelope κ (J:=0) le_rfl
  obtain ⟨D,dp,G⟩ := radial_log_derivative κ
  refine ⟨2*A+D+1,by positivity,?_⟩
  intro p k H B pn kn hn hb f Z
  let U := hurwitzRadialIntegral κ
  let Q := (H:ℝ)*k
  let b := sqrt Q
  let L := 1+max 0 (log ((p:ℝ)/Q))
  have hr := Nat.cast_pos (α:=ℝ).mpr hn
  have kr := Nat.cast_pos (α:=ℝ).mpr kn
  have pr := Nat.cast_pos (α:=ℝ).mpr pn
  have qp : 0<Q := mul_pos hr kr
  have bp : 0<b := sqrt_pos.mpr qp
  have sq : b^2=Q := sq_sqrt qp.le
  have l1 : 1≤L := by dsimp only [L];linarith [le_max_left (0:ℝ) (log ((p:ℝ)/Q))]
  let q (i : ℕ) := (i:ℝ)*k
  let y (i) := q i/p
  let r (i) := sqrt (q i)
  have qm {i : ℕ} (hi : H ≤ i) : Q≤q i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) kr.le
  have ac {i : ℕ} (hi : H ≤ i) : ‖U (y i)‖≤A*L := by
    have qi := qp.trans_le (qm hi)
    have a := F (div_pos qi pr)
    rw [rpow_zero,min_self,mul_one,inv_div] at a
    apply a.trans
    dsimp only [L]
    gcongr
    exact qm hi
  have val (i) : hurwitzMellinParityWeight κ p (i,k)=U (y i)/(r i:ℂ) := by
    simp only [hurwitzMellinParityWeight,hurwitzRayArea,Nat.cast_mul,U,r,y,q]
  have endb : ‖hurwitzMellinParityWeight κ p (B,k)‖≤A*L/b := by
    rw [val,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) (ac hb) bp (sqrt_le_sqrt (qm hb))
  have step (i : ℕ) (hi : i∈Ioc H (B-1)) :
      ‖hurwitzMellinParityWeight κ p (i+1,k)-hurwitzMellinParityWeight κ p (i,k)‖≤(D+A*L)/(H*b) := by
    have h := (mem_Ioc.mp hi).1.le
    have qi := qp.trans_le (qm h)
    have yr := div_pos qi pr
    have di : y (i+1)-y i=(k:ℝ)/p := by dsimp only [y,q];push_cast;ring
    have yl : y i≤y (i+1) := by linarith [div_pos kr pr]
    have yb : Q/p≤y i := div_le_div_of_nonneg_right (qm h) pr.le
    have yp : 0<Q/(p:ℝ) := div_pos qp pr
    have gd (w : ℝ) (hw : w∈Set.Icc (y i) (y (i+1))) := G (yr.trans_le hw.1)
    have sl : ‖U (y (i+1))-U (y i)‖≤D/H := by
      have a := norm_image_sub_le_of_norm_deriv_le_segment' (f:=U) (a:=y i) (b:=y (i+1))
        (fun w hw => (gd w hw).1.hasDerivAt.hasDerivWithinAt) (C:=D/(Q/p)) (fun w hw => ?_)
        (y (i+1)) ⟨yl,le_rfl⟩
      · rw [di] at a
        exact a.trans_eq (by dsimp only [Q];field_simp)
      · have wl := yb.trans hw.1
        have wp := yp.trans_le wl
        have eq := (gd w ⟨hw.1,hw.2.le⟩).2
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp] at eq
        apply (le_div_iff₀ yp).mpr
        exact (mul_le_mul_of_nonneg_left wl (norm_nonneg _)).trans ((mul_comm ..).le.trans eq)
    have br : b≤r i := sqrt_le_sqrt (qm h)
    have rt : r i≤r (i+1) := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) kr.le)
    have iq : (r (i+1))^2-(r i)^2=k := by dsimp [r,q];rw [sq_sqrt (by positivity),sq_sqrt (by positivity)];push_cast;ring
    have inv := inverse_root_step bp br rt kr.le iq
    have idem : (k:ℝ)/(b*b^2)=(H*b)⁻¹ := by rw [sq];dsimp only [Q];field_simp
    rw [idem] at inv
    rw [val,val]
    have alg : U (y (i+1))/(r (i+1):ℂ)-U (y i)/(r i:ℂ)=
        (U (y (i+1))-U (y i))/(r (i+1):ℂ)+U (y i)*(((r (i+1))⁻¹-(r i)⁻¹:ℝ):ℂ) := by
      push_cast;ring
    rw [alg]
    apply (norm_add_le ..).trans
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (div_le_div₀ (by positivity) sl bp (br.trans rt))
      (mul_le_mul (ac h) inv (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pn
  have q1 : 1≤Q := by dsimp only [Q];exact_mod_cast (show 1≤H*k from Nat.mul_pos hn kn)
  have l : L≤1+log (p:ℝ) := by
    dsimp only [L];apply add_le_add le_rfl
    exact max_le (log_nonneg p1) (log_le_log (div_pos pr qp) (div_le_self pr.le q1))
  have a : A*L≤(2*A+D+1)*(1+log (p:ℝ)) := by
    exact mul_le_mul (by linarith) l (by linarith) (by positivity)
  refine ⟨endb.trans (div_le_div_of_nonneg_right a bp.le),fun i hi=>?_⟩
  apply (step i hi).trans
  have d : D+A*L≤(2*A+D+1)*(1+log (p:ℝ)) := by
    have h:=mul_le_mul_of_nonneg_left l ap
    nlinarith [mul_nonneg dp (log_nonneg p1),log_nonneg p1]
  exact (div_le_div_of_nonneg_right d (mul_pos hr bp).le).trans_eq (by dsimp only [Z,b,Q];ring)

private theorem signed_window : ∃ E : ℝ,0<E ∧ ∀ {p k H B : ℕ},0<p → 0<k → 0<H → H≤B → ∀ s : Bool,
    let f := fun i => hurwitzMellinAreaWeight p s (i*k)
    let Z := E*(1+log (p:ℝ))/sqrt ((H:ℝ)*k)
    ‖f B‖≤ Z ∧ ∀ i∈Ioc H (B-1),‖f (i+1)-f i‖≤Z/H := by
  obtain ⟨A,ap,F⟩ := parity_window 0
  obtain ⟨D,dp,G⟩ := parity_window 1
  refine ⟨(A+D)/2,by positivity,?_⟩
  intro p k H B pp kp hp hb s f Z
  obtain ⟨f1,f2⟩:=F pp kp hp hb
  obtain ⟨g1,g2⟩:=G pp kp hp hb
  let x (i : ℕ) := hurwitzMellinParityWeight 0 p (i,k)
  let y (i : ℕ) := hurwitzMellinParityWeight 1 p (i,k)
  have e (i : ℕ) : f i=(if s then (x i-y i)/2 else (x i+y i)/2) := rfl
  have w (a b : ℂ) : ‖if s then (a-b)/2 else (a+b)/2‖≤(‖a‖+‖b‖)/2 := by
    cases s
    · simp only [Bool.false_eq_true,ite_false,norm_div,Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)
    · simp only [ite_true,norm_div,Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_sub_le ..) (by norm_num)
  constructor
  · rw [e]
    exact (w ..).trans ((div_le_div_of_nonneg_right (add_le_add f1 g1) (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [Z];ring))
  · intro i hi
    have d : f (i+1)-f i =
        if s then (x (i+1)-x i-(y (i+1)-y i))/2 else (x (i+1)-x i+(y (i+1)-y i))/2 := by
      rw [e,e];split_ifs <;> ring
    rw [d]
    exact (w ..).trans ((div_le_div_of_nonneg_right (add_le_add (f2 i hi) (g2 i hi))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [Z];ring))

noncomputable def hurwitzReciprocityGainWindow (p d K : ℕ) (s : Bool) (h k : ℕ) : ℂ :=
  if K<k then hurwitzMellinAreaWeight p s (d^2*(h*k)) else 0

theorem hurwitz_reciprocity_gain_window : ∃ C : ℝ,0<C ∧ ∀ {p d K M H B : ℕ},0<p → 0<d → 0<H → H≤B →
    ∀ s : Bool, HurwitzReciprocityGainLipschitz H B M (hurwitzReciprocityGainWindow p d K s)
      (C*(1+log (p:ℝ))/sqrt ((H:ℝ)*((d^2*(K+1):ℕ):ℝ))) := by
  obtain ⟨C,cp,win⟩:=signed_window
  refine ⟨C,cp,fun {p d K M H B} pp dp hp hb s=>?_⟩
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  let Z:=C*(1+log (p:ℝ))/sqrt ((H:ℝ)*((d^2*(K+1):ℕ):ℝ))
  have zp : 0<Z := by dsimp only [Z];positivity [log_nonneg p1]
  have bound (k : ℕ) (hk : K<k) :
      C*(1+log (p:ℝ))/sqrt ((H:ℝ)*((d^2*k:ℕ):ℝ))≤Z := by
    dsimp only [Z]
    exact div_le_div_of_nonneg_left (by positivity [log_nonneg p1]) (by positivity)
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hk)) (by positivity)))
  have eq (h k : ℕ) (hk : K<k) : hurwitzReciprocityGainWindow p d K s h k =
      hurwitzMellinAreaWeight p s (h*(d^2*k)) := by
    simp only [hurwitzReciprocityGainWindow,hk,ite_true];congr 1;ring
  refine ⟨zp,fun k hk=>?_,fun i hi k hk=>?_⟩
  · by_cases kk : K<k
    · rw [eq _ _ kk]
      exact (win pp (Nat.mul_pos (pow_pos dp 2) (Nat.zero_lt_of_lt kk)) hp hb s).1.trans (bound k kk)
    · simp only [hurwitzReciprocityGainWindow,kk,ite_false,norm_zero];exact zp.le
  · by_cases kk : K<k
    · rw [eq _ _ kk,eq _ _ kk]
      exact ((win pp (Nat.mul_pos (pow_pos dp 2) (Nat.zero_lt_of_lt kk)) hp hb s).2 i hi).trans
        (div_le_div_of_nonneg_right (bound k kk) (by positivity))
    · simp only [hurwitzReciprocityGainWindow,kk,ite_false,sub_zero,norm_zero]
      exact div_nonneg zp.le (by positivity)

theorem HurwitzReciprocityGainLipschitz.conj {A B M : ℕ} {F : ℕ→ℕ→ℂ} {T : ℝ}
    (f : HurwitzReciprocityGainLipschitz A B M F T) :
    HurwitzReciprocityGainLipschitz A B M (fun h k=>conj (F h k)) T := by
  refine ⟨f.positive,fun k hk=>?_,fun i hi k hk=>?_⟩
  · rw [RCLike.norm_conj];exact f.final k hk
  · rw [←map_sub,RCLike.norm_conj];exact f.step i hi k hk

end YoungWu
end

-- ReciprocityGainPrimitive
section
open Real Finset
namespace YoungWu

open private harmonic_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

theorem hurwitz_reciprocity_gain_harmonic {p M U : ℕ} (mp : M<p) (up : U<p)
    (F : ℕ→ℕ→ℂ) {C : ℝ} (cp : 0≤C)
    (bound : ∀ d∈Icc 1 M,∀ e∈Icc 1 U,(d:ℝ)*e*‖F d e‖≤C) :
    ‖∑ d∈Icc 1 M,∑ e∈Icc 1 U,(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*F d e‖≤
      C*(1+log (p:ℝ))^2 := by
  have mu (d : ℕ) : ‖(ArithmeticFunction.moebius d:ℂ)‖≤1 := by
    rw [Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  have harmonic (N : ℕ) (np : N<p) : (∑ d∈Icc 1 N,(d:ℝ)⁻¹)≤1+log p := by
    apply le_trans _ (harmonic_bound p)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl np.le) (fun i _ _=>by positivity)
  have p1 : 1≤(p:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt mp)
  calc
    _ ≤ ∑ d∈Icc 1 M,∑ e∈Icc 1 U,C*((d:ℝ)⁻¹*(e:ℝ)⁻¹) := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro d hd
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro e he
      have dp := Nat.cast_pos (α:=ℝ).mpr (show 0<d from (mem_Icc.mp hd).1)
      have ep := Nat.cast_pos (α:=ℝ).mpr (show 0<e from (mem_Icc.mp he).1)
      rw [norm_mul,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (mu d) (mu e) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).trans
      rw [←mul_inv,←div_eq_mul_inv,le_div_iff₀ (mul_pos dp ep),mul_comm]
      exact bound d hd e he
    _ = C*((∑ d∈Icc 1 M,(d:ℝ)⁻¹)*(∑ e∈Icc 1 U,(e:ℝ)⁻¹)) := by
      simp only [mul_sum,sum_mul];rw [sum_comm]
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (harmonic M mp) (harmonic U up)
        (sum_nonneg fun _ _=>by positivity) (by linarith [log_nonneg p1])) cp

end YoungWu
end

-- ReciprocityGainBlock
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

open private matrix_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform

private theorem short_root {d H K M : ℕ} (dp : 0<d) (dh : d≤H) (mk : M≤2*(K+1)) :
    sqrt ((H:ℝ)*M)≤2*sqrt (((H/d:ℕ):ℝ)*((d^2*(K/d+1):ℕ):ℝ)) := by
  have h:= (hurwitz_fkm_floor_bounds dp dh).2.1
  have kr:=Nat.mod_lt K dp
  have ke:=Nat.mod_add_div K d
  have k : K<d*(K/d+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have m : M≤2*(d*(K/d+1)) := mk.trans (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have b : H*M≤2^2*(H/d*(d^2*(K/d+1))) :=
    (Nat.mul_le_mul h m).trans_eq (by ring)
  exact_mod_cast b

set_option maxHeartbeats 800000 in

theorem hurwitz_reciprocity_gain_block {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],0<d → 0<e → d≤H → e≤V → e≤U →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ (a : (ZMod p)ˣ) (s t : Bool),
    ‖hurwitzFkmDivisorBlock a s t H B V E K M L U d e‖*(sqrt ((H:ℝ)*M)*sqrt ((V:ℝ)*U)) ≤
      C*(1+log (p:ℝ))^2*(p:ℝ)^ε*hurwitzReciprocityGainProfile p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e-V/e:ℕ):ℝ)*p := by
  obtain ⟨C,cp,win⟩:=hurwitz_reciprocity_gain_window
  obtain ⟨A,ap,box⟩:=hurwitz_reciprocity_gain_normalized ep
  refine ⟨36*C^2*A,by positivity,?_⟩
  intro p H B V E K M L U d e _ dp e0 dh ev eu hb bh bp ve xv xp mk ul mp up a s t
  have pp:=(Fact.out:p.Prime).pos
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have hd : H/d≤B/d:=Nat.div_le_div_right hb
  have vv : V/e≤E/e:=Nat.div_le_div_right ve
  obtain ⟨hp,_,hcap⟩:=hurwitz_fkm_floor_bounds dp dh
  obtain ⟨vp,_,vcap⟩:=hurwitz_fkm_floor_bounds e0 ev
  let F:=hurwitzReciprocityGainWindow p d (K/d) s
  let G:=fun v u=>conj (hurwitzReciprocityGainWindow p e (L/e) t v u)
  let J:=sqrt (((H/d:ℕ):ℝ)*((d^2*(K/d+1):ℕ):ℝ))
  let R:=sqrt (((V/e:ℕ):ℝ)*((e^2*(L/e+1):ℕ):ℝ))
  let W:=C*(1+log (p:ℝ))
  let Q:=hurwitzReciprocityGainProfile p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e-V/e:ℕ):ℝ)
  have jp : 0<J := by dsimp only [J];positivity
  have rp : 0<R := by dsimp only [R];positivity
  have qp : 0≤Q := by dsimp only [Q,hurwitzReciprocityGainProfile];positivity
  have left : HurwitzReciprocityGainLipschitz (H/d) (B/d) (M/d) F (W/J) := win pp dp hp hd s
  have right : HurwitzReciprocityGainLipschitz (V/e) (E/e) (U/e) G (W/R) := (win pp e0 vp vv t).conj
  let c:=fun h v k u=>hurwitzFkmKernel a k h u v
  have eq : hurwitzFkmDivisorBlock a s t H B V E K M L U d e =
      ∑ h∈Ioc (H/d) (B/d),∑ v∈Ioc (V/e) (E/e),∑ k∈Icc 1 (M/d),∑ u∈Icc 1 (U/e),
        F h k*G v u*c h v k u := by
    simp only [hurwitzFkmDivisorBlock,hurwitzFkmBox,sum_product]
    apply sum_congr rfl;intro h _;apply sum_congr rfl;intro v _
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro u _
    simp only [F,G,c,hurwitzFkmKernel,hurwitzFkmBoxCoefficient,hurwitzFkmFirstArea,hurwitzFkmSecondArea,
      hurwitzReciprocityGainWindow]
    by_cases km: K/d<k <;> by_cases lu:L/e<u <;> simp [km,lu,mul_comm]
  have b:=hurwitz_reciprocity_gain_product_abel hp (hcap B bh) vp (vcap E xv) F G c left right
    (show 0≤A*(p:ℝ)^ε*Q*p by positivity) (fun i hi j hj f g hf hg=>?_ )
  · rw [eq]
    apply (mul_le_mul b (mul_le_mul (short_root dp dh mk) (short_root e0 ev ul) (by positivity)
      (by positivity)) (by positivity) (by positivity [left.positive,right.positive])).trans_eq
    change _*(2*J*(2*R))=_
    dsimp only [Q,W];field_simp;ring
  · change ‖∑ h∈Ioc (H/d) i,∑ v∈Ioc (V/e) j,hurwitzOppositeMatrix a (M/d) (U/e) f g h v‖ ≤ _
    rw [matrix_sum]
    have b:=box p (M/d) (U/e) _ i _ j ((Nat.div_le_self ..).trans_lt mp) (Nat.div_pos eu e0)
      ((Nat.div_le_self ..).trans_lt up) (mem_Ioc.mp hi).1
      ((mem_Ioc.mp hi).2.trans_lt ((Nat.div_le_self ..).trans_lt bp)) (mem_Ioc.mp hj).1
      ((mem_Ioc.mp hj).2.trans_lt ((Nat.div_le_self ..).trans_lt xp)) a f g hf hg
    apply ((div_le_iff₀ pr).mp b).trans
    dsimp only [Q,hurwitzReciprocityGainProfile]
    have ii:=(mem_Ioc.mp hi).2
    have jj:=(mem_Ioc.mp hj).2
    gcongr

end YoungWu
end

-- ReciprocityGainVolume
section
open Finset Real
namespace YoungWu

theorem hurwitz_reciprocity_gain_volume {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],0<d → 0<e → d≤H → e≤V → d≤M → e≤U →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ {D δ : ℝ},1≤D → 0≤δ → (M:ℝ)*U≤D*V*(p:ℝ)^(-2*δ) → (d:ℝ)≤D*H*(p:ℝ)^(-(1/2:ℝ)-2*δ) →
    ∀ (a : (ZMod p)ˣ) (s t : Bool),
    (d:ℝ)*e*‖hurwitzFkmDivisorBlock a s t H B V E K M L U d e‖ ≤
      C*(1+log (p:ℝ))^2*D*(p:ℝ)^(-δ+ε) := by
  obtain ⟨C,cp,raw⟩:=hurwitz_reciprocity_gain_block ep
  refine ⟨5*C,by positivity,?_⟩
  intro p H B V E K M L U d e _ dp e0 dh ev dm eu hb bh bp ve xv xp mk ul mp up D δ c1 d0 first second a s t
  have pp:=(Fact.out:p.Prime).pos
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  have dr : 1≤(d:ℝ) := by exact_mod_cast dp
  have er : 1≤(e:ℝ) := by exact_mod_cast e0
  have pr:=zero_lt_one.trans_le p1
  let Q:=hurwitzReciprocityGainProfile p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e-V/e:ℕ):ℝ)
  let Z:=sqrt ((H:ℝ)*M)*sqrt ((V:ℝ)*U)
  have zp : 0<Z := by dsimp only [Z];positivity [dp.trans_le dh,e0.trans_le ev,dp.trans_le dm,e0.trans_le eu]
  let Lg:=C*(1+log (p:ℝ))^2
  have lg0 : 0≤Lg := by dsimp only [Lg];positivity
  have b:=raw p H B V E K M L U d e dp e0 dh ev eu hb bh bp ve xv xp mk ul mp up a s t
  have shape : ((d:ℝ)*e)*(Q*p)≤5*D*(p:ℝ)^(-δ)*Z := by
    apply hurwitz_reciprocity_gain_shape p1 dr er c1 d0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _ _ _ first second
    · exact_mod_cast ((Nat.mul_le_mul_right d (Nat.sub_le (B/d) (H/d))).trans (Nat.div_mul_le_self B d)).trans bh
    · exact_mod_cast Nat.div_mul_le_self M d
    · exact_mod_cast ((Nat.mul_le_mul_right e (Nat.sub_le (E/e) (V/e))).trans (Nat.div_mul_le_self E e)).trans xv
    · exact_mod_cast Nat.div_mul_le_self U e
  apply le_of_mul_le_mul_right _ zp
  rw [mul_assoc ((d:ℝ)*e)]
  apply (mul_le_mul_of_nonneg_left b (show 0≤(d:ℝ)*e by positivity)).trans
  calc
    _ = Lg*(p:ℝ)^ε*((d:ℝ)*e*(Q*p)) := by dsimp only [Lg,Q];ring
    _ ≤ Lg*(p:ℝ)^ε*(5*D*(p:ℝ)^(-δ)*Z) := mul_le_mul_of_nonneg_left shape (by positivity)
    _ = _ := by dsimp only [Lg];rw [rpow_add pr];ring

end YoungWu
end

-- ReciprocityGainThin
section
open Finset Real
namespace YoungWu
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

def HurwitzReciprocityGainRegion (p H B V E M U : ℕ) (D δ : ℝ) : Prop :=
    (M:ℝ)*B*U*E≤((p:ℝ)^(1-δ))^2 ∨
    (M:ℝ)*U≤D*V*(p:ℝ)^(-2*δ) ∧ (M:ℝ)*B*U*E≤(D*H*(p:ℝ)^(1/2-3*δ))^2

private theorem region_cutoff {p H B V E M U : ℕ} {D δ : ℝ} (p1 : 1≤(p:ℝ)) (hp : 0<H)
    (c1 : 1≤D) (reg : HurwitzReciprocityGainRegion p H B V E M U D δ) :
    ∃ W : ℝ,0<W ∧ (M:ℝ)*B*U*E≤(W*p)^2 ∧
      (W*(p:ℝ)^δ≤1 ∨ (M:ℝ)*U≤D*V*(p:ℝ)^(-2*δ) ∧ W*(p:ℝ)^δ=D*H*(p:ℝ)^(-(1/2:ℝ)-2*δ)) := by
  have p0:=zero_lt_one.trans_le p1
  have cp:=zero_lt_one.trans_le c1
  rcases reg with small|⟨first,second⟩
  · refine ⟨(p:ℝ)^(-δ),by positivity,small.trans_eq ?_,Or.inl ?_⟩
    · rw [←rpow_add_one p0.ne',show -δ+1=1-δ by ring]
    · rw [←rpow_add p0,neg_add_cancel,rpow_zero]
  · refine ⟨D*H*(p:ℝ)^(-(1/2:ℝ)-3*δ),by positivity,second.trans_eq ?_,Or.inr ⟨first,?_⟩⟩
    · rw [mul_assoc (D*H),←rpow_add_one p0.ne',show -(1/2:ℝ)-3*δ+1=1/2-3*δ by ring]
    · rw [mul_assoc (D*H),←rpow_add p0,show -(1/2:ℝ)-3*δ+δ=-(1/2:ℝ)-2*δ by ring]

theorem HurwitzReciprocityGainRegion.volume {p H B V E M U : ℕ} {D δ : ℝ}
    (reg : HurwitzReciprocityGainRegion p H B V E M U D δ) (p1 : 1≤(p:ℝ)) (hp : H≤p)
    (c1 : 1≤D) (d0 : 0≤δ) :
    (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤D*(p:ℝ)^(1-δ)*p := by
  have p0:=zero_lt_one.trans_le p1
  have cp:=zero_lt_one.trans_le c1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
  have id : (M:ℝ)*B*(U*E)=(M:ℝ)*B*U*E := by ring
  rw [id]
  rcases reg with small|⟨_,second⟩
  · apply small.trans
    exact pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_left (by positivity) c1).trans
      (le_mul_of_one_le_right (by positivity) p1)) 2
  · apply second.trans
    rw [mul_right_comm D (H:ℝ)]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by linarith)) cp.le)
      (Nat.cast_le.mpr hp) (by positivity) (by positivity)

theorem hurwitz_reciprocity_gain_thin {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],0<H → M≤H → U≤V →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ {D δ : ℝ},1≤D → 0≤δ → HurwitzReciprocityGainRegion p H B V E M U D δ →
    ∀ sg s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p sg) s t H B V E K M L U‖≤
      C*D*(p:ℝ)^(-δ+ε) := by
  have ht : 0<ε/2 := by linarith
  obtain ⟨A,ap,early⟩:=hurwitz_reciprocity_gain_volume ht
  obtain ⟨B',bp',late⟩:=hurwitz_fkm_divisor_block_tail ht
  obtain ⟨G,gp,logs⟩:=polylog_loss 4 ht
  refine ⟨(A+B')*G,by positivity,?_⟩
  intro p H B V E K M L U _ hp mh uv hb bl bp ve el eu mk ul mp up D δ c1 d0 reg sg s t
  have p1 : 1≤(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_le
  have p0:=zero_lt_one.trans_le p1
  have cp:=zero_lt_one.trans_le c1
  obtain ⟨W,wp,cap,choice⟩:=region_cutoff p1 hp c1 reg
  let X:=W*(p:ℝ)^δ
  have wx : W≤X := le_mul_of_one_le_right wp.le (one_le_rpow p1 d0)
  let F:=hurwitzFkmDivisorBlock (hurwitzFkmPhase p sg) s t H B V E K M L U
  let R:=1+log (p:ℝ)
  have r1 : 1≤R := by dsimp only [R];linarith [log_nonneg p1]
  let Z:=(A+B')*R^2*D*(p:ℝ)^(-δ+ε/2)
  have z0 : 0≤Z := by dsimp only [Z];positivity
  have point (d : ℕ) (hd : d∈Icc 1 M) (e : ℕ) (he : e∈Icc 1 U) : (d:ℝ)*e*‖F d e‖≤Z := by
    have dp : 0<d:=(mem_Icc.mp hd).1
    have e0 : 0<e:=(mem_Icc.mp he).1
    have dm := (mem_Icc.mp hd).2
    have ee := (mem_Icc.mp he).2
    have er : (1:ℝ)≤e := by exact_mod_cast e0
    have de : 0<(d:ℝ)*e := by positivity
    rcases lt_or_ge ((d:ℝ)*e) X with small|big
    · have dr : (1:ℝ)≤d := by exact_mod_cast dp
      obtain ⟨first,cut⟩:=choice.resolve_left (not_le.mpr ((one_le_mul_of_one_le_of_one_le dr er).trans_lt small))
      have dx : (d:ℝ)≤X := (le_mul_of_one_le_right (Nat.cast_nonneg _) er).trans small.le
      have g:=early p H B V E K M L U d e dp e0 (dm.trans mh) (ee.trans uv) dm ee hb bl bp ve el eu
        mk ul mp up c1 d0 first (dx.trans_eq cut) (hurwitzFkmPhase p sg) s t
      apply g.trans
      dsimp only [Z,R];gcongr;exact le_add_of_nonneg_right bp'
    · have g:=late p H B V E K M L U d e dp e0 (Nat.mul_le_mul mh uv) wp (wx.trans big) cap sg s t
      apply (mul_le_mul_of_nonneg_left g de.le).trans
      calc
        _ = B'*W*(p:ℝ)^(ε/2)/((d:ℝ)*e) := by field_simp
        _ ≤ B'*W*(p:ℝ)^(ε/2)/X := div_le_div_of_nonneg_left (by positivity) (wp.trans_le wx) big
        _ = B'*(p:ℝ)^(-δ+ε/2) := by
          dsimp only [X];rw [rpow_add p0,rpow_neg p0.le];field_simp
        _ ≤ Z := by
          dsimp only [Z]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (le_add_of_nonneg_left ap).trans ((le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ r1 : 1≤R^2)).trans (le_mul_of_one_le_right (by positivity) c1))
  rw [hurwitz_fkm_primitive_reduction _ _ _ _ _ _ _ _ _ _ _ mp up]
  apply (hurwitz_reciprocity_gain_harmonic mp up F z0 point).trans
  calc
    _ = (A+B')*D*(p:ℝ)^(-δ+ε/2)*R^4 := by dsimp only [Z,R];ring
    _ ≤ (A+B')*D*(p:ℝ)^(-δ+ε/2)*(G*(p:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left (logs p1) (by positivity)
    _ = _ := by rw [show -δ+ε=(-δ+ε/2)+ε/2 by ring,rpow_add p0 (-δ+ε/2)];ring

end YoungWu
end

-- OrbitFlexGlue
section
open Real MeasureTheory Set Filter Asymptotics Polynomial
open scoped FourierTransform Topology ContDiff
namespace YoungWu
open private kernel_moments from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair
open private line_inverse from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part030RadialMellinPair

noncomputable def hurwitzFlexGlue (c:ℝ) (P:ℝ[X]) (F:ℝ→ℂ) (z:ℝ×ℝ):ℂ:=
  (P.eval z.1⁻¹*expNegInvGlue z.1) • F (c*z.1⁻¹+z.2)

private noncomputable def glue_grad (c:ℝ) (P:ℝ[X]) (F:ℝ→ℂ) (z:ℝ×ℝ):(ℝ×ℝ) →L[ℝ] ℂ:=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    (hurwitzFlexGlue c (X^2*(P-derivative P)) F z-c • hurwitzFlexGlue c (X^2*P) (deriv F) z)+
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (hurwitzFlexGlue c P (deriv F) z)

set_option maxHeartbeats 900000 in
private theorem glue_deriv (c:ℝ) (P:ℝ[X]) (F:ℝ→ℂ)
    (hf:Differentiable ℝ F) (bf:∃B:ℝ,∀x,‖F x‖≤B) (z:ℝ×ℝ):
    HasFDerivAt (hurwitzFlexGlue c P F) (glue_grad c P F z) z:=by
  let r:=fun x:ℝ×ℝ=>P.eval x.1⁻¹*expNegInvGlue x.1
  let m:=fun x:ℝ×ℝ=>c*x.1⁻¹+x.2
  have hz:HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) z:=hasFDerivAt_fst
  have hs:HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z:=hasFDerivAt_snd
  have dr:=(expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P z.1).comp_hasFDerivAt z hz
  by_cases zero:z.1=0
  · obtain ⟨B,bd⟩:=bf
    have d:HasFDerivAt r (0:(ℝ×ℝ) →L[ℝ] ℝ) z:=by
      simpa only [zero,expNegInvGlue.zero,mul_zero,zero_smul] using! dr
    have oo:r =o[𝓝 z] (fun w=>w-z):=by
      have h:=d.isLittleO
      have rz:r z=0:=by simp [r,zero]
      simpa only [rz,zero_apply,sub_zero] using h
    have b:hurwitzFlexGlue c P F =O[𝓝 z] r:=by
      refine isBigO_iff.mpr ⟨B,Eventually.of_forall fun w=>?_⟩
      change ‖r w • F (m w)‖≤B*‖r w‖
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (bd _) (norm_nonneg _)
    have val:hurwitzFlexGlue c P F z=0:=by simp [hurwitzFlexGlue,zero]
    have grad:glue_grad c P F z=0:=by
      apply ContinuousLinearMap.ext;intro w;simp [glue_grad,hurwitzFlexGlue,zero]
    rw [hasFDerivAt_iff_isLittleO,grad,val]
    simpa only [zero_apply,sub_zero] using (b.trans_isLittleO oo)
  have dm:=(((hasDerivAt_inv zero).comp_hasFDerivAt z hz).const_smul c).add hs
  change HasFDerivAt m _ z at dm
  have df:=(hf (m z)).hasFDerivAt.comp z dm
  have result:=dr.smul df
  convert! result using 1
  apply ContinuousLinearMap.ext;intro w
  simp [glue_grad,hurwitzFlexGlue,m,smul_eq_mul,Complex.real_smul]
  ring

set_option maxHeartbeats 800000 in
theorem hurwitz_flex_glue_smooth (c:ℝ) (P:ℝ[X]) (F:ℝ→ℂ)
    (hf:ContDiff ℝ ∞ F) (bf:∀n:ℕ,∃B:ℝ,∀x,‖iteratedDeriv n F x‖≤B):
    ContDiff ℝ ∞ (hurwitzFlexGlue c P F):=by
  have all (n:ℕ) (p:ℝ[X]) (f:ℝ→ℂ) (h:ContDiff ℝ ∞ f)
      (b:∀m:ℕ,∃B:ℝ,∀x,‖iteratedDeriv m f x‖≤B):
      ContDiff ℝ (n:WithTop ℕ∞) (hurwitzFlexGlue c p f):=by
    induction n generalizing p f with
    | zero =>
      have der:=glue_deriv c p f (h.differentiable (by simp)) (by simpa using b 0)
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x=>(der x).continuousAt)
    | succ n ih =>
      have der:=glue_deriv c p f (h.differentiable (by simp)) (by simpa using b 0)
      rw [show ((n+1:ℕ):WithTop ℕ∞)=(n:WithTop ℕ∞)+1 from rfl]
      refine contDiff_succ_iff_fderiv.mpr ⟨fun z=>(der z).differentiableAt,by simp,?_⟩
      rw [show fderiv ℝ (hurwitzFlexGlue c p f)=glue_grad c p f from funext fun z=>(der z).fderiv]
      have dh:ContDiff ℝ ∞ (deriv f):=(contDiff_infty_iff_deriv.mp h).2
      have db (m:ℕ):∃B:ℝ,∀x,‖iteratedDeriv m (deriv f) x‖≤B:=by
        rw [←iteratedDeriv_succ'];exact b (m+1)
      have a:=ih (X^2*(p-derivative p)) f h b
      have q:=ih (X^2*p) (deriv f) dh db
      have l:=ih p (deriv f) dh db
      exact ((contDiff_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight
        (a.sub ((contDiff_const (c:=c)).smul q))).add
        ((contDiff_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight l)
  exact contDiff_all_iff_nat.mpr (fun n=>all n P F hf bf) (⊤:ℕ∞)

noncomputable def hurwitzFlexFourier (κ:ℕ):ℝ→ℂ:=
  𝓕 (fun t:ℝ=>hurwitzRadialKernel κ 1 (vertical 1 ((2*Real.pi)*t)))

set_option maxHeartbeats 700000 in
theorem hurwitz_flex_fourier_glue (κ:ℕ) (c:ℝ):
    ContDiff ℝ ∞ (hurwitzFlexGlue c 1 (hurwitzFlexFourier κ)):=by
  let k:=fun t:ℝ=>hurwitzRadialKernel κ 1 (vertical 1 ((2*Real.pi)*t))
  have fk:ContDiff ℝ ∞ (𝓕 k):=Real.contDiff_fourier (fun n _=>kernel_moments κ n)
  have me:AEStronglyMeasurable k volume:=by
    let K (u:ℝ):=hurwitzRadialKernel κ 1 (vertical 1 u)
    have kc:Continuous K:=by
      have vc:Continuous (vertical 1):=by unfold vertical;fun_prop
      have vn (u:ℝ):vertical 1 u≠0:=fun e=>by simpa using congrArg Complex.re e
      apply continuous_iff_continuousAt.mpr;intro t
      have a:=(hurwitz_radial_numerator_analytic (κ:=κ) (y:=1) (by norm_num)
        (z:=vertical 1 t) (by norm_num)).continuousAt
      exact ((a.div (continuousAt_id.pow 2) (pow_ne_zero _ (vn t))).comp vc.continuousAt).congr
        (Filter.Eventually.of_forall (fun u=>hurwitz_radial_kernel_regular (vn u)))
    exact (kc.comp (show Continuous (fun t:ℝ=>(2*Real.pi)*t) by fun_prop)).aestronglyMeasurable
  have moments (n:ℕ) (_:n≤(⊤:ℕ∞)):Integrable (fun x:ℝ=>x^n • k x):=by
    apply (kernel_moments κ n).mono' ((measurable_id.pow_const n).aestronglyMeasurable.smul me)
    apply Eventually.of_forall;intro x
    change ‖x^n • k x‖≤‖x‖^n*‖k x‖
    rw [norm_smul,norm_pow]
  apply hurwitz_flex_glue_smooth _ _ _ fk
  intro n
  rw [Real.iteratedDeriv_fourier moments le_top]
  exact ⟨_,fun x=>Real.norm_fourier_le_integral_norm _ x⟩

theorem hurwitz_flex_fourier_exact (κ:ℕ) {x:ℝ} (xp:0<x):
    hurwitzRadialIntegral κ x=(x:ℂ)⁻¹*hurwitzFlexFourier κ (Real.log x):=by
  rw [hurwitzRadialIntegral,←hurwitz_radial_line_integral,←line_inverse,
    mellinInv_eq_fourierInv 1 (hurwitzRadialKernel κ 1) xp]
  have kdef:(fun t:ℝ=>hurwitzRadialKernel κ 1 ((1:ℂ)+2*(Real.pi:ℂ)*(t:ℂ)*Complex.I))=
      (fun t:ℝ=>hurwitzRadialKernel κ 1 (vertical 1 ((2*Real.pi)*t))):=by
    funext t;dsimp [vertical];push_cast;rfl
  rw [Complex.ofReal_one,kdef,fourierInv_eq_fourier_neg,neg_neg,Complex.cpow_neg,
    Complex.cpow_one,smul_eq_mul]
  rfl

end YoungWu
end
