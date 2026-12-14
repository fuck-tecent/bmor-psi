import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part058CrossSliceAngle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part059CrossOrbitExact
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part057CrossGrid
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part055AngleHeatDivisors
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part052RTFamily
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle

-- CrossSliceWindow
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossBox

noncomputable def hurwitzCrossSmoothDefect (p:ℕ) (H K V U:ℝ) (w z:Bool):ℂ:=
  hurwitzCrossWindowSum p H K V U (hurwitzCrossPhysicalValue p (w.xor z) w z)

noncomputable def hurwitzCrossSliceCell (p:ℕ) [Fact p.Prime] (τ H K V U:ℝ) (w z:Bool):ℂ:=
  if HurwitzCrossSlice p τ H K V U then hurwitzOrbitCell p H K V U w z else 0

theorem hurwitz_cross_slice_cost {τ ε:ℝ} (t0:0<τ) (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {H K V U:ℝ},
      16≤p → 64≤(p:ℝ)^(1/7:ℝ) → 0<H → 0<K → 0<V → 0<U →
      ∀w z:Bool,‖hurwitzCrossSmoothDefect p H K V U w z-hurwitzCrossSliceCell p τ H K V U w z‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨A,a0,near⟩:=near_estimate ep
  obtain ⟨B,b0,model⟩:=model_price ep
  obtain ⟨C,c0,out⟩:=hurwitz_cross_slice_outside t0 ep
  obtain ⟨D,d0,orbit⟩:=hurwitz_cross_orbit_error ep
  let R:=A+B+C+D
  have rn:0≤R:=by unfold R;positivity
  refine ⟨R,rn,?_⟩
  intro p _ H K V U p16 large hp kp vp up w z
  have pp:0<p:=by omega
  have pr:0<(p:ℝ):=by positivity
  let T:=(p:ℝ)^(-(1/14)+ε:ℝ)
  have tp:0<T:=by unfold T;positivity
  have e:((p:ℝ)^(1/14:ℝ))^2=(p:ℝ)^(1/7:ℝ):=by rw [←rpow_mul_natCast pr.le];norm_num
  by_cases f:4*H*V≤K*U*(p:ℝ)^(1/7:ℝ)
  · rw [hurwitzCrossSliceCell,ite_eq_right (fun m=>not_lt.mpr f m.far),sub_zero]
    unfold hurwitzCrossSmoothDefect
    apply hurwitz_cross_window_bound hp kp vp up _ (by positivity)
    intro J m
    rw [←diff_eq]
    by_cases off:J.X≤J.a ∨ J.B≤J.y
    · obtain ⟨x,y⟩:=J.off pp off (w.xor z) w z
      rw [x,y,sub_zero,norm_zero];positivity
    obtain ⟨v,a⟩:=m.cut off
    obtain ⟨x,y⟩:=J.clipped pp (w.xor z) w z
    rw [←x,←y]
    exact (near v (a.near up (by rwa [e])) _ _ _).trans (mul_le_mul_of_nonneg_right
      (by unfold R;linarith) tp.le)
  have far:=lt_of_not_ge f
  let F:=hurwitzCrossActualWindow p H K V U (w.xor z) w z
  let G:ℕ→ℕ→ℕ→ℕ→ℂ:=fun k l h j=>
    hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
      (hurwitzCrossMeanAtom p (w.xor z) (p^3) k l h j:ℂ)
  have sub:hurwitzCrossSmoothDefect p H K V U w z-F= -hurwitzCrossWindowSum p H K V U G:=by
    simp only [hurwitzCrossSmoothDefect,F,hurwitzCrossActualWindow,hurwitzCrossWindowSum,value,
      G,hurwitzCrossPhysicalValue,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
    ring
  rw [show hurwitzCrossSmoothDefect p H K V U w z-hurwitzCrossSliceCell p τ H K V U w z=
    (hurwitzCrossSmoothDefect p H K V U w z-F)+(F-hurwitzCrossSliceCell p τ H K V U w z) by ring]
  apply (norm_add_le ..).trans
  apply le_trans _ (show B*T+(C+D)*T≤R*T by
    rw [←add_mul];exact mul_le_mul_of_nonneg_right (by unfold R;linarith) tp.le)
  apply add_le_add
  · rw [sub,norm_neg]
    apply hurwitz_cross_window_bound hp kp vp up G (by positivity)
    intro J m
    change ‖J.model p (w.xor z) w z‖≤B*T
    by_cases off:J.X≤J.a ∨ J.B≤J.y
    · rw [(J.off pp off _ _ _).2,norm_zero];positivity
    obtain ⟨v,a⟩:=m.cut off
    rw [←(J.clipped pp _ _ _).2]
    exact model v (a.far hp kp vp (by rwa [e])) _ _ _
  rw [hurwitzCrossSliceCell]
  split
  next m=>
    exact (orbit p hp kp vp up m.hk m.vu w z).trans
      (mul_le_mul_of_nonneg_right (by linarith) tp.le)
  next m=>
    rw [sub_zero]
    exact (out p p16 large hp kp vp up far m w z).trans
      (mul_le_mul_of_nonneg_right (by linarith) tp.le)

end YoungWu
end

-- CrossSliceSum
section
open Real Finset
open scoped Classical
namespace YoungWu
open HurwitzCrossBox

abbrev HurwitzSliceKernel := ∀ (p : ℕ) [Fact p.Prime], ℝ → ℝ → ℝ → ℝ → Bool → Bool → ℂ

def HurwitzSliceApprox (M:HurwitzSliceKernel):Prop:=
  ∀{ε:ℝ},0<ε→∃C:ℝ,0≤C ∧ ∃N:ℕ,∀(p:ℕ) [Fact p.Prime],N≤p→∀{H K V U:ℝ},
    0<H → 0<K → 0<V → 0<U → ∀w z:Bool,
      ‖hurwitzCrossSmoothDefect p H K V U w z-M p H K V U w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ)

noncomputable def hurwitzCrossSliceSum (M:HurwitzSliceKernel) (p:ℕ) [Fact p.Prime] (w z:Bool):ℂ:=
  ∑i∈hurwitzCrossSmoothIndices p,
    M p (hurwitzCrossSmoothScale i.1) (hurwitzCrossSmoothScale i.2.1)
      (hurwitzCrossSmoothScale i.2.2.1) (hurwitzCrossSmoothScale i.2.2.2) w z

noncomputable def hurwitzCrossSliceTotal (M:HurwitzSliceKernel) (p:ℕ) [Fact p.Prime]:ℝ:=
  2*(hurwitzFourSignMass (fun _=>hurwitzCrossSliceSum M p) p).re

theorem hurwitz_cross_eventual_power {x b:ℝ} (xp:0<x):
    ∃N:ℕ,∀(p:ℕ),N≤p→b≤(p:ℝ)^x:=by
  have z:=((tendsto_rpow_atTop xp).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop b)
  exact Filter.eventually_atTop.1 z

theorem hurwitz_cross_slice_sum {M:HurwitzSliceKernel} (m:HurwitzSliceApprox M) {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∃N:ℕ,∀(p:ℕ) [Fact p.Prime],N≤p → ∀w z:Bool,
      ‖hurwitzTrueOppositeMass p w z-hurwitzCrossMain p w z-hurwitzCrossSliceSum M p w z‖≤
        C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  have et:0<ε/2:=by positivity
  obtain ⟨C,c0,h⟩:=hurwitz_cross_long_physical
  obtain ⟨A,a0,N,bd⟩:=m et
  obtain ⟨D,d0,n⟩:=hurwitz_cross_smooth_card et
  refine ⟨C+D*A,by positivity,N,?_⟩
  intro p _ pN w z
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=by exact_mod_cast pp
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  let F:=(whole p).actual p (w.xor z) w z
  have g:‖hurwitzTrueOppositeMass p w z-F‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=
    (h p w z).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (le_add_of_nonneg_right ep.le)) c0)
  rw [show hurwitzTrueOppositeMass p w z-hurwitzCrossMain p w z-hurwitzCrossSliceSum M p w z=
    hurwitzTrueOppositeMass p w z-F+(F-hurwitzCrossMain p w z-hurwitzCrossSliceSum M p w z) by ring,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add g
  have eq:F-hurwitzCrossMain p w z=(whole p).value (hurwitzCrossPhysicalValue p (w.xor z) w z):=
    diff_eq (whole p) p (w.xor z) w z
  unfold hurwitzCrossSliceSum
  rw [eq,hurwitz_cross_smooth_partition,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i _=>bd p pN (hurwitz_cross_smooth_pos i.1)
    (hurwitz_cross_smooth_pos i.2.1) (hurwitz_cross_smooth_pos i.2.2.1)
    (hurwitz_cross_smooth_pos i.2.2.2) w z)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (n pp) (by positivity)).trans_eq
  rw [show -(1/14:ℝ)+ε=ε/2+(-(1/14)+ε/2) by ring,rpow_add pr (ε/2)]
  ring

end YoungWu
end

-- CrossSliceCriterion
section
open Real Finset
open scoped Classical
namespace YoungWu
open private hz_prime_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

set_option maxRecDepth 8192 in
theorem hurwitz_cross_eventual_primes {F : (p : ℕ) → [Fact p.Prime] → ℝ}
    (h : ∀ ε : ℝ,0<ε → ∃ C : ℝ,0<C ∧ ∃N:ℕ,∀ (p : ℕ) [Fact p.Prime],N≤p →
      |F p|≤C*(p:ℝ)^(-(1/14:ℝ)+ε)) : HurwitzPrimeError F := by
  classical
  intro ε he
  obtain ⟨C,cp,N,H⟩ := h ε he
  let w (p : ℕ) := (p:ℝ)^(-(1/14:ℝ)+ε)
  let g (p : ℕ) := if t : p.Prime then |@F p ⟨t⟩|/w p else 0
  have g0 (i : ℕ) : 0≤g i := by
    dsimp [g];split
    · exact div_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  let D := ∑ i∈range N,g i
  have d0 : 0≤D := Finset.sum_nonneg (fun i _ => g0 i)
  refine ⟨C+D,by linarith,fun p hp hp3 => ?_⟩
  have wp : 0<w p := rpow_pos_of_pos (by exact_mod_cast (show 0<p by omega)) _
  by_cases large : N≤p
  · exact (H p large).trans (mul_le_mul_of_nonneg_right (by linarith) wp.le)
  · have bound : g p≤D := single_le_sum (fun i _ => g0 i) (mem_range.mpr (by omega))
    dsimp only [g] at bound
    rw [dite_eq_left hp.out] at bound
    exact ((div_le_iff₀ wp).mp bound).trans (mul_le_mul_of_nonneg_right (by linarith) wp.le)

namespace HurwitzSliceApprox
variable {M:HurwitzSliceKernel} (m:HurwitzSliceApprox M)
include m

theorem error:HurwitzPrimeError (fun p _=>
    hurwitzCrossDefect p-hurwitzCrossSliceTotal M p):=by
  apply hurwitz_cross_eventual_primes
  intro ε ep
  obtain ⟨C,c0,N,h⟩:=hurwitz_cross_slice_sum m ep
  refine ⟨8*C+1,by positivity,N,?_⟩
  intro p _ hp
  let U (w z:Bool):=(hurwitzTrueOppositeMass p w z).re-(hurwitzCrossMain p w z).re-
    (hurwitzCrossSliceSum M p w z).re
  let Y:=C*(p:ℝ)^(-(1/14)+ε:ℝ)
  have b (w z:Bool):|U w z|≤Y:=by
    have v:=(Complex.abs_re_le_norm _).trans (h p (by omega) w z)
    simpa only [U,Y,Complex.sub_re] using v
  have e:hurwitzCrossDefect p-hurwitzCrossSliceTotal M p=2*(U false false+U true true+U false true+U true false):=by
    simp only [U,hurwitzFourSignMass,hurwitzCrossDefect,hurwitzCrossSliceTotal,Complex.add_re];ring
  rw [e,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have g:|U false false+U true true+U false true+U true false|≤Y+Y+Y+Y:=
    (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (b false false) (b true true))) (b false true))) (b true false))
  apply (mul_le_mul_of_nonneg_left g (show (0:ℝ)≤2 by norm_num)).trans
  unfold Y;linarith only [show 0≤(p:ℝ)^(-(1/14)+ε:ℝ) by positivity]

theorem direction:HurwitzPrimeError (fun p _=>
    hurwitzFourDirectionRemainder p-
      (hurwitzModularForwardConstant+hurwitzCrossMainConstant+hurwitzCrossSliceTotal M p)):=by
  intro ε ep
  obtain ⟨C,cp,h⟩:=hz_prime_add hurwitz_cross_direction_error m.error ε ep
  refine ⟨C,cp,fun p _ hp=>?_⟩
  convert h p hp using 2;dsimp only;ring

end HurwitzSliceApprox

end YoungWu
end

-- CrossBandArea
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private signed_mass from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
open private physical_difference from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
open private cross_wide_diff cross_wide_prices from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part057CrossGrid

set_option maxHeartbeats 800000 in
theorem hurwitz_cross_band_area {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p a b A B x X y Y:ℕ) [Fact p.Prime],16≤p →
    0<x → x≤X → X≤2*x → X<p → 0<A → A≤B → B≤2*A → B<p →
    b≤x → b≤2*(a+1) → Y≤A → Y≤2*(y+1) →
    ∀{W δ:ℝ},0≤δ → δ≤1/14 → 1≤W → (b:ℝ)*X*Y*B≤(W*p)^2 →
    (HurwitzOrbitInverseRegion p x X A B b Y W δ ∨ HurwitzReciprocityGainRegion p x X A B b Y W δ) →
    ∀w z:Bool,‖∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)‖≤C*W*(p:ℝ)^(-δ+ε:ℝ):=by
  obtain ⟨D,d0,cover⟩:=hurwitz_orbit_inverse_physical ep
  obtain ⟨H,h0,small⟩:=hurwitz_reciprocity_gain_physical ep
  obtain ⟨E,e0,err⟩:=hurwitz_fkm_change_density ep
  obtain ⟨G,g0,finite⟩:=physical_difference
  refine ⟨E+G+(D+H),by positivity,?_⟩
  intro p a b A B x X y Y _ p16 px xx dx xp pA AB dA Bp bx db YA dY W δ dl dh w1 cap axis w z
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have wp:=zero_lt_one.trans_le w1
  have bp:=bx.trans_lt (xx.trans_lt xp)
  have Yp:=YA.trans_lt (AB.trans_lt Bp)
  have vol:(sqrt (b:ℝ)*sqrt (X:ℝ))*(sqrt (Y:ℝ)*sqrt (B:ℝ))≤W*p:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
      sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),←mul_assoc]
    exact cap
  let S:=∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,
      hurwitzMellinAreaWeight p w (h*k)*conj (hurwitzMellinAreaWeight p z (j*l))*
        (hurwitzCrossPoint p (w.xor z) k l h j:ℂ)
  let T:=∑k∈Ioc a b,∑j∈Ioc y Y,hurwitzOppositeSignedWindow p k j x X A B w z
  let F:=hurwitzFkmPrimitiveCell (hurwitzFkmPhase p (w.xor z)) w z x X A B a b y Y
  let P:=hurwitzReciprocityGainPhysical p x X A B a b y Y w z
  have changePrice:‖S-T‖≤‖T-F‖:=by
    dsimp only [S,T,F]
    rw [cross_wide_diff (by omega) xp Bp bx YA w z,signed_mass x X A B a b y Y w z xp Yp,
      norm_mul,norm_mul (((p:ℂ)-1)⁻¹-(hurwitzHyperbolaDensity p:ℂ))]
    exact mul_le_mul_of_nonneg_right (cross_wide_prices (p:=p)) (norm_nonneg _)
  have s:‖S-T‖≤E*W*(p:ℝ)^(-δ+ε:ℝ):=by
    apply (changePrice.trans (err p x X A B a b y Y xp Yp wp.le vol w z)).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le p1 (by linarith)) (by positivity)
  have t:‖T-P‖≤G*W*(p:ℝ)^(-δ+ε:ℝ):=by
    rw [norm_sub_rev]
    apply (finite p x X A B a b y Y xp bp Bp Yp w z).trans
    exact mul_le_mul (le_mul_of_one_le_right g0 w1) (rpow_le_rpow_of_exponent_le p1 (by linarith))
      (by positivity) (by positivity)
  have r:‖P‖≤(D+H)*W*(p:ℝ)^(-δ+ε:ℝ):=by
    rcases axis with axis|axis
    · have hc:HurwitzOrbitInverseCell p x X A B a b y Y W δ:=
        ⟨⟨px,xx,dx,xp⟩,⟨pA,AB,dA,Bp⟩,⟨bx,db⟩,⟨YA,dY⟩,.inl axis⟩
      apply (cover p x X A B a b y Y (by omega) w1 dl (by linarith) hc w z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h0)
        wp.le) (by positivity)
    · have hc:HurwitzReciprocityGainPhysicalCell p x X A B a b y Y W δ:=
        ⟨⟨px,xx,dx,xp⟩,⟨pA,AB,dA,Bp⟩,⟨bx,db⟩,⟨YA,dY⟩,.inl axis⟩
      apply (small p x X A B a b y Y w1 dl (by linarith) hc w z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left d0)
        wp.le) (by positivity)
  have total:‖S‖≤‖S-T‖+‖T-P‖+‖P‖:=by
    have n:=(norm_add_le ((S-T)+(T-P)) P).trans (add_le_add_left (norm_add_le (S-T) (T-P)) ‖P‖)
    simpa only [sub_add_sub_cancel,sub_add_cancel] using n
  exact total.trans ((add_le_add (add_le_add s t) r).trans_eq (by ring))

end YoungWu
end

-- CrossBandScale
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossSlice
variable {p:ℕ} {H K V U τ δ:ℝ} (m:HurwitzCrossSlice p τ H K V U)

include m in
theorem product (pp:0<(p:ℝ)):
    H*K*V*U≤((p:ℝ)^τ*p)^2:=by
  have g:=m.vp;have h:=m.up
  rw [←rpow_add_one pp.ne',add_comm τ 1,sq,mul_assoc (H*K)]
  exact mul_le_mul m.first.le m.second.le (by positivity) (by positivity)

include m in
theorem lower_long (pp:0<(p:ℝ)) (tall:K*U*(p:ℝ)^(5/7:ℝ)≤H*V):
    (p:ℝ)^(9/7:ℝ)≤4*H*V:=by
  have h:=m.hp;have k:=m.kp;have v:=m.vp;have u:=m.up
  apply le_of_sq_le_sq _ (by positivity)
  rw [←rpow_mul_natCast pp.le,show (9/7:ℝ)*(2:ℕ)=13/7+5/7 by norm_num,rpow_add pp]
  linarith only [mul_le_mul_of_nonneg_right m.volume.le (show (0:ℝ)≤(p:ℝ)^(5/7:ℝ) by positivity),
    mul_le_mul_of_nonneg_left tall (mul_pos h v).le]

include m in
theorem lower (po:1≤(p:ℝ)) (large:64≤(p:ℝ)^(1/7:ℝ))
    (tall:K*U*(p:ℝ)^(5/7:ℝ)≤H*V) (t:τ≤1/8) (dh:δ≤1/14):
    2*(p:ℝ)^(3*δ)≤V:=by
  have pp:=zero_lt_one.trans_le po
  have h:H≤p:=by linarith only [m.inside t large,m.hp]
  have b:8≤(p:ℝ)^(1/14:ℝ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [←rpow_mul_natCast pp.le,show (1/14:ℝ)*(2:ℕ)=1/7 by norm_num];linarith
  have c:8*(p:ℝ)^(3*δ)*p≤(p:ℝ)^(9/7:ℝ):=by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity:0≤(p:ℝ)^(3*δ))) pp.le).trans
    rw [←rpow_add pp,←rpow_add_one pp.ne']
    exact rpow_le_rpow_of_exponent_le po (by linarith)
  apply le_of_mul_le_mul_right _ pp
  linarith only [c,m.lower_long pp tall,mul_le_mul_of_nonneg_right h m.vp.le]

include m in
theorem short_large (po:1≤(p:ℝ)) (ord:V≤H) (dh:δ≤1/14)
    (large:(p:ℝ)^(1-4*δ)≤V):
    K*U*(p:ℝ)^(2*δ)≤((p:ℝ)^τ)^2*V ∧ (p:ℝ)≤H*(p:ℝ)^(1/2-3*δ):=by
  have pp:=zero_lt_one.trans_le po
  have h:=m.hp;have v:=m.vp
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos h v)
    have l:(p:ℝ)^2*(p:ℝ)^(2*δ)≤H*V*V:=by
      apply le_trans _ (mul_le_mul (mul_le_mul (large.trans ord) large (by positivity) h.le)
        large (by positivity) (mul_pos h v).le)
      rw [←rpow_natCast,←rpow_add pp,←rpow_add pp,←rpow_add pp]
      apply rpow_le_rpow_of_exponent_le po;push_cast;linarith
    have q:=mul_le_mul_of_nonneg_right (m.product pp) (show (0:ℝ)≤(p:ℝ)^(2*δ) by positivity)
    linarith only [q,mul_le_mul_of_nonneg_left l (sq_nonneg ((p:ℝ)^τ))]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (large.trans ord) (by positivity))
    rw [←rpow_add pp]
    exact (rpow_one (p:ℝ)).symm.le.trans (rpow_le_rpow_of_exponent_le po (by linarith))

end YoungWu.HurwitzCrossSlice
end

-- CrossBandBox
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox

set_option maxHeartbeats 740000 in
theorem Support.band {p:ℕ} {H K V U τ δ:ℝ} {I:HurwitzCrossBox} (a:I.Support p H K V U)
    (po:1≤(p:ℝ)) (large:64≤(p:ℝ)^(1/7:ℝ)) (tp:0≤τ) (t:τ≤1/8) (dh:δ≤1/14)
    (m:HurwitzCrossSlice p τ H K V U) (tall:K*U*(p:ℝ)^(5/7:ℝ)≤H*V)
    (ord:V≤H) (short:K*U*(p:ℝ)^(2*δ)≤(p:ℝ)^τ*H):
    let D:=8*((p:ℝ)^τ)^2
    (I.b:ℝ)*I.X*I.Y*I.B≤(D*p)^2 ∧
      (HurwitzOrbitInverseRegion p I.x I.X I.A I.B I.b I.Y D δ ∨
       HurwitzReciprocityGainRegion p I.x I.X I.A I.B I.b I.Y D δ):=by
  let W:=(p:ℝ)^τ
  intro D
  have pp:=zero_lt_one.trans_le po
  have h:=m.hp;have k:=m.kp;have v:=m.vp;have u:=m.up
  have w1:1≤W:=one_le_rpow po tp
  have w0:=zero_lt_one.trans_le w1
  have ws:W≤W^2:=le_self_pow₀ w1 (by decide)
  have wD:4*W≤D:=by change 4*W≤8*W^2;linarith
  have d2:2≤D:=by linarith
  have sep:=a.separated m.hk m.vu
  have hx:H≤2*I.x:=a.lower.2.2.1.trans (by exact_mod_cast sep.dx')
  have va:V≤2*I.A:=a.lower.2.1.trans (by exact_mod_cast sep.dA')
  have l:(I.b:ℝ)*I.Y≤4*(K*U):=by
    linarith only [mul_le_mul a.bK a.YU (by positivity) (by positivity)]
  have r:(I.X:ℝ)*I.B≤4*(H*V):=by
    linarith only [mul_le_mul a.XH a.BV (by positivity) (by positivity)]
  have cap:(I.b:ℝ)*I.X*I.Y*I.B≤(4*W*p)^2:=by
    have q:H*K*V*U≤(W*p)^2:=m.product pp
    linarith only [mul_le_mul l r (by positivity) (by positivity),q]
  have vol:=cap.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right wD pp.le) 2)
  refine ⟨vol,?_⟩
  have bound {A:ℝ} {s:ℕ} (b:A≤2*s) (g:K*U*(p:ℝ)^(2*δ)≤W^2*A):
      (I.b:ℝ)*I.Y≤D*s*(p:ℝ)^(-2*δ):=by
    rw [neg_mul,rpow_neg pp.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    change _≤8*W^2*s
    linarith only [mul_le_mul_of_nonneg_right l (by positivity:0≤(p:ℝ)^(2*δ)),
      g,mul_le_mul_of_nonneg_left b (sq_nonneg W)]
  rcases le_total V ((p:ℝ)^(1-4*δ)) with low|high
  · left
    refine ⟨vol,bound hx (short.trans (mul_le_mul_of_nonneg_right ws h.le)),?_,?_⟩
    · exact a.BV.trans (mul_le_mul d2 low v.le (by linarith))
    linarith only [m.lower po large tall t dh,va]
  right;right
  obtain ⟨g,y⟩:=m.short_large po ord dh high
  refine ⟨bound va g,cap.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  change 4*W*p≤8*W^2*I.x*(p:ℝ)^(1/2-3*δ)
  linarith only [mul_le_mul_of_nonneg_left y w0.le,
    mul_le_mul_of_nonneg_right (mul_le_mul ws hx h.le (sq_nonneg _)) (by positivity:0≤(p:ℝ)^(1/2-3*δ))]

end YoungWu.HurwitzCrossBox
end

-- CrossBandOrbit
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossBox

theorem hurwitz_cross_band_inverse {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {H K V U τ δ:ℝ},
      16≤p → 64≤(p:ℝ)^(1/7:ℝ) → 0≤τ → τ≤1/8 → τ≤ε/4 → 0≤δ → δ≤1/14 →
      HurwitzCrossSlice p τ H K V U → K*U*(p:ℝ)^(5/7:ℝ)≤H*V →
      K*U*(p:ℝ)^(2*δ)≤(p:ℝ)^τ*max H V → ∀w z:Bool,
      ‖hurwitzOrbitCell p H K V U w z‖≤C*(p:ℝ)^(-δ+ε:ℝ):=by
  obtain ⟨C,c0,box⟩:=hurwitz_cross_band_area (by positivity:0<ε/2)
  obtain ⟨B,b0,orbit⟩:=hurwitz_cross_orbit_error ep
  refine ⟨8*C+B,by positivity,?_⟩
  intro p _ H K V U τ δ p16 large tp t te dl dh m tall short w z
  have pp:0<p:=by omega
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:=zero_lt_one.trans_le po
  have wp:1≤(p:ℝ)^τ:=one_le_rpow po tp
  let D:=8*((p:ℝ)^τ)^2
  have d1:1≤D:=by unfold D;have l:=one_le_pow₀ (n:=2) wp;linarith
  let T:=(p:ℝ)^(-δ+ε:ℝ)
  let F:=hurwitzCrossActualWindow p H K V U (w.xor z) w z
  let G:=hurwitzOrbitCell p H K V U w z
  have fee:‖F-G‖≤B*T:=(orbit p m.hp m.kp m.vp m.up m.hk m.vu w z).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) b0)
  have triangle:=norm_sub_le F (F-G)
  rw [sub_sub_cancel] at triangle
  rw [add_mul]
  apply triangle.trans
  apply add_le_add _ fee
  have cost:C*D*(p:ℝ)^(-δ+ε/2:ℝ)≤8*C*T:=by
    rw [show C*D*(p:ℝ)^(-δ+ε/2:ℝ)=8*C*(p:ℝ)^(τ*2+(-δ+ε/2)) by
      unfold D;rw [←rpow_mul_natCast pr.le,rpow_add pr (τ*2)];push_cast;ring]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity)
  apply le_trans _ cost
  unfold F hurwitzCrossActualWindow
  apply hurwitz_cross_window_bound m.hp m.kp m.vp m.up _ (by have:=zero_lt_one.trans_le d1;positivity)
  intro I a
  change ‖I.actual p (w.xor z) w z‖≤C*D*(p:ℝ)^(-δ+ε/2:ℝ)
  have side {I:HurwitzCrossBox} {H K V U:ℝ} (m:HurwitzCrossSlice p τ H K V U)
      (a:I.Support p H K V U) (f:K*U*(p:ℝ)^(5/7:ℝ)≤H*V)
      (o:V≤H) (s:K*U*(p:ℝ)^(2*δ)≤(p:ℝ)^τ*H) (w z:Bool):
      ‖I.actual p (w.xor z) w z‖≤C*D*(p:ℝ)^(-δ+ε/2:ℝ):=by
    obtain ⟨vol,r⟩:=a.band po large tp t dh m f o s
    have k:=a.separated m.hk m.vu
    have v:=k.toValid
    have xp:=v.bpos.trans_le k.bx'
    have Ap:=v.ypos.trans_le k.ya
    exact box p _ _ _ _ _ _ _ _ p16 xp v.xx.le k.dx' v.xp Ap v.AB.le k.dA' v.Bp
      k.bx' v.da k.ya v.dy dl dh d1 vol r w z
  rcases le_total V H with o|o
  · rw [max_eq_left o] at short;exact side m a tall o short w z
  rw [max_eq_right o] at short
  have b:=side m.flip a.flipped (by linarith only [tall]) o (by linarith only [short]) z w
  rwa [Bool.xor_comm,actual_flip,RCLike.norm_conj] at b

end YoungWu
end

-- CrossPeak
section
open Real Finset
open scoped Classical
namespace YoungWu

structure HurwitzCrossPeak (p:ℕ) (H K V U:ℝ):Prop extends HurwitzCrossSlice p (1/8) H K V U where
  lowerAngle:K*U*(p:ℝ)^(5/7:ℝ)<H*V
  upperAngle:H*V<K*U*(p:ℝ)^(6/7:ℝ)
  shortProduct:max H V<K*U*(p:ℝ)^(1/7:ℝ)

noncomputable def hurwitzCrossPeakCell:HurwitzSliceKernel:=fun p _ H K V U w z=>
  if HurwitzCrossPeak p H K V U then hurwitzOrbitCell p H K V U w z else 0

noncomputable def hurwitzCrossPeakMass (p:ℕ) [Fact p.Prime]:ℝ:=
  hurwitzCrossSliceTotal hurwitzCrossPeakCell p

namespace HurwitzCrossSlice
variable {p:ℕ} {H K V U τ:ℝ}

theorem monotone (po:1≤(p:ℝ)) (t:τ≤1/8) (m:HurwitzCrossSlice p τ H K V U):
    HurwitzCrossSlice p (1/8) H K V U:=by
  have h:(p:ℝ)^(1+τ)≤(p:ℝ)^(1+1/8:ℝ):=rpow_le_rpow_of_exponent_le po (by linarith)
  exact ⟨m.hp,m.kp,m.vp,m.up,m.hk,m.vu,m.gap,m.far,m.left,m.right,m.angle,m.volume,
    m.first.trans_le h,m.second.trans_le h⟩

theorem high_angle (po:1≤(p:ℝ)) (tp:0≤τ) (m:HurwitzCrossSlice p τ H K V U)
    (wide:K*U*(p:ℝ)^(6/7:ℝ)≤H*V):
    K*U*(p:ℝ)^(1/7:ℝ)≤(p:ℝ)^τ*max H V:=by
  have pp:=zero_lt_one.trans_le po
  have h:=m.hp;have k:=m.kp;have v:=m.vp;have u:=m.up
  have q:K*U≤(p:ℝ)^τ*(p:ℝ)^(4/7:ℝ):=by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<(p:ℝ)^(6/7:ℝ) by positivity)
    calc
      _ = K*U*(K*U*(p:ℝ)^(6/7:ℝ)):=by ring
      _ ≤ H*K*V*U:=by linarith only [mul_le_mul_of_nonneg_left wide (mul_pos k u).le]
      _ ≤ _:=by
        apply (m.product pp).trans_eq
        rw [mul_pow,mul_pow ((p:ℝ)^τ) ((p:ℝ)^(4/7:ℝ)),←rpow_mul_natCast pp.le (4/7:ℝ),mul_assoc,←rpow_add pp]
        norm_num
  apply le_of_sq_le_sq _ (by positivity)
  have w:K*U*(p:ℝ)^(6/7:ℝ)≤(max H V)^2:=wide.trans (by
    rw [sq];exact mul_le_mul (le_max_left ..) (le_max_right ..) v.le (by positivity))
  have z:1≤(p:ℝ)^τ:=one_le_rpow po tp
  have a:=mul_le_mul_of_nonneg_right q (by positivity:0≤K*U*((p:ℝ)^(1/7:ℝ))^2)
  have eq:(p:ℝ)^(4/7:ℝ)*((p:ℝ)^(1/7:ℝ))^2=(p:ℝ)^(6/7:ℝ):=by
    rw [←rpow_mul_natCast pp.le,←rpow_add pp];norm_num
  calc
    _ ≤ (p:ℝ)^τ*(K*U*(p:ℝ)^(6/7:ℝ)):=by rw [←eq];linarith only [a]
    _ ≤ (p:ℝ)^τ*(max H V)^2:=by gcongr
    _ ≤ _:=by rw [mul_pow];exact mul_le_mul_of_nonneg_right (le_self_pow₀ z (by decide)) (sq_nonneg _)

theorem peak_or_edges (po:1≤(p:ℝ)) (tp:0≤τ) (t:τ≤1/8) (m:HurwitzCrossSlice p τ H K V U)
    (notPeak:¬HurwitzCrossPeak p H K V U):
    H*V≤K*U*(p:ℝ)^(5/7:ℝ) ∨
      K*U*(p:ℝ)^(5/7:ℝ)≤H*V ∧ K*U*(p:ℝ)^(2*(1/14):ℝ)≤(p:ℝ)^τ*max H V:=by
  by_cases f:H*V≤K*U*(p:ℝ)^(5/7:ℝ)
  · exact .inl f
  right;refine ⟨(lt_of_not_ge f).le,?_⟩
  rw [show (2*(1/14):ℝ)=1/7 by norm_num]
  by_cases u:K*U*(p:ℝ)^(6/7:ℝ)≤H*V
  · exact high_angle po tp m u
  have r:K*U*(p:ℝ)^(1/7:ℝ) ≤ max H V:=by
    by_contra! e
    exact notPeak ⟨monotone po t m,lt_of_not_ge f,lt_of_not_ge u,e⟩
  have:=m.hp
  exact r.trans (le_mul_of_one_le_left (by positivity) (one_le_rpow po tp))
end HurwitzCrossSlice

end YoungWu
end

-- BandPrice
section
open Complex Finset
open scoped Classical ComplexConjugate

namespace YoungWu.Band

variable {p : ℕ} [Fact p.Prime] {i : Quad}

noncomputable def area (p κ n : ℕ) : ℂ :=
  hurwitzRadialIntegral κ ((n:ℝ)/p)/(Real.sqrt n:ℂ)

theorem area_sum (p : ℕ) [Fact p.Prime] (κ : ℕ) (x : Pair) (l : 0 < x.1) (r : 0 < x.2) :
    HasSum (fun d : ℕ => hurwitzSecondCoefficient p κ (d*x.1) (d*x.2))
      (area p κ (x.1*x.2)) := by
  have xp : 0 < (((x.1*x.2:ℕ):ℝ)/p) :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos l r)) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  unfold area
  rw [div_eq_mul_inv]
  apply ((hurwitz_radial_zeta_series κ xp).mul_right _).congr_fun
  intro d
  rw [hurwitz_second_reduced_coefficient]
  push_cast
  rw [show (d:ℝ)^2*x.1*x.2/p = (d:ℝ)^2*((x.1:ℝ)*x.2/p) by ring]
  ring

theorem area_real (p : ℕ) [Fact p.Prime] (κ : ℕ) {n : ℕ} (np : 0 < n) :
    conj (area p κ n) = area p κ n := by
  have xp : 0 < (n:ℝ)/p := div_pos (Nat.cast_pos.mpr np)
    (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  rw [area,map_div₀,Complex.conj_ofReal,hurwitz_radial_integral_real κ xp]

private theorem product_sum_pair {f g : ℕ → ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun j : Pair => f j.1 * g j.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

private theorem zero_stretched (p κ : ℕ) (v : Quad) (j : Pair) :
    box p κ (dilation j.1 j.2 v) 0 =
      hurwitzSecondCoefficient p κ (j.1*v.1.1) (j.1*v.1.2) *
      hurwitzSecondCoefficient p κ (j.2*v.2.1) (j.2*v.2.2) :=
  box_zero p κ (dilation j.1 j.2 v)

set_option maxHeartbeats 1200000 in
theorem paired_area (p : ℕ) [Fact p.Prime] (κ : ℕ) (v : Quad) (h : Positive v) :
    HasSum (fun j : Pair => box p κ (dilation j.1 j.2 v) 0)
      (area p κ (v.1.1*v.1.2) * area p κ (v.2.1*v.2.2)) := by
  have s := area_sum p κ v.1 h.1.1 h.1.2
  have t := area_sum p κ v.2 h.2.1 h.2.2
  exact (product_sum_pair s t).congr_fun (zero_stretched p κ v)

theorem center_paired (p : ℕ) [Fact p.Prime] (v : Quad) (h : Positive v) :
    HasSum (fun j : Pair => pairKernel p v (fun κ => box p κ (dilation j.1 j.2 v) 0))
      (pairKernel p v (fun κ => area p κ (v.1.1*v.1.2) * area p κ (v.2.1*v.2.2))) := by
  simp_rw [pairKernel,←sum_prime_parity]
  exact (hasSum_sum (fun χ _ => (paired_area p (parity χ) v h).mul_left
    (χ (top p v)*χ⁻¹ (bottom p v)))).mul_left _

private theorem small_unit {m : ℕ} (h : m∈Ioc 0 (p-1)) : (m:ZMod p) ≠ 0 := by
  obtain ⟨l,r⟩ := mem_Ioc.mp h
  have hp := (Fact.out : p.Prime).pos
  exact fun e => Nat.not_dvd_of_pos_of_lt l (by omega : m<p)
    ((ZMod.natCast_eq_zero_iff ..).mp e)

theorem grid_units (p : ℕ) [Fact p.Prime] (i : Quad) (h : i∈grid p) :
    top p (switch i) ≠ 0 ∧ bottom p (switch i) ≠ 0 := by
  simp only [grid] at h
  have l := mem_product.mp (mem_filter.mp (mem_product.mp h).1).1
  have r := mem_product.mp (mem_filter.mp (mem_product.mp h).2).1
  exact ⟨mul_ne_zero (small_unit l.1) (small_unit r.2),mul_ne_zero (small_unit l.2) (small_unit r.1)⟩

private theorem split_kernel (A B : ZMod p) (na : A ≠ 0) (nb : B ≠ 0) (f : ℕ → ℂ) :
    ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel A B f =
      ((if A = B then (1:ℂ) else 0) - ((p:ℂ)-1)⁻¹) * ((f 0+f 1)/2) +
      ((if A = -B then (1:ℂ) else 0) - ((p:ℂ)-1)⁻¹) * ((f 0-f 1)/2) := by
  have h := (Fact.out : p.Prime).two_le
  have e : ((p-1:ℕ):ℂ) = (p:ℂ)-1 := by rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  have ne : (p:ℂ)-1 ≠ 0 := by rw [←e];exact Nat.cast_ne_zero.mpr (by omega)
  rw [primeParityKernel,ite_eq_right (not_or.mpr ⟨na,nb⟩),e]
  simp only [show B = A ↔ A = B from eq_comm,show B = -A ↔ A = -B by constructor <;> intro hz <;> rw [hz,neg_neg]]
  split_ifs <;> field_simp <;> ring

theorem center_signed (h : i∈grid p) (f : ℕ → ℂ) :
    pairKernel p (switch i) f =
      hurwitzFkmKernel (hurwitzHeckeSignedUnit p false) i.1.2 i.1.1 i.2.1 i.2.2 *
        ((f 0+f 1)/2) +
      hurwitzFkmKernel (hurwitzHeckeSignedUnit p true) i.1.2 i.1.1 i.2.1 i.2.2 *
        ((f 0-f 1)/2) := by
  obtain ⟨na,nb⟩ := grid_units p i h
  rw [pairKernel,split_kernel _ _ na nb]
  unfold hurwitzFkmKernel
  apply congrArg₂ (fun x y : ℂ => x + y)
  · apply congrArg (fun x : ℂ => (x-((p:ℂ)-1)⁻¹)*((f 0+f 1)/2))
    refine if_congr ?_ rfl rfl
    simp [top,bottom,switch,hurwitzHeckeSignedUnit]
  apply congrArg (fun x : ℂ => (x-((p:ℂ)-1)⁻¹)*((f 0-f 1)/2))
  refine if_congr ?_ rfl rfl
  simp [top,bottom,switch,hurwitzHeckeSignedUnit]

theorem area_split (p n : ℕ) (s : Bool) :
    hurwitzMellinAreaWeight p s n = if s then (area p 0 n-area p 1 n)/2
      else (area p 0 n+area p 1 n)/2 := rfl

theorem weight_real (p : ℕ) [Fact p.Prime] (s : Bool) {n : ℕ} (np : 0 < n) :
    conj (hurwitzMellinAreaWeight p s n) = hurwitzMellinAreaWeight p s n := by
  cases s <;> simp [area_split,map_div₀,map_ofNat,area_real p 0 np,area_real p 1 np]

noncomputable def residueBox (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (i : Quad) : ℂ :=
  (pairCut H K i.1 * pairCut V U (switch i).2) *
    pairKernel p (switch i) (fun κ =>
      area p κ (i.1.1*i.1.2) * area p κ (i.2.2*i.2.1))

noncomputable def orbitPoint (p : ℕ) [Fact p.Prime] (H K V U : ℝ)
    (i : Quad) (s t : Bool) : ℂ :=
  hurwitzFkmKernel (hurwitzHeckeSignedUnit p (s.xor t)) i.1.2 i.1.1 i.2.1 i.2.2 *
    (hurwitzOrbitCoefficient p H K s false i.1 * hurwitzOrbitCoefficient p U V t true i.2)

set_option maxHeartbeats 600000 in
theorem residue_point (h : i∈grid p) (H K V U : ℝ) :
    residueBox p H K V U i = ∑ s : Bool, ∑ t : Bool, orbitPoint p H K V U i s t := by
  have a := (grid_positive p i h).2
  have np : 0 < i.2.1*i.2.2 := Nat.mul_pos a.2 a.1
  rw [residueBox,center_signed h,Nat.mul_comm i.2.2 i.2.1]
  simp only [Fintype.sum_bool,orbitPoint,hurwitzOrbitCoefficient,ite_true,
    Bool.false_eq_true,ite_false,weight_real p _ np,pairCut,switch,Complex.ofReal_mul]
  simp [area_split]
  ring

noncomputable def residuePiece (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (j : Pair) : ℂ :=
  ∑ i∈grid p, (pairCut H K i.1 * pairCut V U (switch i).2) * pairKernel p (switch i)
    (fun κ => box p κ (dilation j.1 j.2 (switch i)) 0)

theorem grid_residue (p : ℕ) [Fact p.Prime] (H K V U : ℝ) :
    HasSum (residuePiece p H K V U)
      (∑ s : Bool, ∑ t : Bool, hurwitzOrbitCell p H K V U s t) := by
  have row (i : Quad) (hi : i∈grid p) :
      HasSum (fun j : Pair => (pairCut H K i.1 * pairCut V U (switch i).2) *
        pairKernel p (switch i) (fun κ => box p κ (dilation j.1 j.2 (switch i)) 0))
        (residueBox p H K V U i) :=
    (center_paired p (switch i) (grid_positive p i hi)).mul_left _
  have eq : (∑ i∈grid p, residueBox p H K V U i) =
      ∑ s : Bool, ∑ t : Bool, hurwitzOrbitCell p H K V U s t := by
    rw [Finset.sum_congr rfl (fun i hi => residue_point hi H K V U)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [grid,Finset.sum_product,hurwitzOrbitCell,orbitPoint]
  rw [←eq]
  exact hasSum_sum row

end YoungWu.Band

open Complex Finset
open scoped Classical

namespace YoungWu.Band

variable {p κ : ℕ} [Fact p.Prime] {i : Quad} {T : ℝ}

def bad (p : ℕ) (j : Pair) : Prop := (j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0

noncomputable def offset (take : Bool) : ℝ := if take then 1/2 else -(1/2)

noncomputable def weight (H K V U : ℝ) (i : Quad) : ℂ :=
  pairCut H K i.1 * pairCut V U (switch i).2

noncomputable def gridSide (p : ℕ) [Fact p.Prime] (H K V U T : ℝ) : ℂ :=
  ∑ i∈grid p, weight H K V U i * primitiveSide p T (switch i)

noncomputable def edgePiece (p : ℕ) [Fact p.Prime] (H K V U T a : ℝ) (j : Pair) : ℂ :=
  ∑ i∈grid p, weight H K V U i * pairKernel p (switch i)
    (fun κ => edge T a (box p κ (dilation j.1 j.2 (switch i))))

omit [Fact p.Prime] in
theorem grid_visible (h : i∈grid p) : visible (switch i) := by
  have a := grid_positive p i h
  simp only [grid] at h
  exact ⟨a,(mem_filter.mp (mem_product.mp h).1).2,
    Nat.Coprime.symm (mem_filter.mp (mem_product.mp h).2).2⟩

theorem grouped_grid (h : i∈grid p) (T : ℝ) (j : Pair) :
    grouped p T (switch i,j) =
      if bad p j then 0 else pairKernel p (switch i)
        (fun κ => side p T κ (dilation j.1 j.2 (switch i))) := by
  by_cases e : j.1 = 0 ∨ j.2 = 0
  · rcases e with e|e <;> simp [grouped,indexSet,bad,e]
  have mem : (switch i,j)∈indexSet :=
    ⟨grid_visible h,Nat.pos_of_ne_zero (not_or.mp e).1,Nat.pos_of_ne_zero (not_or.mp e).2⟩
  by_cases z : (j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0 <;> simp [grouped,mem,bad,z]

theorem edge_atom (p : ℕ) [Fact p.Prime] (tp : 0 < T)
    (hk : κ ≤ 1) (take : Bool) (v : Quad) :
    side p T κ v = (if take then box p κ v 0 else 0) - edge T (offset take) (box p κ v) := by
  cases take
  · simp [side,high,edge,offset]
  exact (box_strip hk v).high_low tp (by norm_num : (0:ℝ)<1/2) le_rfl

theorem split_atom (h : i∈grid p) (tp : 0 < T) (take : Bool) (v : Quad) :
    pairKernel p (switch i) (fun κ => side p T κ v) =
    (if take then pairKernel p (switch i) (fun κ => box p κ v 0) else 0) -
      pairKernel p (switch i) (fun κ => edge T (offset take) (box p κ v)) := by
  simp only [center_signed h,edge_atom p tp (by norm_num : (0:ℕ)≤1) take,
    edge_atom p tp (by norm_num : (1:ℕ)≤1) take]
  cases take <;> simp <;> ring

theorem edgePiece_signed (p : ℕ) [Fact p.Prime] (H K V U T a : ℝ) (j : Pair) :
    edgePiece p H K V U T a j =
      (flexEdge p 0 H K V U T a false j.1 j.2 +
       flexEdge p 1 H K V U T a false j.1 j.2 +
       flexEdge p 0 H K V U T a true j.1 j.2 -
       flexEdge p 1 H K V U T a true j.1 j.2) / 2 := by
  simp only [edgePiece,flexEdge,←sum_add_distrib,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i h
  rw [center_signed h]
  unfold signed weight;ring

noncomputable def sidePiece (p : ℕ) [Fact p.Prime] (H K V U T : ℝ) (j : Pair) : ℂ :=
  ∑ i∈grid p, weight H K V U i * grouped p T (switch i,j)

theorem grid_sum (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (tp : 0 < T) :
    HasSum (sidePiece p H K V U T) (gridSide p H K V U T) := by
  have h := (side_reindex p tp).summable
  have row (i : Quad) (_ : i∈grid p) : HasSum
      (fun j : Pair => weight H K V U i * grouped p T (switch i,j))
      (weight H K V U i * primitiveSide p T (switch i)) :=
    (h.prod_factor (switch i)).hasSum.mul_left _
  exact hasSum_sum row

theorem sidePiece_eq (p : ℕ) [Fact p.Prime] (H K V U : ℝ)
    (tp : 0 < T) (take : Bool) (j : Pair) :
    sidePiece p H K V U T j = if bad p j then 0 else
      (if take then residuePiece p H K V U j else 0) - edgePiece p H K V U T (offset take) j := by
  by_cases h : bad p j
  · rw [ite_eq_left h]
    apply sum_eq_zero
    intro i hi
    rw [grouped_grid hi,ite_eq_left h,mul_zero]
  rw [ite_eq_right h]
  have m : (if take then residuePiece p H K V U j else 0) =
      ∑ i∈grid p, weight H K V U i * (if take then pairKernel p (switch i)
        (fun κ => box p κ (dilation j.1 j.2 (switch i)) 0) else 0) := by
    cases take <;> simp [residuePiece,weight]
  rw [m,sidePiece,edgePiece,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [grouped_grid hi,ite_eq_right h,split_atom hi tp take,mul_sub]

noncomputable def defect (p : ℕ) [Fact p.Prime] (H K V U T : ℝ) (take : Bool) (j : Pair) : ℂ :=
  if bad p j then -(if take then residuePiece p H K V U j else 0)
  else -edgePiece p H K V U T (offset take) j

theorem grid_defect (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (tp : 0 < T) (take : Bool) :
    HasSum (defect p H K V U T take)
      (gridSide p H K V U T - if take then
        (∑ s : Bool, ∑ t : Bool, hurwitzOrbitCell p H K V U s t) else 0) := by
  have hr : HasSum (fun j : Pair => if take then residuePiece p H K V U j else 0)
      (if take then (∑ s : Bool, ∑ t : Bool, hurwitzOrbitCell p H K V U s t) else 0) := by
    cases take
    · exact hasSum_zero
    · exact grid_residue p H K V U
  apply ((grid_sum p H K V U tp).sub hr).congr_fun
  intro j
  simp only [defect,sidePiece_eq p H K V U tp take]
  split <;> ring

end YoungWu.Band

namespace YoungWu.Band

open private YoungWu.hz_normalized_kernel YoungWu.hz_coefficient_tail from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

variable {κ : ℕ}

noncomputable def cheap (d : ℕ) : ℝ := (d:ℝ)^(-(2:ℝ))

theorem cheap_sum : Summable cheap := Real.summable_nat_rpow.mpr (by norm_num)

theorem cheap_nonneg (d : ℕ) : 0 ≤ cheap d := by unfold cheap;positivity

theorem coarse_coeff (hk : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (x : Pair),
    0 < x.1 → 0 < x.2 →
    ‖physical p κ (stretch d x) 0‖ ≤ C * (p:ℝ)^(2:ℝ) * cheap d ∧
    ((d:ZMod p) = 0 → ‖physical p κ (stretch d x) 0‖ ≤ C * (p:ℝ)^(-(9:ℝ)) * cheap d) := by
  obtain ⟨L,l,f⟩ := physical_bound hk (by norm_num : (0:ℝ)<2)
  obtain ⟨R,r,g⟩ := YoungWu.hz_coefficient_tail κ (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)≤9)
  refine ⟨L+R,by positivity,?_⟩
  intro p _ d x h k
  by_cases z : d=0
  · subst d;simp [stretch,hurwitzSecondCoefficient,cheap]
  have dp := Nat.pos_of_ne_zero z
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  have dl : (d:ℝ) ≤ (d*x.1:ℕ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ h)
  have dk : (d:ℝ) ≤ (d*x.2:ℕ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ k)
  have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have prod (s : ℝ) (hs : s ≤ -2) :
      ((d*x.1:ℕ):ℝ)^s * ((d*x.2:ℕ):ℝ)^s ≤ cheap d := by
    apply (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (d1.trans dk) (by linarith : s ≤ 0))).trans
    exact (Real.rpow_le_rpow_of_nonpos dr dl (by linarith : s≤0)).trans
      (Real.rpow_le_rpow_of_exponent_le d1 hs)
  have cd := cheap_nonneg d
  constructor
  · have b := f p (stretch d x) (by norm_num : |(0:ℝ)| ≤ 1/2) 0
    simp only [show vertical 0 0 = 0 by simp [vertical],zero_pow (by decide : (2:ℕ)≠0),neg_zero,Real.exp_zero,mul_one] at b
    apply b.trans
    dsimp only [mass,stretch]
    rw [sub_zero,add_zero,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right r) (by positivity))
      (prod _ (by norm_num)) (by positivity) (by positivity)
  intro m
  have pl : (p:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd dp ((ZMod.natCast_eq_zero_iff ..).mp m))
  have cap : (p:ℝ)^(1+(1:ℝ)) ≤ ((d*x.1:ℕ):ℝ)*(d*x.2:ℕ) := by
    rw [one_add_one_eq_two,Real.rpow_two,sq]
    exact mul_le_mul (pl.trans dl) (pl.trans dk) (by positivity) (by positivity)
  rw [physical_zero]
  apply (g p _ _ cap).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left l) (by positivity))
    (prod _ le_rfl) (by positivity) (by positivity)

theorem bad_box (hk : κ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (v : Quad), Positive v →
    ∀ j : Pair, bad p j → ‖box p κ (dilation j.1 j.2 v) 0‖ ≤
      C * (p:ℝ)^(-(7:ℝ)) * (cheap j.1 * cheap j.2) := by
  obtain ⟨D,d,h⟩ := coarse_coeff hk
  refine ⟨D*D,by positivity,?_⟩
  intro p _ v pos j m
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨l,fl⟩ := h p j.1 v.1 pos.1.1 pos.1.2
  obtain ⟨r,fr⟩ := h p j.2 v.2 pos.2.1 pos.2.2
  have u := cheap_nonneg j.1
  have e := cheap_nonneg j.2
  have exp : (p:ℝ)^(-(7:ℝ)) = (p:ℝ)^(-(9:ℝ)) * (p:ℝ)^(2:ℝ) := by
    rw [← Real.rpow_add pp];norm_num
  rw [box,norm_mul,exp]
  rcases m with a|b
  · exact (mul_le_mul (fl a) r (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul l (fr b) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem pairCut_bound (H K : ℝ) (x : Pair) : ‖pairCut H K x‖ ≤ 1 := by
  have w (y : ℝ) : ‖(hurwitzOrbitWindow y:ℂ)‖ ≤ 1 := by
    obtain ⟨l,r⟩ := hurwitz_orbit_window_bounds y
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
  rw [pairCut,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (w _)).trans (w _)

theorem size_grid (p : ℕ) : ((grid p).card:ℝ) ≤ (p:ℝ)^(4:ℝ) := by
  let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  have b : X.card ≤ p*p := by
    apply (card_filter_le _ _).trans
    rw [card_product,Nat.card_Ioc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have e : (grid p).card ≤ p^4 := by
    rw [grid,card_product]
    exact (Nat.mul_le_mul b b).trans_eq (by ring)
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast e

theorem bad_residue :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (H K V U : ℝ) (j : Pair), bad p j →
    ‖residuePiece p H K V U j‖ ≤ C * (p:ℝ)^(-(3:ℝ)) * (cheap j.1 * cheap j.2) := by
  obtain ⟨L,l,f⟩ := bad_box (by norm_num : (0:ℕ)≤1)
  obtain ⟨R,r,g⟩ := bad_box (by norm_num : (1:ℕ)≤1)
  refine ⟨L+R,by positivity,?_⟩
  intro p _ H K V U j m
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let D := (L+R) * (p:ℝ)^(-(7:ℝ)) * (cheap j.1 * cheap j.2)
  have dn : 0 ≤ D := by unfold D cheap;positivity
  have point (i : Quad) (hi : i∈grid p) :
      ‖(pairCut H K i.1 * pairCut V U (switch i).2) * pairKernel p (switch i)
        (fun κ => box p κ (dilation j.1 j.2 (switch i)) 0)‖ ≤ D := by
    have a := grid_positive p i hi
    have w : ‖pairCut H K i.1 * pairCut V U (switch i).2‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pairCut_bound _ _ _)).trans (pairCut_bound _ _ _)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) w).trans
    apply (YoungWu.hz_normalized_kernel (top p (switch i)) (bottom p (switch i))
      (fun κ => box p κ (dilation j.1 j.2 (switch i)) 0)).trans
    exact (add_le_add (f p _ a j m) (g p _ a j m)).trans_eq (by unfold D;ring)
  rw [residuePiece]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (size_grid p) dn).trans_eq
  rw [show (p:ℝ)^(-(3:ℝ)) = (p:ℝ)^(4:ℝ) * (p:ℝ)^(-(7:ℝ)) by
    rw [←Real.rpow_add pp];norm_num]
  unfold D;ring

end YoungWu.Band

open Real Finset
namespace YoungWu.Band
open private YoungWu.common_residue_count from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle

theorem product_count_large {ε:ℝ} (ep:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (p V N:ℕ) [Fact p.Prime],V≤p^4 → N≤p^4 →
    ∀ (S T:Finset ℕ),S⊆Icc 1 V → T⊆Icc 1 N → ∀ c:ZMod p,
    ((((S×ˢT).filter (fun z=>(z.1:ZMod p)*(z.2:ZMod p)=c)).card:ℝ)≤
      C*(p:ℝ)^ε*(1+(V:ℝ)*N/p)) := by
  obtain ⟨C,cp,divs⟩:=QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/8 by linarith)
  refine ⟨C,cp.le,fun p V N _ vp np S T hS hT c=>?_⟩
  let A:=(S×ˢT).filter (fun z=>(z.1:ZMod p)*(z.2:ZMod p)=c)
  let B:=(Icc 1 (V*N)).filter (fun n:ℕ=>(n:ZMod p)=c)
  let f:ℕ×ℕ→ℕ:=fun z=>z.1*z.2
  have fB {z:ℕ×ℕ} (hz:z∈A):f z∈B:=by
    obtain ⟨st,eq⟩:=mem_filter.mp hz
    obtain ⟨s,t⟩:=mem_product.mp st
    obtain ⟨s0,sV⟩:=mem_Icc.mp (hS s)
    obtain ⟨t0,tN⟩:=mem_Icc.mp (hT t)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos s0 t0,Nat.mul_le_mul sV tN⟩,by simpa [f] using eq⟩
  have fiber (n:ℕ) (hn:n∈B) : (A.filter fun z=>f z=n).card≤n.divisors.card:=by
    have pos:=((mem_Icc.mp (mem_filter.mp hn).1).1 : 0<n)
    apply card_le_card_of_injOn Prod.fst
    · intro z hz;have eq: z.1*z.2=n:=(mem_filter.mp hz).2
      exact Nat.mem_divisors.mpr ⟨⟨z.2,eq.symm⟩,(by omega)⟩
    · rintro ⟨x,y⟩ hx ⟨x',y'⟩ hy eq
      change x=x' at eq;subst x'
      have ex:x*y=n:=(mem_filter.mp hx).2
      have ey:x*y'=n:=(mem_filter.mp hy).2
      have x0:0<x:=(mem_Icc.mp (hS (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1)).1
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left x0 (ex.trans ey.symm))
  have pp:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have single (n:ℕ) (hn:n∈B):((A.filter fun z=>f z=n).card:ℝ)≤C*(p:ℝ)^ε:=by
    obtain ⟨lo,hi⟩:=mem_Icc.mp (mem_filter.mp hn).1
    apply (Nat.cast_le.mpr (fiber n hn)).trans ((divs n (by omega)).trans _)
    apply mul_le_mul_of_nonneg_left _ cp.le
    have le:n≤p^8:=(hi.trans (Nat.mul_le_mul vp np)).trans_eq (by ring)
    apply (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le : (n:ℝ)≤(p:ℝ)^8) (by linarith : 0≤ε/8)).trans_eq
    rw [←rpow_natCast_mul pp.le];congr 1;ring
  have nc:(B.card:ℝ)≤1+(V:ℝ)*N/p:=by
    have hi:=YoungWu.common_residue_count (p:=p) (V*N) c
    apply (Nat.cast_le.mpr hi).trans
    push_cast
    have div:((V*N/p:ℕ):ℝ)≤(V:ℝ)*N/p:=by
      rw [le_div_iff₀ pp];exact_mod_cast Nat.div_mul_le_self (V*N) p
    linarith only [div]
  change (A.card:ℝ)≤_
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=B) (fun _ h=>fB h),Nat.cast_sum]
  apply (sum_le_sum single).trans
  rw [sum_const,nsmul_eq_mul,mul_comm];exact mul_le_mul_of_nonneg_left nc (by positivity)

variable {p : ℕ} [Fact p.Prime]

theorem rawF_point (p κ k v h u : ℕ) [Fact p.Prime] :
    ‖rawF p κ k v h u‖ ≤
      (if (v:ZMod p)*(h:ZMod p)=(k:ZMod p)*(u:ZMod p) then (1:ℝ) else 0) +
      (if (v:ZMod p)*(h:ZMod p)= -((k:ZMod p)*(u:ZMod p)) then (1:ℝ) else 0) + 2/p := by
  let A := (h:ZMod p)*(v:ZMod p)
  let B := (k:ZMod p)*(u:ZMod p)
  let W (l : ℕ) : ℂ := if l=κ then 1 else 0
  let m := ((p-1:ℕ):ℂ)
  have two : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have nn : m ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Fact.out : p.Prime).two_le;omega)
  have small : ‖m⁻¹‖ ≤ 2/p := by
    unfold m
    rw [norm_inv,Complex.norm_natCast,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one,
      ← one_div,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have w (j : ℕ) : ‖W j‖ ≤ 1 := by unfold W;split <;> simp
  have a : ‖(W 0+W 1)/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le ..).trans ((add_le_add (w 0) (w 1)).trans_eq (by norm_num))
  have b : ‖(W 0-W 1)/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_sub_le ..).trans ((add_le_add (w 0) (w 1)).trans_eq (by norm_num))
  have single (c : Prop) [Decidable c] (x : ℂ) (hx : ‖x‖ ≤ 1) :
      ‖m⁻¹*((if c then m else 0)*x)‖ ≤ (if c then (1:ℝ) else 0) := by
    split
    · rwa [←mul_assoc,inv_mul_cancel₀ nn,one_mul]
    simp
  rw [mul_comm (v:ZMod p)]
  change ‖m⁻¹ * primeParityKernel A B W‖ ≤
    (if A=B then (1:ℝ) else 0) + (if A= -B then (1:ℝ) else 0) + 2/p
  rw [primeParityKernel]
  by_cases z : A=0 ∨ B=0
  · rw [ite_eq_left z,mul_zero,norm_zero]
    split_ifs <;> positivity
  rw [ite_eq_right z,mul_sub,mul_add]
  simp only [show B=A ↔ A=B from eq_comm,show B= -A ↔ A= -B by constructor <;> intro hz <;> rw [hz,neg_neg]]
  apply (norm_sub_le ..).trans
  apply add_le_add ((norm_add_le ..).trans (add_le_add (single (A=B) _ a) (single (A= -B) _ b)))
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (w 0)).trans small

theorem primitiveF_point (p κ k v h u : ℕ) [Fact p.Prime] :
    ‖primitiveF p κ k v h u‖ ≤ ‖rawF p κ k v h u‖ := by
  unfold primitiveF;split
  · exact le_rfl
  rw [norm_zero];exact norm_nonneg _

set_option maxHeartbeats 2000000 in
theorem absolute_pairs {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (I : HurwitzCrossBox),
      I.B ≤ p^4 → I.X ≤ p^4 → ∀ κ k u : ℕ,
      ‖∑ v∈Ioc I.A I.B, ∑ h∈Ioc I.x I.X, primitiveF p κ k v h u‖ ≤
        C*(p:ℝ)^ε*(1+(I.B:ℝ)*I.X/p) := by
  obtain ⟨D,d,f⟩ := product_count_large ep
  refine ⟨2*D+2,by positivity,?_⟩
  intro p _ I bp xp κ k u
  let S := Ioc I.A I.B
  let T := Ioc I.x I.X
  let P := S ×ˢ T
  have hS : S ⊆ Icc 1 I.B := fun _ h =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩
  have hT : T ⊆ Icc 1 I.X := fun _ h =>
    mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩
  let R := (I.B:ℝ)*I.X/p
  have hit (c : ZMod p) :
      (∑ z∈P, if (z.1:ZMod p)*(z.2:ZMod p)=c then (1:ℝ) else 0) ≤ D*(p:ℝ)^ε*(1+R) := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact f p _ _ bp xp S T hS hT c
  have size : (P.card:ℝ) ≤ (I.B:ℝ)*I.X := by
    have s : S.card ≤ I.B := by simp [S]
    have t : T.card ≤ I.X := by simp [T]
    unfold P
    rw [card_product,Nat.cast_mul]
    exact_mod_cast Nat.mul_le_mul s t
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have rem : (∑ _z∈P, (2:ℝ)/p) ≤ 2*(p:ℝ)^ε*(1+R) := by
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (2:ℝ)/p)).trans
    calc
      _ = 2 * 1 * R := by unfold R;ring
      _ ≤ _ := by
        have rn : 0 ≤ R := by unfold R;positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.one_le_rpow po ep.le) (by norm_num))
          (le_add_of_nonneg_left zero_le_one) rn (by positivity)
  let F : ℕ × ℕ → ℂ := fun i => primitiveF p κ k i.1 i.2 u
  have eq : (∑ z∈P, F z) = ∑ v∈Ioc I.A I.B, ∑ h∈Ioc I.x I.X, primitiveF p κ k v h u :=
    Finset.sum_product S T F
  rw [←eq]
  apply (norm_sum_le ..).trans
  have point (i : ℕ × ℕ) (_ : i∈P) :
      ‖F i‖ ≤ (if (i.1:ZMod p)*(i.2:ZMod p)=(k:ZMod p)*(u:ZMod p) then (1:ℝ) else 0) +
        (if (i.1:ZMod p)*(i.2:ZMod p)= -((k:ZMod p)*(u:ZMod p)) then (1:ℝ) else 0) + 2/p :=
    (primitiveF_point p κ k i.1 i.2 u).trans (rawF_point p κ k i.1 i.2 u)
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add (hit ((k:ZMod p)*(u:ZMod p))) (hit (-((k:ZMod p)*(u:ZMod p))))) rem).trans_eq (by unfold R;ring)

end YoungWu.Band

namespace YoungWu.Band

theorem axis_fourth {q H K τ : ℝ} (q2 : 2 ≤ q) (ts : τ ≤ 1/100)
    (hp : 0 < H) (ks : 1/2 ≤ K) (hk : H*K ≤ q^(1+τ)) :
    2*H ≤ q^4 := by
  have po : 1 ≤ q := by linarith
  have h2 : q^(1+τ) ≤ q^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le po (by linarith)
  have hh : 2*H ≤ 4*q^2 := by
    nlinarith only [hk,h2,mul_le_mul_of_nonneg_left ks hp.le]
  apply hh.trans
  rw [show q^4=q^2*q^2 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

set_option maxHeartbeats 800000 in
theorem primitiveF_absolute {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ},
      τ ≤ 1/100 → 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) → ∀ (N κ : ℕ),
      OnBoxes N H K V U (primitiveF p κ) (Real.sqrt (H*K*V*U) *
        (C*(p:ℝ)^ε*(Real.sqrt (H*K*V*U)/p + (K*U)/Real.sqrt (H*K*V*U)))) := by
  obtain ⟨D,d,f⟩ := absolute_pairs ep
  refine ⟨16*D,by positivity,?_⟩
  intro p _ τ H K V U ts hs ks vs us hk vu N κ I m
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have p2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have pp : 0 < (p:ℝ) := by linarith
  have bx : I.B ≤ p^4 := by exact_mod_cast m.BV.trans (axis_fourth p2 ts vp us vu)
  have xx : I.X ≤ p^4 := by exact_mod_cast m.XH.trans (axis_fourth p2 ts hp ks hk)
  have ck : ((Ioc I.a I.b).card:ℝ) ≤ 2*K := by
    apply le_trans _ m.bK
    exact_mod_cast (by simp : (Ioc I.a I.b).card ≤ I.b)
  have cu : ((Ioc I.y I.Y).card:ℝ) ≤ 2*U := by
    apply le_trans _ m.YU
    exact_mod_cast (by simp : (Ioc I.y I.Y).card ≤ I.Y)
  let Z := Real.sqrt (H*K*V*U)
  have zn : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have zz : Z^2 = H*K*V*U := Real.sq_sqrt (by positivity)
  have e : I.value (primitiveF p κ) =
      ∑ k∈Ioc I.a I.b, ∑ u∈Ioc I.y I.Y, ∑ v∈Ioc I.A I.B, ∑ h∈Ioc I.x I.X,
        primitiveF p κ k v h u := by
    rw [HurwitzCrossBox.value]
    apply sum_congr rfl
    intro k _
    simp_rw [sum_comm (s:=Ioc I.x I.X) (t:=Ioc I.y I.Y)]
    rw [sum_comm]
  rw [e]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun k _ => (norm_sum_le ..).trans
    (sum_le_sum (fun u _ => f p I bx xx κ k u)))).trans
  simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ 2*K * (2*U * (D * (p:ℝ)^ε * (1+(2*V)*(2*H)/p))) := by
      have bv := m.BV
      have xh := m.XH
      gcongr
    _ ≤ 2*K * (2*U * (D * (p:ℝ)^ε * (4+(2*V)*(2*H)/p))) := by gcongr;norm_num
    _ = Z*(16*D*(p:ℝ)^ε*(Z/p+K*U/Z)) := by
      rw [mul_left_comm Z, mul_add Z, ←mul_div_assoc, ←mul_div_assoc, ←sq,zz]
      field_simp;ring

end YoungWu.Band

open Complex Finset
open scoped Classical

namespace YoungWu.Band

variable {p N : ℕ} [Fact p.Prime] {H K V U T δ σ ρ : ℝ}

noncomputable def selectedF (b : Bool) (p : ℕ) [Fact p.Prime] (κ : ℕ) : Matrix :=
  if b then primitiveF p κ else rawF p κ

noncomputable def selectedSide (b : Bool) (p : ℕ) [Fact p.Prime] (T : ℝ) : Quad → ℂ :=
  if b then primitiveSide p T else sideTerm p T

noncomputable def component (b : Bool) (p : ℕ) [Fact p.Prime] (T : ℝ) (j : Pair) (v : Quad) :=
  if b then grouped p T (v,j) else if j = (1,1) then sideTerm p T v else 0

def allowed (b : Bool) (p : ℕ) (j : Pair) : Prop :=
  if b then ¬ ((j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0) else j=(1,1)

theorem allowed_positive {b : Bool} {j : Pair} (m : allowed b p j) :
    0 < j.1 ∧ 0 < j.2 := by
  cases b
  · change j=(1,1) at m;subst j;decide
  change ¬ ((j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0) at m
  exact ⟨Nat.pos_of_ne_zero (fun e => m (.inl (by simp [e]))),
    Nat.pos_of_ne_zero (fun e => m (.inr (by simp [e])))⟩

theorem component_sum (b : Bool) (p : ℕ) [Fact p.Prime] (tp : 0 < T) (v : Quad) :
    HasSum (fun j => component b p T j v) (selectedSide b p T v) := by
  cases b
  · exact hasSum_ite_eq (1,1) (sideTerm p T v)
  exact ((side_reindex p tp).summable.prod_factor v).hasSum

theorem cut_component_sum (b : Bool) (p : ℕ) [Fact p.Prime] (tp : 0 < T)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) :
    HasSum (fun j => cutTotal H K V U (component b p T j))
      (cutTotal H K V U (selectedSide b p T)) := by
  obtain ⟨N,hn⟩ := exists_nat_gt (2*H+2*K+2*V+2*U)
  have eq := cutTotal_finite (N:=N) hp kp vp up (by linarith) (by linarith)
    (by linarith) (by linarith)
  simp_rw [eq]
  exact hasSum_sum (fun v _ => (component_sum b p tp v).mul_left _)

theorem no_component (b : Bool) (p : ℕ) [Fact p.Prime] (T H K V U : ℝ) (j : Pair)
    (m : ¬allowed b p j) : cutTotal H K V U (component b p T j) = 0 := by
  have eq (v : Quad) : component b p T j v = 0 := by
    cases b
    · change ¬ j = (1,1) at m
      simp [component,m]
    have z : (j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0 := not_not.mp m
    simp [component,grouped,z]
  simp [cutTotal,eq]

theorem raw_reorder (N : ℕ) (f : Quad → ℂ) :
    (∑ v∈rawGrid N, f v) = ∑ v∈rawGrid N, f (transpose v) := by
  let S := Ioc 0 (N-1)
  simp only [rawGrid,Finset.sum_product,transpose]
  change (∑ h∈S,∑ k∈S,∑ v∈S,∑ u∈S,f ((h,k),(v,u))) =
    ∑ k∈S,∑ v∈S,∑ h∈S,∑ u∈S,f ((h,k),(v,u))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem separate_kernel (x y : ZMod p) (F : ℕ → ℂ) :
    ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel x y F =
    ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel x y (fun i => if i=0 then 1 else 0) * F 0 +
    ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel x y (fun i => if i=1 then 1 else 0) * F 1 := by
  simp only [primeParityKernel,ite_true,ite_eq_right Nat.zero_ne_one,ite_eq_right Nat.one_ne_zero]
  by_cases z : x = 0 ∨ y = 0
  · simp only [ite_eq_left z,mul_zero,zero_mul,add_zero]
  simp only [ite_eq_right z]
  ring

theorem separate (p : ℕ) [Fact p.Prime] (v : Quad) (F : ℕ → ℂ) :
    pairKernel p v F =
      rawF p 0 v.1.2 v.2.1 v.1.1 v.2.2 * F 0 + rawF p 1 v.1.2 v.2.1 v.1.1 v.2.2 * F 1 :=
  separate_kernel (top p v) (bottom p v) F

theorem component_eq {b : Bool} {j : Pair} {v : Quad} (m : allowed b p j) (h : Positive v) :
    component b p T j v =
      selectedF b p 0 v.1.2 v.2.1 v.1.1 v.2.2 * side p T 0 (dilation j.1 j.2 v) +
      selectedF b p 1 v.1.2 v.2.1 v.1.1 v.2.2 * side p T 1 (dilation j.1 j.2 v) := by
  obtain ⟨l,r⟩ := allowed_positive m
  cases b
  · change j=(1,1) at m
    subst j
    simp [component,sideTerm,separate,selectedF,dilation,stretch]
  change ¬ ((j.1:ZMod p)=0 ∨ (j.2:ZMod p)=0) at m
  by_cases a : v.1.1.Coprime v.1.2 ∧ v.2.2.Coprime v.2.1
  · have mem : (v,j)∈indexSet := ⟨⟨h,a.1,a.2.symm⟩,l,r⟩
    have proj (κ : ℕ) :
        selectedF true p κ v.1.2 v.2.1 v.1.1 v.2.2 = rawF p κ v.1.2 v.2.1 v.1.1 v.2.2 := by
      change (if v.1.1.Coprime v.1.2 ∧ v.2.2.Coprime v.2.1 then
        rawF p κ v.1.2 v.2.1 v.1.1 v.2.2 else 0) = _
      rw [if_pos a]
    simp [component,grouped,mem,m,separate,proj]
  have n : (v,j)∉indexSet := fun e => a ⟨e.1.2.1,e.1.2.2.symm⟩
  simp [component,grouped,n,selectedF,primitiveF,a]

theorem neg_edge {κ : ℕ} (hk : κ ≤ 1) (p : ℕ) [NeZero p] (tp : 0 < T)
    (dp : 0 < δ) (ds : δ ≤ 1/2) (v : Quad) :
    side p T κ v = -edge T (-δ) (box p κ v) := by
  rw [side,← (box_strip hk v).high_same tp dp ds]
  rfl

set_option maxHeartbeats 800000 in
theorem component_rectangle (b : Bool) (p : ℕ) [Fact p.Prime] (tp : 0 < T)
    (dp : 0 < δ) (ds : δ ≤ 1/2) (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hn : 2*H < N) (kn : 2*K < N) (vn : 2*V < N) (un : 2*U < N)
    {j : Pair} (m : allowed b p j) :
    cutTotal H K V U (component b p T j) =
      -(rectangularEdge p 0 N H K V U T (-δ) j.1 j.2 (selectedF b p 0) +
        rectangularEdge p 1 N H K V U T (-δ) j.1 j.2 (selectedF b p 1)) := by
  rw [cutTotal_finite hp kp vp up hn kn vn un]
  change (∑ v∈rawGrid N,fourCut H K V U v * component b p T j v) = _
  rw [raw_reorder,rectangularEdge,rectangularEdge,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [component_eq m (raw_positive N i hi),neg_edge (by norm_num : (0:ℕ)≤1) p tp dp ds,
    neg_edge (by norm_num : (1:ℕ)≤1) p tp dp ds]
  dsimp only [rawCoefficient,transpose,fourCut,pairCut]
  ring

end YoungWu.Band

open Real Finset

namespace YoungWu.Band

noncomputable def divisorPair (σ ρ : ℝ) (j : Pair) : ℝ :=
  divisorPrice σ j.1 * divisorPrice ρ j.2

theorem divisorPair_nonneg (σ ρ : ℝ) (j : Pair) : 0 ≤ divisorPair σ ρ j := by
  unfold divisorPair divisorPrice;positivity

theorem divisorPair_sum {σ ρ : ℝ} (sp : 0 < σ) (rp : 0 < ρ) :
    Summable (divisorPair σ ρ) :=
  summable_mul_of_summable_norm (divisor_sum sp).norm (divisor_sum rp).norm

set_option maxHeartbeats 800000 in
theorem cut_rectangle {δ σ ρ : ℝ} (dp : 0 < δ) (ds : δ ≤ 1/2) (sp : 0 < σ) (rp : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (p : ℕ) [Fact p.Prime] {H K V U T B : ℝ},
    0 < H → 0 < K → 0 < V → 0 < U → 0 < T → 0 ≤ B →
    (∀ N κ : ℕ, κ≤1 → OnBoxes N H K V U (selectedF b p κ) (Real.sqrt (H*K*V*U)*B)) →
    ‖cutTotal H K V U (selectedSide b p T)‖ ≤
      C * (T^2*K*U/(H*V))^(-δ) * (H*K/p)^(-σ) * (V*U/p)^(-ρ) * B := by
  have ad : |-δ| ≤ 1/2 := by rwa [abs_neg,abs_of_pos dp]
  obtain ⟨L,l,f⟩ := rectangle_transfer (by norm_num : (0:ℕ)≤1) ad (neg_ne_zero.mpr dp.ne') sp rp
  obtain ⟨R,r,g⟩ := rectangle_transfer (by norm_num : (1:ℕ)≤1) ad (neg_ne_zero.mpr dp.ne') sp rp
  let D := ∑' j, divisorPair σ ρ j
  have dn : 0 ≤ D := tsum_nonneg (divisorPair_nonneg _ _)
  refine ⟨(L+R)*D,by positivity,?_⟩
  intro b p _ H K V U T B hp kp vp up tp bn test
  obtain ⟨N,hn⟩ := exists_nat_gt (2*H+2*K+2*V+2*U)
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let A := (L+R) * (T^2*K*U/(H*V))^(-δ) * (H*K/p)^(-σ) * (V*U/p)^(-ρ) * B
  have point (j : Pair) :
      ‖cutTotal H K V U (component b p T j)‖ ≤ A * divisorPair σ ρ j := by
    by_cases m : allowed b p j
    · obtain ⟨u,v⟩ := allowed_positive m
      rw [component_rectangle (N:=N) b p tp dp ds hp kp vp up
          (by linarith) (by linarith) (by linarith) (by linarith) m,norm_neg]
      apply (norm_add_le ..).trans
      exact (add_le_add (f p N u v hp kp vp up tp _ bn (test N 0 (by norm_num)))
        (g p N u v hp kp vp up tp _ bn (test N 1 (by norm_num)))).trans_eq
        (by unfold A divisorPair;ring)
    rw [no_component _ _ _ _ _ _ _ _ m,norm_zero]
    exact mul_nonneg (by unfold A;positivity) (divisorPair_nonneg _ _ _)
  exact ((cut_component_sum b p tp hp kp vp up).norm_le_of_bounded
    ((divisorPair_sum sp rp).hasSum.mul_left A) point).trans_eq (by unfold A D;ring)

end YoungWu.Band

open Real

namespace YoungWu.Band

variable {H K V U T τ q : ℝ}

noncomputable def speed (H K V U : ℝ) : ℝ := Real.sqrt (H*V/(K*U))

noncomputable def attenuation (H K V U T : ℝ) : ℝ := min 1 (speed H K V U / T)

theorem speed_pos (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) :
    0 < speed H K V U := Real.sqrt_pos.mpr (by positivity)

theorem attenuation_pos (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (tp : 0 < T) : 0 < attenuation H K V U T :=
  lt_min zero_lt_one (div_pos (speed_pos hp kp vp up) tp)

theorem speed_price (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) (tp : 0 < T) :
    (T^2*K*U/(H*V))^(-(1/2):ℝ) = speed H K V U / T := by
  rw [Real.rpow_neg_eq_inv_rpow, ←Real.sqrt_eq_rpow,
    show (T^2*K*U/(H*V))⁻¹ = (H*V/(K*U))/T^2 by field_simp,
    Real.sqrt_div (by positivity),Real.sqrt_sq tp.le,speed]

theorem speed_volume (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) :
    speed H K V U * (K*U) = Real.sqrt (H*K*V*U) ∧
    speed H K V U * Real.sqrt (H*K*V*U) = H*V := by
  have first : speed H K V U * (K*U) = Real.sqrt (H*K*V*U) := by
    calc
      _ = Real.sqrt (H*V/(K*U))*Real.sqrt ((K*U)^2) := by
        rw [Real.sqrt_sq (mul_pos kp up).le];rfl
      _ = _ := by
        rw [←Real.sqrt_mul (by positivity)]
        congr 1;field_simp
  refine ⟨first,?_⟩
  rw [←first,←mul_assoc,←sq,speed,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem short_price (q2 : 2 ≤ q) (ts : τ ≤ 1/100) (tp : 0 < τ) (tone : 1 ≤ T)
    (hs : 1/2 ≤ H) (ks : 1/2 ≤ K) (vs : 1/2 ≤ V) (us : 1/2 ≤ U)
    (hk : H*K ≤ q^(1+τ)) (vu : V*U ≤ q^(1+τ)) :
    (T^2*K*U/(H*V))^(-τ) ≤ q^(8*τ) := by
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have pp : 0 < q := by linarith
  have t0 : 0 < T := by linarith
  have h : 2*H ≤ q^4 := axis_fourth q2 ts hp ks hk
  have v : 2*V ≤ q^4 := axis_fourth q2 ts vp us vu
  rw [Real.rpow_neg_eq_inv_rpow,inv_div,
    show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast_mul pp.le]
  apply Real.rpow_le_rpow (by positivity) _ tp.le
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (q^4/2)*(q^4/2) := by gcongr <;> linarith
    _ = q^8 * (1^2*(1/2)*(1/2)) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 600000 in
theorem moderated (tp : 0 < τ) (ts : τ ≤ 1/100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (p : ℕ) [Fact p.Prime] {H K V U T B : ℝ},
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) → 1 ≤ T → 0 ≤ B →
      (∀ N κ : ℕ, κ≤1 → OnBoxes N H K V U (selectedF b p κ) (Real.sqrt (H*K*V*U)*B)) →
      ‖cutTotal H K V U (selectedSide b p T)‖ ≤
        C * (p:ℝ)^(10*τ) * (attenuation H K V U T * B) := by
  obtain ⟨L,l,f⟩ := cut_rectangle (by norm_num : (0:ℝ)<1/2) le_rfl tp tp
  obtain ⟨R,r,g⟩ := cut_rectangle tp (by linarith) tp tp
  refine ⟨(L+R)*(4^τ*4^τ),by positivity,?_⟩
  intro b p _ H K V U T B hs ks vs us hk vu tone bn test
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have p2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have po : 1 ≤ (p:ℝ) := by linarith
  have pp : 0 < (p:ℝ) := by linarith
  have t0 : 0 < T := by linarith
  have an := attenuation_pos hp kp vp up t0
  have h₁ := radial_price pp hs ks tp
  have h₂ := radial_price pp vs us tp
  have common : ‖cutTotal H K V U (selectedSide b p T)‖ ≤
      (L+R) * ((p:ℝ)^(8*τ) * attenuation H K V U T) *
        (H*K/p)^(-τ) * (V*U/p)^(-τ) * B := by
    by_cases lo : speed H K V U/T ≤ 1
    · apply (f b p hp kp vp up t0 bn test).trans
      rw [speed_price hp kp vp up t0,←show attenuation H K V U T = speed H K V U/T from min_eq_right lo]
      have e : 1 ≤ (p:ℝ)^(8*τ) := one_le_rpow po (by positivity)
      have t := le_mul_of_one_le_left an.le e
      have ll : L ≤ L+R := le_add_of_nonneg_right r
      gcongr
    apply (g b p hp kp vp up t0 bn test).trans
    rw [show attenuation H K V U T = 1 from min_eq_left (le_of_not_ge lo),mul_one]
    have e := short_price p2 ts tp tone hs ks vs us hk vu
    have rr : R ≤ L+R := le_add_of_nonneg_left l
    gcongr
  apply common.trans
  calc
    _ ≤ (L+R) * ((p:ℝ)^(8*τ) * attenuation H K V U T) *
        (4^τ * (p:ℝ)^τ) * (4^τ * (p:ℝ)^τ) * B := by gcongr
    _ = _ := by
      rw [show 10*τ=8*τ+τ+τ by ring, Real.rpow_add pp (8*τ+τ),Real.rpow_add pp (8*τ)]
      ring

end YoungWu.Band

namespace YoungWu.Band

open Finset

theorem crude_boxes (b : Bool) (p : ℕ) [Fact p.Prime] {H K V U : ℝ}
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U) (N κ : ℕ) :
    OnBoxes N H K V U (selectedF b p κ)
      (Real.sqrt (H*K*V*U) * (48*Real.sqrt (H*K*V*U))) := by
  intro I m
  have p2 : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have q : (2:ℝ)/p ≤ 1 := (div_le_one (by linarith : 0 < (p:ℝ))).mpr p2
  have each (k v h u : ℕ) : ‖selectedF b p κ k v h u‖ ≤ 3 := by
    have a : ‖selectedF b p κ k v h u‖ ≤ ‖rawF p κ k v h u‖ := by
      cases b
      · exact le_rfl
      exact primitiveF_point _ _ _ _ _ _
    apply (a.trans (rawF_point p κ k v h u)).trans
    split_ifs <;> linarith
  have card {a b : ℕ} {S : ℝ} (h : (b:ℝ) ≤ 2*S) : ((Ioc a b).card:ℝ) ≤ 2*S := by
    apply le_trans _ h
    exact_mod_cast (by simp : (Ioc a b).card ≤ b)
  rw [HurwitzCrossBox.value]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun k _ => (norm_sum_le ..).trans (sum_le_sum (fun v _ =>
    (norm_sum_le ..).trans (sum_le_sum (fun h _ => (norm_sum_le ..).trans
      (sum_le_sum (fun u _ => each k v h u)))))))).trans
  simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ 2*K*(2*V*(2*H*(2*U*3))) := by gcongr <;> apply card <;> first
      | exact m.bK
      | exact m.BV
      | exact m.XH
      | exact m.YU
    _ = _ := by rw [mul_left_comm (Real.sqrt _) 48,←sq,Real.sq_sqrt (by positivity)];ring

theorem high_axis_price {q A τ : ℝ} (po : 1 ≤ q) (tp : 0 < τ) (m : q^(1+τ) ≤ A) :
    A^2 * (A/q)^(-(2+4/τ)) ≤ q^(-(2:ℝ)) := by
  have pp := zero_lt_one.trans_le po
  have ap := (Real.rpow_pos_of_pos pp (1+τ)).trans_le m
  have n : q^τ ≤ A/q := by
    rw [le_div_iff₀ pp,←Real.rpow_add_one pp.ne']
    rwa [add_comm]
  calc
    _ = q^2 * (A/q)^(-(4/τ)) := by
      rw [neg_add,Real.rpow_add (by positivity),Real.rpow_neg (by positivity) (2:ℝ),
        Real.rpow_two]
      field_simp
    _ ≤ q^2 * (q^τ)^(-(4/τ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) n (by
        have : 0 < 4/τ := by positivity
        linarith)) (sq_nonneg _)
    _ = _ := by
      rw [←Real.rpow_two,←Real.rpow_mul pp.le,←Real.rpow_add pp]
      congr 1;field_simp;ring

theorem high_area_price {q A B H V T τ : ℝ} (po : 1 ≤ q) (tp : 0 < τ)
    (ts : τ ≤ 1/100) (tone : 1 ≤ T) (m : q^(1+τ) ≤ A) (n : 1/4 ≤ B)
    (hp : 0 < H) (vp : 0 < V) (h : H ≤ 2*A) (v : V ≤ 2*A) :
    H*V/T * (A/q)^(-(2+4/τ)) * (B/q)^(-τ) ≤ (4*4^τ)*q^(-(1:ℝ)) := by
  have pp := zero_lt_one.trans_le po
  have bp : 0 < B := by linarith
  have ap : 0 < A := by linarith
  have r : (B/q)^(-τ) ≤ 4^τ*q^τ := by
    rw [Real.rpow_neg_eq_inv_rpow,inv_div,←Real.mul_rpow (by norm_num) pp.le]
    exact Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ bp).mpr (by linarith only [mul_le_mul_of_nonneg_left n pp.le])) tp.le
  have t : H*V/T ≤ 4*A^2 := by
    apply (div_le_self (by positivity) tone).trans
    exact (mul_le_mul h v vp.le (by positivity)).trans_eq (by ring)
  calc
    _ ≤ 4*A^2 * (A/q)^(-(2+4/τ)) * (4^τ*q^τ) := by gcongr
    _ = 4 * (A^2 * (A/q)^(-(2+4/τ))) * (4^τ*q^τ) := by ring
    _ ≤ 4 * q^(-(2:ℝ)) * (4^τ*q^τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (high_axis_price po tp m)
        (by norm_num)) (by positivity)
    _ = 4*4^τ*q^(-2+τ) := by rw [Real.rpow_add pp];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le po (by linarith))
      (by positivity)

set_option maxHeartbeats 500000 in
theorem large_cell {τ : ℝ} (tp : 0 < τ) (ts : τ ≤ 1/100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (p : ℕ) [Fact p.Prime] {H K V U T : ℝ},
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U → 1 ≤ T →
      (p:ℝ)^(1+τ) ≤ max (H*K) (V*U) →
      ‖cutTotal H K V U (selectedSide b p T)‖ ≤ C*(p:ℝ)^(-(1:ℝ)) := by
  have ap : 0 < 2+4/τ := by positivity
  obtain ⟨L,l,f⟩ := cut_rectangle (by norm_num : (0:ℝ)<1/2) le_rfl ap tp
  obtain ⟨R,r,g⟩ := cut_rectangle (by norm_num : (0:ℝ)<1/2) le_rfl tp ap
  refine ⟨(L+R)*48*(4*4^τ),by positivity,?_⟩
  intro b p _ H K V U T hs ks vs us tone m
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have t0 := zero_lt_one.trans_le tone
  have t : (T^2*K*U/(H*V))^(-(1/2):ℝ) * Real.sqrt (H*K*V*U) = H*V/T := by
    rw [speed_price hp kp vp up t0,div_mul_eq_mul_div,(speed_volume hp kp vp up).2]
  have nn : 0 ≤ 48*Real.sqrt (H*K*V*U) := by positivity
  have test := fun N κ (_ : κ≤1) => crude_boxes b p hp kp vp up N κ
  rcases le_total (V*U) (H*K) with d|d
  · rw [max_eq_left d] at m
    have a := high_area_price po tp ts tone m (by nlinarith : 1/4 ≤ V*U)
      hp vp (by nlinarith) (by nlinarith)
    apply (f b p hp kp vp up t0 nn test).trans
    calc
      _ = L*48*(H*V/T * (H*K/p)^(-(2+4/τ)) * (V*U/p)^(-τ)) := by rw [←t];ring
      _ ≤ (L+R)*48*((4*4^τ)*(p:ℝ)^(-(1:ℝ))) :=
        mul_le_mul (by linarith) a (by positivity) (by positivity)
      _ = _ := by ring
  rw [max_eq_right d] at m
  have a := high_area_price po tp ts tone m (by nlinarith : 1/4 ≤ H*K)
    hp vp (by nlinarith) (by nlinarith)
  apply (g b p hp kp vp up t0 nn test).trans
  calc
    _ = R*48*(H*V/T * (V*U/p)^(-(2+4/τ)) * (H*K/p)^(-τ)) := by rw [←t];ring
    _ ≤ (L+R)*48*((4*4^τ)*(p:ℝ)^(-(1:ℝ))) :=
      mul_le_mul (by linarith) a (by positivity) (by positivity)
    _ = _ := by ring

end YoungWu.Band

namespace YoungWu.Band

variable {H K V U q τ : ℝ}

theorem volume_radial (po : 1 ≤ q) (_hp : 0 < H) (_kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hk : H*K ≤ q^(1+τ)) (vu : V*U ≤ q^(1+τ)) :
    Real.sqrt (H*K*V*U)/q ≤ q^τ := by
  have pp := zero_lt_one.trans_le po
  rw [div_le_iff₀ pp,←Real.rpow_add_one pp.ne',add_comm τ 1]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    rw [mul_assoc (H*K) V U,sq]
    exact mul_le_mul hk vu (by positivity) (by positivity)⟩

theorem attenuated_volume (po : 1 ≤ q) (tp : 0 < τ)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hk : H*K ≤ q^(1+τ)) (vu : V*U ≤ q^(1+τ))
    (branch : H*V ≤ K*U*q^(4/7:ℝ) ∨ 16*H*K*V*U ≤ q^(13/7:ℝ)) :
    attenuation H K V U (q^(5/14:ℝ)) * (Real.sqrt (H*K*V*U)/q + K*U/Real.sqrt (H*K*V*U)) ≤
      2*q^(-(1/14)+τ) := by
  have pp := zero_lt_one.trans_le po
  let a := attenuation H K V U (q^(5/14:ℝ))
  have ap : 0 < a := attenuation_pos hp kp vp up (by positivity)
  have sl : a ≤ speed H K V U/q^(5/14:ℝ) := min_le_right _ _
  let Z := Real.sqrt (H*K*V*U)
  have zp : 0 < Z := Real.sqrt_pos.mpr (by positivity)
  have one : a * (K*U/Z) ≤ q^(-(1/14)+τ) := by
    calc
      _ ≤ speed H K V U/q^(5/14:ℝ)*(K*U/Z) :=
        mul_le_mul_of_nonneg_right sl (by positivity)
      _ = q^(-(5/14):ℝ) := by
        rw [div_mul_div_comm,(speed_volume hp kp vp up).1,Real.rpow_neg pp.le]
        change Z/(q^(5/14:ℝ)*Z) = _
        field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le po (by linarith)
  have two : a * (Z/q) ≤ q^(-(1/14)+τ) := by
    rcases branch with l|r
    · have sp : speed H K V U ≤ q^(2/7:ℝ) := by
        rw [speed,Real.sqrt_le_iff,←Real.rpow_mul_natCast pp.le]
        constructor
        · positivity
        rw [div_le_iff₀ (mul_pos kp up)]
        norm_num;linarith only [l]
      have short : a ≤ q^(-(1/14):ℝ) := by
        apply sl.trans
        rw [show -(1/14:ℝ)=2/7-5/14 by norm_num,Real.rpow_sub pp]
        exact div_le_div_of_nonneg_right sp (by positivity)
      rw [Real.rpow_add pp]
      exact mul_le_mul short (volume_radial po hp kp vp up hk vu) (by positivity) (by positivity)
    have z : Z ≤ q^(13/14:ℝ) := by
      rw [show Z=Real.sqrt (H*K*V*U) from rfl,Real.sqrt_le_iff,←Real.rpow_mul_natCast pp.le]
      constructor
      · positivity
      norm_num
      linarith only [r,show 0 < H*K*V*U by positivity]
    apply (mul_le_of_le_one_left (by positivity : 0 ≤ Z/q)
      (show a ≤ 1 from min_le_left _ _)).trans
    rw [div_le_iff₀ pp,←Real.rpow_add_one pp.ne']
    exact z.trans (Real.rpow_le_rpow_of_exponent_le po (by linarith))
  rw [mul_add,two_mul]
  exact add_le_add two one

theorem small_cell (tp : 0 < τ) (ts : τ ≤ 1/100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {H K V U : ℝ},
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      (H*V ≤ K*U*(p:ℝ)^(4/7:ℝ) ∨ 16*H*K*V*U ≤ (p:ℝ)^(13/7:ℝ)) →
      ‖cutTotal H K V U (primitiveSide p ((p:ℝ)^(5/14:ℝ)))‖ ≤
        C*(p:ℝ)^(-(1/14)+12*τ) := by
  obtain ⟨A,a,g⟩ := moderated tp ts
  obtain ⟨D,d,f⟩ := primitiveF_absolute tp
  refine ⟨2*A*D,by positivity,?_⟩
  intro p _ H K V U hs ks vs us hk vu branch
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le po
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  let T := (p:ℝ)^(5/14:ℝ)
  have t : 1 ≤ T := Real.one_le_rpow po (by norm_num)
  let R := Real.sqrt (H*K*V*U)/p + K*U/Real.sqrt (H*K*V*U)
  have n : 0 ≤ D*(p:ℝ)^τ*R := by unfold R;positivity
  apply (g true p hs ks vs us hk vu t n
    (fun N κ _ => f ts hs ks vs us hk vu N κ)).trans
  calc
    _ = A*(p:ℝ)^(10*τ)*(D*(p:ℝ)^τ)*(attenuation H K V U T * R) := by ring
    _ ≤ A*(p:ℝ)^(10*τ)*(D*(p:ℝ)^τ)*(2*(p:ℝ)^(-(1/14)+τ)) :=
      mul_le_mul_of_nonneg_left (attenuated_volume po tp hp kp vp up hk vu branch) (by positivity)
    _ = _ := by
      rw [show -(1/14)+12*τ = 10*τ+τ+(-(1/14)+τ) by ring,
        Real.rpow_add pp (10*τ+τ),Real.rpow_add pp (10*τ)]
      ring

end YoungWu.Band

open Real Finset
open scoped Classical

namespace YoungWu.Band

variable {p : ℕ} [Fact p.Prime] {H K V U T τ ε : ℝ}

theorem primitive_zero {v : Quad} (bad : ¬ visible v) (p : ℕ) [Fact p.Prime] (T : ℝ) :
    primitiveSide p T v = 0 := by
  have z (j : Pair) : grouped p T (v,j) = 0 := by
    have n : (v,j)∉indexSet := fun e => bad e.1
    rw [grouped,ite_eq_right n]
  simp [primitiveSide,z]

set_option maxHeartbeats 800000 in
theorem gridSide_eq (m : HurwitzCrossSlice p τ H K V U)
    (ts : τ ≤ 1/8) (big : 64 ≤ (p:ℝ)^(1/7:ℝ)) (T : ℝ) :
    gridSide p H K V U T = cutTotal H K V U (primitiveSide p T) := by
  have h := m.inside ts big
  have v := m.flip.inside ts big
  have k := m.kp
  have u := m.up
  have hk := m.hk
  have vu := m.vu
  let X := (Ioc 0 (p-1)) ×ˢ (Ioc 0 (p-1))
  have sub : grid p ⊆ X ×ˢ X := by
    intro i hi
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hi).1).1,
      (mem_filter.mp (mem_product.mp hi).2).1⟩
  have van (i : Quad) (mem : i∈X ×ˢ X) (not_mem : i∉grid p) :
      weight H K V U i * primitiveSide p T (switch i) = 0 := by
    have n : ¬ visible (switch i) := by
      intro a
      exact not_mem (mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp mem).1,a.2.1⟩,
        mem_filter.mpr ⟨(mem_product.mp mem).2,a.2.2.symm⟩⟩)
    rw [primitive_zero n,mul_zero]
  rw [gridSide,sum_subset sub van,cutTotal_finite m.hp m.kp m.vp m.up h
    (by linarith) v (by linarith)]
  simp only [X,sum_product,weight,pairCut,switch,fourCut]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  exact sum_comm

noncomputable def takeCentral (q H K V U : ℝ) : Bool :=
  decide (K*U*q^(5/7:ℝ) < H*V)

theorem take_offset (q H K V U : ℝ) :
    offset (takeCentral q H K V U) = turn q H K V U := by
  by_cases h : H*V ≤ K*U*q^(5/7:ℝ)
  · simp [offset,takeCentral,turn,h,not_lt.mpr h]
  simp [offset,takeCentral,turn,h,lt_of_not_ge h]

noncomputable def peakSum (p : ℕ) [Fact p.Prime] (H K V U : ℝ) : ℂ :=
  ∑ w : Bool, ∑ z : Bool, hurwitzCrossPeakCell p H K V U w z

noncomputable def orbitSum (p : ℕ) [Fact p.Prime] (H K V U : ℝ) : ℂ :=
  ∑ w : Bool, ∑ z : Bool, hurwitzOrbitCell p H K V U w z

theorem peakSum_eq (p : ℕ) [Fact p.Prime] (H K V U : ℝ) :
    peakSum p H K V U =
      if HurwitzCrossPeak p H K V U then orbitSum p H K V U else 0 := by
  by_cases m : HurwitzCrossPeak p H K V U <;>
    simp [peakSum,hurwitzCrossPeakCell,orbitSum,m]

theorem four_signs (f : Bool → Bool → ℂ) {B : ℝ} (h : ∀ w z, ‖f w z‖ ≤ B) :
    ‖∑ w : Bool, ∑ z : Bool, f w z‖ ≤ 4*B := by
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun w _ => (norm_sum_le ..).trans (sum_le_sum (fun z _ => h w z)))).trans
  simp only [Fintype.sum_bool]
  linarith

theorem off_peak (tp : 0 < τ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {H K V U : ℝ},
      16 ≤ p → 64 ≤ (p:ℝ)^(1/7:ℝ) →
      (¬ (HurwitzCrossSlice p τ H K V U ∧ H*V ≤ K*U*(p:ℝ)^(6/7:ℝ))) →
      ‖peakSum p H K V U‖ ≤ C * (p:ℝ)^(-(1/14)+ε) := by
  obtain ⟨A,a,f⟩ := hurwitz_cross_slice_cost tp ep
  obtain ⟨B,b,g⟩ := hurwitz_cross_slice_cost (by norm_num : (0:ℝ)<1/8) ep
  refine ⟨4*(A+B),by positivity,?_⟩
  intro p _ H K V U p16 big out
  rw [peakSum_eq]
  by_cases peak : HurwitzCrossPeak p H K V U
  · rw [ite_eq_left peak,orbitSum,mul_assoc 4 (A+B)]
    apply four_signs
    intro w z
    have n : ¬HurwitzCrossSlice p τ H K V U := fun m => out ⟨m,peak.upperAngle.le⟩
    have r := f p p16 big peak.hp peak.kp peak.vp peak.up w z
    have s := g p p16 big peak.hp peak.kp peak.vp peak.up w z
    rw [hurwitzCrossSliceCell,ite_eq_right n,sub_zero] at r
    rw [hurwitzCrossSliceCell,ite_eq_left peak.toHurwitzCrossSlice] at s
    let F := hurwitzCrossSmoothDefect p H K V U w z
    calc
      _ = ‖F - (F - hurwitzOrbitCell p H K V U w z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le ..).trans ((add_le_add r s).trans_eq (by ring))
  rw [ite_eq_right peak,norm_zero];positivity

theorem compare_orbit (tp : 0 < τ) (ts : τ ≤ 1/8) (ep : 0 < ε) (te : τ ≤ ε/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {H K V U : ℝ},
      16 ≤ p → 64 ≤ (p:ℝ)^(1/7:ℝ) → HurwitzCrossSlice p τ H K V U →
      ‖(if takeCentral p H K V U then orbitSum p H K V U else 0) - peakSum p H K V U‖ ≤
        C * (p:ℝ)^(-(1/14)+ε) := by
  obtain ⟨C,c,g⟩ := hurwitz_cross_band_inverse ep
  refine ⟨4*C,by positivity,?_⟩
  intro p _ H K V U p16 big m
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [peakSum_eq,takeCentral,mul_assoc 4 C]
  by_cases peak : HurwitzCrossPeak p H K V U
  · simp only [ite_eq_left peak,decide_eq_true_eq,ite_eq_left peak.lowerAngle,sub_self,norm_zero]
    positivity
  rw [ite_eq_right peak,sub_zero]
  rcases HurwitzCrossSlice.peak_or_edges po tp.le ts m peak with l|⟨l,r⟩
  · simp only [decide_eq_true_eq,ite_eq_right (not_lt.mpr l),norm_zero]
    positivity
  by_cases m' : K*U*(p:ℝ)^(5/7:ℝ)<H*V
  · simp only [decide_eq_true_eq,ite_eq_left m',orbitSum]
    apply four_signs
    exact g p p16 big tp.le ts te (by norm_num) le_rfl m l r
  simp only [decide_eq_true_eq,ite_eq_right m',norm_zero]
  positivity

end YoungWu.Band
end

-- BandCells
section
open Real

namespace YoungWu.Band

variable {κ : ℕ} {a τ : ℝ}

set_option maxHeartbeats 600000 in
theorem lower_fixed (hk : κ ≤ 1) (tp : 0 < τ) (ts : τ ≤ 1/2000)
    (ha : |a| ≤ 1/2) (an : a ≠ 0) (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, HurwitzCrossSlice p τ H K V U →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*V ≤ K*U*(p:ℝ)^(6/7:ℝ) → turn p H K V U = a →
      ∀ {d e : ℕ}, 0 < d → 0 < e →
      ‖flexEdge p κ H K V U ((p:ℝ)^(5/14:ℝ)) a b d e‖ ≤
        C * (p:ℝ)^(-(1/14)+23*τ) * (divisorPrice τ d * divisorPrice τ e) := by
  obtain ⟨D,f,g⟩ := flex_transfer hk ha an tp tp
  obtain ⟨E,r,N,h⟩ := hurwitz_rt_flex_uniform tp ts b
    (1/2+τ+a) (1/2+τ-a) (1/2+τ+a) (1/2+τ-a)
  refine ⟨D * E * (4^τ*4^τ),by positivity,N,?_⟩
  intro p _ pn H K V U m hs ks vs us hi eq d e dp ep
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le po
  obtain ⟨x,l,u,angle,saving⟩ := lower_choice po m.hp m.kp m.vp m.up hi
  rw [eq] at saving
  let L := E * (p:ℝ)^((x-1/2)/2+21*τ)
  have test : FlexTest p H K V U b a τ τ L := by
    intro i j k r
    exact (h l u p pn m angle i j k r).trans_eq (by unfold L;ring)
  have t0 : 0 < (p:ℝ)^(5/14:ℝ) := by positivity
  apply (g p dp ep m.hp m.kp m.vp m.up t0 b (by unfold L;positivity : 0 ≤ L) test).trans
  let P := divisorPrice τ d * divisorPrice τ e
  have p0 : 0 ≤ P := by dsimp [P,divisorPrice];positivity
  have hp := m.hp
  have kp := m.kp
  have vp := m.vp
  have up := m.up
  have h₁ := radial_price pp hs ks tp
  have h₂ := radial_price pp vs us tp
  calc
    _ = D * E * P * ((((p:ℝ)^(5/14:ℝ))^2*K*U/(H*V))^a * (p:ℝ)^((x-1/2)/2)) *
        (H*K/p)^(-τ) * (V*U/p)^(-τ) * (p:ℝ)^(21*τ) := by
        unfold P L;rw [Real.rpow_add pp];ring
    _ ≤ D * E * P * (p:ℝ)^(-(1/14):ℝ) * (4^τ * (p:ℝ)^τ) *
        (4^τ * (p:ℝ)^τ) * (p:ℝ)^(21*τ) := by gcongr
    _ = _ := by
      rw [show -(1/14)+23*τ= -(1/14)+τ+τ+21*τ by ring]
      simp only [P,Real.rpow_add pp];ring

end YoungWu.Band

namespace YoungWu.Band

variable {κ : ℕ} {τ : ℝ}

theorem lower_turn (hk : κ ≤ 1) (tp : 0 < τ) (ts : τ ≤ 1/2000) (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, HurwitzCrossSlice p τ H K V U →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*V ≤ K*U*(p:ℝ)^(6/7:ℝ) →
      ∀ {d e : ℕ}, 0 < d → 0 < e →
      ‖flexEdge p κ H K V U ((p:ℝ)^(5/14:ℝ)) (turn p H K V U) b d e‖ ≤
        C * (p:ℝ)^(-(1/14)+23*τ) * (divisorPrice τ d * divisorPrice τ e) := by
  obtain ⟨L,l,M,f⟩ := lower_fixed hk tp ts (a:= -(1/2)) (by norm_num) (by norm_num) b
  obtain ⟨R,r,N,g⟩ := lower_fixed hk tp ts (a:= 1/2) (by norm_num) (by norm_num) b
  refine ⟨L+R,by positivity,max M N,?_⟩
  intro p _ pn H K V U m hs ks vs us top d e dp ep
  have nn : 0 ≤ divisorPrice τ d * divisorPrice τ e := by unfold divisorPrice;positivity
  rcases turn_cases p H K V U with a|a <;> rw [a]
  · exact (f p (by omega) m hs ks vs us top a dp ep).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right r)
        (by positivity)) nn)
  exact (g p (by omega) m hs ks vs us top a dp ep).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left l)
      (by positivity)) nn)

set_option maxHeartbeats 800000 in
theorem edge_piece_bound (tp : 0 < τ) (ts : τ ≤ 1/2000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, HurwitzCrossSlice p τ H K V U →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*V ≤ K*U*(p:ℝ)^(6/7:ℝ) →
      ∀ j : Pair, ¬ bad p j →
      ‖edgePiece p H K V U ((p:ℝ)^(5/14:ℝ)) (turn p H K V U) j‖ ≤
        C * (p:ℝ)^(-(1/14)+23*τ) * (divisorPrice τ j.1 * divisorPrice τ j.2) := by
  obtain ⟨A,a,Na,f⟩ := lower_turn (by norm_num : (0:ℕ)≤1) tp ts false
  obtain ⟨B,b,Nb,g⟩ := lower_turn (by norm_num : (1:ℕ)≤1) tp ts false
  obtain ⟨C,c,Nc,h⟩ := lower_turn (by norm_num : (0:ℕ)≤1) tp ts true
  obtain ⟨D,d,Nd,k⟩ := lower_turn (by norm_num : (1:ℕ)≤1) tp ts true
  refine ⟨(A+B+C+D)/2,by positivity,max (max Na Nb) (max Nc Nd),?_⟩
  intro p _ pn H K V U m hs ks vs us top j ok
  have jl : 0 < j.1 := Nat.pos_of_ne_zero (fun e => ok (.inl (by simp [e])))
  have jr : 0 < j.2 := Nat.pos_of_ne_zero (fun e => ok (.inr (by simp [e])))
  have aa := f p (by omega) m hs ks vs us top jl jr
  have bb := g p (by omega) m hs ks vs us top jl jr
  have cc := h p (by omega) m hs ks vs us top jl jr
  have dd := k p (by omega) m hs ks vs us top jl jr
  rw [edgePiece_signed,norm_div,Complex.norm_ofNat]
  have ab := (norm_add_le ..).trans (add_le_add aa bb)
  have abc := (norm_add_le ..).trans (add_le_add ab cc)
  have abcd := (norm_sub_le ..).trans (add_le_add abc dd)
  exact (div_le_div_of_nonneg_right abcd (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

noncomputable def errorBudget (τ : ℝ) (j : Pair) :=
  divisorPrice τ j.1 * divisorPrice τ j.2 + cheap j.1 * cheap j.2

theorem budget_sum (tp : 0 < τ) : Summable (errorBudget τ) :=
  (summable_mul_of_summable_norm (divisor_sum tp).norm (divisor_sum tp).norm).add
    (summable_mul_of_summable_norm cheap_sum.norm cheap_sum.norm)

theorem budget_pos (τ : ℝ) (j : Pair) : 0 ≤ errorBudget τ j := by
  unfold errorBudget divisorPrice cheap;positivity

set_option maxHeartbeats 800000 in
theorem grid_control (tp : 0 < τ) (ts : τ ≤ 1/2000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, HurwitzCrossSlice p τ H K V U →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*V ≤ K*U*(p:ℝ)^(6/7:ℝ) →
      ‖gridSide p H K V U ((p:ℝ)^(5/14:ℝ)) -
        (if takeCentral p H K V U then orbitSum p H K V U else 0)‖ ≤
        C * (p:ℝ)^(-(1/14)+23*τ) := by
  obtain ⟨A,a,N,f⟩ := edge_piece_bound tp ts
  obtain ⟨B,b,g⟩ := bad_residue
  let S := ∑' j, errorBudget τ j
  have s : 0 ≤ S := tsum_nonneg (budget_pos τ)
  refine ⟨(A+B)*S,by positivity,N,?_⟩
  intro p _ pn H K V U m hs ks vs us top
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le po
  let take := takeCentral p H K V U
  let T := (p:ℝ)^(5/14:ℝ)
  have t : 0 < T := by unfold T;positivity
  let D := (A+B)*(p:ℝ)^(-(1/14)+23*τ)
  have dn : 0 ≤ D := by unfold D;positivity
  have point (j : Pair) : ‖defect p H K V U T take j‖ ≤ D * errorBudget τ j := by
    have l : 0 ≤ divisorPrice τ j.1 * divisorPrice τ j.2 := by unfold divisorPrice;positivity
    have r := mul_nonneg (cheap_nonneg j.1) (cheap_nonneg j.2)
    rw [defect]
    by_cases badp : bad p j
    · rw [ite_eq_left badp,norm_neg]
      split
      · apply (g p H K V U j badp).trans
        exact mul_le_mul (mul_le_mul (le_add_of_nonneg_left a)
          (Real.rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity) (by positivity))
          (le_add_of_nonneg_left l) r dn
      rw [norm_zero]
      exact mul_nonneg dn (budget_pos _ _)
    rw [ite_eq_right badp,norm_neg,show offset take = turn p H K V U from take_offset ..]
    exact (f p pn m hs ks vs us top j badp).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b) (by positivity))
        (le_add_of_nonneg_right r) l dn)
  exact ((grid_defect p H K V U t take).norm_le_of_bounded
    ((budget_sum tp).hasSum.mul_left D) point).trans_eq (by unfold S D;ring)

set_option maxHeartbeats 800000 in
theorem balanced_cell (tp : 0 < τ) (ts : τ ≤ 1/2000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, 16 ≤ p → 64 ≤ (p:ℝ)^(1/7:ℝ) → HurwitzCrossSlice p τ H K V U →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*V ≤ K*U*(p:ℝ)^(6/7:ℝ) →
      ‖cutTotal H K V U (primitiveSide p ((p:ℝ)^(5/14:ℝ))) - peakSum p H K V U‖ ≤
        C * (p:ℝ)^(-(1/14)+23*τ) := by
  have t : τ ≤ 1/8 := by linarith
  obtain ⟨A,a,N,f⟩ := grid_control tp ts
  obtain ⟨B,b,g⟩ := compare_orbit tp t (by positivity : 0 < 23*τ) (by linarith)
  refine ⟨A+B,by positivity,N,?_⟩
  intro p _ pn H K V U p16 big m hs ks vs us top
  rw [←gridSide_eq m t big]
  have x := f p pn m hs ks vs us top
  have y := g p p16 big m
  have xy := (norm_add_le ..).trans (add_le_add x y)
  rw [sub_add_sub_cancel,←add_mul] at xy
  exact xy

end YoungWu.Band

open Real Finset
open scoped Classical

namespace YoungWu.Band

variable {ε τ : ℝ}

theorem eventual_cell_inputs :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p →
      16 ≤ p ∧ 64 ≤ (p:ℝ)^(1/7:ℝ) ∧ 500 ≤ Real.log p := by
  obtain ⟨M,f⟩ := hurwitz_cross_eventual_power (b:=64) (by norm_num : (0:ℝ)<1/7)
  obtain ⟨N,g⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 500)
  exact ⟨max 16 (max M N),fun p h => ⟨by omega,f p (by omega),g p (by omega)⟩⟩

theorem upper_moderate (tp : 0 < τ) (ts : τ ≤ 1/100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {H K V U : ℝ},
      500 ≤ Real.log p → 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      ‖cutTotal H K V U (sideTerm p ((p:ℝ)^(3/7:ℝ)))‖ ≤
        C*(p:ℝ)^(-(1/14)+12*τ) := by
  obtain ⟨C,c,f⟩ := rawF_upper tp
  obtain ⟨D,d,g⟩ := moderated tp ts
  refine ⟨D*C,by positivity,?_⟩
  intro p _ H K V U big hs ks vs us hk vu
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le po
  let T := (p:ℝ)^(3/7:ℝ)
  have tone : 1 ≤ T := Real.one_le_rpow po (by norm_num)
  have a : 0 < attenuation H K V U T :=
    attenuation_pos (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have n : 0 ≤ C*(p:ℝ)^(-(1/14)+τ+τ)/attenuation H K V U T := by positivity
  apply (g false p hs ks vs us hk vu tone n (f big tp.le ts hs ks vs us hk vu)).trans_eq
  rw [←mul_div_assoc (attenuation H K V U T),mul_div_cancel_left₀ _ a.ne',show -(1/14)+12*τ=10*τ+(-(1/14)+τ+τ) by ring,
    Real.rpow_add pp (10*τ)]
  ring

theorem upper_cell (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      ‖cutTotal H K V U (sideTerm p ((p:ℝ)^(3/7:ℝ)))‖ ≤
        C*(p:ℝ)^(-(1/14)+ε) := by
  let t := min (ε/12) (1/100)
  have tp : 0 < t := by unfold t;positivity
  have ts : t ≤ 1/100 := min_le_right ..
  have te : t ≤ ε/12 := min_le_left ..
  obtain ⟨C,c,f⟩ := upper_moderate tp ts
  obtain ⟨D,d,g⟩ := large_cell tp ts
  obtain ⟨N,b⟩ := eventual_cell_inputs
  refine ⟨C+D,by positivity,N,?_⟩
  intro p _ pn H K V U hs ks vs us
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  by_cases m : (p:ℝ)^(1+t) ≤ max (H*K) (V*U)
  · apply (g false p hs ks vs us (Real.one_le_rpow po (by norm_num : (0:ℝ)≤3/7)) m).trans
    exact mul_le_mul (le_add_of_nonneg_left c) (Real.rpow_le_rpow_of_exponent_le po
      (by linarith)) (by positivity) (by positivity)
  obtain ⟨x,y⟩ := max_lt_iff.mp (lt_of_not_ge m)
  apply (f p (b p pn).2.2 hs ks vs us x.le y.le).trans
  exact mul_le_mul (le_add_of_nonneg_right d) (Real.rpow_le_rpow_of_exponent_le po
    (by linarith)) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
theorem range_cover {p : ℕ} {H K V U τ : ℝ} (po : 1 ≤ (p:ℝ))
    (big : 64 ≤ (p:ℝ)^(1/7:ℝ)) (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hk : H*K < (p:ℝ)^(1+τ)) (vu : V*U < (p:ℝ)^(1+τ))
    (out : ¬ (HurwitzCrossSlice p τ H K V U ∧ H*V ≤ K*U*(p:ℝ)^(6/7:ℝ))) :
    (H*V ≤ K*U*(p:ℝ)^(4/7:ℝ) ∨ 16*H*K*V*U ≤ (p:ℝ)^(13/7:ℝ)) ∨
    K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V ∨
    (K*U*(p:ℝ)^(4/7:ℝ) ≤ H*V ∧
      (K*V*(p:ℝ)^(1/7:ℝ) ≤ 16*H*U ∨ U*H*(p:ℝ)^(1/7:ℝ) ≤ 16*V*K)) := by
  by_cases sm : H*V ≤ K*U*(p:ℝ)^(4/7:ℝ) ∨ 16*H*K*V*U ≤ (p:ℝ)^(13/7:ℝ)
  · exact .inl sm
  right
  obtain ⟨n,b⟩ := not_or.mp sm
  have a := lt_of_not_ge n
  by_cases top : K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V
  · exact .inl top
  right;refine ⟨a.le,?_⟩
  by_contra z
  have u := lt_of_not_ge (not_or.mp z).1
  have v := lt_of_not_ge (not_or.mp z).2
  have h : K*U*(p:ℝ)^(1/7:ℝ) < H*V :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le po (by norm_num : (1/7:ℝ)≤4/7))
      (mul_pos kp up).le).trans_lt a
  have left : 16*H*U<K*V*(p:ℝ)^(1/7:ℝ) := u
  have right : 16*K*V<H*U*(p:ℝ)^(1/7:ℝ) := by linarith only [v]
  have far : K*U*(p:ℝ)^(1/7:ℝ)<4*H*V := by linarith only [h,mul_pos hp vp]
  have rev : U*K*(p:ℝ)^(1/7:ℝ)<4*V*H := by linarith only [far]
  have l := HurwitzCrossSlice.ordered hp kp vp far right
  have r := HurwitzCrossSlice.ordered vp up hp rev (by linarith only [left])
  have high := lt_of_not_ge top
  apply out
  refine ⟨⟨hp,kp,vp,up,l,r,?_,far,left,right,?_,lt_of_not_ge b,hk,vu⟩,high.le⟩
  · linarith only [h,mul_le_mul_of_nonneg_left big (mul_pos kp up).le,mul_pos kp up]
  linarith only [high,mul_pos hp vp]

end YoungWu.Band

namespace YoungWu.Band

variable {ε τ : ℝ}

set_option maxHeartbeats 800000 in
theorem lower_moderate (tp : 0 < τ) (ts : τ ≤ 1/100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] {H K V U : ℝ},
      500 ≤ Real.log p → 64 ≤ (p:ℝ)^(1/7:ℝ) →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K < (p:ℝ)^(1+τ) → V*U < (p:ℝ)^(1+τ) →
      (¬ (HurwitzCrossSlice p τ H K V U ∧ H*V ≤ K*U*(p:ℝ)^(6/7:ℝ))) →
      ‖cutTotal H K V U (primitiveSide p ((p:ℝ)^(5/14:ℝ)))‖ ≤
        C*(p:ℝ)^(-(1/14)+12*τ) := by
  obtain ⟨A,a,small⟩ := small_cell tp ts
  obtain ⟨B,b,wide⟩ := primitiveF_upper tp
  obtain ⟨C,c,slender⟩ := primitiveF_slender tp
  obtain ⟨D,d,g⟩ := moderated tp ts
  let L := A+D*B+D*C
  have ln : 0 ≤ L := by unfold L;positivity
  refine ⟨L,ln,?_⟩
  intro p _ H K V U big p64 hs ks vs us hk vu out
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le po
  let T := (p:ℝ)^(5/14:ℝ)
  have tone : 1 ≤ T := Real.one_le_rpow po (by norm_num)
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have meet {E : ℝ} (en : 0 ≤ E) (le : D*E ≤ L)
      (test : ∀ N κ : ℕ, κ ≤ 1 → OnBoxes N H K V U (primitiveF p κ)
        (Real.sqrt (H*K*V*U)*(E*(p:ℝ)^(-(1/14)+τ+τ)))) :
      ‖cutTotal H K V U (primitiveSide p T)‖ ≤ L*(p:ℝ)^(-(1/14)+12*τ) := by
    have n : 0 ≤ E*(p:ℝ)^(-(1/14)+τ+τ) := by positivity
    apply (g true p hs ks vs us hk.le vu.le tone n test).trans
    calc
      _ ≤ D*(p:ℝ)^(10*τ)*(E*(p:ℝ)^(-(1/14)+τ+τ)) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left n (min_le_left _ _)) (by positivity)
      _ = D*E*(p:ℝ)^(-(1/14)+12*τ) := by
        rw [show -(1/14)+12*τ=10*τ+(-(1/14)+τ+τ) by ring,Real.rpow_add pp (10*τ)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right le (by positivity)
  have bn : 0 ≤ B := by linarith
  have cn : 0 ≤ C := by linarith
  rcases range_cover po p64 hp kp vp up hk vu out with low|hi|⟨lo,thin⟩
  · exact (small p hs ks vs us hk.le vu.le low).trans
      (mul_le_mul_of_nonneg_right (by unfold L;linarith [mul_nonneg d bn,mul_nonneg d cn])
        (by positivity))
  · exact meet bn (by unfold L;linarith [mul_nonneg d cn])
      (wide big tp.le ts hs ks vs us hk.le vu.le hi)
  exact meet cn (by unfold L;linarith [mul_nonneg d bn])
    (slender big tp.le ts hs ks vs us hk.le vu.le lo thin)

set_option maxHeartbeats 800000 in
theorem lower_cell (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ {H K V U : ℝ}, 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      ‖cutTotal H K V U (primitiveSide p ((p:ℝ)^(5/14:ℝ))) -
        (∑ w : Bool, ∑ z : Bool, hurwitzCrossPeakCell p H K V U w z)‖ ≤
        C*(p:ℝ)^(-(1/14)+ε) := by
  let t := min (ε/23) (1/2000)
  have tp : 0 < t := by unfold t;positivity
  have ts : t ≤ 1/2000 := min_le_right ..
  have te : t ≤ ε/23 := min_le_left ..
  have tx : t ≤ 1/100 := by linarith
  obtain ⟨A,a,M,f⟩ := balanced_cell tp ts
  obtain ⟨B,b,g⟩ := lower_moderate tp tx
  obtain ⟨C,c,h⟩ := large_cell tp tx
  obtain ⟨D,d,k⟩ := off_peak tp ep
  obtain ⟨N,u⟩ := eventual_cell_inputs
  refine ⟨A+B+C+D,by positivity,max M N,?_⟩
  intro p _ pn H K V U hs ks vs us
  obtain ⟨p16,big,lg⟩ := u p (by omega)
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  by_cases cell : HurwitzCrossSlice p t H K V U ∧ H*V ≤ K*U*(p:ℝ)^(6/7:ℝ)
  · apply (f p (by omega) p16 big cell.1 hs ks vs us cell.2).trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le po
      (by linarith)) (by positivity) (by positivity)
  apply (norm_sub_le ..).trans
  rw [add_mul]
  apply add_le_add _ (k p p16 big cell)
  by_cases m : (p:ℝ)^(1+t) ≤ max (H*K) (V*U)
  · apply (h true p hs ks vs us (Real.one_le_rpow po (by norm_num : (0:ℝ)≤5/14)) m).trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le po
      (by linarith)) (by positivity) (by positivity)
  obtain ⟨x,y⟩ := max_lt_iff.mp (lt_of_not_ge m)
  apply (g p lg big hs ks vs us x y cell).trans
  exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le po
    (by linarith)) (by positivity) (by positivity)

end YoungWu.Band
end

-- CrossConstant
section
open Real Finset
open scoped Classical
namespace YoungWu

noncomputable def hurwitzDirectionConstant:ℝ:=
  hurwitzModularForwardConstant+hurwitzCrossMainConstant

end YoungWu
end

-- CrossPeakReduction
section
open Real Finset
open scoped Classical
namespace YoungWu

theorem hurwitz_cross_peak_approx : HurwitzSliceApprox hurwitzCrossPeakCell:=by
  intro ε ep
  let τ:=min (ε/100) (1/2000)
  have tp:0<τ:=by unfold τ;positivity
  have ts:τ≤1/2000:=min_le_right ..
  have te:τ≤ε/100:=min_le_left ..
  obtain ⟨A,a0,N,low⟩:=hurwitz_orbit_flex_uniform (d:=5/14) le_rfl (by norm_num) tp ts
  obtain ⟨B,b0,high⟩:=hurwitz_cross_band_inverse ep
  obtain ⟨C,c0,fixed⟩:=hurwitz_cross_slice_cost (by norm_num:0<(1/8:ℝ)) ep
  obtain ⟨D,d0,shrink⟩:=hurwitz_cross_slice_cost tp ep
  obtain ⟨Q,q⟩:=hurwitz_cross_eventual_power (b:=64) (show (0:ℝ)<1/7 by norm_num)
  let R:=A+B+C+D
  have rn:0≤R:=by unfold R;positivity
  refine ⟨R,rn,max N (max 16 Q),?_⟩
  intro p _ pn H K V U hp kp vp up w z
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have p16:16≤p:=by omega
  have big:=q p (by omega)
  let T:=(p:ℝ)^(-(1/14)+ε:ℝ)
  have tn:0≤T:=by unfold T;positivity
  rw [hurwitzCrossPeakCell]
  split
  next peak=>
    have f:=fixed p p16 big hp kp vp up w z
    rw [hurwitzCrossSliceCell,ite_eq_left peak.toHurwitzCrossSlice] at f
    exact f.trans (mul_le_mul_of_nonneg_right (by unfold R;linarith) tn)
  next notPeak=>
    rw [sub_zero]
    have g:=shrink p p16 big hp kp vp up w z
    rw [hurwitzCrossSliceCell] at g
    split at g
    next m=>
      have triangle:=norm_add_le (hurwitzCrossSmoothDefect p H K V U w z-hurwitzOrbitCell p H K V U w z)
        (hurwitzOrbitCell p H K V U w z)
      rw [sub_add_cancel] at triangle
      apply triangle.trans
      apply le_trans _ (show D*T+(A+B)*T≤R*T by
        rw [←add_mul];exact mul_le_mul_of_nonneg_right (by unfold R;linarith) tn)
      apply add_le_add g
      rcases HurwitzCrossSlice.peak_or_edges po tp.le (by linarith) m notPeak with l|⟨l,r⟩
      · rw [show (5/7:ℝ)=2*(5/14) by norm_num] at l
        exact (low p (by omega) m l w z).trans (mul_le_mul (by linarith)
          (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity) (by positivity))
      exact (high p p16 big tp.le (by linarith) (by linarith) (by norm_num) le_rfl m l r w z).trans
        (mul_le_mul_of_nonneg_right (by linarith) tn)
    next _=>
      rw [sub_zero] at g
      exact g.trans (mul_le_mul_of_nonneg_right (by unfold R;linarith) tn)

theorem hurwitz_cross_peak_direction :
    HurwitzPrimeError (fun p _=>hurwitzFourDirectionRemainder p-hurwitzDirectionConstant-hurwitzCrossPeakMass p):=by
  intro ε ep
  obtain ⟨C,c,h⟩:=HurwitzSliceApprox.direction hurwitz_cross_peak_approx ε ep
  refine ⟨C,c,fun p _ hp=>?_⟩
  convert h p hp using 2;dsimp only [hurwitzDirectionConstant,hurwitzCrossPeakMass];ring

end YoungWu
end

-- RSPhysical
section
open Real Finset
namespace YoungWu.Band
noncomputable section

def bottomScale (p : ℕ) : ℝ := (p:ℝ)^(5/14:ℝ)
def topScale (p : ℕ) : ℝ := (p:ℝ)^(3/7:ℝ)

def peakAt (p : ℕ) [Fact p.Prime] (i : HurwitzCrossIndex) :=
  ∑ w : Bool, ∑ z : Bool, hurwitzCrossPeakCell p
    (hurwitzCrossSmoothScale i.1) (hurwitzCrossSmoothScale i.2.1)
    (hurwitzCrossSmoothScale i.2.2.1) (hurwitzCrossSmoothScale i.2.2.2) w z

def peak (p : ℕ) [Fact p.Prime] := ∑ i ∈ hurwitzCrossSmoothIndices p, peakAt p i

theorem peak_eq (p : ℕ) [Fact p.Prime] :
    hurwitzCrossPeakMass p = 2 * (peak p).re := by
  simp only [hurwitzCrossPeakMass,hurwitzCrossSliceTotal,hurwitzFourSignMass,hurwitzCrossSliceSum,
    peak,peakAt,Fintype.sum_bool,sum_add_distrib,Complex.add_re]
  ring

theorem scale_order (p : ℕ) [Fact p.Prime] :
    1 ≤ bottomScale p ∧ bottomScale p ≤ topScale p := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  exact ⟨one_le_rpow h (by norm_num),rpow_le_rpow_of_exponent_le h (by norm_num)⟩

theorem all_cells {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ‖sumCut p (primitiveSide p (bottomScale p)) - sumCut p (sideTerm p (topScale p)) -
        peak p‖ ≤ C * (p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨A,ha,m,f⟩ := lower_cell (half_pos ep)
  obtain ⟨B,hb,n,g⟩ := upper_cell (half_pos ep)
  obtain ⟨D,hd,r⟩ := hurwitz_cross_smooth_card (half_pos ep)
  refine ⟨D*(A+B),by positivity,max m n,?_⟩
  intro p inst np
  have pp := (Fact.out : p.Prime).pos
  have rp : 0 < (p:ℝ) := Nat.cast_pos.mpr pp
  rw [sub_right_comm,sumCut,peak,sumCut,← sum_sub_distrib,← sum_sub_distrib]
  have bound (i : HurwitzCrossIndex) :
      ‖cutAt i (primitiveSide p (bottomScale p)) - peakAt p i -
        cutAt i (sideTerm p (topScale p))‖ ≤
      (A+B)*(p:ℝ)^(-(1/14:ℝ)+ε/2) := by
    have h := hurwitz_cross_smooth_half i.1
    have k := hurwitz_cross_smooth_half i.2.1
    have v := hurwitz_cross_smooth_half i.2.2.1
    have u := hurwitz_cross_smooth_half i.2.2.2
    rw [add_mul]
    exact (norm_sub_le ..).trans (add_le_add (f p (by omega) h k v u) (g p (by omega) h k v u))
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun i _ => bound i)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (r pp) (by positivity)).trans_eq
  rw [show -(1/14:ℝ)+ε=ε/2+(-(1/14)+ε/2) by ring,Real.rpow_add rp (ε/2)]
  ring

theorem physical_match {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ‖average (bottomScale p) (topScale p) p - peak p‖ ≤
        C * (p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨A,ha,h⟩ := truncated_both
  obtain ⟨B,hb,N,g⟩ := all_cells ep
  refine ⟨2*A+B,by positivity,N,?_⟩
  intro p inst np
  obtain ⟨l,o⟩ := scale_order p
  have u := l.trans o
  have t := zero_lt_one.trans_le l
  let T := bottomScale p
  let U := topScale p
  let L := sumCut p (primitiveSide p T)
  let R := sumCut p (sideTerm p U)
  have e : average T U p - peak p =
      ((sideTotal p T - L) - (sideTotal p U - R)) + (L - R - peak p) := by
    rw [average_split p t (t.trans_le o)]
    ring
  rw [e]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add (h p l).2 (h p u).1)) (g p np)).trans
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have j := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le po
    (show (-2:ℝ) ≤ -(1/14)+ε by linarith)) ha
  linarith only [j]

end
end YoungWu.Band
end

-- RSConclusion
section
open Real Finset
namespace YoungWu.Band
open YoungWu.Angle
noncomputable section

theorem local_rp (p : ℕ) [Fact p.Prime] (large : 1344 ≤ p) (η : ℝ) :
    RA.LocalRP η p := by
  intro K hk w hw H i
  exact Heat.Hecke.rt_lam_bound H i Fact.out large

theorem geometric_bound {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ‖average (bottomScale p) (topScale p) p‖ ≤ C * (p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨A,ha,h⟩ := average_bound_rp ep
  obtain ⟨N,q⟩ := eventual_cell_inputs
  refine ⟨A,ha,max 1344 N,?_⟩
  intro p inst np
  exact h p (q p (by omega)).2.2 (local_rp p (by omega) _) le_rfl (scale_order p).2 le_rfl

theorem peak_saving : HurwitzPrimeError (fun p _ => hurwitzCrossPeakMass p) := by
  apply hurwitz_cross_eventual_primes
  intro ε ep
  obtain ⟨A,ha,m,h⟩ := physical_match ep
  obtain ⟨B,hb,n,g⟩ := geometric_bound ep
  refine ⟨2*(B+A),by positivity,max m n,?_⟩
  intro p inst np
  have b := h p (le_trans (le_max_left ..) np)
  have z := g p (le_trans (le_max_right ..) np)
  rw [peak_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.abs_re_le_norm _).trans
  have t := (norm_sub_le (average (bottomScale p) (topScale p) p)
      (average (bottomScale p) (topScale p) p - peak p)).trans (add_le_add z b)
  rw [sub_sub_cancel,← add_mul] at t
  exact t

end
end YoungWu.Band

namespace YoungWu
open private hz_prime_add from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers

theorem direction_rate :
    HurwitzPrimeError (fun p _ => hurwitzFourDirectionRemainder p - hurwitzDirectionConstant) := by
  simpa only [sub_add_cancel] using hz_prime_add hurwitz_cross_peak_direction Band.peak_saving

theorem direction_constant :
    ∃ c : ℝ, HurwitzPrimeError (fun p _ => hurwitzFourDirectionRemainder p - c) :=
  ⟨hurwitzDirectionConstant,direction_rate⟩

theorem young_wu_fourth_moment : frozen :=
  hurwitz_frozen_iff_direction_constant.mpr direction_constant

end YoungWu
end
