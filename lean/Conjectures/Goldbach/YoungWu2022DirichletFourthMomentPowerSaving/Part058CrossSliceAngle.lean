import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part057CrossGrid
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part046HeckeRegularProfileWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part047NarrowGridReconstruction
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part043HeckeCongruenceSlice
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

-- CrossSliceAngle
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu.HurwitzCrossBox.Support

variable {I:HurwitzCrossBox} {p:ℕ} {H K V U:ℝ} (v:I.Support p H K V U)
    (hp:0<H) (kp:0<K) (vp:0<V) (up:0<U)

include v up in
theorem near (h:4*H*V≤K*U*((p:ℝ)^(1/14:ℝ))^2):I.Near p:=by
  have H0:=lt_of_lt_of_le (show (0:ℝ)<I.X by exact_mod_cast Nat.zero_lt_of_lt v.xx) v.XH
  have Xb:(I.X:ℝ)*I.B≤K*U*((p:ℝ)^(1/14:ℝ))^2:=
    (mul_le_mul v.XH v.BV (by positivity) H0.le).trans (by linarith only [h])
  have a:=Xb.trans (mul_le_mul_of_nonneg_right (mul_le_mul v.lower.1 v.lower.2.2.2 up.le
    (by positivity)) (sq_nonneg _))
  unfold Near
  apply le_of_sq_le_sq _ (by unfold Z;positivity)
  rw [mul_pow I.Z,I.zsq]
  linarith only [mul_le_mul_of_nonneg_left a (by positivity:0≤(I.X:ℝ)*I.B)]

private theorem scaled {a b:ℝ} (pp:0<p) (a0:0≤a)
    (h:a*((p:ℝ)^(1/14:ℝ))^2≤64*b) (e:a*b=I.Z^2):
    a≤8*((p:ℝ)^(-(1/14):ℝ)*I.Z):=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  rw [rpow_neg pr.le,←div_eq_inv_mul,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by unfold Z;positivity)
  rw [mul_pow,mul_pow,←e]
  linarith only [mul_le_mul_of_nonneg_left h a0]

include v hp kp vp in
theorem far (h:K*U*((p:ℝ)^(1/14:ℝ))^2<4*H*V):
    (I.b:ℝ)*I.Y≤8*((p:ℝ)^(-(1/14):ℝ)*I.Z):=by
  refine scaled (b:=(I.X:ℝ)*I.B) ((Nat.zero_lt_of_lt v.xx).trans v.xp)
    (by positivity) ?_ (by rw [I.zsq];ring)
  have g:=mul_le_mul_of_nonneg_right (mul_le_mul v.bK v.YU (by positivity) (by positivity))
    (sq_nonneg ((p:ℝ)^(1/14:ℝ)))
  have b:=mul_le_mul v.lower.2.2.1 v.lower.2.1 vp.le (by positivity)
  linarith only [h,g,b,mul_pos hp vp]

include v kp up in
theorem slender (h:K*V*((p:ℝ)^(1/14:ℝ))^2≤16*H*U):
    (I.b:ℝ)*I.B≤8*((p:ℝ)^(-(1/14):ℝ)*I.Z):=by
  refine scaled (b:=(I.X:ℝ)*I.Y) ((Nat.zero_lt_of_lt v.xx).trans v.xp)
    (by positivity) ?_ (by rw [I.zsq];ring)
  have g:=mul_le_mul_of_nonneg_right (mul_le_mul v.bK v.BV (by positivity) (by positivity))
    (sq_nonneg ((p:ℝ)^(1/14:ℝ)))
  have b:=mul_le_mul v.lower.2.2.1 v.lower.2.2.2 up.le (by positivity)
  linarith only [h,g,b]

include v kp vp in
theorem wide (sep:I.Separated p) (e:16*K*U*(p:ℝ)^(6/7:ℝ)≤H*V):I.Wide p:=by
  have g:=mul_le_mul_of_nonneg_right (mul_le_mul v.bK v.YU (by positivity) (by positivity))
    (by positivity:0≤(p:ℝ)^(6/7:ℝ))
  have ha:H≤2*I.x:=v.lower.2.2.1.trans (by exact_mod_cast sep.dx')
  have va:V≤2*I.A:=v.lower.2.1.trans (by exact_mod_cast sep.dA')
  unfold Wide
  linarith only [g,e,mul_le_mul ha va vp.le (by positivity)]

include v hp kp up in
theorem small (e:16*H*K*V*U≤((p:ℝ)^(13/14:ℝ))^2):I.Small p:=by
  unfold Small
  rw [show (1-1/14:ℝ)=13/14 by norm_num]
  have a:=mul_le_mul v.bK v.XH (by positivity) (by positivity)
  have b:=mul_le_mul v.YU v.BV (by positivity) (by positivity)
  linarith only [mul_le_mul a b (by positivity) (by positivity),e]

end YoungWu.HurwitzCrossBox.Support
end

-- CrossSlice
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu

structure HurwitzCrossSlice (p:ℕ) (τ H K V U:ℝ):Prop where
  hp:0<H
  kp:0<K
  vp:0<V
  up:0<U
  hk:2*K≤H
  vu:2*U≤V
  gap:16*K*U≤H*V
  far:K*U*(p:ℝ)^(1/7:ℝ)<4*H*V
  left:16*H*U<K*V*(p:ℝ)^(1/7:ℝ)
  right:16*K*V<H*U*(p:ℝ)^(1/7:ℝ)
  angle:H*V<16*K*U*(p:ℝ)^(6/7:ℝ)
  volume:(p:ℝ)^(13/7:ℝ)<16*H*K*V*U
  first:H*K<(p:ℝ)^(1+τ)
  second:V*U<(p:ℝ)^(1+τ)

namespace HurwitzCrossSlice
variable {p:ℕ} {τ H K V U:ℝ}

theorem flip (m:HurwitzCrossSlice p τ H K V U):HurwitzCrossSlice p τ V U H K:=by
  refine ⟨m.vp,m.up,m.hp,m.kp,m.vu,m.hk,?_,?_,?_,?_,?_,?_,m.second,m.first⟩
  · linarith only [m.gap]
  · linarith only [m.far]
  · linarith only [m.right]
  · linarith only [m.left]
  · linarith only [m.angle]
  · linarith only [m.volume]

theorem aspect (m:HurwitzCrossSlice p τ H K V U):H<K*(p:ℝ)^(1/2:ℝ):=by
  have a:=m.hp;have b:=m.kp;have c:=m.vp;have d:=m.up
  have q:=mul_lt_mul_of_pos_left m.angle d
  have r:=mul_lt_mul_of_pos_right m.left (show 0<K*(p:ℝ)^(6/7:ℝ) by
    have pp:0<p:=by
      by_contra! l
      have t:=m.angle
      rw [Nat.eq_zero_of_le_zero l] at t
      norm_num [Real.zero_rpow] at t;exact (not_lt_of_ge (mul_pos a c).le) t
    positivity)
  have eq:(p:ℝ)^(1/7:ℝ)*(p:ℝ)^(6/7:ℝ)=(p:ℝ):=by
    rw [←rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,←rpow_mul_natCast (by positivity),show (1/2:ℝ)*(2:ℕ)=1 by norm_num,rpow_one]
  apply lt_of_mul_lt_mul_right _ (mul_pos c d).le
  linarith only [mul_lt_mul_of_pos_left q a,mul_lt_mul_of_pos_right r d,
    congrArg (fun x:ℝ=>K^2*V*U*x) eq]

theorem inside (m:HurwitzCrossSlice p τ H K V U) (t:τ≤1/8) (p16:64≤(p:ℝ)^(1/7:ℝ)):
    2*H<(p:ℝ):=by
  have pp:0<p:=by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l] at p16
    norm_num [Real.zero_rpow] at p16
  have pr:0<(p:ℝ):=by positivity
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  have b:4≤(p:ℝ)^(1/7:ℝ):=by linarith
  have h:=m.hp
  apply lt_of_pow_lt_pow_left₀ 2 pr.le
  calc
    _ = 4*(H*H):=by ring
    _ < 4*(H*K*(p:ℝ)^(1/2:ℝ)):=by linarith only [mul_lt_mul_of_pos_left m.aspect h]
    _ ≤ (p:ℝ)^(1/7:ℝ)*((p:ℝ)^(1+τ)*(p:ℝ)^(1/2:ℝ)):=by
      have:=m.kp;gcongr;exact m.first.le
    _ ≤ _:=by
      rw [←rpow_add pr,←rpow_add pr,←rpow_natCast]
      apply rpow_le_rpow_of_exponent_le po;push_cast;linarith

theorem ordered {D:ℝ} (hp:0<H) (kp:0<K) (vp:0<V)
    (far:K*U*D<4*H*V) (b:16*K*V<H*U*D):2*K≤H:=by
  by_contra! e
  have l:K*(U*D)<K*(8*V):=by linarith only [far,mul_lt_mul_of_pos_right e vp]
  have r:=lt_of_mul_lt_mul_left l kp.le
  linarith only [b,mul_lt_mul_of_pos_left r hp,mul_lt_mul_of_pos_right e vp]

theorem unbalanced {D:ℝ} (kp:0<K) (vp:0<V) (up:0<U)
    (d:64≤D) (far:K*U*D<4*H*V) (b:K*V*D≤16*H*U):2*K≤H:=by
  by_contra! e
  have l:K*(U*D)<K*(8*V):=by linarith only [far,mul_lt_mul_of_pos_right e vp]
  have r:=lt_of_mul_lt_mul_left l kp.le
  have t:K*(V*D)<K*(32*U):=by linarith only [b,mul_lt_mul_of_pos_right e up]
  linarith only [r,lt_of_mul_lt_mul_left t kp.le,mul_le_mul_of_nonneg_left d up.le,
    mul_le_mul_of_nonneg_left d vp.le,up]

end HurwitzCrossSlice

end YoungWu
end

-- CrossSliceOutside
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open HurwitzCrossBox HurwitzCrossSlice

set_option maxHeartbeats 850000 in

theorem hurwitz_cross_slice_outside {τ ε:ℝ} (t0:0<τ) (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] {H K V U:ℝ},
      16≤p → 64≤(p:ℝ)^(1/7:ℝ) → 0<H → 0<K → 0<V → 0<U →
      K*U*(p:ℝ)^(1/7:ℝ)<4*H*V → ¬HurwitzCrossSlice p τ H K V U →
      ∀w z:Bool,‖hurwitzCrossActualWindow p H K V U (w.xor z) w z‖≤C*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,thin⟩:=slender_price ep
  obtain ⟨D,d0,wide⟩:=hurwitz_cross_wide ep
  obtain ⟨E,e0,small⟩:=hurwitz_cross_wide_small ep
  obtain ⟨F,f0,high⟩:=Support.high t0
  let R:=C+D+E+F
  have rn:0≤R:=by unfold R;positivity
  refine ⟨R,rn,?_⟩
  intro p _ H K V U p16 large hp kp vp up far out w z
  have pp:0<p:=by omega
  have po:1≤(p:ℝ):=by exact_mod_cast pp
  have pr:0<(p:ℝ):=by positivity
  let T:=(p:ℝ)^(-(1/14)+ε:ℝ)
  have tp:0<T:=by unfold T;positivity
  have fs:F*(p:ℝ)^(-(1:ℝ))≤R*T:=by
    exact mul_le_mul (by unfold R;linarith) (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity) rn
  have cs:C*T≤R*T:=mul_le_mul_of_nonneg_right (by unfold R;linarith) tp.le
  have e:((p:ℝ)^(1/14:ℝ))^2=(p:ℝ)^(1/7:ℝ):=by rw [←rpow_mul_natCast pr.le];norm_num
  unfold hurwitzCrossActualWindow
  apply hurwitz_cross_window_bound hp kp vp up _ (by positivity)
  intro J m
  change ‖J.actual p (w.xor z) w z‖≤R*T
  by_cases off:J.X≤J.a ∨ J.B≤J.y
  · rw [(J.off pp off _ _ _).1,norm_zero];positivity
  obtain ⟨v,a⟩:=m.cut off
  rw [←(J.clipped pp (w.xor z) w z).1]
  let I:=J.clip
  change I.Valid p at v
  change I.Support p H K V U at a
  have rev:U*K*(p:ℝ)^(1/7:ℝ)<4*V*H:=by linarith only [far]
  by_cases u:K*V*(p:ℝ)^(1/7:ℝ)≤16*H*U
  · have t:=a.first (unbalanced kp vp up large far u)
    exact (thin v t (a.slender kp up (by rwa [e])) _ _ _).trans cs
  by_cases r:U*H*(p:ℝ)^(1/7:ℝ)≤16*V*K
  · have t:=a.flipped.first (unbalanced up hp kp large rev r)
    have b:=thin v.flipped t (a.flipped.slender up kp (by rwa [e])) (w.xor z) z w
    rw [actual_flip,RCLike.norm_conj] at b
    exact b.trans cs
  have l₁:16*H*U<K*V*(p:ℝ)^(1/7:ℝ):=lt_of_not_ge u
  have l₂:16*K*V<H*U*(p:ℝ)^(1/7:ℝ):=by linarith only [lt_of_not_ge r]
  have h:=ordered hp kp vp far l₂
  have g:=ordered vp up hp rev (by linarith only [l₁])
  have k:=a.separated h g
  have xp:=v.bpos.trans_le k.bx'
  have Ap:=v.ypos.trans_le k.ya
  by_cases u:16*K*U*(p:ℝ)^(6/7:ℝ)≤H*V
  · exact (wide p _ _ _ _ _ _ _ _ p16 xp v.xx.le k.dx' v.xp Ap v.AB.le k.dA' v.Bp k.bx' v.da k.ya v.dy
      (a.wide kp vp k u) w z).trans (mul_le_mul_of_nonneg_right (by unfold R;linarith) tp.le)
  by_cases b:16*H*K*V*U≤(p:ℝ)^(13/7:ℝ)
  · have eq:((p:ℝ)^(13/14:ℝ))^2=(p:ℝ)^(13/7:ℝ):=by rw [←rpow_mul_natCast pr.le];norm_num
    exact (small p _ _ _ _ _ _ _ _ p16 xp v.xx.le k.dx' v.xp Ap v.AB.le k.dA' v.Bp k.bx' v.da k.ya v.dy
      (a.small hp kp up (by rwa [eq])) w z).trans (mul_le_mul_of_nonneg_right (by unfold R;linarith) tp.le)
  by_cases l:(p:ℝ)^(1+τ)≤H*K
  · exact (high a hp kp l _ _ _).trans fs
  by_cases q:(p:ℝ)^(1+τ)≤V*U
  · have y:=high a.flipped vp up q (w.xor z) z w
    rw [actual_flip,RCLike.norm_conj] at y
    exact y.trans fs
  exfalso
  exact out ⟨hp,kp,vp,up,h,g,by linarith only [far,mul_le_mul_of_nonneg_left large (mul_pos kp up).le],
    far,l₁,l₂,lt_of_not_ge u,lt_of_not_ge b,lt_of_not_ge l,lt_of_not_ge q⟩

end YoungWu
end

-- OrbitFlexScale
section
open Real MeasureTheory Filter
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

namespace HurwitzCrossSlice

variable {p:ℕ} [Fact p.Prime] {τ H K V U:ℝ}

theorem flex_inside (m:HurwitzCrossSlice p τ H K V U) (ts:τ≤1/2000) (big:136≤(p:ℝ)^τ):
    2*H≤(↑(p-1:ℕ):ℝ) ∧ 2*K≤(↑(p-1:ℕ):ℝ):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have p2:2≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).two_le
  have hp:=m.hp
  have kp:=m.kp
  have b:16≤(p:ℝ)^τ:=by linarith
  have hh:4*H<(p:ℝ):=by
    apply lt_of_pow_lt_pow_left₀ 2 pp.le
    calc
      _=16*(H*H):=by ring
      _<16*(H*K*(p:ℝ)^(1/2:ℝ)):=by linarith only [mul_lt_mul_of_pos_left m.aspect hp]
      _≤(p:ℝ)^τ*((p:ℝ)^(1+τ)*(p:ℝ)^(1/2:ℝ)):=by gcongr;exact m.first.le
      _≤_:=by
        rw [←rpow_add pp,←rpow_add pp,←rpow_natCast]
        apply rpow_le_rpow_of_exponent_le po;push_cast;linarith
  rw [Nat.cast_sub (Fact.out:p.Prime).one_le,Nat.cast_one]
  constructor <;> linarith [m.hk]

theorem flex_upper (m:HurwitzCrossSlice p τ H K V U):H*K/p≤(p:ℝ)^τ:=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  rw [div_le_iff₀ pp,←rpow_add_one pp.ne']
  exact m.first.le.trans_eq (by rw [add_comm τ])

theorem flex_inverse (m:HurwitzCrossSlice p τ H K V U) (ts:τ≤1/2000) (big:136≤(p:ℝ)^τ):
    (H*K/p)⁻¹≤(p:ℝ)^(1/6:ℝ):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp:=m.hp
  have kp:=m.kp
  have vp:=m.vp
  have up:=m.up
  have h:=mul_le_mul_of_nonneg_right m.volume.le (show 0≤(p:ℝ)^(1/7:ℝ) by positivity)
  rw [←rpow_add pp,show (13/7:ℝ)+1/7=2 by norm_num,rpow_two] at h
  have e:(H*K/p)⁻¹≤16*(V*U/p)*(p:ℝ)^(1/7:ℝ):=by
    rw [inv_le_iff_one_le_mul₀ (by positivity:0<H*K/p)]
    field_simp;linarith only [h]
  apply e.trans
  have b:16≤(p:ℝ)^τ:=by linarith
  calc
    _≤(p:ℝ)^τ*(p:ℝ)^τ*(p:ℝ)^(1/7:ℝ):=by gcongr;exact m.flip.flex_upper
    _≤_:=by rw [←rpow_add pp,←rpow_add pp];apply rpow_le_rpow_of_exponent_le po;linarith

theorem flex_ratio (m:HurwitzCrossSlice p τ H K V U):
    sqrt (H*K/p)*sqrt (V*U/p)*(p:ℝ)^(1/14:ℝ)≤2*(H*V/p):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have hp:=m.hp
  have kp:=m.kp
  have vp:=m.vp
  have up:=m.up
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    ←rpow_mul_natCast pp.le,show (1/14:ℝ)*(2:ℕ)=1/7 by norm_num]
  field_simp
  linarith only [m.far]

theorem flex_upper_T (m:HurwitzCrossSlice p τ H K V U) (ts:τ≤1/2000) (big:136≤(p:ℝ)^τ):
    H*V/p≤(p:ℝ):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have vp:=m.vp
  have u:(↑(p-1:ℕ):ℝ)≤p:=by exact_mod_cast Nat.sub_le p 1
  rw [div_le_iff₀ pp]
  exact mul_le_mul (by linarith [(m.flex_inside ts big).1]) (by linarith [(m.flip.flex_inside ts big).1]) vp.le pp.le

end HurwitzCrossSlice

theorem hurwitz_flex_effective_scales {p H K V U d:ℝ} (pp:0<p) (kp:0<K) (up:0<U)
    (kh:K≤H) (uv:U≤V) (angle:H*V≤K*U*p^(2*d)):
    let x:=sqrt (p*K/H)
    let y:=sqrt (p*U/V)
    0<x ∧ 0<y ∧ x≤ sqrt p ∧ y≤ sqrt p ∧ p^(1-d)≤x*y:=by
  intro x y
  have hp:=kp.trans_le kh
  have vp:=up.trans_le uv
  have xp:0<x:=by dsimp only [x];positivity
  have yp:0<y:=by dsimp only [y];positivity
  refine ⟨xp,yp,sqrt_le_sqrt ((div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left kh pp.le)),
    sqrt_le_sqrt ((div_le_iff₀ vp).mpr (mul_le_mul_of_nonneg_left uv pp.le)),?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  dsimp only [x,y]
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),←rpow_mul_natCast pp.le,
    show (1-d)*(2:ℕ)=2-2*d by push_cast;ring,rpow_sub pp,rpow_two]
  field_simp
  linarith only [angle]

theorem hurwitz_flex_perturb {p H K V U η:ℝ}
    (pp:0<p) (kp:0<K) (up:0<U) (kh:K≤H) (uv:U≤V) (ep:0<η) (sm:η≤1/2):
    let x:=sqrt (p*K/H)
    let y:=sqrt (p*U/V)
    let α:=η*x^2/p
    let β:=η*y^2/p
    let δ:=16*η
    let r:=sqrt p
    ∀g,hurwitzPositiveBump α β η g≠0 →
      HurwitzRowPerturbation (K/r) (2*H/r) δ g ∧ HurwitzRowPerturbation (V/r) (2*U/r) δ g:=by
  intro x y α β δ r
  have rp:0<r:=sqrt_pos.mpr pp
  have hp:=kp.trans_le kh
  have vp:=up.trans_le uv
  have a:α=η*K/H:=by dsimp only [α,x];rw [sq_sqrt (by positivity)];field_simp
  have b:β=η*U/V:=by dsimp only [β,y];rw [sq_sqrt (by positivity)];field_simp
  have ax:0<α:=by rw [a];positivity
  have bx:0<β:=by rw [b];positivity
  have aa:α≤η:=by rw [a,div_le_iff₀ hp];gcongr
  have bb:β≤η:=by rw [b,div_le_iff₀ vp];gcongr
  have ab:α*β≤η:= (mul_le_mul aa (show β≤1 by linarith) bx.le ep.le).trans_eq (mul_one _)
  have margin:4*η≤δ:=by dsimp only [δ];linarith
  have e1:η≤δ:=by linarith only [margin,ep]
  have e2:2*η≤δ:=by linarith only [margin,ep]
  have long {h k:ℝ} (k0:0<k) (h0:0<h):
      2*h/r*(η*k/h)≤k/r*δ:=by
    dsimp only [δ];field_simp;norm_num
  have tiny {h k σ:ℝ} (kk:0≤k) (hbig:k≤h) (hp:0≤h) (ss:0≤σ) (sc:σ≤η):
      k/r*σ≤2*h/r*δ ∧ 2*k/r*σ≤h/r*δ:=by
    have zb:0≤δ:=by dsimp [δ];positivity
    constructor
    · gcongr
      · linarith
      · exact sc.trans e1
    · calc
        _=(k/r)*(2*σ):=by ring
        _≤(h/r)*δ:=by gcongr;linarith
  intro g ng
  constructor
  · exact hurwitz_bump_row_perturbation (by positivity) (by positivity) ax bx ep sm ab margin
      (by rw [a];exact long kp hp) (tiny kp.le kh hp.le bx.le bb).1 ng
  · apply hurwitz_bump_row_perturbation (by positivity) (by positivity) ax bx ep sm ab margin
      (tiny up.le uv vp.le ax.le aa).2 _ ng
    rw [b]
    dsimp only [δ];field_simp;norm_num

end YoungWu
end

-- OrbitFlexCost
section
open Real MeasureTheory Filter
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

private theorem flex_exp_cost {p q:ℝ} (po:1≤p) (qp:0<q) (inv:q⁻¹≤p^(1/6:ℝ)):
    hurwitzFlexCost q≤Real.exp 1*p^(5/12:ℝ):=by
  have pp:=zero_lt_one.trans_le po
  unfold hurwitzFlexCost
  rcases le_total 1 q with h|h
  · rw [abs_of_nonneg (Real.log_nonneg h),Real.exp_add,Real.exp_log qp]
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_rpow po (by norm_num)))
    rw [div_le_iff₀ (by positivity)]
    have sq:1≤ sqrt q:=by simpa using Real.sqrt_le_sqrt h
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right qp.le sq) (Real.exp_pos _).le
  · rw [abs_of_nonpos (Real.log_nonpos qp.le h),Real.exp_add,Real.exp_neg,Real.exp_log qp]
    have e:(q⁻¹)^(5/2:ℝ)=(q⁻¹)^2*(sqrt q)⁻¹:=by
      rw [show (5/2:ℝ)=2+1/2 by norm_num,rpow_add (by positivity),rpow_two,
        ←sqrt_eq_rpow,Real.sqrt_inv]
    calc
      _=Real.exp 1*(q⁻¹)^(5/2:ℝ):=by rw [e];field_simp
      _≤Real.exp 1*(p^(1/6:ℝ))^(5/2:ℝ):=by gcongr
      _=Real.exp 1*p^(5/12:ℝ):=by rw [←rpow_mul pp.le];norm_num

theorem hurwitz_flex_cost {p A B t τ C:ℝ} (po:1≤p) (tp:0<τ) (ts:τ≤1/2000)
    (ap:0<A) (bp:0<B) (c0:0≤C) (eq:A*B=2*t) (hi:t≤p^τ) (lo:t⁻¹≤p^(1/6:ℝ)):
    hurwitzFlexCost (A*B)*(hurwitzOrbitRowCount A B*C)≤19*Real.exp 1*C*p^(3/7:ℝ):=by
  have pp:=zero_lt_one.trans_le po
  have w1:=one_le_rpow po tp.le
  have q:=mul_pos ap bp
  have pos:0<t:=by linarith only [eq,q]
  have inv: (A*B)⁻¹≤p^(1/6:ℝ):=by
    apply le_trans _ lo
    simpa only [one_div] using one_div_le_one_div_of_le pos (show t≤A*B by linarith)
  have cnt:hurwitzOrbitRowCount A B≤19*p^τ:=(hurwitz_flex_row_count ap bp).trans
    (by linarith only [eq,w1,hi])
  have cn:0≤hurwitzOrbitRowCount A B:=by dsimp only [hurwitzOrbitRowCount];positivity
  calc
    _≤(Real.exp 1*p^(5/12:ℝ))*(19*p^τ*C):=mul_le_mul (flex_exp_cost po q inv)
      (mul_le_mul_of_nonneg_right cnt c0) (by positivity) (by positivity)
    _=19*Real.exp 1*C*p^(5/12+τ:ℝ):=by rw [rpow_add pp];ring
    _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity)

private theorem flex_area_power {p t τ:ℝ} (po:1≤p) (tp:0<τ) (xp:0<t)
    (lo:t⁻¹≤p^(1/6:ℝ)):
    t^(-(1/2+τ):ℝ)*sqrt t≤p^τ:=by
  have pp:=zero_lt_one.trans_le po
  rw [sqrt_eq_rpow,←rpow_add xp,show -(1/2+τ)+1/2= -τ by ring,rpow_neg xp.le,←inv_rpow xp.le]
  exact rpow_le_rpow (by positivity) (lo.trans
    ((rpow_le_rpow_of_exponent_le po (show (1/6:ℝ)≤1 by norm_num)).trans_eq (rpow_one _))) tp.le

theorem hurwitz_flex_moment {p t τ Z:ℝ} (po:1≤p) (tp:0<τ) (xp:0<t) (hi:t≤p^τ) (lo:t⁻¹≤p^(1/6:ℝ)):
    hurwitzFlexMoment Z (1/2+τ) t≤19*Z^2*p^(3*τ):=by
  have pp:=zero_lt_one.trans_le po
  have w1:=one_le_rpow po tp.le
  have y:=flex_area_power po tp xp lo
  have q:3+16*t≤19*p^τ:=by linarith
  calc
    _=(3+16*t)*Z^2*(t^(-(1/2+τ):ℝ)*sqrt t)^2:=by
      rw [mul_pow,sq_sqrt xp.le];unfold hurwitzFlexMoment;ring
    _≤(19*p^τ)*Z^2*(p^τ)^2:=by gcongr
    _=19*Z^2*p^(3*τ):=by rw [show 3*τ=τ+τ+τ by ring,rpow_add pp,rpow_add pp];ring

theorem hurwitz_flex_log {p T τ:ℝ} (po:1≤p) (tp:0<τ) (Tp:0<T) (hi:T≤p):
    3+log (1+5*T)≤(3+log 6+1/τ)*p^τ:=by
  have pp:=zero_lt_one.trans_le po
  have w1:=one_le_rpow po tp.le
  have h:=Real.log_le_log (show 0<1+5*T by positivity) (show 1+5*T≤6*p by linarith)
  rw [Real.log_mul (by norm_num) pp.ne'] at h
  have l6:0≤log 6:=log_nonneg (by norm_num)
  have z:=le_mul_of_one_le_right (show 0≤3+log 6 by positivity) w1
  linarith only [h,z,Real.log_le_rpow_div pp.le tp,show (1/τ)*p^τ=p^τ/τ by ring]

theorem hurwitz_flex_haar_cost {p a b T τ Z:ℝ} (po:1≤p) (tp:0<τ) (ap:0<a) (bp:0<b) (Tp:0<T)
    (_z0:0≤Z) (al:a⁻¹≤p^(1/6:ℝ)) (bl:b⁻¹≤p^(1/6:ℝ))
    (ratio:sqrt a*sqrt b*p^(1/14:ℝ)≤2*T) (hi:T≤p):
    16*(Z*b^(-(1/2+τ):ℝ))*(Z*a^(-(1/2+τ):ℝ))*a*b*(3+log (1+5*T))/T≤
      32*Z^2*(3+log 6+1/τ)*p^(-(1/14)+3*τ:ℝ):=by
  have pp:=zero_lt_one.trans_le po
  have ha:=flex_area_power po tp ap al
  have hb:=flex_area_power po tp bp bl
  have hs:=hurwitz_flex_log po tp Tp hi
  have l6:0≤log 6:=log_nonneg (by norm_num)
  have lt:0≤log (1+5*T):=log_nonneg (by linarith)
  have h:sqrt a*sqrt b≤2*T*p^(-(1/14):ℝ):=by
    rw [rpow_neg pp.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact ratio
  calc
    _=16*Z^2*(a^(-(1/2+τ):ℝ)*sqrt a)*(b^(-(1/2+τ):ℝ)*sqrt b)*
        (sqrt a*sqrt b)*(3+log (1+5*T))/T:=by
      have q:=Real.sq_sqrt ap.le
      have r:=Real.sq_sqrt bp.le
      rw [show 16*Z^2*(a^(-(1/2+τ):ℝ)*sqrt a)*(b^(-(1/2+τ):ℝ)*sqrt b)*(sqrt a*sqrt b)=
        16*(Z*b^(-(1/2+τ):ℝ))*(Z*a^(-(1/2+τ):ℝ))*(sqrt a)^2*(sqrt b)^2 by ring,q,r]
    _≤16*Z^2*p^τ*p^τ*(2*T*p^(-(1/14):ℝ))*((3+log 6+1/τ)*p^τ)/T:=by gcongr
    _=32*Z^2*(3+log 6+1/τ)*p^(-(1/14)+3*τ:ℝ):=by
      rw [show 3*τ=τ+τ+τ by ring,rpow_add pp,rpow_add pp,rpow_add pp];field_simp;ring

end YoungWu
end

-- OrbitFlexBudget
section
open Real
namespace YoungWu

theorem hurwitz_flex_energy_budget {p τ a b Z:ℝ} (po:1≤p) (tp:0<τ) (ap:0<a) (bp:0<b)
    (ah:a≤p^τ) (bh:b≤p^τ) (al:a⁻¹≤p^(1/6:ℝ)) (bl:b⁻¹≤p^(1/6:ℝ)):
    let Da:=hurwitzFlexMoment Z (1/2+τ) a
    let Db:=hurwitzFlexMoment Z (1/2+τ) b
    let D:=19*Z^2
    let B:=(1+4*D+20*D*D)*p^(6*τ)
    1≤B ∧ 4*Da≤B ∧ 4*Db≤B ∧ 20*Da*Db≤B:=by
  intro Da Db D B
  have pp:=zero_lt_one.trans_le po
  have d0:0≤D:=by dsimp only [D];positivity
  have da:0≤Da:=by dsimp only [Da,hurwitzFlexMoment];positivity
  have db:0≤Db:=by dsimp only [Db,hurwitzFlexMoment];positivity
  have au:Da≤D*p^(3*τ):=hurwitz_flex_moment po tp ap ah al
  have bu:Db≤D*p^(3*τ):=hurwitz_flex_moment po tp bp bh bl
  have k:1≤p^(6*τ):=one_le_rpow po (by positivity)
  have e:p^(3*τ)≤p^(6*τ):=rpow_le_rpow_of_exponent_le po (by linarith)
  have b1:1≤1+4*D+20*D*D:=by nlinarith
  have bd:4*D*p^(3*τ)≤B:=mul_le_mul (by nlinarith) e (by positivity) (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le b1 k,?_,?_,?_⟩
  · exact (show 4*Da≤4*D*p^(3*τ) by linarith).trans bd
  · exact (show 4*Db≤4*D*p^(3*τ) by linarith).trans bd
  calc
    _≤20*(D*p^(3*τ))*(D*p^(3*τ)):=by gcongr
    _=20*D*D*p^(6*τ):=by rw [show 6*τ=3*τ+3*τ by ring,rpow_add pp];ring
    _≤B:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem hurwitz_flex_variance_budget {p v C d τ:ℝ} (po:1≤p) (tp:0<τ) (c0:0≤C)
    (var:v≤C*p^(d-1/2+17*τ)):
    v≤((1+sqrt C)*p^((d-1/2)/2+9*τ))^2:=by
  have pp:=zero_lt_one.trans_le po
  rw [mul_pow,←rpow_mul_natCast pp.le]
  apply var.trans
  exact mul_le_mul (by nlinarith only [sq_sqrt c0,sqrt_nonneg C])
    (rpow_le_rpow_of_exponent_le po (by push_cast;linarith)) (by positivity) (by positivity)

theorem hurwitz_flex_smoothing_budget {p A B S d τ:ℝ} {n:ℕ} (po:1≤p)
    (a0:0≤A) (b0:0≤B) (s0:0≤S) (tp:0<τ) (ts:τ≤1/2000) (nt:1≤(n:ℝ)*τ)
    (dl:5/14≤d) (dh:d≤3/7):
    let u:=(d-1/2)/2
    let M:=A*p^(3/7:ℝ)
    let R:=B*p^(6*τ)
    let σ:=S*p^(u+9*τ)
    let δ:=16*p^(-τ)
    let E:=2*(3^n*M*M)*δ^n+5^n*R*σ
    let C:=2*(3^n*A*A)*16^n+5^n*B*S
    8*M*M/p+E*(1+2*R+E)≤(8*A*A+C*(1+2*B+C))*p^(u+21*τ):=by
  intro u M R σ δ E C
  have pp:=zero_lt_one.trans_le po
  have c0:0≤C:=by dsimp only [C];positivity
  have e0:0≤E:=by dsimp only [E,δ,σ,R,M];positivity
  have r0:0≤R:=by dsimp only [R];positivity
  have ul:-(1/14)≤u:=by dsimp only [u];linarith
  have us:u+15*τ≤0:=by dsimp only [u];linarith
  have part:2*(3^n*M*M)*δ^n≤2*(3^n*A*A)*16^n*p^(u+15*τ):=by
    calc
      _=2*(3^n*A*A)*16^n*p^((3/7:ℝ)+3/7+(-τ)*(n:ℝ)):=by
        dsimp only [M,δ];rw [mul_pow,←rpow_mul_natCast pp.le,rpow_add pp,rpow_add pp];ring
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity)
  have cap:E≤C*p^(u+15*τ):=by
    dsimp only [E,C]
    rw [add_mul]
    apply add_le_add part
    dsimp only [R,σ]
    rw [show u+15*τ=6*τ+(u+9*τ) by ring,rpow_add pp (6*τ)]
    exact le_of_eq (by ring)
  have ceil:E≤C:=cap.trans (mul_le_of_le_one_right c0 (rpow_le_one_of_one_le_of_nonpos po us))
  have k:1≤p^(6*τ):=one_le_rpow po (by positivity)
  have tail:1+2*R+E≤(1+2*B+C)*p^(6*τ):=by
    dsimp only [R];linarith only [k,ceil,le_mul_of_one_le_right c0 k]
  have diag:8*M*M/p≤8*A*A*p^(u+21*τ):=by
    calc
      _=8*A*A*p^((3/7:ℝ)+3/7-1):=by
        dsimp only [M];rw [rpow_sub pp,rpow_one,rpow_add pp];ring
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity)
  rw [add_mul (8*A*A)]
  apply add_le_add diag
  apply (mul_le_mul cap tail (by positivity) (by positivity)).trans_eq
  rw [show u+21*τ=(u+15*τ)+6*τ by ring,rpow_add pp (u+15*τ)]
  ring

end YoungWu
end

-- OrbitFlexSigned
section
open Real MeasureTheory Filter
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_orbit_flex_signed {d τ:ℝ} (dl:5/14≤d) (dh:d≤3/7)
    (tp:0<τ) (ts:τ≤1/2000) (s t:Bool):
    ∃C:ℝ,0≤C ∧ ∃N:ℕ,∀(p:ℕ) [Fact p.Prime],N≤p→∀{H K V U:ℝ},
    HurwitzCrossSlice p τ H K V U→H*V≤K*U*(p:ℝ)^(2*d)→
      ‖hurwitzOrbitCell p H K V U s t‖≤C*(p:ℝ)^((d-1/2)/2+21*τ):=by
  obtain ⟨n,n0⟩:=exists_nat_gt (1/τ)
  have nt:=((div_lt_iff₀ tp).mp n0).le
  obtain ⟨C,c0,variance⟩:=hurwitz_orbit_variance tp ts dl dh
  obtain ⟨Z,z0,mass⟩:=hurwitz_flex_packet_mass (σ:=1/2+τ) (by linarith) (by linarith)
  obtain ⟨L,e,l0,ep,left⟩:=hurwitz_flex_packet_differences n false s false
  obtain ⟨R,h,r0,hp,right⟩:=hurwitz_flex_packet_differences n (s.xor t) t true
  have lim:=(tendsto_rpow_neg_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,small⟩:=eventually_atTop.mp (lim.eventually_lt_const
    (show 0< min (1/136) (min 1 (min e h)/16) by positivity))
  let A:=1+19*Real.exp 1*L+19*Real.exp 1*R
  let D:=19*Z^2
  let B:=1+4*D+20*D*D
  let S:=1+sqrt C
  let J:=2*(3^n*A*A)*16^n+5^n*B*S
  let P:=8*A*A+J*(1+2*B+J)
  let Q:=32*Z^2*(3+log 6+1/τ)
  have a1:1≤A:=by dsimp only [A];exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ap:=zero_lt_one.trans_le a1
  have b0:0≤B:=by dsimp only [B,D];positivity
  have sp:0<S:=by dsimp only [S];positivity
  have p0:0≤P:=by dsimp only [P,J];positivity
  have q0:0≤Q:=by
    have lg:0≤log 6:=log_nonneg (by norm_num)
    dsimp only [Q];positivity
  refine ⟨P+Q,by positivity,N,?_⟩
  intro p _ pn H K V U m angle
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp':=m.hp
  have kp:=m.kp
  have vp:=m.vp
  have up:=m.up
  have kh:K≤H:=by linarith only [m.hk,kp]
  have uv:U≤V:=by linarith only [m.vu,up]
  let r:=sqrt (p:ℝ)
  let x:=sqrt ((p:ℝ)*K/H)
  let y:=sqrt ((p:ℝ)*U/V)
  let η:=(p:ℝ)^(-τ)
  let α:=η*x^2/p
  let β:=η*y^2/p
  let δ:=16*η
  let Ω:=Function.support (hurwitzPositiveBump α β η)
  let M:=A*(p:ℝ)^(3/7:ℝ)
  let W:=B*(p:ℝ)^(6*τ)
  let σ:=S*(p:ℝ)^((d-1/2)/2+9*τ)
  let f:=hurwitzOrbitPacket (K/r) (2*H/r) false s false
  let g:=hurwitzOrbitPacket (V/r) (2*U/r) (s.xor t) t true
  have rp:0<r:=sqrt_pos.mpr pp
  have ηp:0<η:=rpow_pos_of_pos pp _
  have dp:0<δ:=by dsimp only [δ];positivity
  have m1:1≤M:=one_le_mul_of_one_le_of_one_le a1 (one_le_rpow po (by norm_num))
  have σp:0<σ:=by dsimp only [σ];positivity
  obtain ⟨sm,ds⟩:=le_min_iff.mp (small p pn).le
  change η≤1/136 at sm
  have big:136≤(p:ℝ)^τ:=by
    have q:=sm
    dsimp only [η] at q
    rw [rpow_neg pp.le,←one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at q
    linarith
  have dd:δ≤ min 1 (min e h):=by
    rw [show δ=η*16 by dsimp only [δ];ring]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mp ds
  obtain ⟨ds',de⟩:=le_min_iff.mp dd
  obtain ⟨xp,yp,xh,yh,xy⟩:=hurwitz_flex_effective_scales pp kp up kh uv angle
  have var:=variance p xp yp xh yh xy sm
  have width:(p:ℝ)^(4/7:ℝ)≤x*y:=
    (rpow_le_rpow_of_exponent_le po (show 4/7≤1-d by linarith)).trans xy
  have band:=hurwitz_orbit_band tp ts xp yp xh yh width sm
  have pert:=hurwitz_flex_perturb pp kp up kh uv ηp (by linarith)
  have aeq:K/r*(2*H/r)=2*(H*K/p):=by
    rw [div_mul_div_comm,show r*r=(p:ℝ) from Real.mul_self_sqrt pp.le];ring
  have beq:V/r*(2*U/r)=2*(V*U/p):=by
    rw [div_mul_div_comm,show r*r=(p:ℝ) from Real.mul_self_sqrt pp.le];ring
  have al:=m.flex_inverse ts big
  have bl:=m.flip.flex_inverse ts big
  have lm:19*Real.exp 1*L≤A:=by dsimp only [A];linarith only [show 0≤19*Real.exp 1*R by positivity]
  have rm:19*Real.exp 1*R≤A:=by dsimp only [A];linarith only [show 0≤19*Real.exp 1*L by positivity]
  have xf:HurwitzOrbitDifferences Ω δ n M (hurwitzPrimitiveSiegel f):=by
    apply (left (A:=K/r) (B:=2*H/r) (by positivity) (by positivity) dp (de.trans (min_le_left ..)) Ω
      (fun u h=>(pert u h).1)).mono dp.le
    exact (hurwitz_flex_cost po tp ts (by positivity) (by positivity) l0 aeq m.flex_upper al).trans
      (mul_le_mul_of_nonneg_right lm (by positivity))
  have yg:HurwitzOrbitDifferences Ω δ n M (hurwitzPrimitiveSiegel g):=by
    apply (right (A:=V/r) (B:=2*U/r) (by positivity) (by positivity) dp (de.trans (min_le_right ..)) Ω
      (fun u h=>(pert u h).2)).mono dp.le
    exact (hurwitz_flex_cost po tp ts (by positivity) (by positivity) r0 beq m.flip.flex_upper bl).trans
      (mul_le_mul_of_nonneg_right rm (by positivity))
  obtain ⟨ef,eg,efg,haar⟩:=mass pp hp' kp vp up m.gap s t (s.xor t)
  obtain ⟨w1,wa,wb,wab⟩:=hurwitz_flex_energy_budget (Z:=Z) po tp (by positivity)
    (by positivity) m.flex_upper m.flip.flex_upper al bl
  have err:=hurwitz_orbit_flex_covariance p n (B:=W) (σ:=σ) m1 w1 σp dp.le ds'
    band.ap band.bp band.ep (by linarith [band.a]) (by linarith [band.b]) sm band.ab
    f g (hurwitz_orbit_packet_measurable ..) (hurwitz_orbit_packet_measurable ..) xf yg
    (ef.trans wa) (eg.trans wb) (efg.trans wab) (hurwitz_flex_variance_budget po tp c0 var)
  have diff:‖hurwitzHeckeFiniteCovariance p f g-hurwitzPrimitiveCovariance f g‖≤
      P*(p:ℝ)^((d-1/2)/2+21*τ):=
    err.trans (hurwitz_flex_smoothing_budget po ap.le b0 sp.le tp ts nt dl dh)
  have center:‖hurwitzPrimitiveCovariance f g‖≤Q*(p:ℝ)^((d-1/2)/2+21*τ):=by
    apply (haar.trans (hurwitz_flex_haar_cost po tp (by positivity) (by positivity) (by positivity)
      z0 al bl m.flex_ratio (m.flex_upper_T ts big))).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) q0
  obtain ⟨hH,hK⟩:=m.flex_inside ts big
  obtain ⟨hV,hU⟩:=m.flip.flex_inside ts big
  rw [hurwitz_orbit_cell_exact p hp' kp vp up hH hK hV hU s t,add_mul P]
  exact (norm_le_norm_sub_add (hurwitzHeckeFiniteCovariance p f g) (hurwitzPrimitiveCovariance f g)).trans
    (add_le_add diff center)

end YoungWu
end

-- RTFlexSigned
section
section
section
open Set Filter
open scoped Topology ContDiff
namespace YoungWu

private noncomputable def rtPhase (t:ℝ):ℂ:=Complex.exp ((t:ℂ)*Complex.I)

private theorem rtPhase_bound (n:ℕ):∃B:ℝ,∀ t:ℝ,‖iteratedDeriv n rtPhase t‖≤B:=by
  have form (m:ℕ):iteratedDeriv m rtPhase=fun t=>Complex.I^m * rtPhase t:=by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      have ht:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=by
        simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using!
          (Complex.ofRealCLM.hasDerivAt (x:=t))
      change deriv (fun x:ℝ=>Complex.I^m * Complex.exp ((x:ℂ)*Complex.I)) t = _
      rw [(((ht.mul_const Complex.I).cexp).const_mul (Complex.I^m)).deriv]
      dsimp only [rtPhase]
      ring
  refine ⟨1,fun t=>?_⟩
  rw [form]
  simp [rtPhase,norm_pow,Complex.norm_exp]

noncomputable def hurwitzRTFlexGlue (z:ℝ×ℝ):ℂ:=
  expNegInvGlue z.1 • rtPhase (z.2/z.1)

private theorem rtPhase_split {D a b y:ℝ} (ap:0<a) (bp:0<b) (ab:a+b=1)
    (dif:D*a-D*b=y) (u:ℝ):
    hurwitzRTFlexGlue (u,y)=hurwitzFlexGlue D 1 rtPhase (u/a,0) *
      hurwitzFlexGlue (-D) 1 rtPhase (u/b,0):=by
  by_cases pos:0<u
  · have scale:expNegInvGlue u=expNegInvGlue (u/a)*expNegInvGlue (u/b):=by
      simp only [expNegInvGlue,not_le.mpr pos,not_le.mpr (div_pos pos ap),
        not_le.mpr (div_pos pos bp),ite_false,←Real.exp_add,inv_div]
      congr 1
      rw [div_eq_mul_inv,div_eq_mul_inv]
      linear_combination u⁻¹*ab
    have phase:rtPhase (y/u)=rtPhase (D*(u/a)⁻¹)*rtPhase (-D*(u/b)⁻¹):=by
      rw [←dif,inv_div,inv_div]
      simp only [rtPhase,←Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [hurwitzRTFlexGlue,hurwitzFlexGlue,Polynomial.eval_one,one_mul,add_zero,
      scale,phase,Complex.real_smul,Complex.ofReal_mul]
    ring
  · have un:=not_lt.mp pos
    have ua:=div_nonpos_of_nonpos_of_nonneg un ap.le
    simp [hurwitzRTFlexGlue,hurwitzFlexGlue,expNegInvGlue.zero_of_nonpos un,
      expNegInvGlue.zero_of_nonpos ua]

theorem hurwitz_rt_flex_glue_smooth:ContDiff ℝ ∞ hurwitzRTFlexGlue:=by
  have ph:ContDiff ℝ ∞ rtPhase:=
    (Complex.ofRealCLM.contDiff.mul (contDiff_const (c:=Complex.I))).cexp
  rw [contDiff_iff_contDiffAt]
  intro z
  let D:=|z.2|+1
  have dp:0<D:=by dsimp only [D];positivity
  let a:=fun x:ℝ×ℝ=>(D+x.2)/(2*D)
  let b:=fun x:ℝ×ℝ=>(D-x.2)/(2*D)
  have ac:ContDiff ℝ ∞ a:=by dsimp only [a];fun_prop
  have bc:ContDiff ℝ ∞ b:=by dsimp only [b];fun_prop
  have ap:0<a z:=div_pos (by dsimp only [D];linarith [neg_le_abs z.2]) (by positivity)
  have bp:0<b z:=div_pos (by dsimp only [D];linarith [le_abs_self z.2]) (by positivity)
  have h (c:ℝ) (q:ℝ×ℝ→ℝ) (qc:ContDiff ℝ ∞ q) (qp:0<q z):
      ContDiffAt ℝ ∞ (fun x:ℝ×ℝ=>hurwitzFlexGlue c 1 rtPhase (x.1/q x,0)) z:=
    (hurwitz_flex_glue_smooth c 1 rtPhase ph rtPhase_bound).contDiffAt.comp z
      ((contDiffAt_fst.div qc.contDiffAt qp.ne').prodMk contDiffAt_const)
  apply ((h D a ac ap).mul (h (-D) b bc bp)).congr_of_eventuallyEq
  filter_upwards [ac.continuous.continuousAt.eventually (eventually_gt_nhds ap),
    bc.continuous.continuousAt.eventually (eventually_gt_nhds bp)] with x ax bx
  apply rtPhase_split ax bx
  · dsimp only [a,b];field_simp;ring
  · dsimp only [a,b];field_simp;ring

noncomputable def rtκ (t:ℝ):ℝ×ℝ:=((1+|t|)⁻¹,t/(1+|t|))

noncomputable def rtK:Set (ℝ×ℝ):=Icc (0,-1) (1,1)

theorem rtκ_mem (t:ℝ):rtκ t∈rtK:=by
  have p:0<1+|t|:=by positivity
  change (0≤(1+|t|)⁻¹ ∧ -1≤t/(1+|t|)) ∧ (1+|t|)⁻¹≤1 ∧ t/(1+|t|)≤1
  exact ⟨⟨by positivity,(le_div_iff₀ p).mpr (by linarith [neg_le_abs t])⟩,
    inv_le_one_of_one_le₀ (by linarith [abs_nonneg t]),
    (div_le_iff₀ p).mpr (by linarith [le_abs_self t])⟩

noncomputable def rtAxis (s:ℝ) (z:(ℝ×ℝ)×ℝ):ℂ:=
  (hurwitzOrbitWindow z.2:ℂ)*Complex.exp (↑(-s*Real.log z.2):ℂ) *
    hurwitzRTFlexGlue (z.1.1,-z.1.2*Real.log z.2)

theorem rtAxis_support (s:ℝ) (v:ℝ×ℝ) (x:ℝ) (h:rtAxis s (v,x)≠0):9/8<x ∧ x<3/2:=
  hurwitz_orbit_window_support (fun e=>h (by simp [rtAxis,e]))

theorem rtAxis_smooth (s:ℝ):ContDiff ℝ ∞ (rtAxis s):=by
  have wc:ContDiff ℝ ∞ (fun z:(ℝ×ℝ)×ℝ=>(hurwitzOrbitWindow z.2:ℂ)):=
    Complex.ofRealCLM.contDiff.comp (hurwitz_orbit_window_smooth.comp contDiff_snd)
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases zp:0<z.2
  · have lg:ContDiffAt ℝ ∞ (fun y:(ℝ×ℝ)×ℝ=>Real.log y.2) z:=
      (Real.contDiffAt_log.mpr zp.ne').comp z contDiffAt_snd
    have ea:ContDiffAt ℝ ∞ (fun y:(ℝ×ℝ)×ℝ=>Complex.exp (↑(-s*Real.log y.2):ℂ)) z:=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul lg)).cexp
    have gb:ContDiffAt ℝ ∞ (fun y:(ℝ×ℝ)×ℝ=>(y.1.1,-y.1.2*Real.log y.2)) z:=
      (contDiffAt_fst.comp z contDiffAt_fst).prodMk
        ((contDiffAt_snd.comp z contDiffAt_fst).neg.mul lg)
    exact (wc.contDiffAt.mul ea).mul (hurwitz_rt_flex_glue_smooth.contDiffAt.comp z gb)
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_lt_nhds (show z.2<9/8 by linarith))] with y hy
    by_contra nz
    exact lt_asymm hy (rtAxis_support s y.1 y.2 nz).1

noncomputable def rtMono (s t x:ℝ):ℂ:=rtAxis s (rtκ t,x)

theorem rtMono_exact (s t x:ℝ):rtMono s t x=
    (Real.exp (-(1+|t|)):ℂ)*hurwitzRTFlexWeight (vertical s t) x:=by
  by_cases xp:0<x
  · have up:0<1+|t|:=by positivity
    have eq:(-(t/(1+|t|))*Real.log x)/(1+|t|)⁻¹= -t*Real.log x:=by field_simp
    have eh:Complex.exp (↑(-s*Real.log x):ℂ)*rtPhase (-t*Real.log x)=
        (x:ℂ)^(-vertical s t):=by
      rw [rtPhase,←Complex.exp_add,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr xp.ne'),
        ←Complex.ofReal_log xp.le]
      congr 1
      dsimp only [vertical]
      push_cast
      ring
    simp only [rtMono,rtAxis,rtκ,hurwitzRTFlexGlue,eq,expNegInvGlue,
      not_le.mpr (inv_pos.mpr up),ite_false,inv_inv,Complex.real_smul,hurwitzRTFlexWeight,←eh]
    ring
  · have h:hurwitzOrbitWindow x=0:=by
      by_contra e;exact xp (by linarith [(hurwitz_orbit_window_support e).1])
    simp [rtMono,rtAxis,hurwitzRTFlexWeight,h]

open private partial_smooth from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part023HeckeParameterProfile

theorem rtMono_bounds (s:ℝ):∃C:ℝ,0≤C ∧
    (∀i x:ℝ,‖rtMono s i x‖≤C) ∧ ∀i:ℝ,∀x∈Icc (1:ℝ) 2,
      DifferentiableAt ℝ (rtMono s i) x ∧ ‖deriv (rtMono s i) x‖≤C:=by
  have sm:=rtAxis_smooth s
  have ck:IsCompact rtK:=isCompact_Icc
  have box:=ck.prod (isCompact_Icc (a:=(1:ℝ)) (b:=2))
  obtain ⟨B,hB⟩:=box.exists_bound_of_continuousOn sm.continuous.continuousOn
  obtain ⟨D,hD⟩:=box.exists_bound_of_continuousOn
    (partial_smooth _ sm 1).continuous.continuousOn
  refine ⟨max 0 (max B D),le_max_left ..,?_,?_⟩
  · intro i x
    by_cases hz:rtMono s i x=0
    · rw [hz,norm_zero];exact le_max_left ..
    obtain ⟨l,h⟩:=rtAxis_support s (rtκ i) x hz
    exact (hB (rtκ i,x) ⟨rtκ_mem i,by constructor <;> linarith⟩).trans
      ((le_max_left B D).trans (le_max_right ..))
  · intro i x hx
    have f:ContDiff ℝ ∞ (rtMono s i):=sm.comp ((contDiff_const (c:=rtκ i)).prodMk contDiff_id)
    refine ⟨f.differentiable (by simp) x,?_⟩
    have u:=hD (rtκ i,x) ⟨rtκ_mem i,hx⟩
    apply le_trans _ ((le_max_right B D).trans (le_max_right ..))
    simpa only [iteratedDeriv_one] using! u

end YoungWu

end

section
open Real MeasureTheory Set Filter
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit ContDiff
namespace YoungWu

noncomputable def rtPacket (A B:ℝ) (b:Bool) (s t i j:ℝ) (z:HurwitzOrbitPlane):ℂ:=
  (A*B)^(-(1/2):ℝ) • (rtMono s i (z.1/A)*rtMono t j (hurwitzOrbitOrdinate b z/B))

private noncomputable def rtProfile (b:Bool) (s t:ℝ)
    (z:((ℝ×ℝ)×(ℝ×ℝ))×HurwitzOrbitPlane):ℂ:=
  rtAxis s (z.1.1,z.2.1)*rtAxis t (z.1.2,2*hurwitzOrbitOrdinate b z.2)

private theorem rtProfile_smooth (b:Bool) (s t:ℝ):ContDiff ℝ ∞ (rtProfile b s t):=by
  have ord:ContDiff ℝ ∞ (fun z:((ℝ×ℝ)×(ℝ×ℝ))×HurwitzOrbitPlane=>
      2*hurwitzOrbitOrdinate b z.2):=by
    cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  exact ((rtAxis_smooth s).comp (by fun_prop : ContDiff ℝ ∞
    (fun z:((ℝ×ℝ)×(ℝ×ℝ))×HurwitzOrbitPlane=>(z.1.1,z.2.1)))).mul
      ((rtAxis_smooth t).comp ((contDiff_snd.comp contDiff_fst).prodMk ord))

private theorem rtProfile_scope (b:Bool) (s t:ℝ) (q:(ℝ×ℝ)×(ℝ×ℝ)):
    HurwitzOrbitInside (1/8) (fun z=>rtProfile b s t (q,z)):=by
  intro z nz
  obtain ⟨x1,x2⟩:=rtAxis_support s q.1 z.1 (left_ne_zero_of_mul nz)
  obtain ⟨y1,y2⟩:=rtAxis_support t q.2 (2*hurwitzOrbitOrdinate b z) (right_ne_zero_of_mul nz)
  refine ⟨by linarith,by linarith,?_⟩
  cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] at y1 y2 <;>
    apply abs_le.mpr <;> constructor <;> linarith

private theorem rtPacket_formula (A B:ℝ) (b:Bool) (s t i j:ℝ) (z:HurwitzOrbitPlane):
    rtPacket A B b s t i j z=(A*B)^(-(1/2):ℝ) • hurwitzOrbitScaledTest A (2*B)
      (fun w=>rtProfile b s t ((rtκ i,rtκ j),w)) z:=by
  have ord:2*hurwitzOrbitOrdinate b (hurwitzOrbitCoordinates A (2*B) z)=
      hurwitzOrbitOrdinate b z/B:=by
    cases b <;> simp only [hurwitzOrbitOrdinate,hurwitzOrbitCoordinates,Bool.false_eq_true,
      ite_false,ite_true] <;> ring
  simp only [rtPacket,hurwitzOrbitScaledTest,rtProfile,ord]
  rfl

theorem rtPacket_measurable (A B:ℝ) (b:Bool) (s t i j:ℝ):
    Measurable (rtPacket A B b s t i j):=by
  have f:= (rtProfile_smooth b s t).continuous.measurable
  have g:Measurable (fun z:HurwitzOrbitPlane=>((rtκ i,rtκ j),hurwitzOrbitCoordinates A (2*B) z)):=by
    unfold hurwitzOrbitCoordinates;fun_prop
  rw [show rtPacket A B b s t i j=fun z=>
      (A*B)^(-(1/2):ℝ) • rtProfile b s t ((rtκ i,rtκ j),hurwitzOrbitCoordinates A (2*B) z)
      from funext (rtPacket_formula A B b s t i j)]
  exact (measurable_const (a:=(A*B)^(-(1/2):ℝ))).smul (f.comp g)

theorem rtPacket_differences (n:ℕ) (b:Bool) (s t:ℝ):
    ∃C d:ℝ,0≤C ∧ 0<d ∧ ∀ i j:ℝ, ∀{A B δ:ℝ},0<A → 0<B → 0<δ → δ≤d →
    ∀Ω:Set HurwitzRealSL,(∀v∈Ω,HurwitzRowPerturbation A (2*B) δ v) →
    HurwitzOrbitDifferences Ω δ n
      ((A*B)^(-(1/2):ℝ)*(hurwitzOrbitRowCount A (2*B)*C))
      (hurwitzPrimitiveSiegel (rtPacket A B b s t i j)):=by
  have ck:IsCompact rtK:=isCompact_Icc
  obtain ⟨C,d,c0,dp,h⟩:=hurwitz_orbit_family_differences n (rtK ×ˢ rtK) (ck.prod ck)
    (rtProfile b s t) (rtProfile_smooth b s t) (show 0<(1/8:ℝ) by norm_num)
  refine ⟨C,d,c0,dp,?_⟩
  intro i j A B δ ap bp del small Ω pert
  let q:=(rtκ i,rtκ j)
  have eq:hurwitzPrimitiveSiegel (rtPacket A B b s t i j)=fun g=>
      (A*B)^(-(1/2):ℝ) • hurwitzPrimitiveSiegel
        (hurwitzOrbitScaledTest A (2*B) (fun w=>rtProfile b s t (q,w))) g:=by
    funext g
    unfold hurwitzPrimitiveSiegel
    rw [←tsum_const_smul'']
    exact tsum_congr (fun _=>rtPacket_formula ..)
  rw [eq]
  exact (h q ⟨rtκ_mem i,rtκ_mem j⟩ (rtProfile_scope b s t q) ap (by positivity)
    del small Ω pert).smul (by positivity)

private theorem rtPacket_dilation {A B u:ℝ} (up:0<u) (b:Bool) (s t i j:ℝ):
    rtPacket (A/u) (B*u) b s t i j=
      rtPacket A B b s t i j ∘ hurwitzHeckePlaneDilation u:=by
  funext z
  have ord:hurwitzOrbitOrdinate b (hurwitzHeckePlaneDilation u z)=hurwitzOrbitOrdinate b z/u:=by
    cases b <;> simp [hurwitzOrbitOrdinate,hurwitzHeckePlaneDilation,neg_div]
  simp only [rtPacket,Function.comp_apply,ord,show A/u*(B*u)=A*B by field_simp,
    div_div_eq_mul_div z.1 A u,show hurwitzOrbitOrdinate b z/(B*u)=
      hurwitzOrbitOrdinate b z/u/B by rw [div_div,mul_comm B u]]
  rfl

private theorem rtPacket_support {A B:ℝ} (ap:0<A) (bp:0<B)
    (b:Bool) (s t i j:ℝ) (z:HurwitzOrbitPlane) (h:rtPacket A B b s t i j z≠0):
    z.1∈Set.Icc A (2*A) ∧ hurwitzOrbitOrdinate b z∈Set.Ioc B (2*B):=by
  let y:=hurwitzOrbitOrdinate b z
  have hx:rtMono s i (z.1/A)≠0:=fun e=>h (by simp [rtPacket,e])
  have hy:rtMono t j (hurwitzOrbitOrdinate b z/B)≠0:=fun e=>h (by simp [rtPacket,e])
  obtain ⟨x1,x2⟩:=rtAxis_support s (rtκ i) (z.1/A) hx
  obtain ⟨y1,y2⟩:=rtAxis_support t (rtκ j) (y/B) hy
  exact ⟨⟨by linarith [(lt_div_iff₀ ap).mp x1],by linarith [(div_lt_iff₀ ap).mp x2]⟩,
    by change B<y;linarith [(lt_div_iff₀ bp).mp y1],
    by change y≤2*B;linarith [(div_lt_iff₀ bp).mp y2]⟩

private theorem rtPacket_bound (s t:ℝ):∃Z:ℝ,0≤Z ∧
    (∀{A B:ℝ},0<A→0<B→∀b:Bool,∀i j:ℝ,∀x,‖rtPacket A B b s t i j x‖≤Z*(A*B)^(-(1/2):ℝ)) ∧
    (∀{a:ℝ},0<a→∀i j:ℝ,∀v:ℝ,∀w∈Set.Icc (1:ℝ) 2,
      let g:=fun u:ℝ=>rtPacket a 1 false s t i j (v,u)
      DifferentiableAt ℝ g w ∧ ‖deriv g w‖≤Z*a^(-(1/2):ℝ)):=by
  obtain ⟨S,sp,sv,_⟩:=rtMono_bounds s
  obtain ⟨T,tp,tv,td⟩:=rtMono_bounds t
  refine ⟨S*T,by positivity,?_,?_⟩
  · intro A B ap bp b i j x
    rw [rtPacket,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (sv ..) (tv ..) (norm_nonneg _) sp) (by positivity)
  · intro a ap i j v w hw g
    obtain ⟨df,bf⟩:=td j w hw
    have dg:HasDerivAt g (a^(-(1/2):ℝ) • (rtMono s i (v/a)*deriv (rtMono t j) w)) w:=by
      simpa only [g,rtPacket,mul_one,hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,div_one]
        using! (df.hasDerivAt.const_mul (rtMono s i (v/a))).const_smul (a^(-(1/2):ℝ))
    refine ⟨dg.differentiableAt,?_⟩
    rw [dg.deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (sv ..) bf (norm_nonneg _) sp) (by positivity)

open private orbit_covariance_comm from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular
open private flex_product_flow from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part050AspectGainRegular

theorem rtPacket_mass (s t u v:ℝ):
    ∃Z:ℝ,0≤Z ∧ ∀{p H K V U:ℝ},0<p→0<H→0<K→0<V→0<U→16*K*U≤H*V→
    ∀ (b:Bool) (i j k l:ℝ),
    let a:=H*K/p
    let d:=V*U/p
    let T:=H*V/p
    let r:=sqrt p
    let f:=rtPacket (K/r) (H/r) false t s j i
    let g:=rtPacket (V/r) (U/r) b u v k l
    let X:=hurwitzPrimitiveSiegel f
    let Y:=hurwitzPrimitiveSiegel g
    hurwitzFlexEnergy X≤4*hurwitzFlexMoment Z (1/2) a ∧
    hurwitzFlexEnergy Y≤4*hurwitzFlexMoment Z (1/2) d ∧
    hurwitzFlexEnergy (fun x=>X x*Y x)≤20*hurwitzFlexMoment Z (1/2) a*hurwitzFlexMoment Z (1/2) d ∧
    ‖hurwitzPrimitiveCovariance f g‖≤16*(Z*d^(-(1/2):ℝ))*(Z*a^(-(1/2):ℝ))*a*d*(3+log (1+5*T))/T:=by
  obtain ⟨C,c0,c,der⟩:=rtPacket_bound t s
  obtain ⟨D,d0,d',_⟩:=rtPacket_bound u v
  let Z:=C+D
  refine ⟨Z,add_nonneg c0 d0,?_⟩
  intro p H K V U pp hp kp vp up gap b i j k l a d T r f g X Y
  have rp:0<r:=sqrt_pos.mpr pp
  have rr:r*r=p:=Real.mul_self_sqrt pp.le
  have ap:0<a:=div_pos (mul_pos hp kp) pp
  have dp:0<d:=div_pos (mul_pos vp up) pp
  have tp:0<T:=div_pos (mul_pos hp vp) pp
  have angle:16*a*d≤T^2:=by
    dsimp only [a,d,T];field_simp
    linarith only [gap]
  let q:=r/V
  have pq:0<q:=div_pos rp vp
  let F:=rtPacket 1 d b u v k l
  let G:=rtPacket a 1 false t s j i
  let B:=G ∘ hurwitzHeckePlaneDilation T
  have fe:f=B ∘ hurwitzHeckePlaneDilation q:=by
    dsimp only [f,B,G]
    rw [←rtPacket_dilation tp,←rtPacket_dilation pq]
    congr 1
    · dsimp only [a,T,q];field_simp
    · dsimp only [T,q];field_simp;linear_combination -rr
  have ge:g=F ∘ hurwitzHeckePlaneDilation q:=by
    dsimp only [g,F];rw [←rtPacket_dilation pq]
    congr 1
    · dsimp only [q];field_simp
    · dsimp only [d,q];field_simp;linear_combination -rr
  have fm:Measurable F:=rtPacket_measurable ..
  have gm:Measurable G:=rtPacket_measurable ..
  have fb (x):‖F x‖≤Z*d^(-(1/2):ℝ):=by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show D≤Z from le_add_of_nonneg_left c0)
      (show 0≤d^(-(1/2):ℝ) by positivity))
    simpa only [F,one_mul] using d' zero_lt_one dp b k l x
  have gb (x):‖G x‖≤Z*a^(-(1/2):ℝ):=by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show C≤Z from le_add_of_nonneg_right d0)
      (show 0≤a^(-(1/2):ℝ) by positivity))
    simpa only [G,mul_one] using c ap zero_lt_one false j i x
  have fs (x) (h:F x≠0):x.1∈Set.Icc 1 2 ∧ |x.2|≤2*d:=by
    obtain ⟨w,m,n⟩:=rtPacket_support zero_lt_one dp b u v k l x h
    rw [mul_one] at w
    refine ⟨w,?_⟩
    cases b <;> simp only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,ite_true] at m n <;>
      apply abs_le.mpr <;> constructor <;> linarith
  have gs (x) (h:G x≠0):x.1∈Set.Icc a (2*a) ∧ x.2∈Set.Ioc 1 2:=by
    simpa only [hurwitzOrbitOrdinate,Bool.false_eq_true,ite_false,mul_one] using
      rtPacket_support ap zero_lt_one false t s j i x h
  dsimp only [X,Y]
  rw [fe,ge,hurwitz_flex_dilate_energy _ pq,hurwitz_flex_dilate_energy _ pq,flex_product_flow _ _ pq,
    hurwitz_hecke_covariance_dilation _ _ q pq,orbit_covariance_comm B F]
  refine ⟨?_,?_,?_,hurwitz_flex_covariance_mass tp ap dp angle F G fm gm fb gb fs gs ?_⟩
  · dsimp only [B];rw [hurwitz_flex_dilate_energy _ tp]
    have sup (x) (h:G x≠0):x.1∈Set.Icc a (2*a) ∧ |x.2|≤2:=by
      obtain ⟨w,m,n⟩:=gs x h;exact ⟨w,by rwa [abs_of_pos (zero_lt_one.trans m)]⟩
    apply (hurwitz_flex_single_energy ap (by norm_num) G gm gb sup).trans_eq
    dsimp only [hurwitzFlexMoment];ring
  · have sup (x) (h:F x≠0):x.1∈Set.Icc 1 (2*1) ∧ |x.2|≤2*d:=by simpa only [mul_one] using fs x h
    apply (hurwitz_flex_single_energy zero_lt_one (by positivity) F fm fb sup).trans_eq
    dsimp only [hurwitzFlexMoment];ring
  · apply (hurwitz_flex_pair_energy tp ap dp angle F G fm gm fb gb fs gs).trans_eq
    dsimp only [hurwitzFlexMoment];ring
  · intro y _ w hw
    obtain ⟨dg,bd⟩:=der ap j i y w hw
    exact ⟨dg,bd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d0) (by positivity))⟩

end YoungWu

end
end

section
section

open Real Finset
namespace YoungWu
open private log_levels from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
open private lift_mem from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part048AspectLogDecay

private theorem rt_orbit_budget {t : ℝ} (tp : 0 < t) :
    ∃C:ℝ,0≤C ∧ ∀ (d:ℝ) (p:ℕ),0<p →
    let η:=(p:ℝ)^(-t)
    let X:=(p:ℝ)^(d+2*t)
    (((Nat.log 2 p + 1:ℕ):ℝ)^2 * ((p:ℝ)^4)^t * (p:ℝ)^t *
        η⁻¹^9 * X * p * Real.sqrt p * (1+Real.log p)) ≤
      C*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2 := by
  obtain ⟨D,dp,h⟩:=polylog_loss 3 tp
  let c:=1+1/log 2
  have cp:0<c:=by dsimp only [c];have:=log_pos (by norm_num : (1:ℝ)<2);positivity
  refine ⟨c^2*D,by positivity,?_⟩
  intro d p pn η X
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have po:1≤(p:ℝ):=by exact_mod_cast pn
  have lp:0≤1+log (p:ℝ):=by linarith [log_nonneg po]
  have levels:((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ))≤c^2*D*(p:ℝ)^t:=by
    calc
      _ ≤ (c*(1+log (p:ℝ)))^2*(1+log (p:ℝ)):=by gcongr;exact log_levels pn
      _ = c^2*(1+log (p:ℝ))^3:=by ring
      _ ≤ c^2*(D*(p:ℝ)^t):=mul_le_mul_of_nonneg_left (h po) (sq_nonneg _)
      _ = _:=by ring
  let W:=((p:ℝ)^4)^t*(p:ℝ)^t*η⁻¹^9*X*p*Real.sqrt p
  have wp:0≤W:=by dsimp only [W,η,X];positivity
  have exp:(p:ℝ)^t*W ≤ (p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2:=by
    have inv:η⁻¹=(p:ℝ)^t:=by dsimp only [η];rw [rpow_neg pp.le,inv_inv]
    have left:(p:ℝ)^t*W=(p:ℝ)^(d-1/2+17*t+2):=by
      dsimp only [W,X]
      rw [inv,←rpow_mul_natCast pp.le,←rpow_natCast_mul pp.le,sqrt_eq_rpow]
      conv_lhs => arg 2;arg 1;arg 2;rw [←rpow_one (p:ℝ)]
      simp only [←rpow_add pp];push_cast;ring_nf
    rw [left]
    calc
      _ = (p:ℝ)^(d-1/2+17*t)*(p:ℝ)^2:=by rw [rpow_add pp _ 2,rpow_two]
      _ ≤ _:=by gcongr;linarith
  calc
    _ = (((Nat.log 2 p+1:ℕ):ℝ)^2*(1+log (p:ℝ)))*W:=by dsimp only [W];ring
    _ ≤ (c^2*D*(p:ℝ)^t)*W:=mul_le_mul_of_nonneg_right levels wp
    _ = c^2*D*((p:ℝ)^t*W):=by ring
    _ ≤ c^2*D*((p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2):=mul_le_mul_of_nonneg_left exp (by positivity)
    _ = _:=by ring

private theorem rt_orbit_central {t : ℝ} (tp : 0 < t) :
    ∃C:ℝ,0≤C ∧ ∀{d:ℝ},d≤3/7 → ∀ (p:ℕ) [Fact p.Prime] {α β η : ℝ},
    HurwitzOrbitBand p t α β η →
    1/(η*α)*(1/(η*β)) ≤ ((p:ℝ)^(d+2*t))^2 →
    let R := ⌊1/(η*α)⌋₊
    let S := ⌊1/(η*β)⌋₊
    ‖hurwitzHeckeCentralBulk p ⌈(5/2:ℝ)*(p:ℝ)⌉₊ R S α β η‖/((p:ℝ)+1)^2 ≤
      C*(p:ℝ)^(d-1/2+17*t) := by
  obtain ⟨B,b0,bd⟩:=hurwitz_hecke_product_dyadic tp
  obtain ⟨D,d0,cost⟩:=rt_orbit_budget tp
  refine ⟨2*B*D,by positivity,?_⟩
  intro d dh p _ α β η h bound R S
  have pn:0<p:=(Fact.out:p.Prime).pos
  have pp:0<(p:ℝ):=by exact_mod_cast pn
  have ap:=h.ap
  have bp:=h.bp
  have ep:=h.ep
  have sm:=h.sm
  have ab:=h.ab
  let X:=(p:ℝ)^(d+2*t)
  have xp:0≤X:=Real.rpow_nonneg pp.le _
  obtain ⟨aw,bw,_,_,rm,sm',rx,sy,cap,_⟩:=h.common
  have xx:X^2≤p:=by
    apply le_trans _ cap
    dsimp only [X];rw [←rpow_mul_natCast pp.le]
    apply rpow_le_rpow_of_exponent_le (show 1≤(p:ℝ) by exact_mod_cast pn)
    push_cast;linarith
  have fr:(R:ℝ)≤1/(η*α):=Nat.floor_le (by positivity)
  have fs:(S:ℝ)≤1/(η*β):=Nat.floor_le (by positivity)
  let Z:=hurwitzHeckeRetainedPairs R S
  let total (τ:ℤ):=∑z∈Z,∑i∈range ⌈(5/2:ℝ)*(p:ℝ)⌉₊,hurwitzHeckeSpectrumTerm p i α β η τ z
  have mem (z:ℕ×ℤ) (zs:z∈Z):0<z.1 ∧ 0<z.2.natAbs ∧ z.1<p ∧ z.2.natAbs≤p ∧
      (z.1:ℝ)*(z.2.natAbs:ℝ)≤X^2 ∧ η*α*(z.2.natAbs:ℝ)≤1 ∧ η*β*(z.1:ℝ)≤1:=by
    obtain ⟨zz,zz'⟩:=mem_product.mp zs
    obtain ⟨zpos,cap⟩:=mem_Icc.mp zz
    obtain ⟨nz,rcap⟩:=(lift_mem ..).mp zz'
    have sr:(z.1:ℝ)≤S:=by exact_mod_cast cap
    have rr:(z.2.natAbs:ℝ)≤R:=by exact_mod_cast rcap
    change 4*R<p at rm;change 4*S<p at sm'
    have prod:(z.1:ℝ)*(z.2.natAbs:ℝ)≤X^2:=
      (mul_le_mul (sr.trans fs) (rr.trans fr) (by positivity) (by positivity)).trans
        ((mul_comm (1/(η*β)) (1/(η*α))).le.trans bound)
    exact ⟨zpos,by omega,by omega,by omega,prod,
      (mul_le_mul_of_nonneg_left rr (mul_pos ep ap).le).trans rx,(mul_le_mul_of_nonneg_left sr (mul_pos ep bp).le).trans sy⟩
  have each (τ:ℤ) (sign:τ=1∨τ= -1):‖total τ‖≤B*D*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2:=by
    apply (bd p ap bp ep sm ab aw bw xp xx Z sign mem).trans
    calc
      _ = B*(((Nat.log 2 p+1:ℕ):ℝ)^2*((p:ℝ)^4)^t*(p:ℝ)^t*
        η⁻¹^9*X*p*Real.sqrt p*(1+Real.log p)):=by ring
      _ ≤ B*(D*(p:ℝ)^(d-1/2+17*t)*((p:ℝ)+1)^2):=by rw [h.et]; exact mul_le_mul_of_nonneg_left (cost d p pn) b0
      _ = _:=by ring
  apply (div_le_iff₀ (by positivity : 0<((p:ℝ)+1)^2)).mpr
  unfold hurwitzHeckeCentralBulk hurwitzHeckeFreqTerm
  rw [hurwitz_hecke_central_mode_window pn rm sm' ap bp ep sm ab]
  change ‖total 1+total (-1)‖≤_
  apply (norm_add_le ..).trans
  linarith only [each 1 (Or.inl rfl),each (-1) (Or.inr rfl)]

theorem rt_orbit_variance {t : ℝ} (tp : 0 < t) (ht : t ≤ 1/2000) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d:ℝ}, 5/14 ≤ d → d ≤ 3/7 → ∀ (p : ℕ) [Fact p.Prime] {K U : ℝ},
    0 < K → 0 < U → K ≤ √(p:ℝ) → U ≤ √(p:ℝ) → (p:ℝ)^(1-d) ≤ K*U →
    let η := (p:ℝ)^(-t)
    η ≤ 1/136 → hurwitzHeckeFrameVariance p (η*K^2/p) (η*U^2/p) η ≤ C*(p:ℝ)^(d-1/2+17*t) := by
  obtain ⟨A,a0,central⟩ := rt_orbit_central tp
  obtain ⟨B,b0,rest⟩ := hurwitz_orbit_variance_remainder tp
  refine ⟨A+B,by positivity,?_⟩
  intro d dl dh p _ K U kp up kh uh ku η sm
  have pn := (Fact.out:p.Prime).pos
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have po : 1 ≤ (p:ℝ) := by exact_mod_cast pn
  have wide : (p:ℝ)^(4/7:ℝ) ≤ K*U :=
    (rpow_le_rpow_of_exponent_le po (show 4/7 ≤ 1-d by linarith)).trans ku
  have h := hurwitz_orbit_band tp ht kp up kh uh wide sm
  have size := hurwitz_orbit_product_cutoff (t:=t) pp kp up ku
  have c := central dh p h size
  have s := rest p h
  have le (x:ℂ) : x.re/((p:ℝ)+1)^2 ≤ ‖x‖/((p:ℝ)+1)^2 := by gcongr;exact Complex.re_le_norm _
  have l := rpow_le_rpow_of_exponent_le po (show -1/7+6*t ≤ d-1/2+17*t by linarith)
  apply s.trans
  rw [add_mul]
  exact add_le_add ((le _).trans c) (mul_le_mul_of_nonneg_left l b0)

theorem rt_flex_cost {p A B t τ C:ℝ} (po:1≤p) (tp:0<τ) (ts:τ≤1/2000)
    (ap:0<A) (bp:0<B) (c0:0≤C) (eq:A*B=t) (hi:t≤p^τ) (lo:t⁻¹≤p^(1/6:ℝ)):
    (A*B)^(-(1/2):ℝ)*(hurwitzOrbitRowCount A (2*B)*C)≤19*C*p^(3/7:ℝ):=by
  have pp:=zero_lt_one.trans_le po
  have w1:=one_le_rpow po tp.le
  have q:=mul_pos ap bp
  have inv:(A*B)^(-(1/2):ℝ)≤p^(1/12:ℝ):=by
    rw [rpow_neg q.le,←inv_rpow q.le,eq]
    calc
      _≤(p^(1/6:ℝ))^(1/2:ℝ):=rpow_le_rpow (by rw [←eq];positivity) lo (by norm_num)
      _=p^(1/12:ℝ):=by rw [←rpow_mul pp.le];norm_num
  have cnt:hurwitzOrbitRowCount A (2*B)≤19*p^τ:=(hurwitz_flex_row_count ap (show 0<2*B by positivity)).trans
    (by linarith only [eq,w1,hi])
  have cn:0≤hurwitzOrbitRowCount A (2*B):=by dsimp only [hurwitzOrbitRowCount];positivity
  calc
    _≤p^(1/12:ℝ)*(19*p^τ*C):=mul_le_mul inv
      (mul_le_mul_of_nonneg_right cnt c0) (by positivity) (by positivity)
    _=19*C*p^(1/12+τ:ℝ):=by rw [rpow_add pp];ring
    _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) (by positivity)

private theorem rt_area_power {p t τ:ℝ} (po:1≤p) (tp:0<τ) (xp:0<t):
    t^(-(1/2):ℝ)*sqrt t≤p^τ:=by
  rw [sqrt_eq_rpow,←rpow_add xp,neg_add_cancel,rpow_zero]
  exact one_le_rpow po tp.le

theorem rt_flex_moment {p t τ Z:ℝ} (po:1≤p) (tp:0<τ) (xp:0<t) (hi:t≤p^τ) (_lo:t⁻¹≤p^(1/6:ℝ)):
    hurwitzFlexMoment Z (1/2) t≤19*Z^2*p^(3*τ):=by
  have pp:=zero_lt_one.trans_le po
  have w1:=one_le_rpow po tp.le
  have y:=rt_area_power po tp xp
  have q:3+16*t≤19*p^τ:=by linarith
  calc
    _=(3+16*t)*Z^2*(t^(-(1/2):ℝ)*sqrt t)^2:=by
      rw [mul_pow,sq_sqrt xp.le];unfold hurwitzFlexMoment;ring
    _≤(19*p^τ)*Z^2*(p^τ)^2:=by gcongr
    _=19*Z^2*p^(3*τ):=by rw [show 3*τ=τ+τ+τ by ring,rpow_add pp,rpow_add pp];ring

theorem rt_flex_haar_cost {p a b T τ Z:ℝ} (po:1≤p) (tp:0<τ) (ap:0<a) (bp:0<b) (Tp:0<T)
    (_z0:0≤Z) (_al:a⁻¹≤p^(1/6:ℝ)) (_bl:b⁻¹≤p^(1/6:ℝ))
    (ratio:sqrt a*sqrt b*p^(1/14:ℝ)≤2*T) (hi:T≤p):
    16*(Z*b^(-(1/2):ℝ))*(Z*a^(-(1/2):ℝ))*a*b*(3+log (1+5*T))/T≤
      32*Z^2*(3+log 6+1/τ)*p^(-(1/14)+3*τ:ℝ):=by
  have pp:=zero_lt_one.trans_le po
  have ha:=rt_area_power po tp ap
  have hb:=rt_area_power po tp bp
  have hs:=hurwitz_flex_log po tp Tp hi
  have l6:0≤log 6:=log_nonneg (by norm_num)
  have lt:0≤log (1+5*T):=log_nonneg (by linarith)
  have h:sqrt a*sqrt b≤2*T*p^(-(1/14):ℝ):=by
    rw [rpow_neg pp.le,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact ratio
  calc
    _=16*Z^2*(a^(-(1/2):ℝ)*sqrt a)*(b^(-(1/2):ℝ)*sqrt b)*
        (sqrt a*sqrt b)*(3+log (1+5*T))/T:=by
      have q:=Real.sq_sqrt ap.le
      have r:=Real.sq_sqrt bp.le
      rw [show 16*Z^2*(a^(-(1/2):ℝ)*sqrt a)*(b^(-(1/2):ℝ)*sqrt b)*(sqrt a*sqrt b)=
        16*(Z*b^(-(1/2):ℝ))*(Z*a^(-(1/2):ℝ))*(sqrt a)^2*(sqrt b)^2 by ring,q,r]
    _≤16*Z^2*p^τ*p^τ*(2*T*p^(-(1/14):ℝ))*((3+log 6+1/τ)*p^τ)/T:=by gcongr
    _=32*Z^2*(3+log 6+1/τ)*p^(-(1/14)+3*τ:ℝ):=by
      rw [show 3*τ=τ+τ+τ by ring,rpow_add pp,rpow_add pp,rpow_add pp];field_simp;ring

theorem rt_flex_energy_budget {p τ a b Z:ℝ} (po:1≤p) (tp:0<τ) (ap:0<a) (bp:0<b)
    (ah:a≤p^τ) (bh:b≤p^τ) (al:a⁻¹≤p^(1/6:ℝ)) (bl:b⁻¹≤p^(1/6:ℝ)):
    let Da:=hurwitzFlexMoment Z (1/2) a
    let Db:=hurwitzFlexMoment Z (1/2) b
    let D:=19*Z^2
    let B:=(1+4*D+20*D*D)*p^(6*τ)
    1≤B ∧ 4*Da≤B ∧ 4*Db≤B ∧ 20*Da*Db≤B:=by
  intro Da Db D B
  have pp:=zero_lt_one.trans_le po
  have d0:0≤D:=by dsimp only [D];positivity
  have da:0≤Da:=by dsimp only [Da,hurwitzFlexMoment];positivity
  have db:0≤Db:=by dsimp only [Db,hurwitzFlexMoment];positivity
  have au:Da≤D*p^(3*τ):=rt_flex_moment po tp ap ah al
  have bu:Db≤D*p^(3*τ):=rt_flex_moment po tp bp bh bl
  have k:1≤p^(6*τ):=one_le_rpow po (by positivity)
  have e:p^(3*τ)≤p^(6*τ):=rpow_le_rpow_of_exponent_le po (by linarith)
  have b1:1≤1+4*D+20*D*D:=by nlinarith
  have bd:4*D*p^(3*τ)≤B:=mul_le_mul (by nlinarith) e (by positivity) (by positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le b1 k,?_,?_,?_⟩
  · exact (show 4*Da≤4*D*p^(3*τ) by linarith).trans bd
  · exact (show 4*Db≤4*D*p^(3*τ) by linarith).trans bd
  calc
    _≤20*(D*p^(3*τ))*(D*p^(3*τ)):=by gcongr
    _=20*D*D*p^(6*τ):=by rw [show 6*τ=3*τ+3*τ by ring,rpow_add pp];ring
    _≤B:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end YoungWu

end

section
open Real Finset
open scoped Classical
namespace YoungWu
open private second_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

private noncomputable def rtCoeff (H K s t i j:ℝ) (x:ℕ×ℕ):ℂ:=
  (rtMono t j ((x.2:ℝ)/K)*rtMono s i ((x.1:ℝ)/H))/(sqrt (H*K):ℂ)

private theorem rtPacket_sample (p:ℕ) [Fact p.Prime] {H K : ℝ}
    (hp : 0 < H) (kp : 0 < K) (hu : 2*H ≤ (↑(p-1:ℕ):ℝ)) (ku : 2*K ≤ (↑(p-1:ℕ):ℝ))
    (b : Bool) (s t i j:ℝ) (m : HurwitzHeckeLine p) :
    let r := sqrt (p:ℝ)
    let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
    hurwitzPrimitiveSiegel (rtPacket (K/r) (H/r) b t s j i) (hurwitzHeckeRowRepresentative m) =
      (r:ℂ)*hurwitzHeckePacket m (hurwitzHeckeSignedUnit p b) X (rtCoeff H K s t i j) := by
  intro r X
  have pn : 0 < p := (Fact.out:p.Prime).pos
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have rp : 0 < r := sqrt_pos.mpr pp
  let W:=fun z:ℝ×ℝ=>(r:ℂ)*((rtMono t j (z.2/K)*rtMono s i (z.1/H))/(sqrt (H*K):ℂ))
  have scale:(K/r*(H/r))^(-(1/2):ℝ)=r/sqrt (H*K):=by
    rw [div_mul_div_comm,show r*r=(p:ℝ) from Real.mul_self_sqrt pp.le,mul_comm K H,
      Real.rpow_neg (by positivity),←Real.sqrt_eq_rpow,Real.sqrt_div (by positivity),inv_div]
  have box:rtPacket (K/r) (H/r) b t s j i=hurwitzHeckeSignedBoxTest p b 0 (p-1) 0 (p-1) W:=by
    funext v
    let x:=hurwitzOrbitOrdinate b v*r
    let z:=v.1*r
    change (K/r*(H/r))^(-(1/2):ℝ) •
      (rtMono t j (v.1/(K/r))*rtMono s i (hurwitzOrbitOrdinate b v/(H/r))) =
      if ((0:ℕ):ℝ)<x ∧ x≤(↑(p-1:ℕ):ℝ) ∧ ((0:ℕ):ℝ)<z ∧ z≤(↑(p-1:ℕ):ℝ)
      then W (x,z) else 0
    rw [div_div_eq_mul_div,div_div_eq_mul_div,Nat.cast_zero,scale]
    by_cases hi : 0<x ∧ x≤(↑(p-1:ℕ):ℝ) ∧ 0<z ∧ z≤(↑(p-1:ℕ):ℝ)
    · rw [ite_eq_left hi,Complex.real_smul,Complex.ofReal_div]
      dsimp only [W,x,z];ring
    · rw [ite_eq_right hi]
      by_cases hx : rtMono s i (x/H) = 0
      · rw [hx,mul_zero,smul_zero]
      by_cases hz : rtMono t j (z/K) = 0
      · rw [hz,zero_mul,smul_zero]
      obtain ⟨x1,x2⟩:=rtAxis_support s (rtκ i) (x/H) hx
      obtain ⟨z1,z2⟩:=rtAxis_support t (rtκ j) (z/K) hz
      exfalso
      apply hi
      exact ⟨by linarith [(lt_div_iff₀ hp).mp x1],by linarith [(div_lt_iff₀ hp).mp x2],
        by linarith [(lt_div_iff₀ kp).mp z1],by linarith [(div_lt_iff₀ kp).mp z2]⟩
  rw [box]
  apply (hurwitz_hecke_signed_box_sample m b 0 (p-1) 0 (p-1) (by omega) W).trans
  rw [hurwitzHeckePacket,hurwitzHeckePacket,mul_sum]
  apply sum_congr rfl
  intro z _
  dsimp only [W,rtCoeff]
  ring

theorem rtPacket_cell (p:ℕ) [Fact p.Prime] {H K V U : ℝ}
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (hu : 2*H ≤ (↑(p-1:ℕ):ℝ)) (ku : 2*K ≤ (↑(p-1:ℕ):ℝ))
    (vu : 2*V ≤ (↑(p-1:ℕ):ℝ)) (uu : 2*U ≤ (↑(p-1:ℕ):ℝ))
    (b:Bool) (s t u v i j k l:ℝ):
    let r:=sqrt (p:ℝ)
    let f:=rtPacket (K/r) (H/r) false t s j i
    let g:=rtPacket (V/r) (U/r) b u v k l
    hurwitzRTFlexCell p H K V U b (vertical s i) (vertical t j) (vertical u k) (vertical v l)=
      (Real.exp (4+(|i|+|j|+|k|+|l|)):ℂ)*hurwitzHeckeFiniteCovariance p f g:=by
  intro r f g
  let F := hurwitzPrimitiveSiegel f
  let G := hurwitzPrimitiveSiegel g
  let P := fun φ => hurwitzHeckeComplexAverage p φ 1
  let X := hurwitzHeckePrimitiveBox 0 (p-1) 0 (p-1)
  let a := hurwitzHeckeSignedUnit p b
  let w := rtCoeff H K s t i j
  let z := rtCoeff U V v u l k
  let A := fun m : HurwitzHeckeLine p => hurwitzHeckePacket m 1 X w
  let B := fun m : HurwitzHeckeLine p => hurwitzHeckePacket m a X z
  let n : ℂ := (p:ℂ)+1
  have pn := (Fact.out:p.Prime).pos
  have pr : 0 < (p:ℝ) := Nat.cast_pos.mpr pn
  have r2 : (r:ℂ)*r=(p:ℂ) := by dsimp only [r];exact_mod_cast Real.mul_self_sqrt pr.le
  have n0 : n≠0 := by dsimp only [n];exact_mod_cast (by omega : p+1≠0)
  have p0 : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr pn.ne'
  have fi (m:HurwitzHeckeLine p) : F (hurwitzHeckeRowRepresentative m)=(r:ℂ)*A m := by
    have h := rtPacket_sample p hp kp hu ku false s t i j m
    simpa only [hurwitzHeckeSignedUnit,Bool.false_eq_true,ite_false,Units.val_one] using h
  have gi (m:HurwitzHeckeLine p) : G (hurwitzHeckeRowRepresentative m)=(r:ℂ)*B m :=
    rtPacket_sample p up vp uu vu b v u l k m
  have den : ∀y∈X, (y.2:ZMod p)≠0 := second_unit (by omega)
  have mA : (∑m,A m)=∑y∈X,w y := hurwitz_hecke_packet_mean _ X w den
  have mB : (∑m,B m)=∑y∈X,z y := hurwitz_hecke_packet_mean _ X z den
  have eval (Φ:HurwitzRealSL→ℂ) : P Φ=n⁻¹*(∑m:HurwitzHeckeLine p,Φ (hurwitzHeckeRowRepresentative m)) := by
    simp only [P,hurwitzHeckeComplexAverage,Complex.real_smul,n,mul_one,Complex.ofReal_inv,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have prod (m:HurwitzHeckeLine p) : F (hurwitzHeckeRowRepresentative m)*G (hurwitzHeckeRowRepresentative m)=
      (p:ℂ)*(A m*B m) := by rw [fi,gi,←r2];ring
  have orig := hurwitz_hecke_physical_orbit a X X w z den den
  have ori : (∑x∈X,∑y∈X,hurwitzFkmKernel a x.2 x.1 y.1 y.2*(w x*z y)) =
      (∑m,A m*B m)-((p:ℂ)-1)⁻¹*(∑y∈X,w y)*(∑y∈X,z y) := by
    simpa only [A,B,hurwitzHeckePacket,one_mul] using orig
  have cov:(∑x∈X,∑y∈X,hurwitzFkmKernel a x.2 x.1 y.1 y.2*(w x*z y))=
      hurwitzHeckeFiniteCovariance p f g:=by
    apply ori.trans
    change (∑m,A m*B m)-((p:ℂ)-1)⁻¹*(∑y∈X,w y)*(∑y∈X,z y) =
      (n/p)*(P (fun x => F x*G x) - (n/((p:ℂ)-1))*P F*P G)
    simp_rw [eval,prod,fi,gi,←mul_sum,mA,mB]
    have rr : (r:ℂ)^2=(p:ℂ) := by rw [pow_two,r2]
    field_simp [n0,p0,show (p:ℂ)-1≠0 by exact sub_ne_zero.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_one)]
    ring_nf
    rw [rr];ring
  rw [←cov]
  dsimp only [hurwitzRTFlexCell]
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro y _
  have e:(Real.exp (4+(|i|+|j|+|k|+|l|)):ℂ)*Real.exp (-(1+|j|))*Real.exp (-(1+|i|))*
      Real.exp (-(1+|k|))*Real.exp (-(1+|l|))=1:=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_mul,
      ←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add,
      show 4+(|i|+|j|+|k|+|l|)+ -(1+|j|)+ -(1+|i|)+ -(1+|k|)+ -(1+|l|)=0 by ring,
      Real.exp_zero,Complex.ofReal_one]
  dsimp only [w,z,a,rtCoeff]
  rw [rtMono_exact,rtMono_exact,rtMono_exact,rtMono_exact,
    show H*K*V*U=H*K*(U*V) by ring,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  conv_lhs => rw [←one_mul (_ / _),←e]
  ring

end YoungWu

end

section
open Real MeasureTheory Filter
open scoped Classical YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_rt_flex_uniform {τ:ℝ} (tp:0<τ) (ts:τ≤1/2000) (b:Bool) (s t u v:ℝ):
    ∃C:ℝ,0≤C ∧ ∃N:ℕ,∀{d:ℝ},5/14≤d→d≤3/7→∀(p:ℕ) [Fact p.Prime],N≤p→∀{H K V U:ℝ},
    HurwitzCrossSlice p τ H K V U→H*V≤K*U*(p:ℝ)^(2*d)→∀(i j k l:ℝ),
    ‖hurwitzRTFlexCell p H K V U b (vertical s i) (vertical t j) (vertical u k) (vertical v l)‖≤
      C*Real.exp (|i|+|j|+|k|+|l|)*(p:ℝ)^((d-1/2)/2+21*τ):=by
  obtain ⟨n,n0⟩:=exists_nat_gt (1/τ)
  have nt:=((div_lt_iff₀ tp).mp n0).le
  obtain ⟨C,c0,variance⟩:=rt_orbit_variance tp ts
  obtain ⟨Z,z0,mass⟩:=rtPacket_mass s t u v
  obtain ⟨L,e,l0,ep,left⟩:=rtPacket_differences n false t s
  obtain ⟨R,h,r0,hp,right⟩:=rtPacket_differences n b u v
  have lim:=(tendsto_rpow_neg_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,small⟩:=eventually_atTop.mp (lim.eventually_lt_const
    (show 0< min (1/136) (min 1 (min e h)/16) by positivity))
  let A:=1+19*L+19*R
  let D:=19*Z^2
  let B:=1+4*D+20*D*D
  let S:=1+sqrt C
  let J:=2*(3^n*A*A)*16^n+5^n*B*S
  let P:=8*A*A+J*(1+2*B+J)
  let Q:=32*Z^2*(3+log 6+1/τ)
  have a1:1≤A:=by dsimp only [A];exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ap:=zero_lt_one.trans_le a1
  have b0:0≤B:=by dsimp only [B,D];positivity
  have sp:0<S:=by dsimp only [S];positivity
  have p0:0≤P:=by dsimp only [P,J];positivity
  have q0:0≤Q:=by
    have lg:0≤log 6:=log_nonneg (by norm_num)
    dsimp only [Q];positivity
  refine ⟨Real.exp 4*(P+Q),by positivity,N,?_⟩
  intro d dl dh p _ pn H K V U m angle i j k l
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have po:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp':=m.hp
  have kp:=m.kp
  have vp:=m.vp
  have up:=m.up
  have kh:K≤H:=by linarith only [m.hk,kp]
  have uv:U≤V:=by linarith only [m.vu,up]
  let r:=sqrt (p:ℝ)
  let x:=sqrt ((p:ℝ)*K/H)
  let y:=sqrt ((p:ℝ)*U/V)
  let η:=(p:ℝ)^(-τ)
  let α:=η*x^2/p
  let β:=η*y^2/p
  let δ:=16*η
  let Ω:=Function.support (hurwitzPositiveBump α β η)
  let M:=A*(p:ℝ)^(3/7:ℝ)
  let W:=B*(p:ℝ)^(6*τ)
  let σ:=S*(p:ℝ)^((d-1/2)/2+9*τ)
  let f:=rtPacket (K/r) (H/r) false t s j i
  let g:=rtPacket (V/r) (U/r) b u v k l
  have rp:0<r:=sqrt_pos.mpr pp
  have ηp:0<η:=rpow_pos_of_pos pp _
  have dp:0<δ:=by dsimp only [δ];positivity
  have m1:1≤M:=one_le_mul_of_one_le_of_one_le a1 (one_le_rpow po (by norm_num))
  have σp:0<σ:=by dsimp only [σ];positivity
  obtain ⟨sm,ds⟩:=le_min_iff.mp (small p pn).le
  change η≤1/136 at sm
  have big:136≤(p:ℝ)^τ:=by
    have q:=sm
    dsimp only [η] at q
    rw [rpow_neg pp.le,←one_div,div_le_div_iff₀ (by positivity) (by norm_num)] at q
    linarith
  have dd:δ≤ min 1 (min e h):=by
    rw [show δ=η*16 by dsimp only [δ];ring]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mp ds
  obtain ⟨ds',de⟩:=le_min_iff.mp dd
  obtain ⟨xp,yp,xh,yh,xy⟩:=hurwitz_flex_effective_scales pp kp up kh uv angle
  have var:=variance dl dh p xp yp xh yh xy sm
  have width:(p:ℝ)^(4/7:ℝ)≤x*y:=
    (rpow_le_rpow_of_exponent_le po (show 4/7≤1-d by linarith)).trans xy
  have band:=hurwitz_orbit_band tp ts xp yp xh yh width sm
  have pert:=hurwitz_flex_perturb pp kp up kh uv ηp (by linarith)
  have aeq:K/r*(H/r)=H*K/p:=by
    rw [div_mul_div_comm,show r*r=(p:ℝ) from Real.mul_self_sqrt pp.le];ring
  have beq:V/r*(U/r)=V*U/p:=by
    rw [div_mul_div_comm,show r*r=(p:ℝ) from Real.mul_self_sqrt pp.le]
  have al:=m.flex_inverse ts big
  have bl:=m.flip.flex_inverse ts big
  have lm:19*L≤A:=by dsimp only [A];linarith only [show 0≤19*R by positivity]
  have rm:19*R≤A:=by dsimp only [A];linarith only [show 0≤19*L by positivity]
  have xf:HurwitzOrbitDifferences Ω δ n M (hurwitzPrimitiveSiegel f):=by
    apply (left j i (A:=K/r) (B:=H/r) (by positivity) (by positivity) dp (de.trans (min_le_left ..)) Ω
      (fun y hy=>by simpa only [mul_div_assoc] using (pert y hy).1)).mono dp.le
    exact (rt_flex_cost po tp ts (by positivity) (by positivity) l0 aeq m.flex_upper al).trans
      (mul_le_mul_of_nonneg_right lm (by positivity))
  have yg:HurwitzOrbitDifferences Ω δ n M (hurwitzPrimitiveSiegel g):=by
    apply (right k l (A:=V/r) (B:=U/r) (by positivity) (by positivity) dp (de.trans (min_le_right ..)) Ω
      (fun y hy=>by simpa only [mul_div_assoc] using (pert y hy).2)).mono dp.le
    exact (rt_flex_cost po tp ts (by positivity) (by positivity) r0 beq m.flip.flex_upper bl).trans
      (mul_le_mul_of_nonneg_right rm (by positivity))
  obtain ⟨ef,eg,efg,haar⟩:=mass pp hp' kp vp up m.gap b i j k l
  obtain ⟨w1,wa,wb,wab⟩:=rt_flex_energy_budget (Z:=Z) po tp (by positivity)
    (by positivity) m.flex_upper m.flip.flex_upper al bl
  have err:=hurwitz_orbit_flex_covariance p n (B:=W) (σ:=σ) m1 w1 σp dp.le ds'
    band.ap band.bp band.ep (by linarith [band.a]) (by linarith [band.b]) sm band.ab
    f g (rtPacket_measurable ..) (rtPacket_measurable ..) xf yg
    (ef.trans wa) (eg.trans wb) (efg.trans wab) (hurwitz_flex_variance_budget po tp c0 var)
  have diff:‖hurwitzHeckeFiniteCovariance p f g-hurwitzPrimitiveCovariance f g‖≤
      P*(p:ℝ)^((d-1/2)/2+21*τ):=
    err.trans (hurwitz_flex_smoothing_budget po ap.le b0 sp.le tp ts nt dl dh)
  have center:‖hurwitzPrimitiveCovariance f g‖≤Q*(p:ℝ)^((d-1/2)/2+21*τ):=by
    apply (haar.trans (rt_flex_haar_cost po tp (by positivity) (by positivity) (by positivity)
      z0 al bl m.flex_ratio (m.flex_upper_T ts big))).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le po (by linarith)) q0
  obtain ⟨hH,hK⟩:=m.flex_inside ts big
  obtain ⟨hV,hU⟩:=m.flip.flex_inside ts big
  have saved:‖hurwitzHeckeFiniteCovariance p f g‖≤(P+Q)*(p:ℝ)^((d-1/2)/2+21*τ):=by
    rw [add_mul]
    exact (norm_le_norm_sub_add (hurwitzHeckeFiniteCovariance p f g) (hurwitzPrimitiveCovariance f g)).trans
      (add_le_add diff center)
  rw [rtPacket_cell p hp' kp vp up hH hK hV hU b s t u v i j k l,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_add]
  exact (mul_le_mul_of_nonneg_left saved (by positivity : 0≤Real.exp 4*Real.exp (|i|+|j|+|k|+|l|))).trans_eq
    (by ring)

end YoungWu

end
end
end

-- RAZ2Rows
section
open Finset Real

namespace YoungWu.Band.UpperRect

variable {p : ℕ} [Fact p.Prime] {A B : ℕ}

set_option maxHeartbeats 1100000 in
noncomputable def centered (a : (ZMod p)ˣ) (x y : ZMod p) : ℂ :=
  if x = 0 ∨ y = 0 then 0
  else (if x = (a:ZMod p)*y then 1 else 0) - ((p:ℂ)-1)⁻¹

set_option maxHeartbeats 1100000 in
noncomputable def entry (a : (ZMod p)ˣ) (k u h v : ℕ) : ℂ :=
  centered a ((h:ZMod p)*(v:ZMod p)) ((k:ZMod p)*(u:ZMod p))

set_option maxHeartbeats 1100000 in
noncomputable def paritySign (κ : ℕ) : ℂ := if κ = 0 then 1 else -1

set_option maxHeartbeats 1100000 in
theorem split_center (x y : ZMod p) (f : ℕ → ℂ) :
    ((p-1:ℕ):ℂ)⁻¹ * primeParityKernel x y f =
    centered 1 x y * ((f 0+f 1)/2) + centered (-1) x y * ((f 0-f 1)/2) := by
  by_cases h : x = 0 ∨ y = 0
  · simp [centered,primeParityKernel,h]
  have pp := (Fact.out : p.Prime).two_le
  have e : ((p-1:ℕ):ℂ) = (p:ℂ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have nz : (p:ℂ)-1 ≠ 0 := by rw [← e]; exact Nat.cast_ne_zero.mpr (by omega)
  simp only [primeParityKernel, ite_eq_right h, e, show y = x ↔ x = y from eq_comm,
    show y = -x ↔ x = -y by constructor <;> intro z <;> rw [z,neg_neg], centered,Units.val_one,Units.val_neg,neg_mul,one_mul]
  split_ifs <;> field_simp <;> ring

set_option maxHeartbeats 1100000 in
theorem raw_entry {κ : ℕ} (hk : κ ≤ 1) (k v h u : ℕ) :
    rawF p κ k v h u =
    (entry (1 : (ZMod p)ˣ) k u h v + paritySign κ * entry (-1 : (ZMod p)ˣ) k u h v) / 2 := by
  rw [rawF, split_center]
  rcases (by omega : κ=0 ∨ κ=1) with rfl|rfl <;> simp [paritySign,entry] <;> ring

set_option maxHeartbeats 1100000 in
theorem unit_lt {n : ℕ} (np : 0 < n) (nl : n < p) : (n:ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt np nl ((ZMod.natCast_eq_zero_iff ..).mp h)

set_option maxHeartbeats 1100000 in
theorem prefix_exact (a : (ZMod p)ˣ) {v c : ZMod p} (vn : v ≠ 0) (cn : c ≠ 0)
    (bp : B < p) :
    (∑ n ∈ Ioc 0 B, centered a ((n:ZMod p)*v) c) =
      (if ((a:ZMod p)*c/v).val ∈ Ioc 0 B then 1 else 0) - (B:ℂ)*((p:ℂ)-1)⁻¹ := by
  let r := (a:ZMod p)*c/v
  calc
    _ = ∑ n ∈ Ioc 0 B, ((if n = r.val then (1:ℂ) else 0) - ((p:ℂ)-1)⁻¹) := by
      refine sum_congr rfl fun n hn => ?_
      have nl := (mem_Ioc.mp hn).2.trans_lt bp
      have un := mul_ne_zero (unit_lt (mem_Ioc.mp hn).1 nl) vn
      have e : (n:ZMod p)*v = (a:ZMod p)*c ↔ n = r.val := by
        rw [← eq_div_iff vn]
        change (n:ZMod p) = r ↔ _
        rw [← (ZMod.val_injective p).eq_iff,ZMod.val_natCast, Nat.mod_eq_of_lt nl]
      simp only [centered, ite_eq_right (not_or.mpr ⟨un,cn⟩), e]
    _ = _ := by
      rw [sum_sub_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

set_option maxHeartbeats 1100000 in
theorem column_zero (a : (ZMod p)ˣ) (v c : ZMod p) :
    ∑ n ∈ Ioc 0 p, centered a ((n:ZMod p)*v) c = 0 := by
  by_cases h : v = 0 ∨ c = 0
  · rcases h with rfl|rfl <;> simp [centered]
  obtain ⟨vn,cn⟩ := not_or.mp h
  have pp := (Fact.out : p.Prime).two_le
  let r := (a:ZMod p)*c/v
  have rn : r ≠ 0 := div_ne_zero (mul_ne_zero a.ne_zero cn) vn
  have rl := r.val_lt
  have rp : r.val ≠ 0 := fun e => rn ((ZMod.val_injective p)
    (e.trans ZMod.val_zero.symm))
  have rm : r.val ∈ Ioc 0 (p-1) := mem_Ioc.mpr ⟨by omega,by omega⟩
  have e := sum_Ioc_succ_top (f := fun n : ℕ => centered a ((n:ZMod p)*v) c)
    (Nat.zero_le (p-1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at e
  have q : ((p-1:ℕ):ℂ) = (p:ℂ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have nz : (p:ℂ)-1 ≠ 0 := by rw [← q]; exact Nat.cast_ne_zero.mpr (by omega)
  rw [e,prefix_exact a vn cn (by omega : p-1 < p),ite_eq_left rm,q,mul_inv_cancel₀ nz]
  simp [centered,ZMod.natCast_self]

set_option maxHeartbeats 1100000 in
theorem column_bound (a : (ZMod p)ˣ) (v c : ZMod p) (bp : B < p) :
    ‖∑ n ∈ Ioc 0 B, centered a ((n:ZMod p)*v) c‖ ≤ 2 := by
  by_cases h : v = 0 ∨ c = 0
  · rcases h with rfl|rfl <;> simp [centered]
  obtain ⟨vn,cn⟩ := not_or.mp h
  have pp := (Fact.out : p.Prime).two_le
  have e : (p:ℂ)-1 = ((p-1:ℕ):ℂ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [prefix_exact a vn cn bp, e]
  apply (norm_sub_le ..).trans
  have q : ‖(B:ℂ)*((p-1:ℕ):ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast,← div_eq_mul_inv]
    exact (div_le_one (Nat.cast_pos.mpr (by omega : 0 < p-1) : 0 < ((p-1:ℕ):ℝ))).mpr
      (Nat.cast_le.mpr (by omega))
  apply (add_le_add (show ‖(if ((a:ZMod p)*c/v).val ∈ Ioc 0 B then (1:ℂ) else 0)‖ ≤ 1 by
    split <;> simp) q).trans
  norm_num

set_option maxHeartbeats 1100000 in
theorem fold_period {p : ℕ} (pp : 0 < p) {F : ℕ → ℂ} (per : ∀ n, F (n+p) = F n)
    (z : ∑ n ∈ Ioc 0 p, F n = 0) (B : ℕ) :
    (∑ n ∈ Ioc 0 B, F n) = ∑ n ∈ Ioc 0 (B % p), F n := by
  induction B using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < p
    · rw [Nat.mod_eq_of_lt h]
    have pt := le_of_not_gt h
    have eq : (∑ n ∈ Ioc 0 (t-p), F n) = ∑ n ∈ Ioc p t, F n := by
      apply sum_bij (fun n _ => n+p)
      · intro n hn; simp only [mem_Ioc] at hn ⊢; omega
      · intro n _ k _ e; omega
      · intro n hn
        refine ⟨n-p,?_,?_⟩ <;> simp only [mem_Ioc] at hn ⊢ <;> omega
      · intro n _; exact (per n).symm
    rw [← sum_Ioc_consecutive F (Nat.zero_le p) pt, z, zero_add, ← eq,
      ih (t-p) (by omega), Nat.mod_eq_sub_mod pt]

set_option maxHeartbeats 1100000 in
theorem line_cut (a : (ZMod p)ˣ) (k u v : ℕ) (ab : A ≤ B) :
    (∑ h ∈ Ioc A B, entry a k u h v) =
    (∑ h ∈ Ioc 0 (B % p), entry a k u h v) - ∑ h ∈ Ioc 0 (A % p), entry a k u h v := by
  let F (h : ℕ) := entry a k u h v
  have e (n : ℕ) : (∑ h ∈ Ioc 0 n, F h) = ∑ h ∈ Ioc 0 (n % p), F h :=
    fold_period (F:=F) (Fact.out : p.Prime).pos (by intro h; simp [F,entry,ZMod.natCast_self])
      (column_zero a v ((k:ZMod p)*(u:ZMod p))) n
  change (∑ h ∈ Ioc A B, F h) = (∑ h ∈ Ioc 0 (B % p), F h) - ∑ h ∈ Ioc 0 (A % p), F h
  rw [← e,← e,← sum_Ioc_consecutive F (Nat.zero_le A) ab, add_sub_cancel_left]

set_option maxHeartbeats 1100000 in
theorem line_bound (a : (ZMod p)ˣ) (k u v : ℕ) (ab : A ≤ B) :
    ‖∑ h ∈ Ioc A B, entry a k u h v‖ ≤ 4 := by
  rw [line_cut a k u v ab]
  have b (n : ℕ) := column_bound a v ((k:ZMod p)*(u:ZMod p)) (Nat.mod_lt n (Fact.out : p.Prime).pos)
  exact (norm_sub_le ..).trans ((add_le_add (b B) (b A)).trans_eq (by norm_num))

set_option maxHeartbeats 1100000 in
noncomputable def rect (a : (ZMod p)ˣ) (k M u R x X y Y : ℕ) : ℂ :=
  ∑ i ∈ Ioc k M, ∑ j ∈ Ioc u R, ∑ h ∈ Ioc x X, ∑ v ∈ Ioc y Y, entry a i j h v

variable {k M u R x X y Y : ℕ}

set_option maxHeartbeats 1100000 in
theorem rect_swap (a : (ZMod p)ˣ) (k M u R x X y Y : ℕ) :
    rect a k M u R x X y Y = rect a k M u R y Y x X := by
  unfold rect
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun h _ => ?_
  unfold entry
  rw [mul_comm (v:ZMod p)]

set_option maxHeartbeats 1100000 in
theorem rect_cut (a : (ZMod p)ˣ) (k M u R y Y : ℕ) (xx : x ≤ X) :
    rect a k M u R x X y Y =
      rect a k M u R 0 (X % p) y Y - rect a k M u R 0 (x % p) y Y := by
  rw [rect,rect,rect,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (s:=Ioc x X),sum_comm (s:=Ioc 0 (X % p)),sum_comm (s:=Ioc 0 (x % p)),
    ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => line_cut a i j v xx

set_option maxHeartbeats 1100000 in
theorem rect_clip (a : (ZMod p)ˣ) (xx : x ≤ X) (yy : y ≤ Y) {C : ℝ}
    (bound : ∀ r s : ℕ, r ≤ X → s ≤ Y → r < p → s < p →
      ‖rect a k M u R 0 r 0 s‖ ≤ C) :
    ‖rect a k M u R x X y Y‖ ≤ 4*C := by
  have pp := (Fact.out : p.Prime).pos
  have first (r : ℕ) (rx : r ≤ X) :
      ‖rect a k M u R 0 (r % p) y Y‖ ≤ C+C := by
    rw [rect_swap,rect_cut a k M u R 0 (r % p) yy,
      rect_swap a k M u R 0 (Y % p),rect_swap a k M u R 0 (y % p)]
    have e (s : ℕ) (sy : s ≤ Y) :=
      bound (r % p) (s % p) ((Nat.mod_le r p).trans rx) ((Nat.mod_le s p).trans sy)
        (Nat.mod_lt r pp) (Nat.mod_lt s pp)
    exact (norm_sub_le ..).trans (add_le_add (e Y le_rfl) (e y yy))
  rw [rect_cut a k M u R y Y xx]
  exact (norm_sub_le ..).trans ((add_le_add (first X le_rfl) (first x xx)).trans_eq (by ring))

set_option maxHeartbeats 1100000 in
theorem rect_small (a : (ZMod p)ˣ) (k M u R y Y : ℕ) (xx : x ≤ X) :
    ‖rect a k M u R x X y Y‖ ≤ 4*M*R*Y := by
  unfold rect
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ Ioc k M, ∑ _j ∈ Ioc u R, ∑ _v ∈ Ioc y Y, (4:ℝ) := by
      refine sum_le_sum fun i _ => (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_)
      rw [sum_comm]
      exact (norm_sum_le ..).trans (sum_le_sum fun v _ => line_bound a i j v xx)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      have e (n m : ℕ) : ((n-m:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n m)
      calc
        _ ≤ (M:ℝ)*(R*(Y*4 : ℝ) : ℝ) :=
          mul_le_mul (e M k) (mul_le_mul (e R u)
            (mul_le_mul_of_nonneg_right (e Y y) (by positivity)) (by positivity) (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring

set_option maxHeartbeats 1100000 in
theorem short_pair (a : (ZMod p)ˣ) (km : 0 < k) (kp : k < p) (ur : 0 < u) (up : u < p)
    (xp : X < p) (yp : Y < p) :
    (∑ h ∈ Ioc 0 X, ∑ v ∈ Ioc 0 Y, entry a k u h v) =
      hurwitzOppositePrimitiveRow a (Ioc 0 X) (Ioc 0 Y) (fun _ => 1) (fun _ => 1) k u := by
  have c := mul_ne_zero (unit_lt km kp) (unit_lt ur up)
  calc
    _ = ∑ h ∈ Ioc 0 X, ∑ v ∈ Ioc 0 Y,
        ((if (h:ZMod p)*(v:ZMod p) = (a:ZMod p)*(k:ZMod p)*(u:ZMod p) then (1:ℂ) else 0) - ((p:ℂ)-1)⁻¹) := by
      refine sum_congr rfl fun h hh => sum_congr rfl fun v hv => ?_
      have n := mul_ne_zero
        (unit_lt (mem_Ioc.mp hh).1 ((mem_Ioc.mp hh).2.trans_lt xp))
        (unit_lt (mem_Ioc.mp hv).1 ((mem_Ioc.mp hv).2.trans_lt yp))
      rw [entry, centered, ite_eq_right (not_or.mpr ⟨n,c⟩),← mul_assoc]
    _ = _ := by
      simp only [hurwitzOppositePrimitiveRow,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul]
      ring

set_option maxHeartbeats 1100000 in
noncomputable def cut (k n : ℕ) : ℂ := if k < n then 1 else 0

set_option maxHeartbeats 1100000 in
theorem cut_norm (k n : ℕ) : ‖cut k n‖ ≤ 1 := by unfold cut; split <;> simp

set_option maxHeartbeats 1100000 in
theorem rect_cell (a : (ZMod p)ˣ) (k u : ℕ) (mp : M < p) (rp : R < p)
    (xp : X < p) (yp : Y < p) :
    rect a k M u R 0 X 0 Y = hurwitzOppositeIntervalCell a M R 0 X 0 Y (cut k) (cut u) := by
  have e (n b : ℕ) : Ioc n b = (Icc 1 b).filter (fun i => n < i) := by
    ext i
    simp only [mem_Ioc,mem_filter,mem_Icc]
    omega
  rw [rect, e k M]
  simp_rw [e u R, sum_filter]
  unfold hurwitzOppositeIntervalCell
  refine sum_congr rfl fun i hi => ?_
  rw [ite_sum_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [short_pair a (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans_lt mp)
    (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans_lt rp) xp yp]
  unfold cut
  split_ifs <;> simp

set_option maxHeartbeats 1100000 in
theorem rearrange (I : HurwitzCrossBox) (F : Matrix) :
    I.value F = ∑ k ∈ Ioc I.a I.b, ∑ u ∈ Ioc I.y I.Y, ∑ h ∈ Ioc I.x I.X,
      ∑ v ∈ Ioc I.A I.B, F k v h u := by
  unfold HurwitzCrossBox.value
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp_rw [sum_comm (s:=Ioc I.A I.B) (t:=Ioc I.y I.Y)]
  rw [sum_comm]

set_option maxHeartbeats 1100000 in
theorem raw_norm {κ : ℕ} (hk : κ ≤ 1) (I : HurwitzCrossBox) {C : ℝ}
    (h : ∀ a : (ZMod p)ˣ, ‖rect a I.a I.b I.y I.Y I.x I.X I.A I.B‖ ≤ C) :
    ‖I.value (rawF p κ)‖ ≤ C := by
  have eq : I.value (rawF p κ) =
      (rect (1:(ZMod p)ˣ) I.a I.b I.y I.Y I.x I.X I.A I.B +
      paritySign κ * rect (-1:(ZMod p)ˣ) I.a I.b I.y I.Y I.x I.X I.A I.B)/2 := by
    rw [rearrange]
    simp only [raw_entry hk,← sum_div,sum_add_distrib,← mul_sum,rect]
  have n : ‖paritySign κ‖ = 1 := by unfold paritySign; split <;> simp
  rw [eq,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le ..).trans
  rw [norm_mul,n,one_mul]
  exact (add_le_add (h 1) (h (-1))).trans_eq (by ring)

end YoungWu.Band.UpperRect

namespace YoungWu.Band.UpperRect

set_option maxHeartbeats 1100000 in
noncomputable def q14 (P : ℝ) := P^(1/14:ℝ)
set_option maxHeartbeats 1100000 in
noncomputable def budget (q H K V U : ℝ) := √(H*K*V*U)/q + K*U*q^5

variable {P D q H K V U m u h v τ : ℝ}

set_option maxHeartbeats 1100000 in
theorem q14_one (p1 : 1 ≤ P) : 1 ≤ q14 P := one_le_rpow p1 (by norm_num)

set_option maxHeartbeats 1100000 in
theorem q14_pow (pp : 0 < P) : (q14 P)^14 = P := by
  rw [q14, ← rpow_mul_natCast pp.le]
  norm_num

set_option maxHeartbeats 1100000 in
theorem q14_six (pp : 0 < P) : (q14 P)^6 = P^(3/7:ℝ) := by
  rw [q14, ← rpow_mul_natCast pp.le]
  norm_num

set_option maxHeartbeats 1100000 in
theorem quarter (p1 : 1 ≤ P) : P^(1/4:ℝ) ≤ (q14 P)^4 := by
  rw [q14, ← rpow_mul_natCast (zero_le_one.trans p1)]
  exact rpow_le_rpow_of_exponent_le p1 (by norm_num)

set_option maxHeartbeats 1100000 in
theorem cap_product (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (a : H*K ≤ P*D) (b : V*U ≤ P*D) : √(H*K*V*U) ≤ P*D := by
  have z : 0 ≤ P*D := (by positivity : 0 ≤ H*K).trans a
  apply (sqrt_le_iff).mpr
  exact ⟨z,by rw [sq,mul_assoc (H*K) V]; exact mul_le_mul a b (by positivity) z⟩

set_option maxHeartbeats 1100000 in
theorem short_axis (pp : 0 < P) (big : 500 ≤ log P) (eta : τ ≤ 1/100)
    (hp : (q14 P)^2 ≤ H) (kp : 0 < K) (cap : H*K ≤ P*P^τ) :
    2*K < P := by
  have u : 2*P^τ < (q14 P)^2 := by
    apply (log_lt_log_iff (by positivity : 0 < 2*P^τ)
      (by unfold q14; positivity : 0 < (q14 P)^2)).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow pp,log_pow,q14,log_rpow pp]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      mul_le_mul_of_nonneg_right eta (by linarith : 0 ≤ log P)]
  have h : 2*P^τ < H := u.trans_le hp
  have b := (mul_lt_mul_of_pos_right h kp).trans_le cap
  exact lt_of_mul_lt_mul_left (by linarith : P^τ*(2*K) < P^τ*P) (by positivity)

set_option maxHeartbeats 1100000 in
theorem budget_swap (q H K V U : ℝ) : budget q V K H U = budget q H K V U := by
  rw [budget,budget,show V*K*H*U=H*K*V*U by ring]

set_option maxHeartbeats 1100000 in
theorem budget_pos (qp : 0 < q) (kp : 0 < K) (up : 0 < U) : 0 < budget q H K V U := by
  unfold budget
  positivity

set_option maxHeartbeats 1100000 in
theorem root_widen {x X : ℝ} (xp : 0 ≤ X) (e : x ≤ 4*X) : √x ≤ 2*√X := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,e.trans_eq ?_⟩
  rw [mul_pow,sq_sqrt xp]
  ring

set_option maxHeartbeats 1100000 in
theorem orbit_price (pp : 0 < P) (qp : 0 < q) (qp' : q^14 = P)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (mn : 0 ≤ m) (un : 0 ≤ u) (_hn : 0 ≤ h) (vn : 0 ≤ v)
    (mk : m ≤ 2*K) (uu : u ≤ 2*U) (hh : h ≤ 2*H) (vv : v ≤ 2*V)
    (mid : q^2 ≤ V) (top : V ≤ q^10) :
    hurwitzOrbitInverseCost P m u h v ≤ 8 * budget q H K V U := by
  have mv : m*u ≤ 4*(K*U) :=
    (mul_le_mul mk uu un (by positivity)).trans_eq (by ring)
  have sv : √v ≤ 2*q^5 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [vv,top,vp]
  have pv : √(P*v) ≤ 2*q^12 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    apply (mul_le_mul_of_nonneg_left (vv.trans (mul_le_mul_of_nonneg_left top
      (by norm_num : (0:ℝ) ≤ 2))) pp.le).trans
    rw [← qp']
    nlinarith only [show 0 ≤ q^24 by positivity]
  have r : 1+v*√(P*v)/P ≤ 5*V/q^2 := by
    have z := (one_le_div (by positivity : 0 < q^2)).mpr mid
    apply (add_le_add z (div_le_div_of_nonneg_right
      (mul_le_mul vv pv (by positivity) (by positivity)) pp.le)).trans_eq
    rw [← qp']
    field_simp; ring
  have d : √(h*m*u*(1+v*√(P*v)/P)) ≤ 8*√(H*K*V*U)/q := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,mul_pow,sq_sqrt (by positivity),mul_assoc h m u]
    apply (mul_le_mul (mul_le_mul hh mv (by positivity) (by positivity)) r
      (by positivity) (by positivity)).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [show 0 ≤ H*K*V*U by positivity]
  unfold hurwitzOrbitInverseCost budget
  apply (add_le_add (mul_le_mul mv sv (by positivity) (by positivity)) d).trans_eq
  ring

set_option maxHeartbeats 1100000 in
theorem reciprocal_price (p1 : 1 ≤ P) (d1 : 1 ≤ D)
    (hp : 0 < H) (kp : 0 < K) (vp : 0 < V) (up : 0 < U)
    (_mn : 0 ≤ m) (un : 0 ≤ u) (_hn : 0 ≤ h) (_vn : 0 ≤ v)
    (mk : m ≤ 2*K) (uu : u ≤ 2*U) (hh : h ≤ 2*H) (vv : v ≤ 2*V)
    (large : (q14 P)^10 ≤ H) (large' : (q14 P)^10 ≤ V)
    (cap : √(H*K*V*U) ≤ P*D) :
    P * hurwitzReciprocityGainProfile P m u h v ≤ 12 * D * budget (q14 P) H K V U := by
  let q := q14 P
  let Z := √(H*K*V*U)
  have q1 : 1 ≤ q := q14_one p1
  have pp := zero_lt_one.trans_le p1
  have qp := zero_lt_one.trans_le q1
  have dp := zero_lt_one.trans_le d1
  have zp : 0 < Z := by unfold Z; positivity
  have mv : m*u ≤ 4*(K*U) :=
    (mul_le_mul mk uu un (by positivity)).trans_eq (by ring)
  have hq : q^5 ≤ √H := by
    apply (le_sqrt (by positivity : 0 ≤ q^5) hp.le).mpr
    exact le_trans (le_of_eq (by ring : (q^5)^2=q^10)) large
  have a : K*U*√H ≤ D*(Z/q) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √H*V)
    calc
      _ = Z^2 := by
        unfold Z
        rw [sq_sqrt (by positivity),mul_assoc (K*U) (√H),←mul_assoc (√H) (√H),
          ←sq,sq_sqrt hp.le]
        ring
      _ ≤ Z*(P*D) := by rw [sq]; exact mul_le_mul_of_nonneg_left cap zp.le
      _ = D*(Z/q)*(q^5*q^10) := by
        rw [show P = q^14 from (q14_pow pp).symm]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hq large' (by positivity)
        (by positivity)) (by positivity)
  have aq : P^(1/4:ℝ) ≤ q^4 := quarter p1
  have b : √(K*U)*√V*P^(1/4:ℝ) ≤ Z/q := by
    apply (le_div_iff₀ qp).mpr
    rw [mul_assoc (√(K*U)*√V)]
    have r : P^(1/4:ℝ)*q ≤ √H :=
      (mul_le_mul_of_nonneg_right aq qp.le).trans (by rw [←pow_succ]; exact hq)
    apply (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ √(K*U)*√V)).trans_eq
    rw [←sqrt_mul (by positivity),←sqrt_mul (by positivity)]
    unfold Z
    congr 1
    ring
  have c : K*U*P^(1/4:ℝ) ≤ K*U*q^5 :=
    mul_le_mul_of_nonneg_left (aq.trans (pow_le_pow_right₀ q1 (by decide : 4 ≤ 5))) (by positivity)
  have d : m*u*√h ≤ 8*(K*U*√H) :=
    (mul_le_mul mv (root_widen hp.le (by linarith : h ≤ 4*H))
      (by positivity) (by positivity)).trans_eq (by ring)
  have e : √(m*u)*√v*P^(1/4:ℝ) ≤ 4*(√(K*U)*√V*P^(1/4:ℝ)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (root_widen (by positivity) mv)
      (root_widen vp.le (by linarith : v ≤ 4*V)) (by positivity) (by positivity))
      (by positivity : 0 ≤ P^(1/4:ℝ))).trans_eq (by ring)
  have f : m*u*P^(1/4:ℝ) ≤ 4*(K*U*P^(1/4:ℝ)) :=
    (mul_le_mul_of_nonneg_right mv (by positivity : 0 ≤ P^(1/4:ℝ))).trans_eq (by ring)
  have g : P * hurwitzReciprocityGainProfile P m u h v =
      m*u*√h + √(m*u)*√v*P^(1/4:ℝ) + m*u*P^(1/4:ℝ) := by
    unfold hurwitzReciprocityGainProfile
    field_simp
  rw [g]
  change _ ≤ 12 * D * (Z/q + K*U*q^5)
  nlinarith only [d,e,f,a,b,c,le_mul_of_one_le_left (by positivity : 0 ≤ Z/q) d1,
    le_mul_of_one_le_left (by positivity : 0 ≤ K*U*q^5) d1,show 0 ≤ K*U*q^5 by positivity]

set_option maxHeartbeats 1100000 in
theorem budget_convert {p : ℕ} (pp : 0 < p) (hp : 0 < H) (kp : 0 < K)
    (vp : 0 < V) (up : 0 < U) :
    budget (q14 p) H K V U * upperBandMode p H K V U ≤
      2*√(H*K*V*U)/q14 p := by
  have pr : 0 < (p:ℝ) := by positivity
  let q := q14 p
  have qp : 0 < q := by unfold q q14; positivity
  have e : √(H*V/(K*U))*(K*U) = √(H*K*V*U) := by
    calc
      _ = √(H*V/(K*U))*√((K*U)^2) := by rw [sqrt_sq (by positivity)]
      _ = _ := by rw [←sqrt_mul (by positivity)]; congr 1; field_simp
  have a : upperBandMode p H K V U ≤ 1 := min_le_left _ _
  have b : upperBandMode p H K V U ≤ √(H*V/(K*U))/q^6 := by
    rw [show q^6 = (p:ℝ)^(3/7:ℝ) from q14_six pr]
    exact min_le_right _ _
  unfold budget
  rw [add_mul]
  apply (add_le_add (mul_le_of_le_one_right (by positivity : 0 ≤ √(H*K*V*U)/q) a)
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ K*U*q^5))).trans_eq
  change √(H*K*V*U)/q + K*U*q^5*(√(H*V/(K*U))/q^6) = 2*√(H*K*V*U)/q
  rw [←e]
  field_simp
  norm_num

end YoungWu.Band.UpperRect

namespace YoungWu.Band

set_option maxHeartbeats 1100000 in
theorem upperBandMode_pos {p : ℕ} {H K V U : ℝ} (pp : 0 < p) (hp : 0 < H) (kp : 0 < K)
    (vp : 0 < V) (up : 0 < U) : 0 < upperBandMode p H K V U :=
  lt_min zero_lt_one (by positivity : 0 < √(H*V/(K*U))/(p:ℝ)^(3/7:ℝ))

end YoungWu.Band
namespace YoungWu.Band.UpperRect

variable {ε : ℝ} {p : ℕ} [Fact p.Prime] {x X y Y k M u R : ℕ} {H K V U : ℝ}

set_option maxHeartbeats 1100000 in
theorem small_rect (a : (ZMod p)ˣ) (k u y : ℕ) (xx : x ≤ X)
    (kp : 0 < K) (up : 0 < U)
    (mk : (M:ℝ) ≤ 2*K) (ru : (R:ℝ) ≤ 2*U) (yv : (Y:ℝ) ≤ 2*V)
    (short : V ≤ (q14 p)^2) :
    ‖rect a k M u R x X y Y‖ ≤ 32*budget (q14 p) H K V U := by
  have a1 := q14_one (P:=p) (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have aq := zero_lt_one.trans_le a1
  have vq := short.trans (pow_le_pow_right₀ a1 (by decide : 2 ≤ 5))
  apply (rect_small a k M u R y Y xx).trans
  have w := yv.trans (mul_le_mul_of_nonneg_left vq (by norm_num))
  calc
    _ ≤ 4*(2*K)*(2*U)*(2*q14 p^5) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left mk (by norm_num)) ru
        (by positivity) (by positivity)) w (by positivity) (by positivity)
    _ = 32*(K*U*q14 p^5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity : 0 ≤ √(H*K*V*U)/q14 p)) (by norm_num)

set_option maxHeartbeats 1100000 in
theorem inverse_rect (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {H K V U : ℝ} (a : (ZMod p)ˣ)
      (k u : ℕ) {M R x X y Y : ℕ}, 3 ≤ p → M < p → R < p → x ≤ X → y ≤ Y →
      0 < H → 0 < K → 0 < V → 0 < U →
      (M:ℝ) ≤ 2*K → (R:ℝ) ≤ 2*U → (X:ℝ) ≤ 2*H → (Y:ℝ) ≤ 2*V →
      (q14 p)^2 ≤ V → V ≤ (q14 p)^10 →
      ‖rect a k M u R x X y Y‖ ≤ C*(p:ℝ)^ε*budget (q14 p) H K V U := by
  obtain ⟨C,cp,c⟩ := hurwitz_orbit_inverse_interval ep
  refine ⟨32*C,by positivity,?_⟩
  intro p ip H K V U a k u M R x X y Y p3 mp rp xx yy hp kp vp up mk ru xh yv mid top
  have pr : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have qp : 0 < q14 p := by unfold q14; positivity
  have bp := budget_pos (H:=H) (V:=V) qp kp up
  let B := C*(p:ℝ)^ε*(8*budget (q14 p) H K V U)
  have b : 0 ≤ B := by unfold B; positivity
  have bd (r s : ℕ) (rx : r ≤ X) (sy : s ≤ Y) (rl : r < p) (sl : s < p) :
      ‖rect a k M u R 0 r 0 s‖ ≤ B := by
    rcases r.eq_zero_or_pos with rfl|r0
    · simpa [rect,Ioc_eq_empty_of_le (le_refl (0:ℕ))] using b
    rcases s.eq_zero_or_pos with rfl|s0
    · simpa [rect,Ioc_eq_empty_of_le (le_refl (0:ℕ))] using b
    rw [rect_cell a k u mp rp rl sl]
    have w := c p M R 0 r 0 s p3 mp rp r0 rl s0 sl a (cut k) (cut u)
      (fun n _ => cut_norm k n) (fun n _ => cut_norm u n)
    rw [Nat.sub_zero] at w
    apply w.trans
    exact mul_le_mul_of_nonneg_left
      (orbit_price pr qp (q14_pow pr) hp kp vp up (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) mk ru ((Nat.cast_le.mpr rx).trans xh)
        ((Nat.cast_le.mpr sy).trans yv) mid top) (by positivity)
  apply (rect_clip a xx yy bd).trans_eq
  unfold B
  ring

set_option maxHeartbeats 1100000 in
theorem gain_rect (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {D H K V U : ℝ} (a : (ZMod p)ˣ)
      (k u : ℕ) {M R x X y Y : ℕ}, M < p → R < p → x ≤ X → y ≤ Y →
      1 ≤ D → 0 < H → 0 < K → 0 < V → 0 < U →
      (M:ℝ) ≤ 2*K → (R:ℝ) ≤ 2*U → (X:ℝ) ≤ 2*H → (Y:ℝ) ≤ 2*V →
      (q14 p)^10 ≤ H → (q14 p)^10 ≤ V → √(H*K*V*U) ≤ (p:ℝ)*D →
      ‖rect a k M u R x X y Y‖ ≤ C*(p:ℝ)^ε*D*budget (q14 p) H K V U := by
  obtain ⟨C,cp,c⟩ := hurwitz_reciprocity_gain_normalized ep
  refine ⟨48*C,by positivity,?_⟩
  intro p ip D H K V U a k u M R x X y Y mp rp xx yy d1 hp kp vp up mk ru xh yv big big' cap
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pr := zero_lt_one.trans_le p1
  have qp : 0 < q14 p := zero_lt_one.trans_le (q14_one p1)
  have bp := budget_pos (H:=H) (V:=V) qp kp up
  have dp := zero_lt_one.trans_le d1
  let B := C*(p:ℝ)^ε*(12*D*budget (q14 p) H K V U)
  have b : 0 ≤ B := by unfold B; positivity
  have bd (r s : ℕ) (rx : r ≤ X) (sy : s ≤ Y) (rl : r < p) (sl : s < p) :
      ‖rect a k M u R 0 r 0 s‖ ≤ B := by
    rcases R.eq_zero_or_pos with rfl|R0
    · simpa [rect,Ioc_eq_empty_of_le (Nat.zero_le u)] using b
    rcases r.eq_zero_or_pos with rfl|r0
    · simpa [rect,Ioc_eq_empty_of_le (le_refl (0:ℕ))] using b
    rcases s.eq_zero_or_pos with rfl|s0
    · simpa [rect,Ioc_eq_empty_of_le (le_refl (0:ℕ))] using b
    rw [rect_cell a k u mp rp rl sl]
    have w := c p M R 0 r 0 s mp R0 rp r0 rl s0 sl a (cut k) (cut u)
      (fun n _ => cut_norm k n) (fun n _ => cut_norm u n)
    simp only [Nat.sub_zero] at w
    apply ((div_le_iff₀ pr).mp w).trans
    rw [mul_assoc (C*(p:ℝ)^ε), mul_comm (hurwitzReciprocityGainProfile ..)]
    exact mul_le_mul_of_nonneg_left
      (reciprocal_price p1 d1 hp kp vp up (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) mk ru ((Nat.cast_le.mpr rx).trans xh)
        ((Nat.cast_le.mpr sy).trans yv) big big' cap) (by positivity)
  apply (rect_clip a xx yy bd).trans_eq
  unfold B
  ring

set_option maxHeartbeats 1100000 in
theorem signed_rect (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ}, 500 ≤ log p →
      0 ≤ τ → τ ≤ 1/100 → 0 < H → 0 < K → 0 < V → 0 < U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      ∀ (a : (ZMod p)ˣ) (k u : ℕ) {M R x X y Y : ℕ}, x ≤ X → y ≤ Y →
      (M:ℝ) ≤ 2*K → (R:ℝ) ≤ 2*U → (X:ℝ) ≤ 2*H → (Y:ℝ) ≤ 2*V →
      ‖rect a k M u R x X y Y‖ ≤ C*(p:ℝ)^ε*(p:ℝ)^τ*budget (q14 p) H K V U := by
  obtain ⟨A,ap,inv⟩ := inverse_rect ep
  obtain ⟨B,bp,gain⟩ := gain_rect ep
  let C := 32+A+B
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro p ip τ H K V U big t0 eta hp kp vp up hk vu a k u M R x X y Y xx yy mk ru xh yv
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp := zero_lt_one.trans_le p1
  have p3 : 3 ≤ p := by
    have b : 3 ≤ (p:ℝ) := by linarith [log_le_sub_one_of_pos pp]
    exact_mod_cast b
  have d1 := one_le_rpow p1 t0
  have e1 := one_le_rpow p1 ep.le
  have d := le_mul_of_one_le_right
    (by positivity : 0 ≤ C*(p:ℝ)^ε) d1
  have ca : A*(p:ℝ)^ε ≤ C*(p:ℝ)^ε*(p:ℝ)^τ :=
    (mul_le_mul_of_nonneg_right (by unfold C; linarith : A ≤ C) (by positivity)).trans d
  have cb : B*(p:ℝ)^ε*(p:ℝ)^τ ≤ C*(p:ℝ)^ε*(p:ℝ)^τ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith : B ≤ C) (by positivity))
      (by positivity)
  have cs : 32 ≤ C*(p:ℝ)^ε*(p:ℝ)^τ :=
    (show (32:ℝ) ≤ C by unfold C;linarith).trans
      ((le_mul_of_one_le_right cp.le e1).trans d)
  have pos := (budget_pos (H:=H) (V:=V) (zero_lt_one.trans_le (q14_one p1)) kp up).le
  by_cases sv : V ≤ q14 p ^ 2
  · exact (small_rect (H:=H) a k u y xx kp up mk ru yv sv).trans (mul_le_mul_of_nonneg_right cs pos)
  by_cases sh : H ≤ q14 p ^ 2
  · rw [rect_swap]
    have z := small_rect (H:=V) a k u x yy kp up mk ru xh sh
    rw [budget_swap] at z
    exact z.trans (mul_le_mul_of_nonneg_right cs pos)
  rw [rpow_add pp,rpow_one] at hk vu
  have mp : M < p := by
    exact_mod_cast mk.trans_lt (short_axis pp big eta (le_of_not_ge sh) kp hk)
  have rp : R < p := by
    exact_mod_cast ru.trans_lt (short_axis pp big eta (le_of_not_ge sv) up vu)
  by_cases mv : V ≤ q14 p ^ 10
  · exact (inv a k u p3 mp rp xx yy hp kp vp up mk ru xh yv (le_of_not_ge sv) mv).trans
      (mul_le_mul_of_nonneg_right ca pos)
  by_cases mh : H ≤ q14 p ^ 10
  · rw [rect_swap]
    have z := inv a k u p3 mp rp yy xx vp kp hp up mk ru yv xh (le_of_not_ge sh) mh
    rw [budget_swap] at z
    exact z.trans (mul_le_mul_of_nonneg_right ca pos)
  exact (gain a k u mp rp xx yy d1 hp kp vp up mk ru xh yv
    (le_of_not_ge mh) (le_of_not_ge mv) (cap_product hp kp vp up hk vu)).trans
    (mul_le_mul_of_nonneg_right cb pos)

end YoungWu.Band.UpperRect

namespace YoungWu.Band

open UpperRect

set_option maxHeartbeats 1100000 in
theorem rawF_upper_rect {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ},
      500 ≤ Real.log p → 0 ≤ τ → τ ≤ 1/100 → 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) → ∀ (κ : ℕ), κ ≤ 1 → ∀ I : HurwitzCrossBox,
      I.x ≤ I.X → I.A ≤ I.B → (I.X:ℝ) ≤ 2*H → (I.b:ℝ) ≤ 2*K → (I.B:ℝ) ≤ 2*V → (I.Y:ℝ) ≤ 2*U →
      ‖I.value (rawF p κ)‖ ≤ Real.sqrt (H*K*V*U)*
        (C*(p:ℝ)^(-(1/14:ℝ)+τ+ε)/upperBandMode p H K V U) := by
  obtain ⟨C,cp,c⟩ := signed_rect ep
  refine ⟨2*C,by positivity,?_⟩
  intro p ip τ H K V U big t0 eta h k v u hk vu κ k0 I xx yy xh bk bv yu
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have vp : 0 < V := by linarith
  have up : 0 < U := by linarith
  have pp := (Fact.out : p.Prime).pos
  have pr : 0 < (p:ℝ) := by positivity
  have m := upperBandMode_pos pp hp kp vp up
  have b := raw_norm (p:=p) k0 I (fun a => c big t0 eta hp kp vp up hk vu a I.a I.y xx yy bk yu xh bv)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ m).mpr
  apply (mul_le_mul_of_nonneg_right b m.le).trans
  rw [mul_assoc (C*(p:ℝ)^ε*(p:ℝ)^τ)]
  apply (mul_le_mul_of_nonneg_left (budget_convert pp hp kp vp up)
    (by positivity : 0 ≤ C*(p:ℝ)^ε*(p:ℝ)^τ)).trans_eq
  rw [q14, show -(1/14:ℝ)+τ+ε = ε+τ-1/14 by ring, rpow_sub pr, rpow_add pr]
  ring

set_option maxHeartbeats 1100000 in
theorem rawF_upper {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ}, 500 ≤ Real.log p →
      0 ≤ τ → τ ≤ 1/100 → 1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      ∀ N κ : ℕ, κ ≤ 1 → OnBoxes N H K V U (rawF p κ) (Real.sqrt (H*K*V*U)*
        (C*(p:ℝ)^(-(1/14:ℝ)+τ+ε)/upperBandMode p H K V U)) := by
  obtain ⟨C,cp,c⟩ := rawF_upper_rect ep
  refine ⟨C,cp,?_⟩
  intro p ip τ H K V U big t0 eta h k v u hk vu N κ hκ I s
  exact c big t0 eta h k v u hk vu κ hκ I s.xx.le s.AB.le s.XH s.bK s.BV s.YU

end YoungWu.Band
end

-- RSSlender
section
open Real Finset
namespace YoungWu.Band
namespace Directed
open UpperRect

theorem project_norm {p κ : ℕ} [Fact p.Prime] (hk : κ ≤ 1)
    (I : HurwitzCrossBox) {C : ℝ} (h : ∀ c : (ZMod p)ˣ, ‖I.value (project c)‖ ≤ C) :
    ‖I.value (primitiveF p κ)‖ ≤ C := by
  have point (k v h u : ℕ) : primitiveF p κ k v h u =
      (project (1:(ZMod p)ˣ) k v h u + paritySign κ * project (-1:(ZMod p)ˣ) k v h u)/2 := by
    simp only [primitiveF,raw_entry hk,project]
    split
    · rfl
    · simp
  have e : I.value (primitiveF p κ) =
      (I.value (project (1:(ZMod p)ˣ)) + paritySign κ * I.value (project (-1:(ZMod p)ˣ)))/2 := by
    simp only [HurwitzCrossBox.value,point,← sum_div,sum_add_distrib,← mul_sum]
  have n : ‖paritySign κ‖ = 1 := by unfold paritySign;split <;> simp
  rw [e,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le ..).trans
  rw [norm_mul,n,one_mul]
  exact (add_le_add (h 1) (h (-1))).trans_eq (by ring)

theorem support_swap {I : HurwitzCrossBox} {N : ℕ} {H K V U : ℝ}
    (h : I.Support N H K V U) : I.swap.Support N V U H K :=
  ⟨h.yy,h.xx,h.AB,h.ab,h.dy,h.dx,h.dA,h.da,h.yp,h.xp,h.Bp,h.bp,
    h.Uy,h.Hx,h.VA,h.Ka,h.YU,h.XH,h.BV,h.bK,h.ty,h.tx,h.tA,h.ta⟩

theorem primitive_swap (I : HurwitzCrossBox) (p : ℕ) [Fact p.Prime] (κ : ℕ) :
    I.swap.value (primitiveF p κ) = I.value (primitiveF p κ) := by
  rw [HurwitzCrossBox.value_flip]
  apply congrArg I.value
  funext k v h u
  simp only [primitiveF,rawF]
  refine if_congr ?_ ?_ rfl
  · exact ⟨fun w => ⟨w.2.symm,w.1.symm⟩,fun w => ⟨w.2.symm,w.1.symm⟩⟩
  · rw [mul_comm (v:ZMod p) (h:ZMod p),mul_comm (u:ZMod p) (k:ZMod p)]

end Directed

theorem primitiveF_slender {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ},
      500 ≤ Real.log p → 0 ≤ τ → τ ≤ 1/100 →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      K*U*(p:ℝ)^(4/7:ℝ) ≤ H*V →
      (K*V*(p:ℝ)^(1/7:ℝ) ≤ 16*H*U ∨ U*H*(p:ℝ)^(1/7:ℝ) ≤ 16*V*K) →
      ∀ N κ : ℕ, κ ≤ 1 → OnBoxes N H K V U (primitiveF p κ)
        (√(H*K*V*U)*(C*(p:ℝ)^(-(1/14:ℝ)+τ+ε))) := by
  obtain ⟨C,hc,f⟩ := Directed.one_direction ep
  refine ⟨C,hc,?_⟩
  intro p inst τ H K V U big t ts h k v u a b r w N κ hk I hi
  rcases w with l|l
  · exact Directed.project_norm hk I (f big t ts h k v u a b r l hi)
  · rw [mul_comm K U,mul_comm H V] at r
    rw [← Directed.primitive_swap,show H*K*V*U = V*U*H*K by ring]
    exact Directed.project_norm hk I.swap (f big t ts v u h k b a r l (Directed.support_swap hi))

end YoungWu.Band

open Real
namespace YoungWu.Band

theorem primitiveF_upper {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime] {τ H K V U : ℝ},
      500 ≤ Real.log p → 0 ≤ τ → τ ≤ 1/100 →
      1/2 ≤ H → 1/2 ≤ K → 1/2 ≤ V → 1/2 ≤ U →
      H*K ≤ (p:ℝ)^(1+τ) → V*U ≤ (p:ℝ)^(1+τ) →
      K*U*(p:ℝ)^(6/7:ℝ) ≤ H*V →
      ∀ N κ : ℕ, κ ≤ 1 → OnBoxes N H K V U (primitiveF p κ)
        (√(H*K*V*U)*(C*(p:ℝ)^(-(1/14:ℝ)+τ+ε))) := by
  obtain ⟨A,ha,f⟩ := rawF_upper_rect (show 0 < ε/3 by positivity)
  obtain ⟨B,hb,g⟩ := hurwitz_modular_log_budget (show 0 < ε/3 by positivity)
  refine ⟨A * (5*(B+1))^2,by positivity,?_⟩
  intro p inst τ H K V U big t ts h k v u a b r N κ hk I hi
  have pp := (Fact.out : p.Prime).pos
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr pp
  have l : 0 ≤ log p := by linarith
  have d : Primitive.Upper p κ τ (A*(p:ℝ)^(-(1/14:ℝ)+τ+ε/3)) :=
    by
      intro H₀ K₀ V₀ U₀ h0 k0 v0 u0 a0 b0
      exact f big t ts h0 k0 v0 u0 a0 b0 κ hk
  have m : 1+log p ≤ (B+1)*(p:ℝ)^(ε/3) :=
    (g pp).1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  apply (Primitive.lift_estimate (by positivity) d ts h k v u a b r N I hi).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left m (show 0 ≤ (5:ℝ) by norm_num)) 2) (by positivity)).trans_eq
  have e : (p:ℝ)^(-(1/14:ℝ)+τ+ε) =
      (p:ℝ)^(-(1/14:ℝ)+τ+ε/3) * ((p:ℝ)^(ε/3))^2 := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1;push_cast;ring
  rw [e]
  ring

end YoungWu.Band
end

-- OrbitFlexSaving
section
open Real
namespace YoungWu

theorem hurwitz_orbit_flex_uniform {d τ:ℝ} (dl:5/14≤d) (dh:d≤3/7)
    (tp:0<τ) (ts:τ≤1/2000):
    ∃C:ℝ,0≤C ∧ ∃N:ℕ,∀(p:ℕ) [Fact p.Prime],N≤p→∀{H K V U:ℝ},
    HurwitzCrossSlice p τ H K V U→H*V≤K*U*(p:ℝ)^(2*d)→∀w z:Bool,
      ‖hurwitzOrbitCell p H K V U w z‖≤C*(p:ℝ)^((d-1/2)/2+21*τ):=by
  obtain ⟨A,a0,i,f⟩:=hurwitz_orbit_flex_signed dl dh tp ts false false
  obtain ⟨B,b0,j,g⟩:=hurwitz_orbit_flex_signed dl dh tp ts false true
  obtain ⟨C,c0,k,h⟩:=hurwitz_orbit_flex_signed dl dh tp ts true false
  obtain ⟨D,d0,l,q⟩:=hurwitz_orbit_flex_signed dl dh tp ts true true
  refine ⟨A+B+C+D,by positivity,max (max i j) (max k l),?_⟩
  intro p _ pn H K V U m a w z
  obtain ⟨ij,kl⟩:=max_le_iff.mp pn
  obtain ⟨pi,pj⟩:=max_le_iff.mp ij
  obtain ⟨pk,pl⟩:=max_le_iff.mp kl
  cases w <;> cases z
  · exact (f p pi m a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (g p pj m a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (h p pk m a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (q p pl m a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end YoungWu
end
