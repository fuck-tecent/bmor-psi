import Conjectures.Goldbach.FctCube10.Jacobian
import Conjectures.Goldbach.FctCube10.OneTools
import Mathlib.NumberTheory.Padics.PadicIntegers
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

section
-- C10PlusOneUnit
namespace FctCube10.PureCubic.Five.PlusOne
noncomputable section
variable {R:Type*} [CommRing R]
set_option maxHeartbeats 1600000 in
def eta (p t:R) : R :=
  1+(1+t^2)*p-p^2+(3+3*t+2*t^2)*p^3-(1+t+t^2)*p^4
set_option maxHeartbeats 1600000 in
def etaInv (p t:R) : R :=
  1-t+(-1+t-t^2)*p+(t+t^2)*p^3+(2+t+t^2)*p^4
set_option maxHeartbeats 1600000 in
def etaTail (p t:R) : R :=
  1+t^2-p+(3+3*t+2*t^2)*p^2-(1+t+t^2)*p^3
set_option maxHeartbeats 1600000 in
theorem eta_mul (p t:R) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    eta p t * etaInv p t = 1 := by
  unfold eta etaInv
  linear_combination (p^3*(-t^4 - 2*t^3 - 4*t^2 - 3*t - 2) +
     p^2*(t^4 + 3*t^3 + 8*t^2 + 8*t + 6) + p*(2*t^4 + 5*t^3 + 5*t^2 + 2*t - 2)
     + 2*t^4 + t^3 + 3*t^2 + 3)*hp +
    (p^4 - 2*p^3 + p^2 + t^4*(-p^3 + p^2 + 2*p + 2) + t^3*(p^2 + p - 3)
       + t^2*(-p^3 + 3*p^2 - 3*p + 3) + t*(-p^4 + p^3 - 4*p^2 + p - 1))*ht
set_option maxHeartbeats 1600000 in
theorem eta_unit (p t:R) (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    IsUnit (eta p t) := ⟨⟨_,etaInv p t,eta_mul p t hp ht,by rw [mul_comm,eta_mul p t hp ht]⟩,rfl⟩
set_option maxHeartbeats 1600000 in
theorem eta_depth (p t:R) : eta p t-1=p*etaTail p t := by
  unfold eta etaTail;ring
set_option maxHeartbeats 1600000 in
theorem eta_res3 {R:Type*} [CommRing R] [IsDomain R] (p t:R)
    (hp:p^5=t*(1-t)^2) (ht:t^3=2) (h3:(3:R)=0) : IsSquare (eta p t) := by
  have h : (t+1)^3=0 := by linear_combination ht+(t^2+t+1)*h3
  have he : t= -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h)
  rw [he] at hp ⊢
  have hp' : p^5=(-1:R) := by linear_combination hp-h3
  refine ⟨p^4+p^3+p,?_⟩
  unfold eta
  linear_combination (-p^3-2*p^2-p-2)*hp' + (-p^4+p^3+p+1)*h3
set_option maxHeartbeats 1600000 in
theorem eta_pos {x t:ℝ} (hx:x^5=t*(1-t)^2) (ht:t^3=2) :
    0<eta x t := by
  have ht0 : 1<t := by by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤t^2+t+1 by nlinarith [sq_nonneg (t+1/2)])]
  have ht1 : t<3/2 := by by_contra! h; nlinarith [pow_le_pow_left₀ (show 0≤(3:ℝ)/2 by norm_num) h 3]
  have hx0 : 0<x := by
    have hz : x^5>0 := by rw [hx];exact mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
    by_contra! h; exact hz.not_ge (by rw [show x^5=x*x^4 by ring];exact mul_nonpos_of_nonpos_of_nonneg h (by positivity))
  have hx1 : x<1 := by
    have h : (1-t)^2 < 1/4 := by nlinarith
    by_contra! h'
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h' 5
    have h2 := mul_lt_mul_of_pos_left h (by linarith : 0<t)
    nlinarith
  have h : 0<(3+3*t+2*t^2)-(1+t+t^2)*x := by
    nlinarith [mul_pos (by nlinarith : 0<1+t+t^2) (by linarith : 0<1-x)]
  unfold eta
  have h1 := mul_pos h (pow_pos hx0 3)
  have h2 := mul_pos (show 0<1+t^2 by positivity) hx0
  nlinarith
end
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOneDepth
namespace FctCube10.PureCubic.Five.PlusOne
noncomputable section
variable {R:Type} [CommRing R] [IsDomain R]
set_option maxHeartbeats 2400000 in
def invE (t:R) : R := -1-t-t^2
set_option maxHeartbeats 2400000 in
theorem E_inv {t:R} (ht:t^3=2) : (1-t)*invE t=1 := by
  unfold invE;linear_combination ht
set_option maxHeartbeats 2400000 in
theorem wt {p t:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    t=p^5*(invE t)^2 := by rw [hp,mul_assoc,← mul_pow,E_inv ht,one_pow,mul_one]
set_option maxHeartbeats 2400000 in
theorem wt2 {p t:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    2=p^15*(invE t)^6 := by
  calc
    _ = (p^5*(invE t)^2)^3 := by rw [← wt hp ht,ht]
    _ = _ := by ring
set_option maxHeartbeats 2400000 in
abbrev Q5 (p:R) := R ⧸ Ideal.span ({p^5}:Set R)
set_option maxHeartbeats 2400000 in
abbrev m5 (p:R) := Ideal.Quotient.mk (Ideal.span ({p^5}:Set R))
set_option maxHeartbeats 2400000 in
theorem eq5 (p x:R) : m5 p x=0 ↔ p^5∣x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
set_option maxHeartbeats 2400000 in
theorem small5 {p t:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2) :
    m5 p t=0 ∧ (2:Q5 p)=0 ∧ m5 p (invE t)=1 := by
  have h0 : m5 p t=0 := (eq5 ..).mpr ⟨_,wt hp ht⟩
  have h2 : (2:Q5 p)=0 := by rw [←map_ofNat (m5 p),←ht,map_pow,h0];norm_num
  exact ⟨h0,h2,by rw [invE,map_sub,map_sub,map_neg,map_one,map_pow,h0];linear_combination -h2⟩
set_option maxHeartbeats 2400000 in
def Ldiff (t u v a b:R) :=
  3*a^2*u^2 + 6*a*b*v^2 + 6*b^2*u*v - t*(3*a^2*u*v + 3*a*b*u^2 + 6*b^2*v^2)
set_option maxHeartbeats 2400000 in
theorem diff_factor (t u v a b:R) (ht:t^3=2) :
    (u^3-2*v^3)*(a-b*t)^3-(a^3-2*b^3)*(u-v*t)^3 =
    (v*a-b*u)*t*Ldiff t u v a b := by
  unfold Ldiff
  linear_combination (v*a-b*u)*(a^2*v^2+a*b*u*v+b^2*u^2)*ht
set_option maxHeartbeats 2400000 in
def sum5 (x y:R) := x^4+x^3*y+x^2*y^2+x*y^3+y^4
set_option maxHeartbeats 2400000 in
theorem fifth_delta {p x y A B:R} (hp:Prime p) (ρ:R →+* ZMod 2)
    (hρ:∀ z:R, p∣z ↔ ρ z=0)
    (h2:(2:Q5 p)=0) (hA:m5 p A=1) (hB:m5 p B=1) (hy:m5 p y=1)
    (he:A*(x^5-y^5)=p^20*B) : p^25 ∣ x-y-p^20 := by
  have hred (z:R) (hz:m5 p z=1) : ρ z=1 := by
    have h : p∣z-1 := dvd_trans (dvd_pow_self _ (by decide : (5:ℕ)≠0))
      ((eq5 ..).mp (by rw [map_sub,hz,map_one,sub_self]))
    simpa only [map_sub,map_one,sub_eq_zero] using (hρ _).mp h
  have hp0 := (hρ p).mp (dvd_refl _)
  have hx0 := congrArg ρ he
  rw [map_mul,map_mul,map_sub,map_pow,map_pow,map_pow,hp0,zero_pow (by decide),
    zero_mul,hred A hA,hred y hy] at hx0
  have hx1 : ρ x=1 := (by decide +kernel : ∀ q:ZMod 2, 1*(q^5-1^5)=0 → q=1) _ hx0
  let D:=A*sum5 x y
  have hn : ¬p∣D := by
    rw [hρ];simp only [D,sum5,map_mul,map_pow,map_add,hx1,hred A hA,hred y hy];decide
  have hD : D*(x-y)=p^20*B := by
    unfold D sum5
    linear_combination he
  have hxy := hp.pow_dvd_of_dvd_mul_left 20 hn (show p^20 ∣ D*(x-y) from ⟨_,hD⟩)
  have hx5 : m5 p x=1 := by
    have hh := (eq5 ..).mpr (dvd_trans (pow_dvd_pow p (by decide:5≤20)) hxy)
    rw [map_sub,hy,sub_eq_zero] at hh
    exact hh
  have hd5 : m5 p D=1 := by
    simp only [D,sum5,map_mul,map_pow,map_add,hA,hx5,hy,one_pow]
    linear_combination 2*h2
  obtain ⟨r,hr⟩ := (eq5 ..).mp (show m5 p (B-D)=0 by rw [map_sub,hB,hd5,sub_self])
  apply hp.pow_dvd_of_dvd_mul_left 25 hn
  refine ⟨r,?_⟩
  linear_combination hD+p^20*hr
set_option maxHeartbeats 2400000 in
theorem proj_delta {p t u v a b d g y:R} (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    (ρ:R →+* ZMod 2) (hρ:∀ z:R, p∣z ↔ ρ z=0)
    (hu:m5 p u=1) (ha:m5 p a=1) (hd:m5 p d=1) (hy:m5 p y=1)
    (hdv:v*a-b*u=2*d)
    (hg:g^5=(1-t)^3*(u^3-2*v^3)*(u-v*t)^2)
    (hc:y^5*(a-b*t)^3=(1-t)^3*(a^3-2*b^3)) :
    p^25 ∣ g-(u-v*t)*y-p^20 := by
  obtain ⟨h0,h2,hi⟩ := small5 hp ht
  let B:=(1-t)^3*(u-v*t)^2*d*(invE t)^8*Ldiff t u v a b
  apply fifth_delta (A:=(a-b*t)^3) (B:=B) hpr ρ hρ h2
  · simp only [map_pow,map_sub,map_mul,h0,ha,mul_zero,sub_zero,one_pow]
  · simp only [B,map_mul,map_pow,map_sub,map_one,h0,hu,hd,hi,mul_zero,sub_zero,one_pow,one_mul]
    simp only [Ldiff,map_sub,map_mul,map_add,map_pow,map_ofNat,h0,hu,ha,zero_mul,sub_zero]
    linear_combination (1+3*m5 p b*(m5 p v)^2+3*(m5 p b)^2*m5 p v)*h2
  · simp only [map_mul,map_sub,hu,hy,h0,mul_zero,sub_zero,one_mul]
  have hd' := diff_factor t u v a b ht
  rw [hdv] at hd'
  have h20 : (2:R)*t=p^20*(invE t)^8 := by
    calc
      _ = (p^15*(invE t)^6)*(p^5*(invE t)^2) := by rw [←wt2 hp ht,←wt hp ht]
      _ = _ := by ring
  unfold B
  linear_combination (a-b*t)^3*hg-(u-v*t)^5*hc+
    (1-t)^3*(u-v*t)^2*hd'+(1-t)^3*(u-v*t)^2*d*Ldiff t u v a b*h20
end
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOneCritical
namespace FctCube10.PureCubic.Five.PlusOne
noncomputable section
variable {R:Type} [CommRing R] [IsDomain R]
set_option maxHeartbeats 1400000 in
def W (p t:R) := p^6*(invE t)^3
set_option maxHeartbeats 1400000 in
def beta (p t A g y:R) := (A-W p t*g)*(A*(1-W p t*y))
set_option maxHeartbeats 1400000 in
theorem m5_red {p t:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    (ρ:R →+* ZMod 2) (hρ:∀ z:R, p∣z ↔ ρ z=0)
    (z:R) (hz:m5 p z=1) : ρ z=1 := by
  have h : p∣z-1 := dvd_trans (dvd_pow_self _ (by decide : (5:ℕ)≠0))
    ((eq5 ..).mp (by rw [map_sub,hz,map_one,sub_self]))
  simpa only [map_sub,map_one,sub_eq_zero] using (hρ _).mp h
set_option maxHeartbeats 1400000 in
theorem beta_depth {p t A g y:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    (ρ:R →+* ZMod 2) (hρ:∀ z:R, p∣z ↔ ρ z=0) (hA:m5 p A=1)
    (hd:p^25 ∣ g-A*y-p^20) :
    ∃ q s:R, ρ q=1 ∧ ρ s=1 ∧ beta p t A g y-q^2=p^29*s := by
  obtain ⟨k,hk⟩ := hd
  let Z:=A*(1-W p t*y)
  let T:=(invE t)^3*(1+p^5*k)
  let J:=(invE t)^6
  have hT : A-W p t*g=Z-p^26*T := by
    unfold Z W T
    linear_combination -p^6*(invE t)^3*hk
  have hJ : 2=p^15*J := wt2 hp ht
  obtain ⟨_,h2,hi⟩ := small5 hp ht
  have h50 : m5 p p ^ 5 = 0 := by rw [←map_pow];exact (eq5 ..).mpr (dvd_refl _)
  have hZ5 : m5 p Z=1 := by
    simp only [Z,W,map_mul,map_sub,map_pow,map_one,hA,show m5 p p^6=0 by rw [pow_succ (m5 p p) 5,h50,zero_mul],
      zero_mul,sub_zero,one_mul]
  have hJ5 : m5 p J=1 := by rw [show J=(invE t)^6 from rfl,map_pow,hi,one_pow]
  have hT5 : m5 p T=1 := by
    simp only [T,map_mul,map_pow,map_add,map_one,hi,h50,one_pow,zero_mul,add_zero,one_mul]
  obtain ⟨r,hr⟩ := (eq5 ..).mp (show m5 p (T+Z)=0 by rw [map_add,hT5,hZ5,one_add_one_eq_two,h2])
  obtain ⟨i,hi'⟩ := (eq5 ..).mp (show m5 p (J+1)=0 by rw [map_add,hJ5,map_one,one_add_one_eq_two,h2])
  have hZ := m5_red hp ht ρ hρ _ hZ5
  have hJ1 := m5_red hp ht ρ hρ _ hJ5
  have hp0 := (hρ p).mp (dvd_refl _)
  refine ⟨Z*(1+p^13+p^14),-Z*(p^2*r+p^4*Z*i+Z*J+p^13*Z*J),?_,?_,?_⟩
  · simp [hZ,hp0]
  · simp [hZ,hp0,hJ1]
  · rw [beta,hT]
    change (Z-p^26*T)*Z-_=_
    linear_combination -p^26*Z*hr-p^28*Z^2*hi'-(p^13+p^14+p^27)*Z^2*hJ
set_option maxHeartbeats 1400000 in
theorem odd_m5 {p t:R} (hp:p^5=t*(1-t)^2) (ht:t^3=2) {u:ℤ} (hu:u % 2=1) :
    m5 p (u:R)=1 := by
  rw [show u=1+2*(u/2) by omega]
  push_cast
  rw [map_add,map_mul,map_ofNat,map_one,(small5 hp ht).2.1,zero_mul,add_zero]
set_option maxHeartbeats 1400000 in
theorem delta_witness {p t g y:R} (hpr:Prime p) (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    (ρ:R →+* ZMod 2) (hρ:∀ z:R, p∣z ↔ ρ z=0)
    {u v a b:ℤ} (hu:u % 2=1) (ha:a % 2=1) (hd:(v*a-b*u) % 4=2) (hy:m5 p y=1)
    (hg:g^5=(1-t)^3*(u^3-2*v^3)*(u-v*t)^2)
    (hc:y^5*(a-b*t)^3=(1-t)^3*(a^3-2*b^3)) :
    ∃ q s:R, ρ q=1 ∧ ρ s=1 ∧ beta p t (u-v*t) g y-q^2=p^29*s := by
  have hu' := odd_m5 hp ht hu
  have ha' := odd_m5 hp ht ha
  let d:ℤ := (v*a-b*u)/2
  have h2d : v*a-b*u=2*d := by unfold d;omega
  have hd' : d % 2=1 := by omega
  have hA : m5 p (u-v*t)=1 := by rw [map_sub,map_mul,hu',(small5 hp ht).1,mul_zero,sub_zero]
  have he : (v:R)*a-b*u=2*(d:R) := by simpa using congrArg (fun i:ℤ => (i:R)) h2d
  exact beta_depth hp ht ρ hρ hA
    (proj_delta hpr hp ht ρ hρ hu' ha' (odd_m5 hp ht hd') hy he hg hc)
end
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10TwistScaling
open NumberField Module IsDedekindDomain Polynomial
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.Ramification
noncomputable section
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
def T (k : ℤ) : 𝓞 K := A * ((E^k : (𝓞 K)ˣ) : 𝓞 K)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem T_eq (k : ℤ) : algebraMap (𝓞 K) K (T k) = a * eps k := by
  rw [T,map_mul];rfl
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem fifth_scaling (s m : ℤ) :
    (3*a^5*eps m)^5 = a * eps (2*s+5*m) * b s := by
  have h : eps (2*s+5*m) * (eps (-s))^2 = (eps m)^5 := by
    rw [sq,←eps_add,←eps_add,show 2*s+5*m+(-s+-s)=m+m+m+m+m by ring]
    simp only [eps_add]
    ring
  have ha : 3^5*a^24=(62208:K) := by
    rw [show (24:ℕ)=3*8 by decide, pow_mul,sub_eq_zero.mp a_relation]
    norm_num
  rw [b_eq_eps]
  calc
    _ = a * (eps m)^5 * (3^5 * a^24) := by ring
    _ = _ := by rw [ha,←h]; ring
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s : ℤ}
  (e : AdjoinRoot (f s) ≃ₐ[K] L)
include e
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem fifth_root (m : ℤ) : ∃ y : 𝓞 L, y^5 = algebraMap (𝓞 K) (𝓞 L) (T (2*s+5*m)) := by
  let θ := e (AdjoinRoot.root (f s))
  have hθ : θ^5 = algebraMap K L (b s) := by
    have h : aeval θ (f s) = 0 := AdjoinRoot.aeval_algHom_eq_zero (f s) e.toAlgHom
    rw [f,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at h
    exact h
  have hn : θ^5 ≠ 0 := by rw [hθ];exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (b_ne s)
  let y := algebraMap K L (3*a^5*eps m) / θ
  let t := algebraMap (𝓞 K) (𝓞 L) (T (2*s+5*m))
  have hy : y^5=algebraMap (𝓞 L) L t := by
    unfold y t
    rw [div_pow,←map_pow,fifth_scaling,map_mul,←hθ,mul_div_cancel_right₀ _ hn]
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,IsScalarTower.algebraMap_apply (𝓞 K) K L,
      T_eq]
  have hi : IsIntegral ℤ y :=
    IsIntegral.of_pow (n:=5) (by decide) (by rw [hy]; exact t.isIntegral_coe)
  let z : 𝓞 L := ⟨y,hi⟩
  refine ⟨z,RingOfIntegers.coe_injective ?_⟩
  rw [map_pow]
  exact hy
omit [NumberField L] in
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem ext_degree : finrank K L=5 :=
  e.toLinearEquiv.finrank_eq.symm.trans (finrank_ext s)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem fibre_of_certificate (w : HeightOneSpectrum (𝓞 L)) (hw : (5:𝓞 L) ∈ w.asIdeal)
    (m k : ℤ) (hk : 2*s+5*m=k)
    (hc : ∃ c d r : 𝓞 K, T k - T k ^ 25 = 5*c ∧ c*d+5*r=1) :
    primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)} = {w} ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨y,hy⟩ := fifth_root e m
  rw [hk] at hy
  obtain ⟨c,d,r,hc,hd⟩ := hc
  let ρ := algebraMap (𝓞 K) (𝓞 L)
  have hu := congrArg ρ hc
  have hv := congrArg ρ hd
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,map_one] at hu hv
  refine five_fibre (ext_degree e) w (shifted w hw hy hu ?_)
  intro hn
  have hx := w.asIdeal.add_mem (w.asIdeal.mul_mem_right (ρ d) hn) (w.asIdeal.mul_mem_right (ρ r) hw)
  rw [hv] at hx
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx isUnit_one)
end
end FctCube10.Ramification
end
section
-- C10TwistUniform
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.Ramification
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Clear (k : ℤ) : Prop := ∃ c d r : 𝓞 K, T k - T k ^ 25 = 5*c ∧ c*d+5*r=1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem clear_one : Clear (1) := by
  have ht : T (1) = -A^2 + A := by
    apply RingOfIntegers.coe_injective
    rw [T_eq]
    simp only [map_add,map_pow,map_neg]
    change a * eps (1) = -a^2 + a
    rw [eps_one]; ring
  let v := T (1)
  have h : v^3 + 6*v + 2 = 0 := by
    unfold v
    rw [ht]
    linear_combination (-A^3 + 3*A^2 - 3*A - 1)*A_relation
  refine ⟨213347328*v^2 - 23058483*v - 30431232, -v^2 + v + 1, -300160809*v^2 + 209045985*v + 100648571, ?_, ?_⟩
  · change v-v^25=_
    linear_combination (-v^22 + 6*v^20 + 2*v^19 - 36*v^18 - 24*v^17 + 212*v^16 + 216*v^15 - 1224*v^14 - 1720*v^13 + 6912*v^12 + 12768*v^11 - 38032*v^10 - 90432*v^9 + 202656*v^8 + 618656*v^7 - 1035072*v^6 - 4117248*v^5 + 4973120*v^4 + 26773632*v^3 - 21604224*v^2 - 170588032*v + 76078080)*h
  · linear_combination (236405811 - 213347328*v)*h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem clear_zero : Clear (0) := by
  have ht : T (0) = A := by
    apply RingOfIntegers.coe_injective
    rw [T_eq]
    change a * eps (0) = a
    rw [eps_zero,mul_one]
  let v := T (0)
  have h : v^3 - 2 = 0 := by
    unfold v
    rw [ht]
    linear_combination (1)*A_relation
  refine ⟨-51*v, 2*v^2, 41, ?_, ?_⟩
  · change v-v^25=_
    linear_combination (-v^22 - 2*v^19 - 4*v^16 - 8*v^13 - 16*v^10 - 32*v^7 - 64*v^4 - 128*v)*h
  · linear_combination (-102)*h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem clear_two : Clear (2) := by
  have ht : T (2) = -2*A^2 + A + 2 := by
    apply RingOfIntegers.coe_injective
    rw [T_eq]
    simp only [map_add,map_mul,map_pow,map_neg,map_ofNat]
    change a * eps (2) = -2*a^2 + a + 2
    rw [show (2:ℤ)=1+1 by decide,eps_add,eps_one];linear_combination a_relation
  let v := T (2)
  have h : v^3 - 6*v^2 + 24*v - 2 = 0 := by
    unfold v
    rw [ht]
    linear_combination (-8*A^3 + 12*A^2 - 6*A - 15)*A_relation
  refine ⟨-82141911840768*v^2 + 5965360467996621*v - 507170057846784, 2*v^2 - 2*v + 2, -11497855559700378*v^2 + 50801350043545950*v - 4240852703895511, ?_, ?_⟩
  · change v-v^25=_
    linear_combination (-v^22 - 6*v^21 - 12*v^20 + 70*v^19 + 696*v^18 + 2472*v^17 - 1732*v^16 - 68328*v^15 - 363456*v^14 - 544328*v^13 + 5320320*v^12 + 44258880*v^11 + 136776944*v^10 - 230910816*v^9 - 4579593792*v^8 - 21662149280*v^7 - 20524466304*v^6 + 387585597312*v^5 + 2774776476608*v^4 + 7305555591552*v^3 - 21986130694656*v^2 - 301700565411968*v - 1267925144616960)*h
  · linear_combination (11109301817585562 - 164283823681536*v)*h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem clear_neg_one : Clear (-1) := by
  have ht : T (-1) = -A^2 - A - 2 := by
    apply RingOfIntegers.coe_injective
    rw [T_eq]
    simp only [map_sub,map_pow,map_neg,map_ofNat]
    change a * eps (-1) = -a^2 - a - 2
    rw [eps_minus_one];linear_combination -a_relation
  let v := T (-1)
  have h : v^3 + 6*v^2 + 6*v + 2 = 0 := by
    unfold v
    rw [ht]
    linear_combination (-A^3 - 3*A^2 - 3*A - 3)*A_relation
  exact t_certificate v h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem ord_15 {B : Type} [CommRing B] [IsDedekindDomain B] [CharZero B]
    (w : HeightOneSpectrum B) (p : ℕ) [Fact (Nat.Prime p)] (hw : (p:B) ∈ w.asIdeal)
    (y u : B) (hy : y^15=(p:B)*u) (hu : u ∉ w.asIdeal) :
    15 ∣ w.asIdeal.ramificationIdx ℤ := by
  have hn : (p:B) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h.symm ▸ w.asIdeal.zero_mem)
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hl : w.asIdeal.LiesOver P := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) Ideal.IsPrime.ne_top' ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (show algebraMap ℤ B (p:ℤ) ∈ w.asIdeal by simpa using hw))
  have hm : P.map (algebraMap ℤ B) = Ideal.span {(p:B)} := by simp [P,Ideal.map_span]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P w.asIdeal
    (by rw [hm];simpa using hn),hm]
  have he : Ideal.span {(p:B)} * Ideal.span {u} = (Ideal.span {y})^15 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow,hy]
  have hh := congrArg (multiplicity w.asIdeal) he
  have hd : ¬w.asIdeal ∣ Ideal.span {u} :=
    fun h => hu (Ideal.dvd_iff_le.mp h (Ideal.subset_span (Set.mem_singleton _)))
  have hne : Ideal.span {(p:B)} * Ideal.span {u} ≠ 0 := by
    rw [Ideal.span_singleton_mul_span_singleton]
    simpa using mul_ne_zero hn hu0
  rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hne),
      multiplicity_eq_zero_of_not_dvd hd,add_zero,multiplicity_pow w.prime] at hh
  exact ⟨_,hh⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s : ℤ}
  (e : AdjoinRoot (f s) ≃ₐ[K] L)
include e
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem five_uniform (hs : s= -2 ∨ s=0 ∨ s=1 ∨ s=2) (w : HeightOneSpectrum (𝓞 L))
    (hw : (5:𝓞 L) ∈ w.asIdeal) :
    primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)} = {w} ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  rcases hs with rfl|rfl|rfl|rfl
  · exact fibre_of_certificate e w hw 1 1 (by decide) clear_one
  · exact fibre_of_certificate e w hw 0 0 (by decide) clear_zero
  · exact fibre_of_certificate e w hw 0 2 (by decide) clear_two
  · exact fibre_of_certificate e w hw (-1) (-1) (by decide) clear_neg_one
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem two_uniform (w : HeightOneSpectrum (𝓞 L)) (hw : (2:𝓞 L) ∈ w.asIdeal) :
    primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)} = {w} ∧ w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  obtain ⟨y,hy⟩ := fifth_root e 0
  let ρ := algebraMap (𝓞 K) (𝓞 L)
  let u := ρ (((E^(2*s+5*0) : (𝓞 K)ˣ):𝓞 K)^3)
  have ht : y^15 = 2*u := by
    rw [show (15:ℕ)=5*3 by decide,pow_mul,hy,← map_pow,T,mul_pow,sub_eq_zero.mp A_relation,
        map_mul,map_ofNat]
  have hu : IsUnit u := ((E^(2*s+5*0)).isUnit.pow 3).map ρ
  have hh := ord_15 w 2 (by simpa using hw) y u (by simpa using ht)
    (fun hn => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hn hu))
  exact five_fibre (ext_degree e) w (dvd_trans (by decide : 5 ∣ 15) hh)
end
end FctCube10.Ramification
end
section
-- C10PlusOneData
open NumberField Module Polynomial IsDedekindDomain
namespace FctCube10.PureCubic.Five.PlusOne
noncomputable section
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
abbrev L := AdjoinRoot (f 1)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
instance nfL : NumberField L := by
  let _ : Module.Finite K L := (AdjoinRoot.powerBasis (irreducible_f 1).ne_zero).finite
  exact NumberField.of_module_finite K _
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
def θ : L := AdjoinRoot.root (f 1)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
def tL : L := algebraMap K L a
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem t_cube : tL^3=2 := by rw [tL,←map_pow,sub_eq_zero.mp a_relation,map_ofNat]
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem theta5 : θ^5 = algebraMap K L (b 1) := root_X_pow_sub_C_pow 5 (b 1)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem theta_ne : θ≠0 := by
  intro h
  have hh:=theta5
  rw [h,zero_pow (by decide : (5:ℕ)≠0)] at hh
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (b_ne 1) hh.symm
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem norm_pi {p t:𝓞 L} (hp:p^5=t*(1-t)^2) (ht:t^3=2) : Algebra.norm ℤ p=2 := by
  have hu := (MinusOne.one_sub_unit ht).map (Algebra.norm ℤ)
  have he : (Algebra.norm ℤ (1-t))^6=1 := by
    rcases Int.isUnit_iff.mp hu with hh|hh <;> rw [hh] <;> norm_num
  have hd : finrank ℚ L=15 := by
    rw [← Module.finrank_mul_finrank ℚ K L,PureCubic.degree,finrank_ext]
  have h2 : Algebra.norm ℤ (2:𝓞 L)=2^15 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank, hd] using
      (Algebra.norm_natCast (R:=ℤ) (S:=𝓞 L) 2)
  have hh : p^15=2*(1-t)^6 := by
    rw [show (15:ℕ)=5*3 by decide,pow_mul,hp,mul_pow,ht,←pow_mul]
  have hn := congrArg (Algebra.norm ℤ) hh
  rw [map_pow,map_mul,map_pow,he,mul_one,h2] at hn
  exact (show Odd (15:ℕ) by decide).pow_injective hn
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem uniformizer : ∃ p t:𝓞 L, (p:L)*θ=3*tL^5 ∧ (t:L)=tL ∧
    Prime p ∧ p^5=t*(1-t)^2 ∧ t^3=2 := by
  let x:=3*tL^5/θ
  have he : x^5=tL*(1-tL)^2 := by
    unfold x
    rw [div_pow,div_eq_iff (pow_ne_zero _ theta_ne),theta5,tL,←map_ofNat (algebraMap K L) 3,
      ←map_pow,←map_mul,←map_pow]
    have h := Ramification.fifth_scaling 1 0
    rw [eps_zero,mul_one,show (2:ℤ)*1+5*0=1+1 by decide,eps_add,eps_one,←sq] at h
    rw [h,map_mul,map_mul,map_pow,map_sub,map_one]
  have hi : IsIntegral ℤ tL := integral_b (sub_eq_zero.mpr t_cube)
  have hj : IsIntegral ℤ x := IsIntegral.of_pow (n:=5) (by decide)
    (by rw [he]; exact hi.mul ((isIntegral_one.sub hi).pow 2))
  let p : 𝓞 L:=⟨x,hj⟩
  let t : 𝓞 L:=⟨tL,hi⟩
  have hp : p^5=t*(1-t)^2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_mul,map_pow,map_sub,map_one]
    exact he
  have ht : t^3=2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_ofNat]
    exact t_cube
  refine ⟨p,t,div_mul_cancel₀ (3*tL^5) theta_ne,rfl,?_,hp,ht⟩
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,norm_pi hp ht]
  exact (show Nat.Prime 2 by decide)
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem center0 : IsTwist 1 (-a^2-a-1) (40*a^2+53*a+67) := by
  rw [IsTwist,eps_one]
  have hn : 1-a≠0 := eps_one ▸ eps_ne 1
  field_simp
  linear_combination (12*a^7 + 60*a^6 + 180*a^5 + 384*a^4 + 660*a^3 - 628*a^2 - 1332*a - 2252)*a_relation
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem center1 : IsTwist 1 (-1) (3*a+3) := by
  rw [IsTwist,eps_one]
  have hn : 1-a≠0 := eps_one ▸ eps_ne 1
  field_simp
  linear_combination -4*a_relation
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem projected_integral {u v:ℤ} {x y:K} {t:𝓞 L} (h:Proj 1 u v x y)
    (ht:(t:L)=tL) : ∃ g:𝓞 L, (g:L)=((u-v*t:𝓞 L):L)*algebraMap K L x ∧
      g^5=(1-t)^3*(u^3-2*v^3)*(u-v*t)^2 := by
  let G:L:=((u-v*t:𝓞 L):L)*algebraMap K L x
  let S:𝓞 L:=(1-t)^3*(u^3-2*v^3)*(u-v*t)^2
  have hf : G^5=algebraMap (𝓞 L) L S := by
    have h' := MinusOne.projected_fifth h
    rw [eps_one] at h'
    have hh := congrArg (algebraMap K L) h'
    change algebraMap (𝓞 L) L t=algebraMap K L a at ht
    unfold G S
    simp only [map_pow,map_sub,map_mul,map_one,map_ofNat,map_intCast,ht] at hh ⊢
    linear_combination ((u:L)-v*algebraMap K L a)^2*hh
  have hi : IsIntegral ℤ G := IsIntegral.of_pow (n:=5) (by decide)
    (by rw [hf];exact S.isIntegral_coe)
  let g:𝓞 L := ⟨G,hi⟩
  refine ⟨g,rfl,RingOfIntegers.coe_injective ?_⟩
  rw [map_pow];exact hf
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem center_witness {u v:ℤ} {p t g:𝓞 L} (hpr:Prime p) (htL:(t:L)=tL)
    (hp:p^5=t*(1-t)^2) (ht:t^3=2)
    (ρ:𝓞 L →+* ZMod 2) (hρ:∀ z:𝓞 L, p∣z ↔ ρ z=0)
    (hu:u % 2=1) (hd:¬(v % 4=0 ∨ v % 4=u % 4))
    (hg:g^5=(1-t)^3*(u^3-2*v^3)*(u-v*t)^2) :
    ∃ (Y:𝓞 L) (x y:K) (q s:𝓞 L), (Y:L)=algebraMap K L x ∧ IsTwist 1 x y ∧
      ρ q=1 ∧ ρ s=1 ∧ beta p t (u-v*t) g Y-q^2=p^29*s := by
  obtain ⟨h0,h2,_⟩ := small5 hp ht
  by_cases hv : v % 4=2
  · let Y := -t^2-t-1
    have hY : m5 p Y=1 := by
      rw [show Y= -t^2-t-1 from rfl,map_sub,map_sub,map_neg,map_pow,map_one,h0]
      linear_combination -h2
    have hc : Y^5*((5:ℤ)-(4:ℤ)*t)^3=(1-t)^3*((5:ℤ)^3-2*(4:ℤ)^3) := by
      unfold Y;push_cast
      linear_combination (64*t^10 + 80*t^9 + 60*t^8 - 177*t^7 - 285*t^6 - 291*t^5 + 36*t^4 +
        225*t^3 + 303*t^2 + 167*t + 61)*ht
    obtain ⟨q,s,hq,hs,he⟩ := delta_witness hpr hp ht ρ hρ hu (a:=5) (b:=4)
      (by decide) (by omega) hY hg hc
    refine ⟨Y,_,_,q,s,?_,center0,hq,hs,he⟩
    change algebraMap (𝓞 L) L t=algebraMap K L a at htL
    simp only [Y,map_sub,map_neg,map_pow,map_one,htL]
  · have hY : m5 p (-1)=1 := by rw [map_neg,map_one];linear_combination -h2
    have hc : (-1:𝓞 L)^5*((1:ℤ)-(1:ℤ)*t)^3=(1-t)^3*((1:ℤ)^3-2*(1:ℤ)^3) := by push_cast;ring
    obtain ⟨q,s,hq,hs,he⟩ := delta_witness hpr hp ht ρ hρ hu (a:=1) (b:=1)
      (by decide) (by omega) hY hg hc
    exact ⟨-1,_,_,q,s,by simp,center1,hq,hs,he⟩
end
end FctCube10.PureCubic.Five.PlusOne
end
section
-- C10PlusOneValuation
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pi : 𝓞 L := uniformizer.choose
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def t : 𝓞 L := uniformizer.choose_spec.choose
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_root : (pi:L)*θ=3*tL^5 := uniformizer.choose_spec.choose_spec.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem t_eq : (t:L)=tL := uniformizer.choose_spec.choose_spec.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_prime : Prime pi := uniformizer.choose_spec.choose_spec.2.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_relation : pi^5=t*(1-t)^2 := uniformizer.choose_spec.choose_spec.2.2.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem t_cube' : t^3=2 := uniformizer.choose_spec.choose_spec.2.2.2.2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def place : HeightOneSpectrum (𝓞 L) :=
  ⟨Ideal.span {pi},(Ideal.span_singleton_prime pi_prime.ne_zero).mpr pi_prime,
    mt Ideal.span_singleton_eq_bot.mp pi_prime.ne_zero⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem place_def : place.asIdeal=Ideal.span {pi} := rfl
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def v (x:L) : ℤ := -log (place.valuation L x)
variable {x y:L}
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_mul (hx:x≠0) (hy:y≠0) : v (x*y)=v x+v y := by
  rw [v,map_mul,log_mul ((place.valuation L).ne_zero_iff.mpr hx)
    ((place.valuation L).ne_zero_iff.mpr hy),neg_add,v,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_eq (hx:x≠0) (hy:y≠0) (h:v x<v y) : v (x+y)=v x := by
  rw [v,v,Valuation.map_add_eq_of_lt_left]
  exact (log_lt_log ((place.valuation L).ne_zero_iff.mpr hy)
    ((place.valuation L).ne_zero_iff.mpr hx)).mp (neg_lt_neg_iff.mp h)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_pow (x:L) (n:ℕ) : v (x^n) = n*v x := by
  rw [v,map_pow,log_pow,nsmul_eq_mul,v,mul_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_inv (x:L) : v x⁻¹ = - v x := by rw [v,map_inv₀,log_inv,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_neg (x:L) : v (-x) = v x := by rw [v,Valuation.map_neg,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_pi : v (pi:L) = 1 := by
  rw [v,place.valuation_of_algebraMap pi,place.intValuation_singleton pi_prime.ne_zero rfl,log_exp,neg_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_t : v tL = 5 := by
  have hx : 1-t ∉ place.asIdeal := fun h =>
    place.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (MinusOne.one_sub_unit t_cube'))
  have he := congrArg place.intValuation pi_relation
  rw [map_pow, place.intValuation_singleton pi_prime.ne_zero place_def,map_mul,map_pow,
    place.intValuation_eq_one_iff.mpr hx,one_pow,mul_one] at he
  rw [v,←t_eq,place.valuation_of_algebraMap t, ←he,log_pow,log_exp,nsmul_eq_mul]
  norm_num
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_two : v 2 = 15 := by rw [← t_cube,v_pow,v_t];norm_num
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_one : v 1 = 0 := by simp [v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_zero : v 0 = 0 := by simp [v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem two_mem : (2:𝓞 L) ∈ place.asIdeal := by
  by_contra h
  have he := place.intValuation_eq_one_iff.mpr h
  have h2 := v_two
  rw [v,show (2:L)=algebraMap (𝓞 L) L (2:𝓞 L) by rw [map_ofNat],place.valuation_of_algebraMap,
    he,log_one] at h2
  norm_num at h2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_div (hx:x≠0) (hy:y≠0) : v (x/y) = v x - v y := by
  rw [div_eq_mul_inv,v_mul hx (inv_ne_zero hy),v_inv,sub_eq_add_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_odd {n:ℤ} (h:¬2 ∣ n) : v (n:L)=0 := by
  have he : Ideal.span {(2:ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 L)) place.asIdeal := by
    have h1 := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    apply (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide))).eq_of_le
      (place.isPrime.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_ofNat]; exact two_mem
  have hn : (n:𝓞 L) ∉ place.asIdeal := by
    rw [← map_intCast (algebraMap ℤ (𝓞 L)) n,←Ideal.mem_comap,←he,Ideal.mem_span_singleton]
    exact h
  rw [v,show (n:L) = algebraMap (𝓞 L) L (n:𝓞 L) from (map_intCast _ _).symm,
      place.valuation_of_algebraMap,place.intValuation_eq_one_iff.mpr hn,log_one,neg_zero]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_int {n:ℤ} (hn:n≠0) : v (n:L)=15*(multiplicity (2:ℤ) n:ℤ) := by
  let k := multiplicity (2:ℤ) n
  obtain ⟨r,hr⟩ := pow_multiplicity_dvd (2:ℤ) n
  have hk : ¬2 ∣ r := by
    intro h
    have hm : FiniteMultiplicity (2:ℤ) n := Int.finiteMultiplicity_iff.mpr ⟨by decide,hn⟩
    apply hm.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    conv_rhs => rw [hr]
    exact mul_dvd_mul_left _ h
  have hr0 : r≠0 := fun h => hk (by rw [h];simp)
  have he : (n:L)=2^k*(r:L) := by
    conv_lhs => rw [hr]
    push_cast
    rfl
  rw [he,v_mul (pow_ne_zero k (by norm_num)) (Int.cast_ne_zero.mpr hr0),v_pow,
    v_two,v_odd hk,add_zero,mul_comm]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_rat {q:ℚ} (hq:q≠0) : v (q:L) = 15*padicValRat 2 q := by
  have hn : q.num≠0 := Rat.num_ne_zero.mpr hq
  have hd : (q.den:ℤ)≠0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def,← Int.cast_natCast,v_div (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hd),
    v_int hn,v_int hd,padicValRat.multiplicity_sub_multiplicity, ←Int.natCast_multiplicity 2 q.den, Nat.cast_ofNat,mul_sub]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ne (_hx:x≠0) (_hy:y≠0) (h:v x<v y) : x+y≠0 := by
  intro e
  have he := eq_neg_of_add_eq_zero_left e
  rw [he,v_neg] at h
  exact lt_irrefl _ h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ge (hx:x≠0) (hy:y≠0) (hs:x+y≠0) : min (v x) (v y) ≤ v (x+y) := by
  rw [v,v,v,min_le_iff,neg_le_neg_iff,neg_le_neg_iff]
  have h := (place.valuation L).map_add x y
  rcases le_max_iff.mp h with h|h
  · exact Or.inl ((log_le_log ((place.valuation L).ne_zero_iff.mpr hs)
      ((place.valuation L).ne_zero_iff.mpr hx)).mpr h)
  · exact Or.inr ((log_le_log ((place.valuation L).ne_zero_iff.mpr hs)
      ((place.valuation L).ne_zero_iff.mpr hy)).mpr h)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_theta : v θ = 24 := by
  have ht : tL≠0 := by intro h; have hh:=v_t;rw [h,v_zero] at hh; contradiction
  have hp : (pi:L)≠0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr pi_prime.ne_zero
  have hv3 : v 3=0 := by simpa using v_odd (n:=3) (by decide)
  have he := congrArg v pi_root
  rw [v_mul hp theta_ne,v_pi,v_mul (by norm_num) (pow_ne_zero 5 ht),hv3,v_pow,v_t] at he
  omega
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneDeep
namespace FctCube10.PureCubic.Five.PlusOne.Halve
open NumberField
noncomputable section
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def At (x:L) (n:ℤ) : Prop := x≠0 ∧ v x=n
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def Ge (x:L) (n:ℤ) : Prop := x=0 ∨ n≤v x
variable {x y:L} {n m:ℤ}
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.mul (a:At x n) (b:At y m) : At (x*y) (n+m) :=
  ⟨mul_ne_zero a.1 b.1,by rw [v_mul a.1 b.1,a.2,b.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.neg (a:At x n) : At (-x) n := ⟨neg_ne_zero.mpr a.1,by rw [v_neg,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.square (a:At x n) : At (x^2) (n+n) := by rw [pow_two];exact a.mul a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.ge (a:At x n) : Ge x n := Or.inr a.2.ge
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.neg (a:Ge x n) : Ge (-x) n := by simp [Ge,v_neg] at *;exact a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.weak (a:Ge x n) (h:m≤n) : Ge x m := a.imp_right (h.trans ·)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.mul (a:Ge x n) (b:Ge y m) : Ge (x*y) (n+m) := by
  by_cases hx:x=0
  · exact Or.inl (by rw [hx,zero_mul])
  by_cases hy:y=0
  · exact Or.inl (by rw [hy,mul_zero])
  exact Or.inr (by rw [v_mul hx hy]; exact add_le_add (a.resolve_left hx) (b.resolve_left hy))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.add (a:Ge x n) (b:Ge y n) : Ge (x+y) n := by
  by_cases hx:x=0
  · rwa [hx,zero_add]
  by_cases hy:y=0
  · rwa [hy,add_zero]
  by_cases h:x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min (a.resolve_left hx) (b.resolve_left hy)).trans (v_add_ge hx hy h))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.add (a:At x n) (b:Ge y m) (h:n<m) : At (x+y) n := by
  by_cases hy:y=0
  · rwa [hy,add_zero]
  have l : v x < v y := a.2.trans_lt (h.trans_le (b.resolve_left hy))
  exact ⟨v_add_ne a.1 hy l,(v_add_eq a.1 hy l).trans a.2⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.sub (a:At x n) (b:Ge y m) (h:n<m) : At (x-y) n := by
  rw [sub_eq_add_neg]; exact a.add b.neg h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at2 : At 2 15 := ⟨by norm_num,v_two⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at1 : At 1 0 := ⟨one_ne_zero,v_one⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no_nearby {z a:L} (ha:At a n) (hd:At (z-a^2) m) (ho:Odd m)
    (hl:m < 30+2*n) : ¬IsSquare z := by
  rintro ⟨b,rfl⟩
  have eq : b*b-a^2=(b-a)*(b+a) := by ring
  rw [eq] at hd
  have hm := hd.2
  have h1 := left_ne_zero_of_mul hd.1
  have h2 := right_ne_zero_of_mul hd.1
  rw [v_mul h1 h2] at hm
  have h3 : v ((b+a) + -(b-a)) = 15+n := by
    rw [show b+a+ -(b-a)=2*a by ring];exact (at2.mul ha).2
  obtain ⟨t,ht⟩ := ho
  rcases lt_trichotomy (v (b-a)) (v (b+a)) with h|h|h
  · rw [add_comm,v_add_eq (neg_ne_zero.mpr h1) h2 (by rwa [v_neg]),v_neg] at h3
    omega
  · omega
  · rw [v_add_eq h2 (neg_ne_zero.mpr h1) (by rwa [v_neg])] at h3
    omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.pow (a:At x n) (i:ℕ) : At (x^i) (i*n) := ⟨pow_ne_zero i a.1,by rw [v_pow,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.div (a:At x n) (b:At y m) : At (x/y) (n-m) := ⟨div_ne_zero a.1 b.1,by rw [v_div a.1 b.1,a.2,b.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.inv (a:At x n) : At x⁻¹ (-n) := ⟨inv_ne_zero a.1,by rw [v_inv,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.nonzero (a:At x n) : x≠0 := a.1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.sub (a:Ge x n) (b:Ge y n) : Ge (x-y) n := by rw [sub_eq_add_neg];exact a.add b.neg
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.raise (a:Ge x n) (i:ℕ) : Ge (x^i) (i*n) := by
  cases i with
  | zero => simpa using at1.ge
  | succ i =>
    by_cases hx:x=0
    · exact Or.inl (by rw [hx, zero_pow (Nat.succ_ne_zero _)])
    exact Or.inr (by rw [v_pow];exact mul_le_mul_of_nonneg_left (a.resolve_left hx) (by positivity))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.div (a:Ge x n) (b:At y m) : Ge (x/y) (n-m) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact a.mul b.inv.ge
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
abbrev P : L := (pi:L)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atP : At P 1 := ⟨by change (pi:L)≠0;exact_mod_cast pi_prime.ne_zero, v_pi⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atT : At tL 5 := by
  have h : tL≠0 := by intro h;have h' := t_cube;rw [h] at h';norm_num at h'
  exact ⟨h,v_t⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at3 : At 3 0 := by rw [show (3:L)=1+2 by norm_num];exact at1.add at2.ge (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at4 : At 4 30 := by rw [show (4:L)=2^2 by norm_num];exact at2.square
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atTh : At (θ/4) (-6) := (show At θ 24 from ⟨theta_ne,v_theta⟩).div at4
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem P5 : P^5 = tL*(1-tL)^2 := by
  have h := congrArg (algebraMap (𝓞 L) L) pi_relation
  simp only [map_pow,map_mul,map_sub,map_one,show algebraMap (𝓞 L) L t=tL from t_eq] at h
  exact h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem t_mod : Ge (tL-P^5) 15 := by
  rw [show tL-P^5=tL^2*(2-tL) by rw [P5];ring]
  exact atT.square.ge.mul ((at2.ge.weak (by decide : (5:ℤ)≤15)).sub atT.ge)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem two_mod : Ge (2-P^15) 25 := by
  rw [show 2-P^15=(tL-P^5)*(tL^2+tL*P^5+P^10) by rw [←t_cube];ring]
  exact t_mod.mul ((atT.square.ge.add (atT.ge.mul (atP.pow 5).ge)).add (atP.pow 10).ge)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def lam (α:L) : L := (θ/4-α)⁻¹
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atLam {α:L} (ha:Ge α 0) : At (lam α) 6 := (atTh.sub ha (by decide)).inv
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem lam_cong {α:L} (ha:Ge α 0) : Ge (lam α-P^6) 11 := by
  have h := atTh.sub ha (by decide)
  have hr : (θ/4)*P*tL=3 := by
    calc
      _ = (P*θ)*tL/4 := by ring
      _ = 3*(tL^3)^2/4 := by rw [show P*θ=3*tL^5 from pi_root];ring
      _ = 3 := by rw [t_cube];norm_num
  have hh : 3*lam α=P*tL*(1+α*lam α) := by
    have h1 : (θ/4-α)*lam α=1 := mul_inv_cancel₀ h.1
    linear_combination P*tL*h1-lam α*hr
  have hp : 3*(lam α-P^6)=P*(tL-P^5)+P*tL*(α*lam α)-2*P^6 := by linear_combination hh
  have hf : Ge (P*(tL-P^5)+P*tL*(α*lam α)-2*P^6) 11 :=
    (((atP.ge.mul t_mod).weak (by decide)).add
      (((atP.ge.mul atT.ge).mul (ha.mul (atLam ha).ge)).weak (by decide))).sub
      ((at2.ge.mul (atP.pow 6).ge).weak (by decide))
  rw [←hp] at hf
  have hu := hf.div at3
  rw [mul_div_cancel_left₀ _ at3.1] at hu
  exact hu
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneCenters
open Polynomial
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem proj_centers :
    Proj 1 5 4 (-a^2-a-1) (40*a^2+53*a+67) ∧
    Proj 1 1 1 (-1) (3*a+3) := by
  constructor
  · refine ⟨⟨1,-1,by norm_num⟩,center0,?_⟩
    push_cast
    rw [eps_one]
    linear_combination -160*a_relation
  · refine ⟨isCoprime_one_left,center1,?_⟩
    push_cast
    rw [eps_one]
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem scaled_monic {x y:K} (h : IsTwist 1 x y) :
    (32*((c 1)^2*y/32))^2=(f 1).eval (4*(c 1*x/4)) := by
  convert on_model h using 2 <;> ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem u_ne_at {u:ℤ} (hu:u % 2=1) : At ((algebraMap K L) (u:K)) 0 := by
  have hd : ¬2∣u := fun h => by
    have hh := Int.emod_eq_zero_of_dvd h
    omega
  have h0 : (u:ℤ)≠0 := by omega
  rw [map_intCast]
  exact ⟨Int.cast_ne_zero.mpr h0,v_odd hd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem normalized_proj {u v:ℤ} {x y:K} (hu:u % 2=1) (h:Proj 1 u v x y) :
    let t := (v:K)/u
    x^5*(1-a*t)^2=(eps 1)^3*(1+a*t+(a*t)^2) ∧
    y*(1-a*t)=3*eps 1*(1+a*t) := by
  dsimp only
  have hu0 : (u:K)≠0 := by
    have hn : u≠0 := by omega
    exact Int.cast_ne_zero.mpr hn
  have h1 : eps 1*y^2=3*(4*x^5-eps 1^3) := by
    rw [h.2.1]
    field_simp [eps_ne 1]
  have h2 : x^5*(u-v*a)^2 = eps 1^3*((u:K)^2+u*v*a+(v:K)^2*a^2) := by
    linear_combination
      -(u-v*a)^2/12*h1+eps 1*(y*(u-v*a)+3*eps 1*(u+v*a))/12*h.2.2
  constructor
  · field_simp [hu0]
    linear_combination h2
  · field_simp [hu0]
    linear_combination h.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 12000 in
theorem diff_normalized {R:Type} [Field R] (x y w z E:R)
    (hw : w^5*(1-x)^2=E^3*(1+x+x^2))
    (hz : z^5*(1-y)^2=E^3*(1+y+y^2)) :
    (w^5-z^5)*(1-x)^2*(1-y)^2=3*E^3*(x-y)*(1-x*y) := by
  linear_combination (1-y)^2*hw-(1-x)^2*hz
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneRatio
open NumberField
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem atUnitDen {q:ℤ} (hq : q % 2=1) : At ((algebraMap K L) (q:K)) 0 := by
  have hd : ¬2∣q := fun h => by have hh:=Int.emod_eq_zero_of_dvd h; omega
  have hn : (q:ℤ)≠0 := by omega
  rw [map_intCast]
  exact ⟨Int.cast_ne_zero.mpr hn,v_odd hd⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem atNumerator {d:ℤ} (hd:d≠0) (h2:2∣d) :
    ∃ n:ℕ, At ((algebraMap K L) (d:K)) (15*((n:ℤ)+1)) := by
  obtain ⟨z,hz⟩ := h2
  have hz0 : z≠0 := fun h => hd (by rw [hz,h,mul_zero])
  refine ⟨multiplicity (2:ℤ) z, ?_⟩
  rw [hz,map_intCast,Int.cast_mul, Int.cast_ofNat]
  have hv : At (z:L) (15*(multiplicity (2:ℤ) z:ℤ)) :=
    ⟨Int.cast_ne_zero.mpr hz0,v_int hz0⟩
  convert at2.mul hv using 1
  ring
set_option maxHeartbeats 150000 in
set_option maxRecDepth 4000 in
theorem raw_ratio {u v q p:ℤ} (hu:u % 2=1) (hq:q % 2=1)
    (hneq:q*v-p*u≠0) (h2:2∣q*v-p*u) :
    Ge ((algebraMap K L) ((v:K)/u)) 0 ∧ Ge ((algebraMap K L) ((p:K)/q)) 0 ∧ ∃ n:ℕ,
    At ((algebraMap K L) ((v:K)/u-(p:K)/q)) (15*((n:ℤ)+1)) := by
  have hu0 := atUnitDen hu
  have hq0 := atUnitDen hq
  have hint (a:ℤ) : Ge ((algebraMap K L) (a:K)) 0 := by
    rw [map_intCast]
    by_cases h:a=0
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rw [v_int h]; positivity)
  have hl : (u:K)≠0 := fun h => hu0.1 (by rw [h,map_zero])
  have hr : (q:K)≠0 := fun h => hq0.1 (by rw [h,map_zero])
  refine ⟨?_,?_,?_⟩
  · rw [map_div₀]; simpa using (hint v).div hu0
  · rw [map_div₀]; simpa using (hint p).div hq0
  · obtain ⟨n,hn⟩ := atNumerator hneq h2
    refine ⟨n,?_⟩
    rw [show (v:K)/u-(p:K)/q=(((q*v-p*u:ℤ):K))/((u:K)*q) by
      push_cast; field_simp [hl,hr],map_div₀,map_mul]
    simpa using hn.div (hu0.mul hq0)
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneValuationK
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
abbrev basePlace : HeightOneSpectrum (𝓞 K) := place.under (𝓞 K)
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem A_ne : A≠0 := by
  intro h;have H:=A_relation;rw [h] at H;norm_num at H
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem base_def : basePlace.asIdeal=Ideal.span {A} := by
  have hn : (Ideal.span {A}).absNorm=2 := by rw [Ideal.absNorm_span_singleton,norm_A];rfl
  have hp : (Ideal.span {A}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hn];exact Nat.prime_two)
  symm
  apply (hp.isMaximal (mt Ideal.span_singleton_eq_bot.mp A_ne)).eq_of_le basePlace.isPrime.ne_top
  rw [Ideal.span_singleton_le_iff_mem]
  apply basePlace.isPrime.mem_of_pow_mem 3
  rw [sub_eq_zero.mp A_relation]
  change algebraMap (𝓞 K) (𝓞 L) (2:𝓞 K) ∈ place.asIdeal
  rw [map_ofNat];exact two_mem
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem ramification : place.asIdeal.ramificationIdx (𝓞 K) = 5 := by
  have he := v_t
  rw [tL,v,←basePlace.valuation_liesOver L place a,
    show a=(A:K) by rfl,basePlace.valuation_of_algebraMap A,
    basePlace.intValuation_singleton A_ne base_def,log_pow,log_exp,nsmul_eq_mul] at he
  omega
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem v_K_eq (x:K) :
    v (algebraMap K L x) = 5 * (-log (basePlace.valuation K x)) := by
  rw [v,←basePlace.valuation_liesOver L place x,ramification,log_pow,nsmul_eq_mul,mul_neg]
  norm_num
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem v_K (x:K) : 5 ∣ v (algebraMap K L x) := ⟨_,v_K_eq x⟩
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneValuationTable
namespace FctCube10.PureCubic.Five.PlusOne.Halve
noncomputable section
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev ι := algebraMap K L
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def Weight (x:L) (P:ℤ→Prop) := x≠0 → P (v x % 5)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem weight_add {x y:L} {P Q:ℤ→Prop} (a:Weight x P) (b:Weight y Q)
    (d:∀i, P i → Q i → False) :
    Weight (x+y) (fun z => P z ∨ Q z) ∧ (Ge (x+y) 50 → Ge x 50 ∧ Ge y 50) := by
  by_cases hx:x=0
  · subst x; rw [zero_add]
    exact ⟨fun h => Or.inr (b h),fun h => ⟨Or.inl rfl,h⟩⟩
  by_cases hy:y=0
  · subst y; rw [add_zero]
    exact ⟨fun h => Or.inl (a h),fun h => ⟨h,Or.inl rfl⟩⟩
  have h : v x≠v y := fun he => d _ (a hx) (by rw [he];exact b hy)
  rcases lt_or_gt_of_ne h with lt|gt
  · have he := v_add_eq hx hy lt
    refine ⟨fun _ => Or.inl (by rw [he];exact a hx),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hx hy lt)
    rw [he] at ht
    exact ⟨Or.inr ht,Or.inr (ht.trans lt.le)⟩
  · rw [add_comm]
    have he := v_add_eq hy hx gt
    refine ⟨fun _ => Or.inr (by rw [he];exact b hy),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hy hx gt)
    rw [he] at ht
    exact ⟨Or.inr (ht.trans gt.le),Or.inr ht⟩
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem term {α:K} (ha:Ge (ι α) 0) (q:K) (i:ℕ) (hi:i≤4) :
    Weight (ι q*lam (ι α)^i) (fun t => t = (6*(i:ℤ)) % 5) ∧
    (Ge (ι q*lam (ι α)^i) 50 → Ge (ι q) 30) := by
  by_cases hz:ι q=0
  · rw [hz,zero_mul];simp [Weight,Ge]
  have hl := (atLam ha).pow i
  have he : v (ι q*lam (ι α)^i)=v (ι q)+i*6 := by rw [v_mul hz hl.1,hl.2]
  have h5 : 5 ∣ v (ι q) := v_K q
  constructor
  · intro _
    rw [he];omega
  · intro h
    have hv := h.resolve_left (mul_ne_zero hz hl.1)
    rw [he] at hv
    exact Or.inr (by omega)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
theorem table {α:K} (ha:Ge (ι α) 0) (z0 z1 z2 z3 z4:K) {y:L}
    (h:y=ι z0+ι z1*lam (ι α)+ι z2*lam (ι α)^2+ι z3*lam (ι α)^3+ι z4*lam (ι α)^4)
    (hy:Ge y 50) :
    Ge (ι z0) 30 ∧ Ge (ι z1) 30 ∧ Ge (ι z2) 30 ∧ Ge (ι z3) 30 ∧ Ge (ι z4) 30 := by
  obtain ⟨a,ha'⟩ := term ha z0 0 (by decide)
  obtain ⟨b,hb'⟩ := term ha z1 1 (by decide)
  obtain ⟨c,hc'⟩ := term ha z2 2 (by decide)
  obtain ⟨d,hd'⟩ := term ha z3 3 (by decide)
  obtain ⟨e,he'⟩ := term ha z4 4 (by decide)
  obtain ⟨m1,s1⟩ := weight_add a b (by norm_num)
  obtain ⟨m2,s2⟩ := weight_add m1 c (by norm_num)
  obtain ⟨m3,s3⟩ := weight_add m2 d (by norm_num; omega)
  obtain ⟨_,s4⟩ := weight_add m3 e (by norm_num; omega)
  rw [h] at hy
  obtain ⟨p4,r4⟩ := s4 (by simp only [pow_zero,mul_one,pow_one]; exact hy)
  obtain ⟨p3,r3⟩ := s3 p4
  obtain ⟨p2,r2⟩ := s2 p3
  obtain ⟨r0,r1⟩ := s1 p2
  exact ⟨ha' r0,hb' r1,hc' r2,hd' r3,he' r4⟩
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def scale : K := 4*eps 1^2
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def denom (α:K) := 3^5-scale*α^5
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem scale_at : At (ι scale) 30 := by
  rw [scale,eps_one,map_mul,map_pow,map_ofNat,map_sub,map_one]
  exact at4.mul (at1.sub atT.ge (by decide)).square
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem scaled : ι scale * (θ/4)^5 = 3^5 := by
  have h : scale*b 1=3^5*4^5 := by
    unfold scale b c
    field_simp [eps_ne 1]
    ring
  rw [div_pow,←mul_div_assoc,div_eq_iff (by norm_num : (4:L)^5≠0),theta5,←map_mul,h]
  rw [map_mul,map_pow,map_pow,map_ofNat,map_ofNat]
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem expansion {u x a:FctCube10.PureCubic.Five.PlusOne.L} (h:u*x^5=3^5)
    (h0:x-a≠0) :
    (3^5-u*a^5)*(x-a)⁻¹^5 = u*(1+5*a*(x-a)⁻¹+10*a^2*(x-a)⁻¹^2+
       10*a^3*(x-a)⁻¹^3+5*a^4*(x-a)⁻¹^4) := by
  rw [←h]
  field_simp
  ring
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
theorem lam5 {α:K} (ha:Ge (ι α) 0) :
    ∃ z0 z1 z2 z3 z4:K,
      lam (ι α)^5=ι z0+ι z1*lam (ι α)+ι z2*lam (ι α)^2+ι z3*lam (ι α)^3+ι z4*lam (ι α)^4 ∧
      Ge (ι z0) 30 ∧ Ge (ι z1) 30 ∧ Ge (ι z2) 30 ∧ Ge (ι z3) 30 ∧ Ge (ι z4) 30 := by
  have hd : At (ι (denom α)) 0 := by
    rw [denom,map_sub,map_pow,map_ofNat,map_mul,map_pow]
    exact (at3.pow 5).sub (scale_at.ge.mul (ha.raise 5)) (by decide)
  let r := scale / denom α
  have hr : Ge (ι r) 30 := by
    rw [show r = scale / denom α from rfl,map_div₀]
    exact (scale_at.div hd).ge
  have h5 : Ge (ι 5) 0 := by
    rw [map_ofNat,show (5:L)=1+4 by norm_num]
    exact (at1.add at4.ge (by decide)).ge
  have h10 : Ge (ι 10) 0 := by
    rw [show (10:K)=5+5 by norm_num,map_add];exact h5.add h5
  refine ⟨r, r*(5*α),r*(10*α^2),r*(10*α^3),r*(5*α^4),?_,hr,?_,?_,?_,?_⟩
  · have hh : ι (denom α)*lam (ι α)^5 = ι scale*(1+5*ι α*lam (ι α)+10*(ι α)^2*lam (ι α)^2+
        10*(ι α)^3*lam (ι α)^3+5*(ι α)^4*lam (ι α)^4) := by
      rw [denom,map_sub,map_pow,map_ofNat,map_mul,map_pow]
      exact expansion scaled (atTh.sub ha (by decide)).1
    dsimp only [r]
    simp only [map_div₀,map_mul,map_pow,map_ofNat]
    have h0 := hd.1
    field_simp
    linear_combination hh
  · rw [map_mul,map_mul];exact hr.mul (h5.mul ha)
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h10.mul (ha.raise 2))
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h10.mul (ha.raise 3))
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h5.mul (ha.raise 4))
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneStartBase
namespace FctCube10.PureCubic.Five.PlusOne.Halve
open NumberField IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem residue_K {x:K} (hx:At (ι x) 0) : Ge (ι x-1) 5 := by
  have hx0 : x≠0 := fun h => hx.1 (by rw [h,map_zero])
  have he := hx.2
  change v (algebraMap K L x)=0 at he
  rw [v_K_eq] at he
  have h0 : log (basePlace.valuation K x)=0 := by omega
  have h1 : basePlace.valuation K x=1 := by
    rw [←WithZero.exp_log ((basePlace.valuation K).ne_zero_iff.mpr hx0),h0,WithZero.exp_zero]
  obtain ⟨a,d,h⟩ := basePlace.exists_primeCompl_mul_eq_of_integer x h1.le
  have hd : (d:𝓞 K)∉basePlace.asIdeal := d.2
  have hvd : basePlace.valuation K (algebraMap (𝓞 K) K (d:𝓞 K))=1 :=
    basePlace.valuation_eq_one_iff_notMem.mpr hd
  have ha : a∉basePlace.asIdeal := by
    apply (basePlace.valuation_eq_one_iff_notMem (K:=K)).mp
    rw [←h,map_mul,h1,hvd,one_mul]
  have hc : Nat.card ((𝓞 K) ⧸ basePlace.asIdeal)=2 := by
    rw [←Submodule.cardQuot_apply,←Ideal.absNorm_apply,base_def,Ideal.absNorm_span_singleton,norm_A]
    rfl
  have hm : a-(d:𝓞 K)∈basePlace.asIdeal := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ((Nat.card_eq_two_iff' 0).mp hc).unique
      (mt (Ideal.Quotient.eq_zero_iff_mem).mp ha) (mt (Ideal.Quotient.eq_zero_iff_mem).mp hd)
  have he' := (basePlace.valuation_lt_one_iff_mem (K:=K) _).mpr hm
  change basePlace.valuation K (algebraMap (𝓞 K) K (a-(d:𝓞 K))) < 1 at he'
  rw [map_sub,←h,←sub_one_mul,map_mul,hvd,mul_one] at he'
  rw [←map_one ι,←map_sub]
  by_cases hne : x-1=0
  · left;rw [hne,map_zero]
  right
  change 5≤v (algebraMap K L (x-1))
  rw [v_K_eq]
  have hlog := (log_lt_log ((basePlace.valuation K).ne_zero_iff.mpr hne) one_ne_zero).mpr he'
  rw [log_one] at hlog
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem initial_digit {x:K} (hx:At (ι x) 5) : Ge (ι x-P^5) 10 := by
  have ht : At (ι (x/a)) 0 := by
    rw [map_div₀];exact hx.div atT
  have h := (residue_K ht).mul atT.ge
  rw [map_div₀,show ι a=tL from rfl,sub_mul,div_mul_cancel₀ _ atT.1,one_mul] at h
  simpa using h.add (t_mod.weak (by decide : (10:ℤ)≤15))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_peel {x y:L} {n:ℤ} (h:At (x*y) n) (hy:At y 0) : At x n := by
  have hh := h.div hy
  rwa [mul_div_cancel_right₀ _ hy.1,sub_zero] at hh
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem v5_unit {x:L} (h:At (x^5) 0) : At x 0 := by
  refine ⟨fun e => h.1 (by rw [e];norm_num),?_⟩
  have hh:=h.2
  rw [v_pow] at hh
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem sum5 {x y:K} (hx:At (ι x) 0) (hy:At (ι y) 0) :
    At ((ι x)^4+(ι x)^3*ι y+(ι x)^2*(ι y)^2+ι x*(ι y)^3+(ι y)^4) 0 := by
  have hu (d:K) (hd:At (ι d) 0) : Ge (ι d-1) 5 := residue_K hd
  have h0 := hu (x^4) (by rw [map_pow];exact hx.pow 4)
  have h1 := hu (x^3*y) (by rw [map_mul,map_pow];exact (hx.pow 3).mul hy)
  have h2 := hu (x^2*y^2) (by rw [map_mul,map_pow,map_pow];exact hx.square.mul hy.square)
  have h3 := hu (x*y^3) (by rw [map_mul,map_pow];exact hx.mul (hy.pow 3))
  have h4 := hu (y^4) (by rw [map_pow];exact hy.pow 4)
  have h := (((h0.add h1).add h2).add h3).add h4
  simp only [map_mul,map_pow] at h
  have h5 : At (5:L) 0 := by rw [show (5:L)=1+4 by norm_num];exact at1.add at4.ge (by decide)
  convert h5.add h (by decide) using 1
  ring
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_val_x {x:K} {s E:L} (hs:Ge s 5) (hE:At E 0)
    (h:(ι x)^5*(1-s)^2=E^3*(1+s+s^2)) : At (ι x) 0 := by
  have hu : At (1-s) 0 := at1.sub hs (by decide)
  have hv : At (1+s+s^2) 0 := (at1.add hs (by decide)).add (hs.raise 2) (by decide)
  apply v5_unit
  apply start_peel _ hu.square
  rw [h]
  exact (hE.pow 3).mul hv
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_diff_at {x z:K} {s t E:L} (hs:Ge s 5) (ht:Ge t 5) (hE:At E 0)
    (hx:(ι x)^5*(1-s)^2=E^3*(1+s+s^2))
    (hz:(ι z)^5*(1-t)^2=E^3*(1+t+t^2))
    {n:ℤ} (hd:At (s-t) n) : At (ι x-ι z) n := by
  have he : ((ι x)^5-(ι z)^5)*(1-s)^2*(1-t)^2=3*E^3*(s-t)*(1-s*t) := by
    linear_combination (1-t)^2*hx-(1-s)^2*hz
  have hg : At ((ι x)^5-(ι z)^5) n := by
    apply start_peel _ (at1.sub hs (by decide)).square
    apply start_peel _ (at1.sub ht (by decide)).square
    rw [he]
    simpa using (((at3.mul (hE.pow 3)).mul hd).mul (at1.sub (hs.mul ht) (by decide)))
  apply start_peel _ (sum5 (start_val_x hs hE hx) (start_val_x ht hE hz))
  convert hg using 1
  ring
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end
section
-- C10PlusOneStartVal
namespace FctCube10.PureCubic.Five.PlusOne.Halve
open NumberField IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem sum_at {y y₀ s t E:L} (hs:Ge s 5) (ht:Ge t 5) (hE:At E 0)
    (hy:y*(1-s)=3*E*(1+s)) (hy₀:y₀*(1-t)=3*E*(1+t)) :
    At ((12/E)^2*y/32+(12/E)^2*y₀/32) 0 := by
  have he : ((12/E)^2*y/32+(12/E)^2*y₀/32)*E*(1-s)*(1-t)=27*(1-s*t) := by
    have hscl : (12/E)^2*E^2=144 := by rw [←mul_pow,div_mul_cancel₀ _ hE.1];norm_num
    apply mul_left_cancel₀ hE.1
    linear_combination (y+y₀)*(1-s)*(1-t)*hscl/32 + 9*(1-t)*hy/2 + 9*(1-s)*hy₀/2
  apply start_peel _ hE
  apply start_peel _ (at1.sub hs (by decide))
  apply start_peel _ (at1.sub ht (by decide))
  rw [he,show (27:L)=3^3 by norm_num]
  exact (at3.pow 3).mul (at1.sub (hs.mul ht) (by decide))
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_val {x x₀ y y₀ t t₀:K} {n:ℕ}
    (ht:Ge (ι t) 0) (ht₀:Ge (ι t₀) 0) (hn:At (ι (t-t₀)) (15*(n+1)))
    (h : x^5*(1-a*t)^2=(eps 1)^3*(1+a*t+(a*t)^2) ∧ y*(1-a*t)=3*eps 1*(1+a*t))
    (h₀ : x₀^5*(1-a*t₀)^2=(eps 1)^3*(1+a*t₀+(a*t₀)^2) ∧ y₀*(1-a*t₀)=3*eps 1*(1+a*t₀)) :
    Ge (ι (c 1*x₀/4)) 0 ∧ At (ι ((c 1*x/4-c 1*x₀/4)/2)) (15*n+5) ∧
      Ge (ι (((c 1*x/4-c 1*x₀/4)/2)/(2:K)^n)-P^5) 10 ∧
      At (ι ((c 1)^2*y/32)+ι ((c 1)^2*y₀/32)) 0 := by
  have hE : At (ι (eps 1)) 0 := by
    rw [eps_one,map_sub,map_one];exact at1.sub atT.ge (by decide)
  have hs : Ge (ι a*ι t) 5 := atT.ge.mul ht
  have hs₀ : Ge (ι a*ι t₀) 5 := atT.ge.mul ht₀
  have hd : At (ι a*ι t-ι a*ι t₀) (5+15*(n+1)) := by
    rw [←mul_sub,←map_sub];exact atT.mul hn
  have hx := congrArg ι h.1
  have hy := congrArg ι h.2
  have hx₀ := congrArg ι h₀.1
  have hy₀ := congrArg ι h₀.2
  simp only [map_mul,map_add,map_pow,map_sub,map_one,map_ofNat] at hx hy hx₀ hy₀
  have hdx := start_diff_at hs hs₀ hE hx hx₀ hd
  have hc : At (ι (c 1/4)) 0 := by
    rw [show c 1/4=3/eps 1 by rw [c];ring,map_div₀,map_ofNat]
    exact at3.div hE
  have hA : At (ι ((c 1*x/4-c 1*x₀/4)/2)) (15*n+5) := by
    rw [show (c 1*x/4-c 1*x₀/4)/2=(c 1/4)*(x-x₀)/2 by ring,map_div₀,map_mul,map_sub,map_ofNat]
    have hh := (hc.mul hdx).div at2
    exact ⟨hh.1,hh.2.trans (by omega)⟩
  refine ⟨?_,hA,initial_digit ?_,?_⟩
  · rw [show c 1*x₀/4=c 1/4*x₀ by ring,map_mul]
    exact (hc.mul (start_val_x hs₀ hE hx₀)).ge
  · rw [map_div₀,map_pow,map_ofNat]
    have hh := hA.div (at2.pow n)
    exact ⟨hh.1,hh.2.trans (by omega)⟩
  · simp only [c,map_div₀,map_pow,map_mul,map_ofNat]
    exact sum_at hs hs₀ hE hy hy₀
end
end FctCube10.PureCubic.Five.PlusOne.Halve
end

