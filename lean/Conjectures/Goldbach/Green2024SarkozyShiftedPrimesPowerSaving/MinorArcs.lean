import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.ExplicitFormula
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

open DirichletCharacter Filter Finset MeasureTheory Metric Topology
noncomputable section

namespace GreenPrimeTarget
open Real
open scoped Pointwise
def TransformBounds (a b : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℂ,
    (∀ n ∈ Icc 1 N, w n ≠ 0 → (n+1).Prime) ∧
    (∀ θ, -(N:ℝ)^(1-a) ≤ (GreenFiniteCosine.transform N w θ).re) ∧
    (N:ℝ)^(1-b) ≤ (GreenFiniteCosine.transform N w 0).re
theorem target_of_transform {a b : ℝ} (hab : b<a) (H : TransformBounds a b) :
    Green65.LargeDifferencePattern Green65.IsPrimeMinusOne := by
  let c := min ((a-b)/2) (1/2)
  have hc : 0<c := lt_min (by linarith) (by norm_num)
  have hgap : 0<a-b-c := by dsimp [c]; linarith [min_le_left ((a-b)/2) (1/2)]
  refine ⟨c,hc,lt_of_le_of_lt (min_le_right ..) (by norm_num),?_⟩
  have grow := ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (3:ℝ))
  filter_upwards [H,grow,eventually_ge_atTop (1:ℕ)] with N hW hg hN
  intro A hA hsize
  obtain ⟨w,hs,hfreq,hm⟩ := hW
  have h1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := zero_lt_one.trans_le h1
  by_contra hbad
  have avoid (x) (hx : x∈A) (y) (hy : y∈A) (n) (hn' : n∈Icc 1 N) (he : x-y=(n:ℤ)) : w n=0 := by
    by_contra hne
    exact hbad ⟨x-y,sub_mem_sub hx hy, n+1,hs n hn' hne,by push_cast; omega⟩
  let E := (N:ℝ)^(1-a)
  have epos : 0<E := rpow_pos_of_pos hn _
  have bound := GreenFiniteCosine.avoid N w E epos.le (fun θ => by linarith [hfreq θ]) A hA avoid
  have large : (N:ℝ)^(1-c)*(N:ℝ)^(1-b) ≤ (2*N+1)*E :=
    (mul_le_mul hsize (hm.trans (le_add_of_nonneg_left epos.le)) (rpow_nonneg hn.le _) (Nat.cast_nonneg _)).trans bound
  have he : (N:ℝ)^(1-c)*(N:ℝ)^(1-b) = (N:ℝ)^(a-b-c)*((N:ℝ)*E) := by
    dsimp [E]; rw [←rpow_add hn, mul_comm (N:ℝ) ((N:ℝ)^_), ← rpow_add_one hn.ne', ←rpow_add hn]
    congr 1; ring
  change 3 < (N:ℝ)^(a-b-c) at hg
  rw [he] at large
  nlinarith only [large, mul_lt_mul_of_pos_right hg (mul_pos hn epos),mul_le_mul_of_nonneg_right h1 epos.le]
end GreenPrimeTarget

section
open Complex GlobalTheory.Lin
namespace GreenShort
end GreenShort
open Complex GlobalTheory.Lin
namespace GreenShort
end GreenShort
open Complex ArithmeticFunction
open scoped Interval
namespace GreenShort
end GreenShort
open Complex ArithmeticFunction GlobalTheory.Lin
namespace GreenShort
noncomputable def fixedZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (η T : ℝ) (hη : η ≤ 1/8) : Finset ℂ :=
  (GreenDisk.finite_box χ T (σ:=1-η) (by linarith)).toFinset
@[simp] theorem mem_fixedZeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {η T : ℝ} {hη : η≤1/8} {z : ℂ} : z∈fixedZeros χ η T hη ↔ z∈zerosBox χ (1-η) T :=
  Set.Finite.mem_toFinset _
end GreenShort
open Complex ArithmeticFunction
namespace GreenShort
/-- A primitive's retained zero list applies to every endpoint on every relevant dyadic interval. -/
theorem transfer_power {T u B d m : ℝ} (hT : 1≤T) (hu : T^B≤u) (hd : 0≤d) (hm : m≤B*d) :
    T^m≤u^d :=
  (Real.rpow_le_rpow_of_exponent_le hT hm).trans ((Real.rpow_mul (zero_le_one.trans hT) B d) ▸
    Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hT) B) hu hd)
end GreenShort
end

namespace GreenRamp
open Complex Real ArithmeticFunction
def zeroSumModel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Z : Finset ℂ) (x : ℝ) : ℂ :=
  (if χ=1 then (x:ℂ)^2/2 else 0) - ∑ z∈Z, (analyticOrderNatAt (LFunction χ) z:ℂ)*riesz x z
theorem smoothedZeroSum : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ), 5≤T → (q:ℝ)≤T → ∃ a τ : ℝ, ∃ Z : Finset ℂ,
    54/64≤a ∧ a≤55/64 ∧ T≤τ ∧ τ≤T+1 ∧
    (∀ z : ℂ, z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0) ∧
    ∀ x : ℝ, T^3≤x → T^3≤x^(9/64:ℝ) →
      ‖rampSum χ x - zeroSumModel χ Z x‖ ≤ C*(Real.log x)^2*(x^2/T) := by
  classical
  obtain ⟨D,hD,HD⟩ := boundary_lines
  refine ⟨72+80*D,by positivity,?_⟩
  intro q _ χ T hT hqT
  have hT0 : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hT2 : 6≤T^2 := by nlinarith [sq_nonneg (T-1)]
  obtain ⟨a,τ,ha,ha',ht,ht',VA⟩ := HD q χ T hT
  let Z := (GreenDisk.finite_box χ τ (σ:=1/2) le_rfl).toFinset.filter (fun z => a<z.re)
  have hz (z : ℂ) : z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0 := by
    simp only [Z,mem_filter,Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨_,h1,h2,h3⟩,hr⟩; exact ⟨hr,h1,h2,h3⟩
    · rintro ⟨hr,h1,h2,h3⟩; exact ⟨⟨by linarith,h1,h2,h3⟩,hr⟩
  refine ⟨a,τ,Z,ha,ha',ht,ht',hz,?_⟩
  intro u hu hg
  have huT := (le_self_pow₀ hT1 (by decide : 3≠0)).trans hu
  have hu1 := hT1.trans huT
  have hu0 := hT0.trans_le huT
  have hl : 1≤Real.log u := by rw [le_log_iff_exp_le hu0]; linarith [exp_one_lt_three]
  let b := 1+1/Real.log u
  have hb : 1<b := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hb2 : b≤2 := by dsimp [b]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hl]
  have ht0 : 0<τ := hT0.trans_le ht
  have h₁ := truncated χ hu0 hb ht0
  have h₂ := shift χ (x:=u) (a:=a) (b:=b) (T:=τ) (H:=D*T*Real.log (3*q*(T+3))^2) (V:=D*T*Real.log (3*q*(T+3))^2)
    hu1 (by linarith) (by linarith) hb ht0 (by positivity) (by positivity) Z
    (fun z => by
      rw [hz]; constructor
      · rintro ⟨hr,h1,hi,hl⟩; exact ⟨⟨hr.le,(h1.trans hb).le⟩,hi,fun e => by simp [e] at h1,hl⟩
      · rintro ⟨hr,hi,he,hz⟩; exact ⟨lt_of_le_of_ne hr.1 (fun e => (VA z hr.1 (hr.2.trans hb2) hi (Or.inl e.symm)).1 hz),
          lt_of_not_ge (fun e => LFunction_ne_zero_of_one_le_re χ (.inr he) e hz),hi,hz⟩)
    (fun z h => by obtain ⟨hr,h1,hi,hl⟩ := (hz z).mp h; exact ⟨hr,h1.trans hb,lt_of_le_of_ne hi (fun e => (VA z hr.le (by linarith) hi (Or.inr e)).1 hl)⟩)
    (fun z hl hr hi => (VA z hl (hr.trans hb2) hi.le (Or.inr hi)).2)
    (fun z hr hi => (VA z hr.ge (by linarith) hi (Or.inl hr)).2)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (raw χ u b τ) _).trans
  change ‖rampSum χ u-raw χ u b τ‖+‖raw χ u b τ-zeroSumModel χ Z u‖≤_
  apply (add_le_add h₁ h₂).trans
  have hxb : u^b ≤ 3*u := by
    dsimp [b]; rw [rpow_add hu0,rpow_one,rpow_def_of_pos hu0,mul_one_div,div_self (by linarith : Real.log u≠0)]
    nlinarith only [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hu0.le]
  have hxa : u^a ≤ u^(55/64:ℝ) := rpow_le_rpow_of_exponent_le hu1 ha'
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hlog0 := log_nonneg (one_le_mul_of_one_le_of_one_le (show 1≤(3:ℝ)*q by linarith) (show 1≤T+3 by linarith))
  have hlog : Real.log (3*(q:ℝ)*(T+3)) ≤ 2*Real.log u := by
    have hp : 3*(q:ℝ)*(T+3) ≤ u^2 := by
      calc _ ≤ (3*T)*(2*T) := by gcongr <;> linarith
           _ ≤ u^2 := by
             have ht' : (3*T)≤u := by nlinarith only [hu,hT0.le,mul_le_mul_of_nonneg_right hT2 hT0.le]
             have ht'' : 2*T≤u := by linarith
             exact (mul_le_mul ht' ht'' (by positivity) hu0.le).trans_eq (sq u).symm
    simpa [log_pow] using log_le_log (by positivity : 0<3*(q:ℝ)*(T+3)) hp
  have hτ : τ≤2*T := by linarith
  have he : b*6/(b-1) ≤ 12*Real.log u := by
    rw [show b-1=1/Real.log u by dsimp [b]; ring,div_div_eq_mul_div,div_one]
    nlinarith only [mul_le_mul_of_nonneg_right hb2 (by linarith : 0≤Real.log u)]
  have h3 : 72*(Real.log u)*(u^2/T) ≤ 72*(Real.log u)^2*(u^2/T) := by gcongr; nlinarith
  have hcut : u*(2*(b*6/(b-1)*u^b)/τ) ≤ 72*(Real.log u)*(u^2/T) := by
    calc _ ≤ u*(2*((12*Real.log u)*(3*u))/T) := by gcongr
         _ = _ := by ring
  let V := D*T*Real.log (3*q*(T+3))^2
  have hV : V ≤ D*T*(2*Real.log u)^2 := by dsimp [V]; gcongr
  have hhor : 2*(V*(u^b*u)/(τ*τ))*(b-a) ≤ 48*D*Real.log u^2*(u^2/T) := by
    calc _ ≤ 2*((D*T*(2*Real.log u)^2)*((3*u)*u)/(T*T))*2 := by gcongr <;> linarith
         _ = _ := by field_simp; ring
  have hv : (V*(u^a*u)/a)*(2*τ) ≤ 32*D*Real.log u^2*(u^2/T) := by
    rw [show 32*D*Real.log u^2*(u^2/T)=32*D*Real.log u^2*u^2/T by ring,le_div_iff₀ hT0]
    calc _ ≤ ((D*T*(2*Real.log u)^2)*(u^(55/64:ℝ)*u)/(1/2))*(2*(2*T))*T := by gcongr <;> linarith
         _ = 32*D*Real.log u^2*u*(T^3*u^(55/64:ℝ)) := by ring
         _ ≤ 32*D*Real.log u^2*u*(u^(9/64:ℝ)*u^(55/64:ℝ)) := by gcongr
         _ = _ := by rw [←rpow_add hu0]; norm_num; ring
  change _+(2*(V*_/_)*(b-a)+(V*_/_)*(2*τ))≤_
  nlinarith only [hcut,h3,hhor,hv]
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GlobalTheory.Lin
def normalTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) (g : ℂ→ℂ) (z : ℂ) :=
  (ord χ z:ℂ)*g z*((u:ℂ)^z/z)
theorem sharpZeroSum : ∃ K : ℝ, 0<K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (T : ℝ), 5≤T → (q:ℝ)≤T → ∃ a τ : ℝ, ∃ Z : Finset ℂ,
    54/64≤a ∧ a≤55/64 ∧ T≤τ ∧ τ≤T+1 ∧
    (∀ z : ℂ, z∈Z ↔ a<z.re ∧ z.re<1 ∧ |z.im|≤τ ∧ LFunction χ z=0) ∧
    ∀ u : ℝ, T≤u → T^3≤u-u*step T → T^3≤(u-u*step T)^(9/64:ℝ) →
    ‖(∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q)) -
      ((if χ=1 then (u:ℂ) else 0)- ∑ z∈Z, normalTerm χ u (zeroMultiplier T) z)‖ ≤ K*Real.log u^2*(u/Real.sqrt T) := by
  obtain ⟨K,hK,H⟩ := smoothedZeroSum
  refine ⟨2*K+3,by positivity,?_⟩
  intro q _ χ T hT hq
  obtain ⟨a,τ,Z,ha,hb,ht,ht',hz,H⟩ := H q χ T hT hq
  refine ⟨a,τ,Z,ha,hb,ht,ht',hz,?_⟩
  intro u hu hv hg
  let h := u*step T
  let v := u-h
  have T0 : 0<T := by linarith
  have u0 : 0<u := by linarith
  have hs := Real.sqrt_pos.mpr T0
  have hs2 : 2≤Real.sqrt T := (Real.le_sqrt (by norm_num : (0:ℝ)≤2) T0.le).mpr (by linarith)
  have hd : h=u/Real.sqrt T := by simp [h,step,max_eq_right hs2,div_eq_mul_inv]
  have h₁ : 1≤h := by rw [hd,one_le_div hs]; exact (Real.sqrt_le_self_iff.mpr (.inr (by linarith))).trans hu
  have hh := zero_lt_one.trans_le h₁
  have v1 : 1≤v := (one_le_pow₀ (by linarith : 1≤T)).trans hv
  have vu : v≤u := by dsimp [v]; linarith
  have v0 := zero_lt_one.trans_le v1
  have Lv := Real.log_nonneg v1
  have Lvu := Real.log_le_log v0 vu
  have L : 1≤Real.log u := by rw [Real.le_log_iff_exp_le u0]; linarith [Real.exp_one_lt_three]
  have hsq : h^2=u^2/T := by rw [hd,div_pow,Real.sq_sqrt T0.le]
  let P := ∑ n∈Icc 1 ⌊u⌋₊, coeff χ n
  let S := ∑ z∈Z, normalTerm χ u (zeroMultiplier T) z
  let M : ℂ := if χ=1 then (u:ℂ) else 0
  have q1 := H u (hv.trans vu) (hg.trans (Real.rpow_le_rpow v0.le vu (by norm_num)))
  have q2 : ‖rampSum χ v-zeroSumModel χ Z v‖≤K*Real.log u^2*h^2 := by
    rw [hsq]; apply (H v hv hg).trans; gcongr
  rw [←hsq] at q1
  have cut := unsmooth χ v1 hh.le
  rw [show v+h=u by dsimp [v]; ring] at cut
  have err : ‖(h:ℂ)*P-(zeroSumModel χ Z u-zeroSumModel χ Z v)‖≤(2*K+2)*Real.log u^2*h^2 := by
    rw [show (h:ℂ)*P-(zeroSumModel χ Z u-zeroSumModel χ Z v)=(rampSum χ u-zeroSumModel χ Z u)-
      (rampSum χ v-zeroSumModel χ Z v)-(rampSum χ u-rampSum χ v-(h:ℂ)*P) by ring]
    apply ((norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)).trans
    have cut' := cut.trans (mul_le_mul_of_nonneg_right (by linarith : h+1≤2*h) (show 0≤h*Real.log u by positivity))
    change ‖_‖+‖_‖+‖_‖≤_
    nlinarith only [q1,q2,cut',mul_le_mul_of_nonneg_right (le_self_pow₀ L (by decide : 2≠0)) (sq_nonneg h)]
  let m : ℂ := if χ=1 then (u:ℂ)-h/2 else 0
  have nz : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have e : (zeroSumModel χ Z u-zeroSumModel χ Z v)/(h:ℂ)=m-S := by
    have princ : ((if χ=1 then (u:ℂ)^2/2 else 0)-(if χ=1 then (v:ℂ)^2/2 else 0))/(h:ℂ)=m := by
      by_cases hχ : χ=1
      · simp only [hχ,if_true,m,v,ofReal_sub]; field_simp; ring
      · simp [hχ,m]
    unfold zeroSumModel
    rw [show ((if χ=1 then (u:ℂ)^2/2 else 0)-_ - ((if χ=1 then (v:ℂ)^2/2 else 0)-_))/(h:ℂ) =
      (((if χ=1 then (u:ℂ)^2/2 else 0)-(if χ=1 then (v:ℂ)^2/2 else 0))/(h:ℂ))-
      ((∑ z∈Z, (ord χ z:ℂ)*riesz u z)-(∑ z∈Z, (ord χ z:ℂ)*riesz v z))/(h:ℂ) by unfold ord; ring,princ]
    congr 1
    rw [←sum_sub_distrib,sum_div]
    apply sum_congr rfl; intro z hm
    have sec := back_secant (T:=T) u0 (show 0<z.re by linarith [((hz z).mp hm).1])
    change (ord χ z*riesz u z-ord χ z*riesz v z)/(h:ℂ)=_
    simp only [normalTerm,←mul_sub,mul_div_assoc,riesz,v,h,sec,mul_assoc]
  have he : ‖P-(m-S)‖≤(2*K+2)*Real.log u^2*h := by
    rw [←e,show P-_ = ((h:ℂ)*P-(zeroSumModel χ Z u-zeroSumModel χ Z v))/(h:ℂ) by field_simp,
      norm_div,norm_real,Real.norm_of_nonneg hh.le,div_le_iff₀ hh]
    exact err.trans_eq (by ring)
  have dm : ‖m-M‖≤h := by
    by_cases hχ : χ=1
    · simp [M,m,hχ,norm_real,abs_of_pos hh]; linarith
    · simp [M,m,hχ,hh.le]
  have pe : (∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q))=P := by simp [P,coeff,mul_comm]
  rw [pe,←hd]
  change ‖P-(M-S)‖≤_
  rw [show P-(M-S)=(P-(m-S))+(m-M) by ring]
  apply (norm_add_le ..).trans ((add_le_add he dm).trans ?_)
  nlinarith only [le_mul_of_one_le_left hh.le (one_le_pow₀ L (n:=2))]
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GlobalTheory.Lin GreenShort
private theorem high_norm {T : ℝ} {z : ℂ} (hT : 5≤T) (h : T≤|z.im|) (hz : 0≤z.re) :
    ‖zeroMultiplier T z‖ ≤ 2/Real.sqrt T := by
  obtain ⟨ha,hb⟩ := step_bounds T
  have T0 : 0<T := by linarith
  have hs := Real.sqrt_pos.mpr T0
  have hs2 : 2≤Real.sqrt T := (Real.le_sqrt (by norm_num : (0:ℝ)≤2) T0.le).mpr (by linarith)
  have he : ‖((1-step T:ℝ):ℂ)^(z+1)‖≤1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
    apply Real.rpow_le_one (by linarith) (by linarith); simp; linarith
  have den : T≤‖z+1‖ := h.trans (by simpa using abs_im_le_norm (z+1))
  rw [zeroMultiplier,integral_cpow (.inl (by linarith : -1<z.re)),ofReal_one,one_cpow,
    norm_div,norm_div,norm_real,Real.norm_of_nonneg ha.le]
  have hb' := (norm_sub_le (1:ℂ) _).trans (add_le_add (le_of_eq norm_one) he)
  calc _ ≤ (1+1)/T/step T := by gcongr
       _ = _ := by rw [step,max_eq_right hs2]; field_simp; nlinarith [Real.sq_sqrt T0.le]
theorem trimmedZeroSum : ∃ C : ℝ, 0<C ∧ ∀ (η : ℝ) (hη : η ≤ 1/8),
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ T : ℝ, 5≤T → (q:ℝ)≤T →
    ∀ u : ℝ, T≤u → T^3≤u-u*step T → T^3≤(u-u*step T)^(9/64:ℝ) → T^4≤u^η →
      ‖(∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)) -
        ((if χ=1 then (u:ℂ) else 0) - ∑ z∈fixedZeros χ η T hη, normalTerm χ u (zeroMultiplier T) z)‖ ≤
      C*(Real.log u^2*(u/Real.sqrt T)) := by
  classical
  obtain ⟨C,hC,H⟩ := sharpZeroSum
  obtain ⟨D,hD,box⟩ := GreenDisk.precise_count
  refine ⟨C+16*D,by positivity,?_⟩
  intro η hη q _ χ T hT hq
  obtain ⟨a,τ,S,ha,hb,ht,ht',hS,hs⟩ := H q χ T hT hq
  let R := fixedZeros χ η T hη
  have sub : R⊆S := by
    intro z hz
    obtain ⟨hl,hr,hi,hz⟩ := mem_fixedZeros.mp hz
    exact (hS z).mpr ⟨by linarith,hr,hi.trans ht,hz⟩
  intro u hTu hu hv he
  have T0 : 0<T := by linarith
  have u0 : 0<u := by linarith
  have hsqrt := Real.sqrt_pos.mpr T0
  have sqrtT : Real.sqrt T≤T := Real.sqrt_le_self_iff.mpr (.inr (by linarith))
  have L : 1≤Real.log u := by rw [Real.le_log_iff_exp_le u0]; linarith [Real.exp_one_lt_three]
  obtain ⟨hf,hct⟩ := box q χ (T+1) (by linarith)
  let f := normalTerm χ u (zeroMultiplier T)
  let W := 2/Real.sqrt T*(u/T)
  have sw (z : ℂ) (hz : z∈S\R) : ‖f z‖≤(ord χ z:ℝ)*W := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    obtain ⟨hl,hr,hi,hz⟩ := (hS z).mp hm
    have hx : 0≤z.re := by linarith
    rw [show f z=(ord χ z:ℂ)*(zeroMultiplier T z*((u:ℂ)^z/z)) by dsimp [f,normalTerm]; ring,
      norm_mul,Complex.norm_natCast,norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos u0]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases high : T≤|z.im|
    · apply mul_le_mul (high_norm hT high hx) _ (by positivity) (by positivity)
      apply div_le_div₀ (by positivity) _ T0 (high.trans (abs_im_le_norm z))
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) hr.le
    have low : z.re≤1-η := le_of_not_ge fun e => hn (mem_fixedZeros.mpr ⟨e,hr,(lt_of_not_ge high).le,hz⟩)
    have hden : (1:ℝ)/2≤‖z‖ := (show 1/2≤z.re by linarith).trans (re_le_norm z)
    apply (mul_le_of_le_one_left (by positivity) (zeroMultiplier_norm hx)).trans
    apply (div_le_div₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤u) low) (by norm_num : 0<(1/2:ℝ)) hden).trans
    have pow : T*Real.sqrt T ≤ u^η := by
      apply le_trans _ he
      calc _ ≤ T^2 := by rw [sq]; gcongr
           _ ≤ T^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    dsimp [W]
    field_simp
    calc _ ≤ u^(1-η)*u^η := by nlinarith only [mul_le_mul_of_nonneg_left pow (Real.rpow_nonneg u0.le (1-η))]
         _ = _ := by rw [←Real.rpow_add u0]; simp
  have incl : S\R⊆hf.toFinset := by
    intro z hz
    obtain ⟨hl,hr,hi,hz⟩ := (hS z).mp (mem_sdiff.mp hz).1
    exact hf.mem_toFinset.mpr ⟨by linarith,hr,hi.trans ht',hz⟩
  have mass := (sum_le_sum_of_subset_of_nonneg incl (f:=fun z=>(ord χ z:ℝ)) (by intros; positivity)).trans hct
  have qpos : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have logbd : Real.log (3*q*(T+1))≤4*Real.log u := by
    rw [show 4*Real.log u=Real.log (u^4) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    calc _ ≤ 3*u*(2*u) := by gcongr <;> linarith
         _ ≤ u^4 := by nlinarith only [mul_le_mul_of_nonneg_right (show 6≤u^2 by nlinarith [sq_nonneg (u-2)]) (sq_nonneg u)]
  have q1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have log0 : 0≤Real.log (3*q*(T+1)) := Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_left (show 1≤T+1 by linarith) (show 0≤(q:ℝ) by positivity)])
  have log2 := logbd.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L (by decide : 2≠0)) (by norm_num : (0:ℝ)≤4))
  have rem : ‖∑ z∈S\R,f z‖≤16*D*Real.log u^2*(u/Real.sqrt T) := by
    apply (norm_sum_le ..).trans ((sum_le_sum sw).trans ?_)
    rw [←sum_mul]
    have W0 : 0≤W := by dsimp [W]; positivity
    refine (mul_le_mul_of_nonneg_right mass W0).trans ?_
    calc _ ≤ D*(2*T)*(4*Real.log u^2)*W := by
           gcongr <;> linarith
         _ = _ := by dsimp [W]; field_simp; ring
  have diff := sum_sdiff sub (f:=f)
  have gain := hs u hTu hu hv
  let P := (∑ n∈Icc 1 ⌊u⌋₊, (Λ n:ℂ)*χ (n:ZMod q))-(if χ=1 then (u:ℂ) else 0)
  rw [sub_sub_eq_add_sub,←sub_add_eq_add_sub]
  change ‖P + ∑ z∈R,f z‖ ≤ _ 
  have ga : ‖P+∑ z∈S,f z‖ ≤ C*Real.log u^2*(u/Real.sqrt T) := by simpa only [P,f,sub_sub_eq_add_sub,sub_add_eq_add_sub] using gain
  rw [show P+∑ z∈R,f z=(P+∑ z∈S,f z)-∑ z∈S\R,f z by rw [←diff]; abel]
  exact (norm_sub_le ..).trans ((add_le_add ga rem).trans_eq (by ring))
end GreenRamp

namespace GreenRamp
open Complex ArithmeticFunction GreenShort
theorem fixedZeroFormula {η B : ℝ} (hη : 0<η) (hη' : η ≤ 1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q:ℝ) ≤ T → ∀ u : ℝ, T^B≤u → u≤T^(2*B) →
      ‖(∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)) -
        ((if χ=1 then (u:ℂ) else 0) - ∑ z∈fixedZeros χ η T hη', normalTerm χ u (zeroMultiplier T) z)‖ ≤ u/T^(9/20:ℝ) := by
  obtain ⟨C,hC,H⟩ := trimmedZeroSum
  let A := C*(2*B)^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hlog := ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/20 by norm_num)).const_mul_left A).bound
    (c:=1) (by norm_num)
  filter_upwards [hlog,eventually_ge_atTop (5:ℝ)] with T hl hT
  intro q hq χ hqT
  have E := H η hη' q χ T hT hqT
  intro u hu hu'
  have hT0 : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have huT : T≤u := (by simpa using Real.rpow_le_rpow_of_exponent_le hT1 (show 1≤B by linarith) : T≤T^B).trans hu
  have hu0 : 0<u := hT0.trans_le huT
  have hlog1 : 1≤Real.log T := by rw [Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  have hbudget : A * Real.log T^2 ≤ T^(1/20:ℝ) := by
    simpa [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg hA,abs_of_nonneg (mul_nonneg hA (sq_nonneg (Real.log T))),abs_of_nonneg (Real.rpow_nonneg hT0.le _)] using hl
  have hL := Real.log_le_log hu0 hu'
  rw [Real.log_rpow hT0] at hL
  have hw : T^(B-1)≤u-u*step T := by
    rw [Real.rpow_sub hT0,Real.rpow_one]
    apply (div_le_div_of_nonneg_right hu hT0.le).trans
    apply (div_le_div_of_nonneg_left hu0.le (by norm_num : (0:ℝ)<2) (by linarith : 2≤T)).trans
    linarith only [mul_le_mul_of_nonneg_left (step_bounds T).2 hu0.le]
  have hv : T^3 ≤ (u-u*step T)^(9/64:ℝ) := by exact_mod_cast transfer_power hT1 hw (by norm_num : (0:ℝ)≤9/64) (by linarith : (3:ℝ)≤(B-1)*(9/64))
  have he : T^4 ≤ u^η := by exact_mod_cast transfer_power hT1 hu hη.le hBη
  have hu2 : T^3≤u-u*step T := by exact_mod_cast (Real.rpow_le_rpow_of_exponent_le hT1 (show 3≤B-1 by linarith)).trans hw
  apply (E u huT hu2 hv he).trans
  have hlog0 : 0≤Real.log u := Real.log_nonneg (by linarith)
  apply le_trans (b:=(A*Real.log T^2)*(u/Real.sqrt T))
  · calc _ ≤ C*((2*B*Real.log T)^2*(u/Real.sqrt T)) := by gcongr
         _ = _ := by dsimp [A]; ring
  apply (mul_le_mul_of_nonneg_right hbudget (show 0≤u/Real.sqrt T by positivity)).trans_eq
  rw [eq_div_iff (Real.rpow_pos_of_pos hT0 _).ne',div_eq_mul_inv]
  calc _ = (T^(1/20:ℝ)*T^(9/20:ℝ))*(u*(Real.sqrt T)⁻¹) := by ring
       _ = _ := by rw [←Real.rpow_add hT0,show (1/20:ℝ)+9/20=1/2 by norm_num,←Real.sqrt_eq_rpow]; field_simp
end GreenRamp

namespace GreenShort
open Complex ArithmeticFunction
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
noncomputable def primeSum (u : ℝ) : ℂ :=
  ∑ n∈(Icc 1 ⌊u⌋₊).filter Nat.Prime, (Real.log (n:ℝ):ℂ)*χ (n:ZMod q)
private theorem prime_power_error {u : ℝ} (hu : 1≤u) :
    ‖primeSum χ u - ∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)‖ ≤
      Chebyshev.psi u - Chebyshev.theta u := by
  classical
  have he : primeSum χ u = ∑ n∈(Icc 1 ⌊u⌋₊).filter Nat.Prime, ((Λ n:ℝ):ℂ)*χ (n:ZMod q) := by
    exact sum_congr rfl (fun n hn => by rw [vonMangoldt_apply_prime (mem_filter.mp hn).2])
  let S : ℂ := ∑ n∈Icc 1 ⌊u⌋₊, ((Λ n:ℝ):ℂ)*χ (n:ZMod q)
  have hΨ : ‖primeSum χ u-S‖ ≤ Chebyshev.psi u - Chebyshev.theta u := by
    rw [he,norm_sub_rev]
    dsimp [S]
    rw [←sum_filter_add_sum_filter_not (Icc 1 ⌊u⌋₊) Nat.Prime,add_sub_cancel_left]
    apply (norm_sum_le _ _).trans
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    have hI : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by ext n; simp; omega
    rw [hI]
    refine sum_le_sum fun n _ => ?_
    rw [norm_mul,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
  exact hΨ
private theorem prime_powers {B : ℝ} (hB : 100≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ), T^B≤u →
      ‖primeSum χ u-∑ n∈Icc 1 ⌊u⌋₊,((Λ n:ℝ):ℂ)*χ (n:ZMod q)‖ ≤ u/T := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (max D 2)] with T hT q _ χ u hu
  have hT2 := (le_max_right D 2).trans hT
  have hT0 : 0<T := by linarith
  have u1 : 1≤u := (Real.one_le_rpow (by linarith : 1≤T) (by linarith : 0≤B)).trans hu
  have u0 : 0≤u := by linarith
  have hh : T^2≤u^(1/2:ℝ) := by exact_mod_cast transfer_power (by linarith : 1≤T) hu (by norm_num : (0:ℝ)≤1/2) (by linarith : (2:ℝ)≤B*(1/2))
  rw [←Real.sqrt_eq_rpow] at hh
  apply ((prime_power_error χ u1).trans (hD u)).trans
  rw [le_div_iff₀ hT0]
  have fact : D*T≤Real.sqrt u := (by nlinarith only [mul_le_mul_of_nonneg_right ((le_max_left D 2).trans hT) hT0.le] : D*T≤T^2).trans hh
  nlinarith only [mul_le_mul_of_nonneg_right fact (Real.sqrt_nonneg u),Real.sq_sqrt u0]
private theorem zero_sum_primitive
    (η T u : ℝ) (hη : η≤1/8) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    (∑ z∈fixedZeros χ η T hη,GreenRamp.normalTerm χ u (GreenRamp.zeroMultiplier T) z)=
      ∑ z∈fixedZeros χ.primitiveCharacter η T hη,GreenRamp.normalTerm χ.primitiveCharacter u (GreenRamp.zeroMultiplier T) z := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hh {z:ℂ} (ha : 1-η ≤ z.re) (hb : z.re<1) :=
    GreenLevel.zero_order χ.conductor_dvd_level χ.primitiveCharacter (s:=z) (by linarith) (fun e=>by simp [e] at hb)
  apply sum_congr
  · ext z
    simp only [mem_fixedZeros]
    change (_ ∧ _ ∧ _ ∧ χ.LFunction z=0) ↔ (_ ∧ _ ∧ _ ∧ χ.primitiveCharacter.LFunction z=0)
    constructor
    · rintro ⟨ha,hb,ht,hz⟩
      have h := (hh ha hb).1; rw [changeLevel_primitiveCharacter] at h
      exact ⟨ha,hb,ht,h.mp hz⟩
    · rintro ⟨ha,hb,ht,hz⟩
      have h := (hh ha hb).1; rw [changeLevel_primitiveCharacter] at h
      exact ⟨ha,hb,ht,h.mpr hz⟩
  · intro z hz
    obtain ⟨ha,hb,_,_⟩ := mem_fixedZeros.mp hz
    have h := (hh ha hb).2; rw [changeLevel_primitiveCharacter] at h
    simp only [GreenRamp.normalTerm,h]
end
/-- For every character and every endpoint in the range, the initial prime sum is modeled by
the primitive character's zeros in the same closed rectangle at height T. -/
theorem prime_closed_model {η B : ℝ} (hη : 0<η) (hη' : η≤1/8) (hB : 100≤B) (hBη : 4≤B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      (q:ℝ)≤T → ∀ u : ℝ, T^B≤u → u≤T^(2*B) →
      ‖primeSum χ u - ((if χ=1 then (u:ℂ) else 0) -
        ∑ z∈fixedZeros χ.primitiveCharacter η T hη', GreenRamp.normalTerm χ.primitiveCharacter u (GreenRamp.zeroMultiplier T) z)‖ ≤
        3*(u/T^(9/20:ℝ)) := by
  filter_upwards [GreenRamp.fixedZeroFormula hη hη' hB hBη,prime_powers hB,eventually_ge_atTop (1:ℝ)] with T H HP hT
  intro q _ χ hq u hu hb
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [←zero_sum_primitive χ]
  have h := H q χ hq u hu hb
  have h0 : 0≤u := (Real.rpow_nonneg (by linarith : 0≤T) B).trans hu
  have h1 : T^(9/20:ℝ)≤T := by simpa using Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (9/20:ℝ)≤1)
  have he := (HP q χ u hu).trans (div_le_div_of_nonneg_left h0 (Real.rpow_pos_of_pos (by linarith) _) h1)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he h).trans
    (by linarith [div_nonneg h0 (Real.rpow_nonneg (by linarith : 0≤T) (9/20:ℝ))]))
end GreenShort

namespace GreenPrefixTransfer
open intervalIntegral
def partialSum (w : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, w n
theorem weighted (w : ℕ → ℂ) {a b E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (F P g : ℝ → ℂ)
    (hF : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x)
    (hP : ∀ x ∈ Set.Icc a b, HasDerivAt P (g x) x)
    (hd : ContinuousOn (deriv F) (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hE : ∀ x ∈ Set.Icc a b, ‖partialSum w x-P x‖ ≤ E) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * w n) - ∫ x in a..b, F x*g x‖ ≤
      E * (‖F a‖ + ‖F b‖ + ∫ x in a..b, ‖deriv F x‖) := by
  have hFc : ContinuousOn F (Set.Icc a b) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P (Set.Icc a b) := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hdi : IntegrableOn (deriv F) (Set.Icc a b) volume := hd.integrableOn_Icc
  have disc := sum_mul_eq_sub_sub_integral_mul w ha hab hF hdi
  rw [← intervalIntegral.integral_of_le hab] at disc
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n*w n) =
    F b*partialSum w b-F a*partialSum w a-∫ x in a..b, deriv F x*partialSum w x at disc
  have cont := integral_deriv_mul_eq_sub_of_hasDerivAt (u:=F) (v:=P)
    (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab])
    (fun x hx => (hF _ (by rw [min_eq_left hab,max_eq_right hab] at hx; exact Set.Ioo_subset_Icc_self hx)).hasDerivAt)
    (fun x hx => hP _ (by rw [min_eq_left hab,max_eq_right hab] at hx; exact Set.Ioo_subset_Icc_self hx))
    (hd.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab)
  have i1 : IntervalIntegrable (fun x => deriv F x*P x) volume a b := (hd.mul hPc).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => F x*g x) volume a b := (hFc.mul hg).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add i1 i2] at cont
  have i3 : IntervalIntegrable (fun x => deriv F x*partialSum w x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_mul_sum_Icc w ha hdi)
  let d := fun x => partialSum w x - P x
  have Id : IntervalIntegrable (fun x => deriv F x*d x) volume a b := by
    simpa [d,mul_sub] using i3.sub i1
  have deq : (∫ x in a..b, deriv F x*d x) = (∫ x in a..b, deriv F x*partialSum w x) -
      ∫ x in a..b, deriv F x*P x := by simp only [d,mul_sub,intervalIntegral.integral_sub i3 i1]
  have Eq : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n*w n) - (∫ x in a..b, F x*g x) =
      F b*d b - F a*d a - ∫ x in a..b, deriv F x*d x := by
    rw [deq,disc]; dsimp [d]; linear_combination -cont
  have hInt : ‖∫ x in a..b, deriv F x*d x‖ ≤ (∫ x in a..b, ‖deriv F x‖)*E := by
    apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
    rw [← intervalIntegral.integral_mul_const]
    apply integral_mono_on hab Id.norm ((hd.intervalIntegrable_of_Icc hab).norm.mul_const E)
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hE x hx) (norm_nonneg _)
  rw [Eq]
  calc
    _ ≤ (‖F b*d b‖ + ‖F a*d a‖) + ‖∫ x in a..b, deriv F x*d x‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ (‖F b‖*E+‖F a‖*E) + (∫ x in a..b, ‖deriv F x‖)*E := by
      simp only [norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hE _ (Set.right_mem_Icc.mpr hab)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hE _ (Set.left_mem_Icc.mpr hab)) (norm_nonneg _))) hInt
    _ = _ := by ring
end GreenPrefixTransfer

namespace GreenShort
open Complex GlobalTheory.Lin
def primeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log (n:ℝ):ℂ)*χ (n:ZMod q) else 0
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
private theorem partialSum_prime (x : ℝ) :
    GreenPrefixTransfer.partialSum (primeCoeff χ) x = primeSum χ x := by
  unfold GreenPrefixTransfer.partialSum primeCoeff primeSum
  rw [← sum_filter]
  congr 1
def zeroSlope (T x : ℝ) (z : ℂ) : ℂ :=
  ((ord χ z:ℂ)*GreenRamp.zeroMultiplier T z) * (x:ℂ)^(z-1)
private theorem zeroTerm_deriv
    (T : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun y => GreenRamp.normalTerm χ y (GreenRamp.zeroMultiplier T) z) (zeroSlope χ T x z) x := by
  have h := (hasDerivAt_ofReal_cpow_const hx.ne' hz).div_const z
  simpa [GreenRamp.normalTerm,zeroSlope,mul_div_cancel_left₀ _ hz] using h.const_mul ((ord χ z:ℂ)*GreenRamp.zeroMultiplier T z)
def zeroProfile (η T : ℝ)
    (hη : η≤1/8) (x : ℝ) : ℂ :=
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  (if χ=1 then 1 else 0) - ∑ z ∈ fixedZeros χ.primitiveCharacter η T hη,
    zeroSlope χ.primitiveCharacter T x z
end
theorem prime_weighted_model {η B : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (hB : 100 ≤ B) (hBη : 4 ≤ B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ)≤T →
    ∀ (a b : ℝ), T^B≤a → a≤b → b≤T^(2*B) → ∀ (F : ℝ → ℂ),
    (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x) → ContinuousOn (deriv F) (Set.Icc a b) →
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * primeCoeff χ n) -
      ∫ x in a..b, F x * zeroProfile χ η T hη' x‖ ≤
      3*(b/T^(9/20:ℝ)) * (‖F a‖ + ‖F b‖ + ∫ x in a..b, ‖deriv F x‖) := by
  filter_upwards [prime_closed_model hη hη' hB hBη, eventually_gt_atTop (1:ℝ)] with T H hT
  intro q _ χ hq a b ha hab hb F hF hdF
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  let Z := fixedZeros ψ η T hη'
  let P := fun x : ℝ => (if χ=1 then (x:ℂ) else 0) - ∑ z ∈ Z, GreenRamp.normalTerm ψ x (GreenRamp.zeroMultiplier T) z
  have hx {x : ℝ} (h : x ∈ Set.Icc a b) : 0 < x :=
    (Real.rpow_pos_of_pos (by linarith : 0<T) B).trans_le (ha.trans h.1)
  have hz (z : ℂ) (h : z ∈ Z) : z ≠ 0 := by
    have hh := (mem_fixedZeros.mp h).1
    rintro rfl; norm_num at hh; linarith
  apply GreenPrefixTransfer.weighted (primeCoeff χ) (hx (Set.left_mem_Icc.mpr hab)).le hab F P
    (zeroProfile χ η T hη') hF _ hdF
  · apply ContinuousOn.sub
    · exact continuousOn_const
    · apply continuousOn_finsetSum
      intro z _
      apply continuousOn_const.mul
      intro y hy
      exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (hx hy))).comp
        continuous_ofReal.continuousAt).continuousWithinAt
  · intro x h
    rw [partialSum_prime]
    exact (H q χ hq x (ha.trans h.1) (h.2.trans hb)).trans (by gcongr; exact h.2)
  · intro x h
    have hmain : HasDerivAt (fun y : ℝ => if χ=1 then (y:ℂ) else 0) (if χ=1 then 1 else 0) x := by
      by_cases hh : χ=1
      · simpa [hh] using (hasDerivAt_id x).ofReal_comp
      · simpa only [if_neg hh] using (hasDerivAt_const x (0:ℂ))
    exact hmain.sub (HasDerivAt.fun_sum (fun z h' => zeroTerm_deriv ψ T (hx h) (hz z h')))
end GreenShort

namespace GreenPeriodicTransfer

variable {m : ℕ} [NeZero m]
section
variable (f : (ZMod m)ˣ → ℂ)
def coefficient (χ : DirichletCharacter ℂ m) :=
  (∑ u, f u * χ ((u:ZMod m)⁻¹)) / (m.totient:ℂ)
theorem expansion (v : (ZMod m)ˣ) :
    ∑ χ : DirichletCharacter ℂ m, coefficient f χ * χ v = f v := by
  have hφ : (m.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [coefficient, div_mul_eq_mul_div, ← sum_div]
  rw [div_eq_iff hφ]
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  simp only [sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj, mul_ite, mul_zero]
  simp
theorem coefficient_bound {C : ℝ} (h : ∀ u, ‖f u‖≤C)
    (χ : DirichletCharacter ℂ m) : ‖coefficient f χ‖ ≤ C := by
  rw [coefficient,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m))]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : (ZMod m)ˣ, C := sum_le_sum fun u _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (h u)
    _ = _ := by simp [ZMod.card_units_eq_totient,mul_comm]
end
end GreenPeriodicTransfer

section
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
namespace GreenShort
def charLabel {m : ℕ} (χ : DirichletCharacter ℂ m) (z : ℂ) : ZeroLabel :=
  ⟨χ.conductor, ⟨χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩, z⟩
def liftTo (M : ℕ) (a : ZeroLabel) : DirichletCharacter ℂ M :=
  if h : a.1∣M then lifted a h else 1
theorem mem_charLabel {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (z : ℂ)
    {η T : ℝ} (hη : η≤1/8) (hm : (m:ℝ)≤T) :
    charLabel χ z ∈ zeroLabels T (1-η) T (by linarith) ↔
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       z∈fixedZeros χ.primitiveCharacter η T hη) := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq : χ.conductor∈Icc 1 ⌊T⌋₊ := mem_Icc.mpr ⟨NeZero.one_le,Nat.le_floor
    ((show (χ.conductor:ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd (NeZero.pos m) χ.conductor_dvd_level).trans hm)⟩
  simp only [charLabel,zeroLabels,mem_sigma,mem_univ,true_and,hq]
  change z∈(if h:χ.conductor=0 then ∅ else _) ↔ _
  rw [dif_neg χ.conductor_ne_zero]
  rfl
theorem lift_charLabel {m M : ℕ} (hm : m∣M) (χ : DirichletCharacter ℂ m) (z : ℂ) :
    liftTo M (charLabel χ z) = changeLevel hm χ := by
  change (if h:χ.conductor∣M then changeLevel h χ.primitiveCharacter else 1)=_
  rw [dif_pos (χ.conductor_dvd_level.trans hm),changeLevel_trans _ χ.conductor_dvd_level hm,changeLevel_primitiveCharacter]
theorem lift_eq_iff_label {m M : ℕ} [NeZero M] (hm : m∣M)
    (χ : DirichletCharacter ℂ m) (a : ZeroLabel) (ha : a.1∣M) :
    changeLevel hm χ = liftTo M a ↔ a=charLabel χ a.2.2 := by
  rcases a with ⟨q,φ,z⟩
  change q∣M at ha
  simp only [liftTo,dif_pos ha,lifted]
  constructor
  · intro h
    have hc := congrArg conductor h
    simp only [conductor_changeLevel] at hc
    have hφ : φ.val.conductor=q := φ.property
    have hq : q=χ.conductor := hφ.symm.trans hc.symm
    subst q
    have he : φ.val=χ.primitiveCharacter := by
      apply changeLevel_injective ha
      rw [changeLevel_trans χ.primitiveCharacter χ.conductor_dvd_level hm,changeLevel_primitiveCharacter] at *
      exact h.symm
    obtain ⟨φ,hφ⟩ := φ
    cases he
    rfl
  · intro h
    have e := congrArg (liftTo M) h
    rw [lift_charLabel hm] at e
    simpa only [liftTo, dif_pos ha,lifted] using e.symm
end GreenShort
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
open scoped Classical
namespace GreenShort
theorem unit_ortho {M : ℕ} [NeZero M] (χ ψ : DirichletCharacter ℂ M) :
    (∑ u : (ZMod M)ˣ, χ u * ψ ((u:ZMod M)⁻¹))/(M.totient:ℂ) = if χ=ψ then 1 else 0 := by
  classical
  have hφ : (M.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have h := gauss_units (χ*ψ⁻¹) (1 : AddChar (ZMod M) ℂ)
  simp [MulChar.mul_apply,MulChar.inv_apply] at h
  simp [ZMod.inv_coe_unit]
  rw [← h]
  by_cases he : χ=ψ
  · subst ψ
    simp [gaussSum_one_one,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,hφ]
  · rw [gaussSum_one_right (mt mul_inv_eq_one.mp he),zero_div,if_neg he]
section
variable {M m : ℕ} [NeZero M] [NeZero m]
section
variable (hm : m∣M) (χ : DirichletCharacter ℂ m) {η T : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
include hm χ η T hη hmT hd
private theorem filter_roots :
    ((zeroLabels T (1-η) T (by linarith)).filter fun a => changeLevel hm χ=liftTo M a) =
      (have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (fixedZeros χ.primitiveCharacter η T hη).image (charLabel χ)) := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  ext a
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨ha,he⟩
    have h := (lift_eq_iff_label hm χ a (hd a ha)).mp he
    exact ⟨a.2.2,(mem_charLabel χ _ hη hmT).mp (h ▸ ha),h.symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(mem_charLabel χ _ hη hmT).mpr hz,(lift_charLabel hm χ z).symm⟩
theorem profile_fibre (x : ℝ) :
    zeroProfile χ η T hη x = (if χ=1 then 1 else 0) -
      ∑ a∈zeroLabels T (1-η) T (by linarith), if changeLevel hm χ=liftTo M a then
        rootWeight T a*(x:ℂ)^(a.2.2-1) else 0 := by
  classical
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  dsimp only [zeroProfile]
  apply congrArg (fun y : ℂ => (if χ=1 then 1 else 0)-y)
  rw [←sum_filter,filter_roots hm χ hη hmT hd,sum_image]
  · apply sum_congr rfl
    intro z _
    simp [zeroSlope,rootWeight,charLabel,GreenFamilyDetector.multiplicity,χ.conductor_ne_zero]
  · intro a _ b _ h; exact congrArg (fun c : ZeroLabel => c.2.2) h
end
end
end GreenShort
open Complex GlobalTheory.Lin GreenFamilyDetector GreenProjectedInverse
open scoped Classical
namespace GreenShort
section
variable {M : ℕ} [NeZero M]
private def unitMean (f : (ZMod M)ˣ → ℂ) : ℂ :=
  (∑ u, f u)/(M.totient:ℂ)
private theorem unitMean_sub (f g : (ZMod M)ˣ → ℂ) :
    unitMean (fun u => f u-g u) = unitMean f-unitMean g := by
  unfold unitMean
  rw [sum_sub_distrib,sub_div]
private theorem mean_distribute {α : Type*} (s : Finset α)
    (c : α → ℂ) (f : α → (ZMod M)ˣ → ℂ) :
    unitMean (fun u => ∑ a∈s,c a*f a u) = ∑ a∈s, c a*unitMean (f a) := by
  unfold unitMean
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro a _
  rw [←mul_sum,mul_div_assoc]
end
section
variable {M m : ℕ} [NeZero M] [NeZero m] (hm : m∣M)
include M m hm
theorem haar_profile
    (χ : DirichletCharacter ℂ m) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
    (hr : ∀ a∈zeroLabels T (1-η) T (by linarith), realPart a≤1) {x : ℝ} (hx : 0<x) :
    (∑ u : (ZMod M)ˣ, (changeLevel hm χ) u * (1+eval (Atom.value x u)
      (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ) =
      zeroProfile χ η T hη x := by
  let S := zeroLabels T (1-η) T (show 0<1-η by linarith)
  let A := changeLevel hm χ
  let c := fun (a : ZeroLabel) => rootWeight T a*(x:ℂ)^(a.2.2-1)
  let W := rootSeries T hX S hd hr
  have hroot (u : (ZMod M)ˣ) : eval (Atom.value x u) W =
      -(∑ a∈S, c a * liftTo M a ((u:ZMod M)⁻¹)) := by
    rw [rootSeries_value T hX S hd hr hx,←sum_attach S (fun a => c a * liftTo M a ((u:ZMod M)⁻¹)),←sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    simp only [c,liftTo,dif_pos (hd a a.property)]
    ring
  have ho := unit_ortho A 1
  simp only [MulChar.one_apply (Units.isUnit _), ZMod.inv_coe_unit, mul_one] at ho
  change unitMean (fun u : (ZMod M)ˣ => A u*(1+eval (Atom.value x u) W)) = _
  simp_rw [hroot,←sub_eq_add_neg,mul_sub,mul_one,mul_sum,mul_left_comm (A _)]
  rw [unitMean_sub,mean_distribute,profile_fibre hm χ hη hmT hd]
  unfold unitMean
  simp_rw [unit_ortho]
  simpa [A,c,S, mul_ite] using congrArg (fun t : ℂ => t - ∑ a ∈ S,
    if A=liftTo M a then c a else 0) ho
theorem haar_zeroProfile
    (f : (ZMod m)ˣ → ℂ) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ a∈zeroLabels T (1-η) T (by linarith), a.1∣M)
    (hr : ∀ a∈zeroLabels T (1-η) T (by linarith), realPart a≤1) {x : ℝ} (hx : 0<x) :
    ∑ χ : DirichletCharacter ℂ m, GreenPeriodicTransfer.coefficient f χ * zeroProfile χ η T hη x =
      (∑ u : (ZMod M)ˣ, f (ZMod.unitsMap hm u) * (1+eval (Atom.value x u)
        (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ) := by
  let S := zeroLabels T (1-η) T (show 0<1-η by linarith)
  let W := rootSeries T hX S hd hr
  let c := GreenPeriodicTransfer.coefficient f
  let g := fun (χ : DirichletCharacter ℂ m) (u : (ZMod M)ˣ) => changeLevel hm χ u*(1+eval (Atom.value x u) W)
  have e (χ : DirichletCharacter ℂ m) : unitMean (g χ)=zeroProfile χ η T hη x := haar_profile hm χ hη hmT hX hd hr hx
  simp_rw [←e]
  rw [←mean_distribute univ c g]
  unfold unitMean
  congr 1; apply sum_congr rfl
  intro u _
  dsimp only [g]
  simp_rw [←mul_assoc]
  rw [←sum_mul]
  congr 1
  convert GreenPeriodicTransfer.expansion f (ZMod.unitsMap hm u) using 2 with χ
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
end
end GreenShort
end

namespace GreenMellin
open Complex Set intervalIntegral
def test (A : ℝ → ℝ) (t u x : ℝ) := (A x:ℂ)*oscillation t u x
theorem test_control {X a b p : ℝ} (hX : 0<X) (ha : X≤a) (hab : a≤b)
    (hp : 0≤p) (t u : ℝ) :
    let F := test (amplitude p X) t u
    (∀ x ∈ Icc a b, DifferentiableAt ℝ F x) ∧ ContinuousOn (deriv F) (Icc a b) ∧
    ‖F a‖+‖F b‖+(∫ x in a..b, ‖deriv F x‖) ≤ 3+(b/X)*|t|+b*|u| := by
  let A := amplitude p X
  let f := oscillation t u
  let F := test A t u
  let D := |t|/X+|u|
  have hpos {x : ℝ} (hx : x∈Icc a b) := hX.trans_le (ha.trans hx.1)
  have hA {x : ℝ} (hx : x∈Icc a b) := amp_bounds hp hX (ha.trans hx.1)
  have hf (x : ℝ) (hx : 0<x) := (amp_deriv p X hx).ofReal_comp.mul (oscillation_hasDerivAt t u hx)
  have hcd : ContDiffOn ℝ 1 F (Set.Ioi 0) := by
    have hlog : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) := Real.contDiffOn_log.mono (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ by intro x hx; exact hx.ne')
    have : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := ofRealCLM.contDiff
    change ContDiffOn ℝ 1 (fun x : ℝ => (Real.exp (p*(Real.log X-Real.log x)):ℂ)*Complex.exp ((t*Real.log x+u*x:ℝ)*I)) (Set.Ioi 0)
    fun_prop
  have hF : ContinuousOn (deriv F) (Icc a b) := (hcd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono
    fun _ hx => hpos hx
  refine ⟨fun x hx => (hf x (hpos hx)).differentiableAt,hF,?_⟩
  have hnorm (x : ℝ) : ‖F x‖=A x := by simp [F,A,test,amplitude,oscillation,norm_exp,abs_of_pos (Real.exp_pos _)]
  have Dpos : 0≤D := by dsimp [D]; positivity
  let g := fun x => x*D-A x
  have hg (x : ℝ) (hx : 0<x) := ((hasDerivAt_id x).mul_const D).sub (amp_deriv p X hx)
  have hI : (∫ x in a..b, ‖deriv F x‖) ≤ g b-g a := by
    apply integral_le_sub_of_hasDeriv_right_of_le hab
      (fun x hx => (hg x (hpos hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (hpos ⟨hx.1.le,hx.2.le⟩)).hasDerivWithinAt) (hF.norm.integrableOn_Icc)
    intro x hx
    have hh : x∈Icc a b := ⟨hx.1.le,hx.2.le⟩
    have x0 := hpos hh
    have hn : ‖f x‖=1 := by simp [f,oscillation,norm_exp]
    rw [show deriv F x = _ from (hf x x0).deriv]
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs,norm_I,
      show ‖oscillation t u x‖=1 from hn,one_mul,mul_one,abs_neg,
      abs_of_nonneg (hA hh).1,abs_of_nonneg (mul_nonneg (div_nonneg hp x0.le) (hA hh).1)]
    have hfreq : |t/x+u|≤D := (abs_add_le ..).trans (by
      dsimp [D]; rw [abs_div,abs_of_pos x0]; gcongr; exact ha.trans hh.1)
    linarith only [mul_le_of_le_one_left (abs_nonneg (t/x+u)) (hA hh).2,hfreq]
  change _ ≤ _ at hI
  dsimp only [g] at hI
  change ‖F a‖+‖F b‖+_ ≤ _
  rw [hnorm,hnorm]
  have he : b*D = (b/X)*|t|+b*|u| := by dsimp [D]; ring
  have hA0 := hX.trans_le ha
  nlinarith only [hI,(hA (left_mem_Icc.mpr hab)).2,mul_nonneg hA0.le Dpos,he]
end GreenMellin

namespace GreenShort
open Complex GreenPeriodicTransfer GreenMellin
def unitValue {q : ℕ} (H : (ZMod q)ˣ → ℂ) (n : ℕ) : ℂ :=
  if hn : n.Coprime q then H (ZMod.unitOfCoprime n hn) else 0
theorem unitValue_expansion {q : ℕ} [NeZero q] (H : (ZMod q)ˣ → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, coefficient H χ * χ (n:ZMod q) = unitValue H n := by
  by_cases hn : n.Coprime q
  · rw [unitValue,dif_pos hn]
    simpa only [ZMod.coe_unitOfCoprime] using expansion H (ZMod.unitOfCoprime n hn)
  · have ha : ¬ IsUnit (n:ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
    simp [unitValue,hn, fun χ : DirichletCharacter ℂ q => MulChar.map_nonunit χ ha]
theorem periodic_prime_model {η B : ℝ} (hη : 0 < η) (hη' : η ≤ 1/8)
    (hB : 100 ≤ B) (hBη : 4 ≤ B*η) :
    ∀ᶠ T : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ)≤T → ∀ (a b : ℝ), T^B≤a → a≤b →
    b≤T^(2*B) → ∀ (F : ℝ → ℂ), (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ F x) →
    ContinuousOn (deriv F) (Set.Icc a b) → ∀ (H : (ZMod q)ˣ → ℂ) (C : ℝ), 0≤C → (∀ x, ‖H x‖≤C) →
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, F n * (if n.Prime then (Real.log (n:ℝ):ℂ) * unitValue H n else 0)) -
      ∑ χ : DirichletCharacter ℂ q, coefficient H χ * ∫ x in a..b, F x*zeroProfile χ η T hη' x‖ ≤
      C * (q.totient * (3*(b/T^(9/20:ℝ))*(‖F a‖+‖F b‖+∫ x in a..b, ‖deriv F x‖))) := by
  filter_upwards [prime_weighted_model hη hη' hB hBη] with T hT
  intro q _ hq a b ha hab hb F hF hd H C hC hH
  let E := 3*(b/T^(9/20:ℝ))*(‖F a‖+‖F b‖+∫ x in a..b, ‖deriv F x‖)
  have he (n : ℕ) :
      F n * (if n.Prime then (Real.log (n:ℝ):ℂ) * unitValue H n else 0) =
      ∑ χ : DirichletCharacter ℂ q, coefficient H χ * (F n*primeCoeff χ n) := by
    by_cases hn : n.Prime
    · simp only [if_pos hn,primeCoeff,← unitValue_expansion,mul_sum]
      apply sum_congr rfl; intro χ _; ring
    · simp [hn,primeCoeff]
  simp_rw [he]
  rw [sum_comm,← sum_sub_distrib]
  simp_rw [← mul_sum, ← mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : DirichletCharacter ℂ q, C*E := sum_le_sum fun χ _ => by
      rw [norm_mul]
      exact mul_le_mul (coefficient_bound H hH χ) (hT q χ hq a b ha hab hb F hF hd) (norm_nonneg _) hC
    _ = _ := by simp [E,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity,mul_left_comm]
end GreenShort

namespace GreenShort
open Complex GreenProjectedInverse GreenFamilyDetector
open scoped Classical
theorem sum_weighted_integral {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a≤b)
    (c : ι → ℂ) (g : ι → ℝ → ℂ) (hg : ∀ i, ContinuousOn (g i) (Set.Icc a b)) :
    (∑ i, c i*∫ x in a..b, g i x) = ∫ x in a..b, ∑ i, c i*g i x := by
  simp_rw [←intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_finsetSum fun i _ =>
    ((continuousOn_const.mul (hg i)).intervalIntegrable_of_Icc hab)).symm
theorem integral_haar_zeroProfile {M m : ℕ} [NeZero M] [NeZero m] (hm : m∣M)
    (H : (ZMod m)ˣ → ℂ) {η T X : ℝ} (hη : η≤1/8) (hmT : (m:ℝ)≤T) (hX : 1<X)
    (hd : ∀ z∈zeroLabels T (1-η) T (by linarith), z.1∣M)
    (hr : ∀ z∈zeroLabels T (1-η) T (by linarith), realPart z≤1)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (F : ℝ → ℂ) (hF : ContinuousOn F (Set.Icc a b)) :
    (∑ χ : DirichletCharacter ℂ m, GreenPeriodicTransfer.coefficient H χ * ∫ x in a..b, F x*zeroProfile χ η T hη x) =
      ∫ x in a..b, F x*((∑ u : (ZMod M)ˣ, H (ZMod.unitsMap hm u)*(1+eval (Atom.value x u)
        (rootSeries T hX (zeroLabels T (1-η) T (by linarith)) hd hr)))/(M.totient:ℂ)) := by
  rw [sum_weighted_integral hab (GreenPeriodicTransfer.coefficient H)
    (fun χ x => F x*zeroProfile χ η T hη x)]
  · apply intervalIntegral.integral_congr; intro x hx
    rw [Set.uIcc_of_le hab] at hx
    dsimp only
    rw [←haar_zeroProfile hm H hη hmT hX hd hr (ha.trans_le hx.1),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro χ
    apply hF.mul
    apply continuousOn_const.sub
    apply continuousOn_finsetSum
    intro z _
    apply continuousOn_const.mul
    intro x hx
    exact ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (ha.trans_le hx.1))).comp
      continuous_ofReal.continuousAt).continuousWithinAt
end GreenShort

namespace GreenMinor
open Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
private def residueWeight {q : ℕ} (M : ℝ) (v : ZMod q) : ℝ :=
  (if v=0 then M else 0) + 2*q*((v.val:ℝ)⁻¹+((-v).val:ℝ)⁻¹)
section
variable {q : ℕ} [NeZero q]
private theorem residue_one (M : ℝ) (hm : 0<M) (t : ℤ) (x : ℝ)
    (hc : |x-(t:ℝ)/q| *M ≤ 1) : G M x ≤ residueWeight M (t:ZMod q) := by
  have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let z := t - q*round x
  have hmod : (z:ZMod q) = t := by simp [z]
  by_cases hzero : (t:ZMod q)=0
  · simpa [residueWeight,hzero] using G_le M x
  let g := G M x
  have hg : 0≤g := G_nonneg hm.le _
  have hdx : g*dist0 x ≤ 1/2 := by
    by_cases h : dist0 x=0
    · simp [h]
    have hd := lt_of_le_of_ne (dist0_nonneg x) (Ne.symm h)
    have hh : G M x*(2*dist0 x) ≤ 1 := (le_div_iff₀ (by positivity : 0<2*dist0 x)).mp
      (G_le_inv (Y:=M) (lt_of_le_of_ne (dist0_nonneg _) (Ne.symm h)))
    dsimp [g]; linarith
  have ha : |(z:ℝ)| ≤ q*(dist0 x + |x-(t:ℝ)/q|) := by
    have he : (z:ℝ) = (q:ℝ)*((x-round x) + ((t:ℝ)/q-x)) := by
      dsimp [z]; push_cast; field_simp; ring
    rw [he,abs_mul,abs_of_pos hq,dist0,abs_sub_comm x ((t:ℝ)/q)]
    gcongr; exact abs_add_le _ _
  have bound : g*|(z:ℝ)| ≤ 2*q := by
    have he := mul_le_mul_of_nonneg_left ha hg
    have hu := (mul_le_mul_of_nonneg_left (G_le M x) (abs_nonneg (x-(t:ℝ)/q))).trans hc
    change |x-(t:ℝ)/q| *g ≤ 1 at hu
    nlinarith only [he,mul_le_mul_of_nonneg_left hdx hq.le,mul_le_mul_of_nonneg_left hu hq.le,hq]
  let v : ZMod q := t
  have hp : 0<(v.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero v).mp hzero)
  have hn : 0<((-v).val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (-v)).mp (neg_ne_zero.mpr hzero))
  have hmin : min (v.val:ℝ) ((-v).val:ℝ) ≤ |(z:ℝ)| := by
    have h := ZMod.natAbs_min_of_le_div_two q v.valMinAbs z (v.coe_valMinAbs.trans hmod.symm) v.natAbs_valMinAbs_le
    rw [←Nat.cast_min,ZMod.neg_val,if_neg hzero,←ZMod.valMinAbs_natAbs_eq_min]
    exact (Nat.cast_le (α:=ℝ) |>.mpr h).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  have h := (le_div_iff₀ (lt_min hp hn)).mpr ((mul_le_mul_of_nonneg_left hmin hg).trans bound)
  rw [residueWeight,if_neg hzero,zero_add]
  apply h.trans
  rw [div_eq_mul_inv]
  gcongr
  rcases le_total (v.val:ℝ) ((-v).val:ℝ) with h|h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
private theorem harmonic_residues :
    (∑ v : ZMod q, (v.val:ℝ)⁻¹) ≤ 1+log q := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ v : Fin (n+1), ((v:ℕ):ℝ)⁻¹) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)⁻¹),sum_range_succ']
    simp only [Nat.cast_zero,inv_zero,add_zero]
    have H := harmonic_le_one_add_log n
    rw [harmonic] at H
    push_cast at H ⊢
    have hl : log (n:ℝ) ≤ log ((n:ℝ)+1) := by simpa using log_le_of_le (Nat.le_succ n)
    linarith only [H,hl]
private theorem sum_residueWeight (M : ℝ) :
    ∑ v : ZMod q, residueWeight M v ≤ M+4*q*(1+log q) := by
  simp only [residueWeight,sum_add_distrib,←mul_sum]
  have H := Equiv.sum_comp (Equiv.neg (ZMod q)) (fun v : ZMod q => (v.val:ℝ)⁻¹)
  change (∑ x : ZMod q, ((-x).val:ℝ)⁻¹) = _ at H
  rw [H]
  simp only [sum_ite_eq',mem_univ,if_true]
  nlinarith [mul_le_mul_of_nonneg_left (harmonic_residues (q:=q)) (Nat.cast_nonneg (α:=ℝ) q)]
end
private theorem count_residues {q K : ℕ} [NeZero q] (a : ZMod q) (hu : IsUnit a) (j : ℕ)
    (f : ZMod q → ℝ) (hf : ∀ v, 0≤f v) :
    (∑ k ∈ Icc 1 K, f (a*((j:ZMod q)-k))) ≤ ((K:ℝ)/q+1) * ∑ v, f v := by
  let g (k : ℕ) := (k/q, a*((j:ZMod q)-k))
  have inj : Set.InjOn g (Icc 1 K : Finset ℕ) := by
    intro x _ y _ h
    have h1 : x/q=y/q := congrArg Prod.fst h
    have h2 := hu.mul_left_cancel (show a*((j:ZMod q)-x)=a*((j:ZMod q)-y) from congrArg Prod.snd h)
    have he : (x:ZMod q)=(y:ZMod q) := sub_right_inj.mp h2
    have hm := (ZMod.natCast_eq_natCast_iff x y q).mp he
    simpa [Nat.mod_add_div] using congrArg₂ (·+·) hm (congrArg (q*·) h1)
  have sub : (Icc 1 K).image g ⊆ range (K/q+1) ×ˢ (univ : Finset (ZMod q)) := by
    rintro v hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hk).2)),mem_univ _⟩
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ × ZMod q => f v.2) sub (fun v _ _ => hf _)
  rw [sum_image inj, sum_product] at h
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_div_le (α:=ℝ)) 1) (sum_nonneg fun i _ => hf i))
/-- A geometric-sum row on a hyperbolic block, uniformly up to its product cutoff. -/
theorem rational_row {q N M K : ℕ} (hq : 0<q) (hM : 0<M) (hMK : M*K≤N)
    {a : ℤ} (ha : IsCoprime a (q:ℤ)) {α : ℝ} (he : |α-(a:ℝ)/q| * N ≤ 1)
    {j : ℕ} (hj : j≤K) :
    ∑ k ∈ Icc 1 K, G M (α*((j:ℝ)-k)) ≤ ((K:ℝ)/q+1)*(M+4*q*(1+log q)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hm : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have hu : IsUnit (a:ZMod q) := by
    have h := ha.map (Int.castRingHom (ZMod q))
    exact isCoprime_zero_right.mp (by simpa using h)
  have bound (k : ℕ) (hk : k ∈ Icc 1 K) :
      G M (α*((j:ℝ)-k)) ≤ residueWeight (q:=q) M ((a:ZMod q)*((j:ZMod q)-(k:ZMod q))) := by
    let t : ℤ := a*((j:ℤ)-k)
    have ha' : |(j:ℝ)-k| ≤ K := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k,
        (Nat.cast_le (α:=ℝ)).mpr hj,(Nat.cast_le (α:=ℝ)).mpr (mem_Icc.mp hk).2]
    have hprod : |(j:ℝ)-k| * M ≤ N := by
      exact (mul_le_mul_of_nonneg_right ha' hm.le).trans (by exact_mod_cast (Nat.mul_comm K M).le.trans hMK)
    have heq : α*((j:ℝ)-k)-(t:ℝ)/q=(α-(a:ℝ)/q)*((j:ℝ)-k) := by dsimp [t]; push_cast; ring
    have := residue_one M hm t (α*((j:ℝ)-k)) (by
      rw [heq,abs_mul,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans he)
    simpa only [t,Int.cast_mul,Int.cast_sub,Int.cast_natCast] using this
  apply (sum_le_sum bound).trans
  have hf (v : ZMod q) : 0 ≤ residueWeight M v := by unfold residueWeight; split_ifs <;> positivity
  exact (count_residues _ hu j _ hf).trans (mul_le_mul_of_nonneg_left (sum_residueWeight M) (by positivity))
end GreenMinor

namespace GreenMinor
open Matrix Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
open scoped Matrix.Norms.L2Operator
theorem gram_block (A b : ℕ → ℝ) (N M : ℕ) (α : ℝ) {W : ℝ} (hW₀ : 0 ≤ W)
    (hW : ∀ j ∈ Icc 1 (N/M), ∑ k ∈ Icc 1 (N/M), G M (α*((j:ℝ)-k)) ≤ W) :
    ‖∑ m ∈ Ioc M (M+M), ∑ k ∈ Icc 1 (N/m), ((A m*b k:ℝ):ℂ)*e ((m*k:ℕ)*α)‖^2 ≤
      (∑ m ∈ Ioc M (M+M), A m^2)*(∑ k ∈ Icc 1 (N/M), b k^2)*W := by
  let D := Ioc M (M+M)
  let K := Icc 1 (N/M)
  let H (m k : ℕ) := if m*k ≤ N then e ((m*k:ℕ)*α) else 0
  let F : Matrix K D ℂ := fun k m => H m k
  let v := (EuclideanSpace.equiv D ℂ).symm (fun m => ((A m : ℝ):ℂ))
  have entries (j k : K) : ‖(F*Fᴴ) j k‖ ≤ G M (α*((j:ℝ)-k)) := by
    let s := D.filter (fun m => m*(j:ℕ) ≤ N ∧ m*(k:ℕ) ≤ N)
    have he : (F*Fᴴ) j k = ∑ m ∈ s, e (m*(α*((j:ℝ)-k))) := by
      rw [Matrix.mul_apply]
      change (∑ m : D, H m j * star (H m k)) = _
      rw [sum_coe_sort D (fun m => H m j * star (H m k))]
      dsimp only [s]
      rw [sum_filter]
      apply sum_congr rfl; intro m hm
      by_cases hj : m*(j:ℕ) ≤ N <;> by_cases hk : m*(k:ℕ) ≤ N <;> simp [H,hj,hk,e_mul_conj]
      congr 1; ring
    rw [he]
    dsimp [s,D]
    rw [filter_Ioc_eq _ _ _ _ (mem_Icc.mp j.property).1 (mem_Icc.mp k.property).1]
    apply (norm_sum_Ioc_e_le _ _ _).trans; apply G_mono; exact_mod_cast min_le_left _ _
  have rows (j : K) : ∑ k, ‖(F*Fᴴ) j k‖ ≤ W := by
    apply (sum_le_sum fun k _ => entries j k).trans
    rw [sum_coe_sort K (fun k => G M (α*((j:ℝ)-k)))]; exact hW j j.property
  have hb := pow_le_pow_left₀ (norm_nonneg _) (F.l2_opNorm_mulVec v) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hb
  have hv : (∑ m : D, ‖v m‖^2) = ∑ m ∈ D, A m^2 := by
    change (∑ m : D, ‖(A m:ℂ)‖^2) = _
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using (sum_coe_sort D (fun m => A m^2))
  rw [hv] at hb
  have hG := hb.trans (mul_le_mul_of_nonneg_right
    (GreenWeakSieve.norm_sq_of_gram_rows F hW₀ rows) (sum_nonneg fun _ _ => sq_nonneg _))
  have heq : ∑ m ∈ D, ∑ k ∈ Icc 1 (N/m), ((A m*b k:ℝ):ℂ)*e ((m*k:ℕ)*α)
      = ∑ k : K, (b k:ℂ) * (F.mulVec v) k := by
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm (s:=univ) (t:=univ)]
    change _ = ∑ m : D, ∑ k : K, (b k:ℂ)*(H m k*(A m:ℂ))
    rw [sum_coe_sort D (fun m => ∑ k : K, (b k:ℂ)*(H m k*(A m:ℂ)))]
    apply sum_congr rfl; intro m hm
    have hm' := mem_Ioc.mp hm
    have hf : K.filter (fun k => m*k≤N) = Icc 1 (N/m) := by
      ext k
      simp only [K,mem_filter,mem_Icc]
      rw [← Nat.mul_comm k m, ← Nat.le_div_iff_mul_le (by omega : 0 < m)]
      have := Nat.div_le_div_left (a:=N) hm'.1.le (by omega : 0 < M)
      omega
    rw [←hf,sum_filter]
    rw [sum_coe_sort K (fun k => (b k:ℂ)*(H m k*(A m:ℂ)))]
    apply sum_congr rfl; intro k _
    by_cases h : m*k ≤ N <;> simp [H,h,mul_comm,mul_left_comm,mul_assoc]
  rw [heq]
  have ht := norm_sum_le (univ:Finset K) (fun k => (b k:ℂ)*(F.mulVec v) k)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at ht
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun k : K => |b k|) (fun k => ‖(F.mulVec v) k‖)
  simp only [sq_abs] at hc
  have hk : (∑ k : K, b k^2) = ∑ k ∈ K, b k^2 := sum_coe_sort K (fun k => b k^2)
  rw [hk] at hc
  calc _ ≤ _ := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hc
       _ ≤ _ := mul_le_mul_of_nonneg_left hG (sum_nonneg fun _ _ => sq_nonneg _)
       _ = _ := by ring
end GreenMinor

namespace GreenMinor
open ArithmeticFunction Real
private theorem divisor_square (n : ℕ) : (sigma 0 n)^2 ≤ (sigma 0 * sigma 0) n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    rw [sigma_zero_apply_prime_pow hp,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => sigma 0 x * sigma 0 y),Nat.sum_divisors_prime_pow hp]
    calc (j+1)^2 = ∑ _k ∈ range (j+1), (j+1) := by simp [sq]
         _ ≤ _ := by
           apply sum_le_sum
           intro k hk
           have h : k ≤ j := by simpa using hk
           rw [Nat.pow_div h hp.pos,sigma_zero_apply_prime_pow hp,sigma_zero_apply_prime_pow hp]
           have hj : j=k+(j-k) := by omega
           nlinarith
  | coprime a b _ _ h ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h,mul_pow,
      (isMultiplicative_sigma.mul isMultiplicative_sigma).map_mul_of_coprime h]
    exact Nat.mul_le_mul ha hb
private theorem mean_zeta (k X : ℕ) :
    (↑(∑ n ∈ Ioc 0 X, (zeta^(k+1)) n):ℝ) ≤ X*(1+Real.log X)^k := by
  induction k generalizing X with
  | zero => simp only [Nat.zero_add,pow_one,pow_zero,mul_one,sum_Ioc_zeta,le_refl]
  | succ k ih =>
    rw [pow_succ' zeta (k+1),sum_Ioc_mul_eq_sum_sum,Nat.cast_sum]
    have hL := log_natCast_nonneg X
    calc _ ≤ ∑ d ∈ Ioc 0 X, ((d:ℝ)⁻¹)*(X*(1+Real.log X)^k) := by
           apply sum_le_sum; intro d hd
           have hd0 := (mem_Ioc.mp hd).1
           rw [zeta_apply,if_neg hd0.ne',one_mul]
           apply (ih (X/d)).trans
           calc _ ≤ ((X:ℝ)/d)*(1+Real.log X)^k := by
                  apply mul_le_mul Nat.cast_div_le (pow_le_pow_left₀ (by linarith [log_natCast_nonneg (X/d)])
                    (add_le_add_right (LeanLab.PNTPort.Vinogradov.log_le_of_le (Nat.div_le_self ..)) 1) _)
                    (by positivity) (by positivity)
                _ = _ := by ring
         _ = (∑ d ∈ Icc 1 X, (d:ℝ)⁻¹)*(X*(1+Real.log X)^k) := by
            rw [←sum_mul]; congr 2
         _ ≤ _ := by
           have h := mul_le_mul_of_nonneg_right (LeanLab.HeathBrown1985.sum_inv_Icc_le_log X)
             (show 0 ≤ (X:ℝ)*(1+Real.log X)^k by positivity)
           simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
theorem divisor_coeff_mean (v K : ℕ) :
    ∑ k ∈ Icc 1 K, LeanLab.PNTPort.Vinogradov.bII v k ^ 2 ≤ K*(1+Real.log K)^3 := by
  have hζ : sigma 0 = zeta^2 := by rw [←zeta_mul_pow_eq_sigma,pow_zero_eq_zeta,sq]
  calc _ ≤ ∑ k ∈ Icc 1 K, ((((sigma 0 * sigma 0) k):ℕ):ℝ) := by
         apply sum_le_sum; intro k _
         apply le_trans _ (Nat.cast_le.mpr (divisor_square k))
         rw [Nat.cast_pow,sigma_zero_apply]
         unfold LeanLab.PNTPort.Vinogradov.bII
         split_ifs
         · rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (LeanLab.PNTPort.BV.abs_gV_le v k) 2
         · simp
       _ ≤ _ := by
         rw [hζ,←pow_add,←Nat.cast_sum,show Icc 1 K=Ioc 0 K by ext; simp; omega]
         exact mean_zeta 3 K
end GreenMinor

namespace GreenMinor
open Real ArithmeticFunction LeanLab.PNTPort.Vinogradov
theorem rational_typeII {N m q u : ℕ} (hu : 0 < u) (hq : 0 < q) (hm : m ≤ N) {a : ℤ}
    (ha : IsCoprime a (q:ℤ)) {α P F : ℝ} (he : |α-(a:ℝ)/q| * m ≤ 1)
    (hP : 0 ≤ P) (hF : 0 ≤ F) (hprod : (N:ℝ)*P=F^2) (huP : (m:ℝ)/u ≤ 2*P)
    (hqP : (q:ℝ) ≤ P) (hmq : (m:ℝ)/q ≤ P) (hqN : (q:ℝ) ≤ N) :
    ‖T4 m u u α‖ ≤ 40*F*(1+Real.log N)^4 := by
  let L := 1+Real.log N
  have hL : 1 ≤ L := by simpa [L] using log_natCast_nonneg N
  have hqr := Nat.cast_pos (α:=ℝ).mpr hq
  have hur := Nat.cast_pos (α:=ℝ).mpr hu
  have hN := Nat.cast_le (α:=ℝ).mpr hm
  let J := Nat.log 2 m + 1
  have hJ : m ≤ u*2^J := (Nat.lt_pow_succ_log_self (b:=2) (by decide) m).le.trans (Nat.le_mul_of_pos_left _ hu)
  rw [T4_eq_blocks m u u α hJ]
  have hB (j : ℕ) : ‖blockII m u (u*2^j) α‖ ≤ 4*F*L^3 := by
    let M := u*2^j
    let K := m/M
    have huM : u ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr (hu.trans_le huM)
    have hKM : K * M ≤ m := Nat.div_mul_le_self m M
    have hMKr := Nat.cast_le (α:=ℝ).mpr hKM
    push_cast at hMKr
    let W := ((K:ℝ)/q+1)*(M+4*q*(1+Real.log q))
    have hrow (k : ℕ) (hk : k ∈ Icc 1 K) := rational_row hq (hu.trans_le huM)
      (show M*K ≤ m by simpa [Nat.mul_comm] using hKM) ha he (mem_Icc.mp hk).2
    have hW0 : 0 ≤ W := by dsimp [W]; have := log_natCast_nonneg q; positivity
    have h := gram_block (fun n => Λ n) (bII u) m M α (W:=W) hW0 hrow
    change ‖blockII m u M α‖^2 ≤ _ at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*F*L^3)).mp
    by_cases hk : K ≤ u
    · rw [sum_bII_sq_eq_zero hk,mul_zero,zero_mul] at h
      exact h.trans (sq_nonneg _)
    have huM' := Nat.cast_le (α:=ℝ).mpr huM
    have huK' : (u:ℝ) ≤ K := by exact_mod_cast (by omega : u ≤ K)
    have hK : (K:ℝ) ≤ 2*P := (le_div_iff₀ hur).mpr (by nlinarith [mul_le_mul_of_nonneg_left huM' (Nat.cast_nonneg (α:=ℝ) K)]) |>.trans huP
    have hM : (M:ℝ) ≤ 2*P := (le_div_iff₀ hur).mpr (by nlinarith [mul_le_mul_of_nonneg_right huK' hMr.le]) |>.trans huP
    have hMKq : (K:ℝ)*M/q ≤ P := (div_le_div_of_nonneg_right hMKr hqr.le).trans hmq
    have hLq : 1+Real.log q ≤ L := add_le_add_right (log_le_log hqr hqN) 1
    have hW : W ≤ 16*P*L := by
      calc W ≤ ((K:ℝ)/q+1)*(M+4*q*L) := by dsimp [W]; gcongr
           _ = (K:ℝ)*M/q + M + 4*K*L + 4*q*L := by field_simp; ring
           _ ≤ _ := by nlinarith only [hMKq,hM,mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ L),
             mul_le_mul_of_nonneg_right hqP (by linarith : 0 ≤ L),mul_le_mul_of_nonneg_left hL hP]
    have hMNm : M ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans hKM
    have hA : ∑ d ∈ Ioc M (M+M), Λ d^2 ≤ M*L^2 := by
      calc ∑ d ∈ Ioc M (M+M), Λ d^2 ≤ ∑ _d ∈ Ioc M (M+M), L^2 := by
            apply sum_le_sum; intro d hd
            apply pow_le_pow_left₀ vonMangoldt_nonneg
            apply vonMangoldt_le_log.trans
            have hdmax := (mem_Ioc.mp hd).2
            have hdn : (d:ℝ) ≤ 2*N := by exact_mod_cast (by omega : d ≤ 2*N)
            have hd0 : 0 < d := (Nat.zero_le M).trans_lt (mem_Ioc.mp hd).1
            have hN0 : (0:ℝ) < N := hMr.trans_le (by exact_mod_cast hMNm.trans hm)
            have hlog := log_le_log (Nat.cast_pos.mpr hd0) hdn
            rw [Real.log_mul (by norm_num) hN0.ne'] at hlog
            dsimp [L]; linarith [log_two_lt_d9]
           _ = M*L^2 := by simp
    have hK' : K ≤ N := (Nat.div_le_self ..).trans hm
    have hB' : ∑ k ∈ Icc 1 K, bII u k^2 ≤ K*L^3 := (divisor_coeff_mean u K).trans (by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by linarith [log_natCast_nonneg K]) (add_le_add_right (log_le_of_le hK') 1) _)
    calc _ ≤ _ := h
         _ ≤ ((M:ℝ)*L^2)*(K*L^3)*(16*P*L) := mul_le_mul
           (mul_le_mul hA hB' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
           hW hW0 (by positivity)
         _ = ((K:ℝ)*M)*(16*P*L^6) := by ring
         _ ≤ (N:ℝ)*(16*P*L^6) := mul_le_mul_of_nonneg_right (hMKr.trans hN) (by positivity)
         _ = (4*F*L^3)^2 := by linear_combination 16*L^6*hprod
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => hB j)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  have hJr : (J:ℝ) ≤ 2*L := by dsimp [J,L]; push_cast; linarith [natLog_le m,log_le_of_le hm]
  calc _ ≤ 2*L*(4*F*L^3) := mul_le_mul_of_nonneg_right hJr (by positivity)
       _ ≤ _ := by dsimp [L]; nlinarith only [mul_nonneg hF (pow_nonneg (by linarith [log_natCast_nonneg N] : 0 ≤ 1+Real.log N) 4)]
end GreenMinor

namespace GreenMinor
open Real LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
theorem away_geom_sum {N U : ℕ} {δ α : ℝ} (hN : 0<N) (h : Away N δ α)
    (hU : (U:ℝ)≤N^δ) (Y : ℕ → ℝ) :
    ∑ d ∈ Icc 1 U, G (Y d) (α*d) ≤ (N:ℝ)^(1-δ)*(1+log U) := by
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have single (d : ℕ) (hd : d ∈ Icc 1 U) :
      G (Y d) (α*d) ≤ (N:ℝ)^(1-δ)*(d:ℝ)⁻¹ := by
    have hp : 0<d := (mem_Icc.mp hd).1
    have hdr : 0<(d:ℝ) := Nat.cast_pos.mpr hp
    let j := round (α*d)
    let r := Rat.divInt j (d:ℤ)
    have hden : r.den∣d := by exact_mod_cast Rat.den_dvd j (d:ℤ)
    have hrat : (r:ℝ)=(j:ℝ)/d := by simp only [r,Rat.cast_divInt,Int.cast_natCast]
    have ha := h r.den r.num r.den_pos (show (r.den:ℝ)≤N^δ from
      (Nat.cast_le.mpr ((Nat.le_of_dvd hp hden).trans (mem_Icc.mp hd).2)).trans hU) r.isCoprime_num_den
    rw [← Rat.cast_def,hrat] at ha
    have hd0 : (N:ℝ)^(-1+δ)*d ≤ dist0 (α*d) := by
      have he : dist0 (α*d) = |α-(j:ℝ)/d| * d := by
        rw [←abs_of_pos hdr,←abs_mul,abs_of_pos hdr]
        unfold dist0
        congr 1; field_simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right ha.le hdr.le
    apply (G_le_inv (lt_of_lt_of_le (by positivity) hd0)).trans
    have he : (N:ℝ)^(1-δ)*((N:ℝ)^(-1+δ))=1 := by rw [←rpow_add hn]; ring_nf; simp
    have hz : 0 < dist0 (α*d) := lt_of_lt_of_le (by positivity) hd0
    rw [div_le_iff₀ (by positivity)]
    calc (1:ℝ) = (N:ℝ)^(1-δ)*(d:ℝ)⁻¹*((N:ℝ)^(-1+δ)*d) := by field_simp; linarith
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd0,hz]) (by positivity)
  apply (sum_le_sum single).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log U
end GreenMinor

namespace GreenMinor
open Real ArithmeticFunction
open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.BV
open scoped ArithmeticFunction.Moebius
private theorem typeI_rows {N m D : ℕ} {δ α C : ℝ} (hN : 0<N) (h : Away N δ α)
    (hD : (D:ℝ)≤(N:ℝ)^δ) (hC : 0≤C) (f : ℕ → ℂ)
    (hf : ∀ t∈Icc 1 m, ‖f t‖ ≤ (if t≤D then C*G ((m:ℝ)/t) (α*t) else 0)) :
    ‖∑ t∈Icc 1 m,f t‖ ≤ C*((N:ℝ)^(1-δ)*(1+Real.log D)) := by
  apply (norm_sum_le ..).trans ((sum_le_sum hf).trans ?_)
  rw [←sum_filter,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  apply le_trans _ (away_geom_sum hN h hD (fun t => (m:ℝ)/t))
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht; simp only [mem_filter,mem_Icc] at ht ⊢; omega
  · intro t _ _; exact G_nonneg (by positivity) _
section
variable {N : ℕ} {δ α : ℝ}
theorem small_T2 (hN : 0<N) (h : Away N δ α) (m u v : ℕ)
    (huv : ((u*v:ℕ):ℝ) ≤ (N:ℝ)^δ) :
    ‖T2 m u v α‖ ≤ Real.log m * ((N:ℝ)^(1-δ)*(1+Real.log (u*v:ℕ))) := by
  unfold T2
  have hlN := log_natCast_nonneg m
  apply typeI_rows hN h huv hlN
  intro t ht
  have ht' := mem_Icc.1 ht
  rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · have h1 := (abs_cT2_le u v t).trans (log_le_of_le ht'.2)
    have h2 := (norm_sum_e_Icc_le (m / t) t α).trans (G_floor_le m t _)
    exact mul_le_mul h1 h2 (norm_nonneg _) hlN
  · rw [cT2_eq_zero (by omega), abs_zero, zero_mul]
theorem small_T3 (hN : 0<N) (h : Away N δ α) (m v : ℕ)
    (hv : (v:ℝ) ≤ (N:ℝ)^δ) :
    ‖T3 m v α‖ ≤ 2*Real.log m * ((N:ℝ)^(1-δ)*(1+Real.log v)) := by
  unfold T3
  have hlN := log_natCast_nonneg m
  apply typeI_rows hN h hv (mul_nonneg (by norm_num) hlN)
  intro d hd
  have hd' := mem_Icc.1 hd
  split_ifs with h
  · have e1 : ∑ h ∈ Icc 1 (m / d), (((μ d : ℝ) * Real.log h : ℝ) : ℂ) * e ((d * h : ℕ) * α) =
        (μ d : ℂ) * ∑ h ∈ Icc 1 (m / d), (Real.log h : ℂ) * e ((d * h : ℕ) * α) := by
      rw [mul_sum]; refine sum_congr rfl fun h _ => ?_; push_cast; ring
    rw [e1, norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    have hB : ∀ k ≤ m / d, ‖∑ h ∈ Icc 1 k, e ((d * h : ℕ) * α)‖ ≤ G ((m : ℝ) / d) (α * d) := by
      intro k hk
      refine (norm_sum_e_Icc_le k d α).trans ((G_mono ?_ _))
      exact (Nat.cast_le.2 hk).trans Nat.cast_div_le
    have h2 := norm_sum_log_le' (fun h => e ((d * h : ℕ) * α)) _ (m / d) hB
    have h3 : Real.log ((m / d : ℕ) : ℝ) ≤ Real.log m := log_le_of_le (Nat.div_le_self m d)
    have hG := G_nonneg (Y := (m : ℝ) / d) (by positivity) (α * d)
    calc ‖(μ d : ℂ)‖ * ‖∑ h ∈ Icc 1 (m / d), (Real.log h : ℂ) * e ((d * h : ℕ) * α)‖
        ≤ 1 * (2 * Real.log ((m / d : ℕ) : ℝ) * G ((m : ℝ) / d) (α * d)) :=
          mul_le_mul hμ h2 (norm_nonneg _) zero_le_one
      _ ≤ 2 * Real.log m * G ((m : ℝ) / d) (α * d) := by nlinarith
  · simp
end
end GreenMinor

namespace GreenMinor
open Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve
theorem partial_small {N m : ℕ} (hN : 1≤N) (hm : m≤N) {δ α : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1/4) (hα : Away N δ α) :
    ‖S m α‖ ≤ 100*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
  let x : ℝ := N
  let L := 1+log x
  let P := x^(1-δ/2)
  let F := x^(1-δ/4)
  let u := ⌊x^(δ/2)⌋₊
  let Q := ⌊x^(1-δ)⌋₊
  have h1 : 1≤x := by dsimp [x]; exact_mod_cast hN
  have hx : 0<x := by linarith
  have mono {a b : ℝ} (h : a≤b) := rpow_le_rpow_of_exponent_le h1 h
  have hL : 1≤L := by dsimp [L]; linarith [log_nonneg h1]
  have hu1 : 1≤x^(δ/2) := one_le_rpow h1 (by positivity)
  have hu : 1≤u := (Nat.one_le_floor_iff _).mpr hu1
  have hUf : (u:ℝ)≤x^(δ/2) := Nat.floor_le (by positivity)
  have huu : ((u*u:ℕ):ℝ) ≤ x^δ := by
    rw [Nat.cast_mul,show δ=δ/2+δ/2 by ring,rpow_add hx]
    exact mul_le_mul hUf hUf (by positivity) (by positivity)
  have hQ : 1≤Q := (Nat.one_le_floor_iff _).mpr (one_le_rpow h1 (by linarith))
  obtain ⟨a,q,hq,hqQ,hcop,ha⟩ := dirichlet_reduced α hQ
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hqx : (q:ℝ) ≤ x^(1-δ) := (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (by positivity))
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hqlo : x^δ ≤ q := by
    by_contra! he
    have h := hα q a hq he.le hcop
    change x^(-1+δ) < _ at h
    rw [show -1+δ= -(1-δ) by ring,rpow_neg hx.le,←one_div] at h
    have hQ' : x^(1-δ) ≤ (Q:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hd := hQ'.trans (le_mul_of_one_le_left (by positivity) hq1)
    linarith [ha.trans (one_div_le_one_div_of_le (rpow_pos_of_pos hx _) hd)]
  have hmX : (m:ℝ)≤x := by dsimp [x]; exact_mod_cast hm
  have hqN : (q:ℝ) ≤ x := hqx.trans (by simpa using mono (show 1-δ≤1 by linarith))
  have hlogm : log m ≤ log x := log_le_of_le hm
  have hlogq := log_le_log hqr hqN
  have hP0 : 0≤P := rpow_nonneg hx.le _
  have hF0 : 0≤F := rpow_nonneg hx.le _
  have hqP : (q:ℝ)≤P := hqx.trans (mono (by linarith))
  have hdu : (m:ℝ)/u ≤ 2*P := by
    rw [div_le_iff₀ (by exact_mod_cast hu : (0:ℝ)<u)]
    have hhalf := floor_ge_half hu1
    have hXeq : P*x^(δ/2) = x := by dsimp [P]; rw [←rpow_add hx]; ring_nf; simp
    nlinarith only [hmX,mul_le_mul_of_nonneg_left hhalf hP0,hXeq]
  have hdq : (m:ℝ)/q ≤ P := by
    rw [div_le_iff₀ hqr]
    have hmon := (mono (show δ/2≤δ by linarith)).trans hqlo
    calc (m:ℝ) ≤ x := hmX
         _ = P*x^(δ/2) := by dsimp [P]; rw [←rpow_add hx]; ring_nf; simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hmon hP0
  have heq : x*P = F^2 := by dsimp [P,F]; rw [mul_comm x,←rpow_mul_natCast hx.le,←rpow_add_one hx.ne']; congr 1; push_cast; ring
  have hclose : |α-(a:ℝ)/q| * m ≤ 1 := by
    have hQ' : x^(1-δ) ≤ (Q:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hx' : x = x^δ*x^(1-δ) := by rw [←rpow_add hx]; ring_nf; simp
    have hsize : (m:ℝ) ≤ q*((Q:ℝ)+1) := hmX.trans (hx'.le.trans (mul_le_mul hqlo hQ' (by positivity) (by positivity)))
    calc _ ≤ (1/((q:ℝ)*((Q:ℝ)+1)))*((q:ℝ)*((Q:ℝ)+1)) := mul_le_mul ha hsize (Nat.cast_nonneg _) (by positivity)
         _ = 1 := by field_simp
  have h4' := rational_typeII hu hq hm hcop hclose hP0 hF0 heq hdu hqP hdq hqN
  change ‖T4 m u u α‖ ≤ 40*F*L^4 at h4'
  have hlog4 := log4_bounds.2
  have h1' := norm_T1_le m u α
  have huF : (u:ℝ) ≤ F := hUf.trans (mono (by linarith))
  have h2 := small_T2 hN hα m u u huu
  have h3 := small_T3 hN hα m u (hUf.trans (mono (by linarith)))
  have huuN : u*u≤N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact huu.trans (by simpa using mono (show δ≤1 by linarith))
  have hlogu := log_le_of_le (show u≤N from (Nat.le_mul_of_pos_right u hu).trans huuN)
  have hloguu := log_le_of_le huuN
  have hpF : x^(1-δ) ≤ F := mono (by linarith)
  have h2' : ‖T2 m u u α‖ ≤ F*L^2 := by
    apply h2.trans
    calc _ ≤ L*(F*L) := by gcongr <;> dsimp [L,x] at * <;> linarith
         _ = _ := by ring
  have h3' : ‖T3 m u α‖ ≤ 2*F*L^2 := by
    apply h3.trans
    calc _ ≤ 2*L*(F*L) := by gcongr <;> dsimp [L,x] at * <;> linarith
         _ = _ := by ring
  rw [S_decomp m u u hu α]
  change _ ≤ 100*F*L^4
  calc _ ≤ ‖T1 m u α‖+‖T2 m u u α‖+‖T3 m u α‖+‖T4 m u u α‖ := by
         exact (norm_sub_le ..).trans (add_le_add_left ((norm_add_le ..).trans (add_le_add_left (norm_sub_le ..) _)) _)
       _ ≤ _ := by
         nlinarith only [h1',h2',h3',h4',huF,mul_le_mul_of_nonneg_right (by linarith : log 4+4≤6) (Nat.cast_nonneg (α:=ℝ) u),
           mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n:=4)) hF0,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2≤4 by decide)) hF0]
end GreenMinor

namespace GreenMinor
open Real
open LeanLab.PNTPort.LargeSieve (e norm_e)
open LeanLab.PNTPort.Vinogradov (S dirichlet_reduced)
open ArithmeticFunction
private theorem small_prime_powers (m : ℕ) (θ : ℝ) :
    ‖primes m θ - S m θ‖ ≤ Chebyshev.psi m - Chebyshev.theta m := by
  classical
  rw [norm_sub_rev, primes, S]
  have hr : ∑ k ∈ (Icc 1 m).filter Nat.Prime, (Real.log k : ℂ)*e (k*θ) =
      ∑ k ∈ (Icc 1 m).filter Nat.Prime, (vonMangoldt k : ℂ)*e (k*θ) := by
    apply sum_congr rfl
    intro k hk
    rw [vonMangoldt_apply_prime (mem_filter.mp hk).2]
  rw [hr, ← sum_filter_add_sum_filter_not (Icc 1 m) Nat.Prime, add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have he : Ioc 0 m = Icc 1 m := by ext i; simp; omega
  simp [he,norm_e,abs_of_nonneg vonMangoldt_nonneg]
theorem small_primes_log {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) {δ θ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hθ : Away N δ θ) :
    ‖primes m θ‖ ≤ 102*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [primes]; positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmr : (m:ℝ) ≤ N := by exact_mod_cast hm
  have hpow : √(m:ℝ) ≤ (N:ℝ)^(1-δ/4) := by
    rw [sqrt_eq_rpow]
    exact (rpow_le_rpow (by positivity) hmr (by norm_num)).trans
      (rpow_le_rpow_of_exponent_le h1 (by linarith))
  have hlog : Real.log m ≤ (1+Real.log N)^4 := by
    have hl := log_natCast_nonneg N
    calc Real.log m ≤ Real.log N := log_le_log (by linarith) hmr
         _ ≤ (1+Real.log N)^1 := by simp
         _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have h := (small_prime_powers m θ).trans (Chebyshev.psi_sub_theta_le hm1')
  have h' : ‖primes m θ - S m θ‖ ≤ 2*(N:ℝ)^(1-δ/4)*(1+Real.log N)^4 := by
    apply h.trans; gcongr
  linarith [norm_le_insert' (primes m θ) (S m θ), partial_small hN hm hδ hδ' hθ]
/-- Uniform in the length of the sum and frequency. -/
theorem primes_partial_relaxed {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, ∀ θ, Away N δ θ → ‖primes m θ‖ ≤ (N:ℝ)^(1-δ/5) := by
  have hε := ((isLittleO_log_rpow_rpow_atTop 4 (show 0 < δ/20 by linarith)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < (1/1632:ℝ) by norm_num)
  filter_upwards [hε, (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hN hL h1
  intro m hm θ hθ
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change ‖Real.log (N:ℝ) ^ (4:ℝ)‖ ≤ (1/1632:ℝ)*‖(N:ℝ)^(δ/20)‖ at hN
  rw [rpow_ofNat, norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hN
  change 1 ≤ Real.log (N:ℝ) at hL
  have hlogs : 102 * (1+Real.log N)^4 ≤ (N:ℝ)^(δ/20) := by
    have : (1+Real.log N)^4 ≤ (2*Real.log N)^4 := by gcongr; linarith
    nlinarith [this]
  calc
    _ ≤ _ := small_primes_log h1 hm hδ hδ' hθ
    _ ≤ (N:ℝ)^(1-δ/4) * (N:ℝ)^(δ/20) := by
      rw [mul_right_comm, mul_comm (102*_)]
      exact mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = _ := by rw [← rpow_add hn]; congr 1; ring
end GreenMinor
