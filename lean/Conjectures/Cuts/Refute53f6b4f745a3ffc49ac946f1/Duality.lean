import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Sampling
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Digits

/-!
Upper bounds for weighted sums of the sampled rows. A phase at
one of the tied terms need not be real. Interpolating the two sign
choices and pairing conjugate sample points removes the mixed terms
in the quadratic bounds.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def Prices (η : ℝ) (u : Bool → ℕ → ℂ) (Y : Bool → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ t : ℂ, ‖t‖ ≤ 1 ∧ (η = 0 → t = 0) ∧
    ∀ s : Bool, quad η (u s 0) (u s 1) (u s 2) t + R^2 ≤ 2 * Y s * R

def mass (p : ℕ → ℂ) : ℝ := ‖p 0‖^2 + ‖p 1‖^2 + ‖p 2‖^2

def cross (p : ℕ → ℂ) : ℂ := conj (p 0)*p 1

namespace Prices

theorem simple {u : Bool → ℕ → ℂ} {Y : Bool → ℝ} {R W : ℝ} (hr : 0 < R) (hw : 0 < W)
    (h : ∀ s, 0 ≤ (2*Y s*W-R)*R - W^2*mass (u s)) : Prices 0 u Y := by
  refine ⟨R/W,div_pos hr hw,0,by simp,fun _ => rfl,fun s => ?_⟩
  rw [quad,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,zero_mul,sub_zero,div_one]
  change mass (u s) + _ ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos hw 2)
  have e : W*(R/W)=R := mul_div_cancel₀ R hw.ne'
  linarith only [h s,congrArg (fun x => x^2) e, congrArg (fun x => 2*Y s*W*x) e]

theorem majorant {p : ℕ → ℂ} {Y R W D h : ℝ} {E : ℂ}
    (hw : 0 < W) (hd : 0 < D) (hE : ‖E‖^2 ≤ D^2)
    (hineq : 0 ≤ 5*((2*Y*W-R)*R)*(2*D^2-‖E‖^2) -
      W^2*(10*D^2*mass p - 2*h*D*(conj E * cross p).re)) :
    quad (h/5) (p 0) (p 1) (p 2) (E / D) + (R/W)^2 ≤ 2*Y*(R/W) := by
  have ed : ‖E/(D:ℂ)‖ = ‖E‖/D := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le]
  have hq : (conj (E / (D:ℂ)) * (conj (p 0)*p 1)).re = (conj E * cross p).re / D := by
    rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,cross,Complex.div_ofReal_re]
  have hden : 0 < 1 - ‖E/(D:ℂ)‖^2/2 := by
    rw [ed,div_pow]
    have : ‖E‖^2/D^2 ≤ 1 := (div_le_one (pow_pos hd 2)).mpr hE
    linarith
  rw [quad,← le_sub_iff_add_le,div_le_iff₀ hden,hq,ed]
  change mass p - _ ≤ _
  field_simp
  linarith only [hineq]

theorem strong {u : Bool → ℕ → ℂ} {Y : Bool → ℝ} {R W D h : ℝ} {E : ℂ}
    (hr : 0 < R) (hw : 0 < W) (hd : 0 < D) (hn : h ≠ 0)
    (hE : 0 ≤ D^2-‖E‖^2)
    (hh : ∀ s, 0 ≤ 5*((2*Y s*W-R)*R)*(2*D^2-‖E‖^2) -
      W^2*(10*D^2*mass (u s) - 2*h*D*(conj E * cross (u s)).re)) :
    Prices (h/5) u Y := by
  have he := sub_nonneg.mp hE
  refine ⟨R/W,div_pos hr hw,E/D,?_,fun h0 => (hn (by linarith)).elim,
    fun s => majorant hw hd he (hh s)⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_le_one hd]
  exact le_of_sq_le_sq he hd.le

end Prices
end MaxTerm513
end

noncomputable section
namespace MaxTerm513.Packed
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def allSigns (f : Bool → Bool) := f true && f false

theorem allSigns_use {f : Bool → Bool} (h : allSigns f = true) (s : Bool) : f s = true := by
  obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp h
  cases s
  · exact hr
  · exact hl

def Lane.rect (Y : Lane) (b n W : ℕ) (R : Lane) :=
  ((Y.scale (2*W)).sub R).mul b n R

def squares (b n : ℕ) (u : ℕ → CLane) :=
  (((u 0).q b n).add ((u 1).q b n)).add ((u 2).q b n)

def plainFee (b n W : ℕ) (u : ℕ → CLane) (Y R : Lane) :=
  (Y.rect b n W R).sub ((squares b n u).scale (W*W))

def exactFee (b n W h : ℕ) (u : ℕ → CLane) (Y R D DD EE : Lane) (E : CLane) :=
  let a := (Y.rect b n W R).scale 5
  let t := (DD.scale 2).sub EE
  let v := (DD.mul b n (squares b n u)).scale 10
  let j := E.inner b n ((u 0).starMul b n (u 1))
  (a.mul b n t).sub ((v.sub ((D.mul b n j).scale (2*h))).scale (W*W))

def priceCheck (b n W h w : ℕ) (u : Bool → ℕ → CLane) (Y : Bool → Lane) : Bool :=
  let R := ((Y true).scale w).add ((Y false).scale (W-w))
  (R.sub (Lane.konst b n 1)).passes b n &&
    if h = 0 then
      allSigns fun j => (plainFee b n W (u j) (Y j) R).passes b n
    else
      let z (j : Bool) := (u j 0).starMul b n (u j 1)
      let E := (((z true).scale w).add ((z false).scale (W-w))).scale (h*W)
      let D := (R.sq b n).scale 5
      let DD := D.sq b n
      let EE := E.q b n
      (DD.sub EE).passes b n &&
        allSigns fun j => (exactFee b n W h (u j) (Y j) R D DD EE E).passes b n

namespace Rep
variable {b n : ℕ}

theorem rect {y r : Lane} {Y R : ℕ → ℝ} (hy : Rep b n y Y) (hr : Rep b n r R)
    (hb : 0 < b) (hn : 0 < n) (W : ℕ) : Rep b n (y.rect b n W r)
        (fun i => (2*Y i*W-R i)*R i) := by
  refine (((hy.scale (2*W)).sub hr).mul hr hb hn).congr ?_
  intro i _
  push_cast
  ring

theorem mass3 {u : ℕ → CLane} {p : ℕ → ℕ → ℂ}
    (hu : ∀ j, CRep b n (u j) (fun i => p i j))
    (hb : 0 < b) (hn : 0 < n) :
    Rep b n (squares b n u) (fun i => mass (p i)) :=
  (((hu 0).q hb hn).add ((hu 1).q hb hn)).add ((hu 2).q hb hn)

theorem plain {y r : Lane} {Y R : ℕ → ℝ} {u : ℕ → CLane} {p : ℕ → ℕ → ℂ}
    (hu : ∀ j, CRep b n (u j) (fun i => p i j))
    (hy : Rep b n y Y) (hr : Rep b n r R)
    (hb : 0 < b) (hn : 0 < n) (W : ℕ) :
    Rep b n (plainFee b n W u y r)
        (fun i => (2*Y i*W-R i)*R i - (W:ℝ)^2*mass (p i)) := by
  refine ((hy.rect hr hb hn W).sub ((mass3 hu hb hn).scale (W*W))).congr ?_
  intro i _
  simp [pow_two]

theorem exactFee_rep {y r d dd ee : Lane} {Y R D : ℕ → ℝ} {u : ℕ → CLane}
    {p : ℕ → ℕ → ℂ} {e : CLane} {E : ℕ → ℂ}
    (hu : ∀ j, CRep b n (u j) (fun i => p i j))
    (hy : Rep b n y Y) (hr : Rep b n r R) (hd : Rep b n d D)
    (hdd : Rep b n dd (fun i => D i ^ 2)) (hee : Rep b n ee (fun i => ‖E i‖ ^ 2))
    (he : CRep b n e E) (hb : 0 < b) (hn : 0 < n) (W h : ℕ) :
    Rep b n (exactFee b n W h u y r d dd ee e)
      (fun i => 5*((2*Y i*W-R i)*R i)*(2*D i^2-‖E i‖^2) -
        (W:ℝ)^2*(10*D i^2*mass (p i) - 2*h*D i*(conj (E i)*cross (p i)).re)) := by
  have ha := (hy.rect hr hb hn W).scale 5
  have ht := (hdd.scale 2).sub hee
  have hv := (hdd.mul (mass3 hu hb hn) hb hn).scale 10
  have hj := he.inner ((hu 0).starMul (hu 1) hb hn) hb hn
  refine ((ha.mul ht hb hn).sub
    ((hv.sub ((hd.mul hj hb hn).scale (2*h))).scale (W*W))).congr ?_
  intro i _
  simp only [cross,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Rep

theorem priceCheck_ok {b n W h w : ℕ} {y : Bool → Lane} {Y : ℕ → Bool → ℝ}
    {u : Bool → ℕ → CLane} {p : ℕ → Bool → ℕ → ℂ} (hb : 0 < b) (hn : 0 < n)
    (hw : 0 < W) (hu : ∀ s j, CRep b n (u s j) (fun i => p i s j))
    (hy : ∀ s, Rep b n (y s) (fun i => Y i s))
    (hc : priceCheck b n W h w u y = true) (i : ℕ) (hi : i < n) :
    Prices ((h:ℝ)/5) (p i) (Y i) := by
  let r := ((y true).scale w).add ((y false).scale (W-w))
  let R (k : ℕ) := (w:ℝ)*Y k true+((W-w:ℕ):ℝ)*Y k false
  have hr : Rep b n r R := ((hy true).scale w).add ((hy false).scale (W-w))
  unfold priceCheck at hc
  obtain ⟨hrc,hc⟩ := (Bool.and_eq_true _ _).mp hc
  have hr' : 0 < R i := by
    have := (hr.sub (Rep.konst hb n 1)).nonneg hb hrc i hi
    simp only [Nat.cast_one] at this
    linarith
  have hw' : 0 < (W:ℝ) := by exact_mod_cast hw
  split at hc
  · rename_i heq
    rw [heq,Nat.cast_zero,zero_div]
    apply Prices.simple hr' hw'
    intro s
    exact (Rep.plain (p := fun k => p k s) (hu s) (hy s) hr hb hn W).nonneg hb
      (allSigns_use hc s) i hi
  · rename_i hne
    obtain ⟨hbound,hfees⟩ := (Bool.and_eq_true _ _).mp hc
    have hz (s : Bool) := (hu s 0).starMul (hu s 1) hb hn
    have he := (((hz true).scale w).add ((hz false).scale (W-w))).scale (h*W)
    have hd := (hr.sq hb hn).scale 5
    have hdd := hd.sq hb hn
    have hee := he.q hb hn
    have hd' : 0 < ((5:ℕ):ℝ)*R i^2 := by positivity
    have he' := (hdd.sub hee).nonneg hb hbound i hi
    refine Prices.strong hr' hw' hd' (by exact_mod_cast hne) he' ?_
    intro s
    exact (Rep.exactFee_rep (p := fun k => p k s) (hu s) (hy s) hr hd hdd hee he hb hn W h).nonneg
      hb (allSigns_use hfees s) i hi

end MaxTerm513.Packed
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

def partA (ν : ℂ) := (1 + ν) / 2
def partB (ν : ℂ) := (1 - ν) / 2

def blend (ν : ℂ) (x : Bool → ℂ) := partA ν * x true + partB ν * x false

def share (ν : ℂ) (x : Bool → ℝ) := ‖partA ν‖^2 * x true + ‖partB ν‖^2 * x false

def connect (f : Bool → ℂ) (k : Bool) := conj (f k)

theorem part_ortho {ν : ℂ} (hν : ‖ν‖ = 1) :
    conj (partA ν)*partB ν + conj (partB ν)*partA ν = 0 := by
  have h : ν*conj ν = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hν]; norm_num
  simp only [partA,partB,map_div₀,map_add,map_sub,map_one,map_ofNat]
  linear_combination -h/2

theorem part_sum {ν : ℂ} (hν : ‖ν‖ = 1) : ‖partA ν‖^2 + ‖partB ν‖^2 = 1 := by
  have e := Law.two_sq (partA ν) (partB ν) 1 norm_one
  have h := congrArg Complex.re (part_ortho hν)
  have h' : partA ν + partB ν * 1 = 1 := by unfold partA partB; ring
  rw [h',norm_one,one_pow,mul_one] at e
  have hf : (conj (partB ν) * partA ν).re = (conj (partA ν)*partB ν).re := by
    rw [← Complex.conj_re (conj (partB ν) * partA ν),map_mul,starRingEnd_self_apply,mul_comm]
  rw [Complex.add_re,hf,Complex.zero_re] at h
  linarith

theorem share_const {ν : ℂ} (hν : ‖ν‖ = 1) (a : ℝ) : share ν (fun _ => a) = a := by
  rw [share,← add_mul,part_sum hν,one_mul]

theorem share_mono (ν : ℂ) {x y : Bool → ℝ} (h : ∀ i, x i ≤ y i) :
    share ν x ≤ share ν y := by
  exact add_le_add (mul_le_mul_of_nonneg_left (h true) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (h false) (sq_nonneg _))

theorem share_sum {ι : Type} (ν : ℂ) (I : Finset ι) (f : ι → Bool → ℝ) :
    ∑ i ∈ I, share ν (f i) = share ν (fun s => ∑ i ∈ I, f i s) := by
  simp only [share,mul_sum,sum_add_distrib]

theorem blend_mul {ν : ℂ} (hν : ‖ν‖ = 1) (x y : Bool → ℂ) :
    conj (blend ν x)*blend ν y +
      conj (conj (blend ν (connect x))*blend ν (connect y)) =
    2*((‖partA ν‖^2:ℝ) * (conj (x true)*y true) +
      (‖partB ν‖^2:ℝ) * (conj (x false)*y false)) := by
  simp only [blend,connect,map_add,map_mul,starRingEnd_self_apply,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  linear_combination (conj (x true)*y false + conj (x false)*y true) * (part_ortho hν)

theorem blend_sq {ν : ℂ} (hν : ‖ν‖ = 1) (x : Bool → ℂ) :
    ‖blend ν x‖^2 + ‖blend ν (connect x)‖^2 = 2*share ν (fun s => ‖x s‖^2) := by
  have h := congrArg Complex.re (blend_mul hν x x)
  have e (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have h2 (z : ℂ) : (2*z).re = 2*z.re := by simp
  have hm (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp
  simpa only [Complex.add_re,Complex.conj_re,h2,hm,e,share] using h

theorem blend_real {ν : ℂ} (hν : ‖ν‖ = 1) (x : Bool → ℝ) :
    ‖blend ν (fun s => x s)‖^2 = share ν (fun s => (x s)^2) := by
  have h := blend_sq hν (fun s => (x s:ℂ))
  have e : connect (fun s => (x s:ℂ)) = (fun s => (x s:ℂ)) := by funext s; simp [connect]
  simp only [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  linarith

theorem blend_term {ν : ℂ} (hν : ‖ν‖ = 1) (x y : Bool → ℂ) (t : ℂ) :
    (conj t * (conj (blend ν x)*blend ν y)).re +
    (conj (conj t) * (conj (blend ν (connect x))*blend ν (connect y))).re =
    2*share ν (fun s => (conj t * (conj (x s)*y s)).re) := by
  rw [← Complex.conj_re (conj (conj t) * _),map_mul,starRingEnd_self_apply,
    ← Complex.add_re,← mul_add,blend_mul hν]
  rw [show ∀ a : ℂ, conj t * (2*a) = 2*(conj t*a) from fun _ => by ring, mul_add,
    mul_left_comm (conj t) ((‖partA ν‖^2:ℝ):ℂ),mul_left_comm (conj t) ((‖partB ν‖^2:ℝ):ℂ)]
  have h2 (z : ℂ) : (2*z).re = 2*z.re := by simp
  have hm (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by simp
  simp only [h2,hm,Complex.add_re,share]

theorem quad_mirror {ν : ℂ} (hν : ‖ν‖ = 1) (x y z : Bool → ℂ) (t : ℂ) (η : ℝ) :
    quad η (blend ν x) (blend ν y) (blend ν z) t +
    quad η (blend ν (connect x)) (blend ν (connect y)) (blend ν (connect z)) (conj t) =
    2*share ν (fun s => quad η (x s) (y s) (z s) t) := by
  rw [quad,quad,RCLike.norm_conj,← add_div]
  have h1 := blend_sq hν x
  have h2 := blend_sq hν y
  have h3 := blend_sq hν z
  have h4 := blend_term hν x y t
  simp only [quad,share] at *
  simp only [div_eq_mul_inv]
  linear_combination (1-‖t‖^2/2)⁻¹ * (h1+h2+h3-η*h4)

def pair (x y z : ℂ) (p : ℕ → ℂ) := (x*conj (p 0)+y*conj (p 1)+z*conj (p 2)).re

theorem Prices.blended {ν : ℂ} (hν : ‖ν‖ = 1) {η C : ℝ} (hC : 0 ≤ C)
    {p : Bool → ℕ → ℂ} {Y : Bool → ℝ} (hp : Prices η p Y)
    {x y z x' y' z' : ℂ} (h : test η C x y z) (h' : test η C x' y' z') :
    pair x y z (fun j => blend ν (fun s => p s j)) +
    pair x' y' z' (fun j => blend ν (fun s => conj (p s j))) ≤ 2*C*share ν Y := by
  obtain ⟨R,hR,t,ht,h0,hb⟩ := hp
  let a := fun j => blend ν (fun s => p s j)
  let b := fun j => blend ν (fun s => conj (p s j))
  have he := h (a 0) (a 1) (a 2) t h0 ht R hR
  have he' := h' (b 0) (b 1) (b 2) (conj t)
    (fun h0' => by rw [h0 h0',map_zero]) (by rwa [RCLike.norm_conj]) R hR
  have hq : quad η (a 0) (a 1) (a 2) t + quad η (b 0) (b 1) (b 2) (conj t) =
      2*share ν (fun s => quad η (p s 0) (p s 1) (p s 2) t) :=
    quad_mirror hν (fun s => p s 0) (fun s => p s 1) (fun s => p s 2) t η
  have hh : (quad η (a 0) (a 1) (a 2) t + R^2) +
      (quad η (b 0) (b 1) (b 2) (conj t) + R^2) ≤ 4*R*share ν Y := by
    have hl := share_mono ν hb
    have ht' := share_const hν (R^2)
    simp only [share] at hl ht' hq ⊢
    linarith only [hl,ht',hq]
  apply le_of_mul_le_mul_left _ (show 0 < 2*R by positivity)
  rw [mul_add]
  refine (add_le_add he he').trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)

end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

open scoped ComplexConjugate

theorem test.bound {η C : ℝ} {x y z : ℂ} (h : test η C x y z) :
    ‖x‖ ≤ C ∧ ‖y‖ ≤ C ∧ ‖z‖ ≤ C := by
  have hh (p q r : ℂ) := h p q r 0 (fun _ => rfl) (by simp) 1 (by norm_num)
  have hx := hh (polar x) 0 0
  have hy := hh 0 (polar y) 0
  have hz := hh 0 0 (polar z)
  simp only [quad,map_zero,mul_zero,zero_mul,zero_add,add_zero,zero_div,sub_zero,div_one,
    norm_zero,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    norm_polar,polar_mul,Complex.ofReal_re,Complex.zero_re] at hx hy hz
  exact ⟨by linarith,by linarith,by linarith⟩

theorem change_term {x p q : ℂ} {C E : ℝ} (hx : ‖x‖ ≤ C) (he : ‖p-q‖ ≤ E) :
    (x*conj p).re ≤ (x*conj q).re + C*E := by
  have he' : (x*conj (p-q)).re ≤ C*E := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul hx he (norm_nonneg _) ((norm_nonneg _).trans hx)
  rw [map_sub,mul_sub,Complex.sub_re] at he'
  linarith only [he']

theorem test.change {η C E : ℝ} {x y z : ℂ} {p q : ℕ → ℂ} (h : test η C x y z)
    (he : ∀ j, ‖p j-q j‖ ≤ E) :
    pair x y z p ≤ pair x y z q + C*(3*E) := by
  obtain ⟨hx,hy,hz⟩ := h.bound
  simp only [pair,Complex.add_re]
  linarith only [change_term hx (he 0), change_term hy (he 1), change_term hz (he 2)]

theorem blend_dist {ν : ℂ} (hν : ‖ν‖ = 1) {p q : Bool → ℂ} {E : ℝ}
    (h : ∀ s, ‖p s-q s‖ ≤ E) : ‖blend ν p - blend ν q‖ ≤ 2*E := by
  rw [blend,blend,add_sub_add_comm,← mul_sub,← mul_sub]
  have ha := part_sum hν
  have h1 : ‖partA ν‖ ≤ 1 := by nlinarith [sq_nonneg ‖partB ν‖]
  have h2 : ‖partB ν‖ ≤ 1 := by nlinarith [sq_nonneg ‖partA ν‖]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (h true))
    ((mul_le_of_le_one_left (norm_nonneg _) h2).trans (h false))

def channelPair (x y z : ℂ) (ν : ℂ) (p : Bool → ℕ → ℂ) :=
  pair x y z (fun j => blend ν (fun s => p s j))

theorem Prices.stable {ν : ℂ} (hν : ‖ν‖ = 1) {η C E : ℝ} (hC : 0 ≤ C)
    {p q q' : Bool → ℕ → ℂ} {Y : Bool → ℝ} (hp : Prices η p Y)
    {x y z x' y' z' : ℂ} (h : test η C x y z) (h' : test η C x' y' z')
    (ha : ∀ s i, ‖q s i - p s i‖ ≤ E) (hb : ∀ s i, ‖q' s i - conj (p s i)‖ ≤ E) :
    channelPair x y z ν q + channelPair x' y' z' ν q' ≤
      2*C*(share ν Y + 6*E) := by
  have h1 : channelPair x y z ν q ≤ channelPair x y z ν p + C*(3*(2*E)) :=
    h.change (fun i => blend_dist hν (fun s => ha s i))
  have h2 : channelPair x' y' z' ν q' ≤
      channelPair x' y' z' ν (fun s i => conj (p s i)) + C*(3*(2*E)) :=
    h'.change (fun i => blend_dist hν (fun s => hb s i))
  have h3 := Prices.blended hν hC hp h h'
  simp only [channelPair] at *
  linarith only [h1,h2,h3]

end MaxTerm513
end

noncomputable section
namespace MaxTerm513.Packed
open Filter Finset
open scoped Topology

structure Grid where
  K : ℕ
  N : ℕ
  h : ℕ
  d : ℕ
  tab : ℕ → CPair ℕ

structure Record where
  amp : ℕ
  fee : ℕ
  mix : ℕ

def sidx (s : Bool) : ℕ := if s then 0 else 1

namespace Grid
variable (A : Grid)

def m := 2*A.K+2
def half := A.N/2+1
def width := if A.h = 0 then 208 else 576

def index (s : Bool) (k j i : ℕ) := ((sidx s * 3 + k) * A.d + j)*A.m + i
def address (s : Bool) (k : ℕ) := (sidx s * 3 + k) * A.half

def readAmp (x : Record) (s : Bool) (k j i : ℕ) : ℕ :=
  if j < A.d then readWord 25 x.amp (A.index s k j i) else 2^24

def amp (x : Record) (s : Bool) (k j i : ℕ) : ℝ :=
  (A.readAmp x s k j i : ℝ) - 2^24

def price (x : Record) (s : Bool) (k l : ℕ) : ℝ :=
  (2:ℝ)^38 * readWord 23 x.fee (A.address s k + l)

def cosine (i l : ℕ) : ℝ := (readWord 36 (A.tab i).re l:ℝ) - 2^35
def sine (i l : ℕ) : ℝ := (readWord 36 (A.tab i).im l:ℝ) - 2^35
def trig (i l : ℕ) : ℂ := ⟨A.cosine i l,A.sine i l⟩

def wave (x : Record) (k l : ℕ) (s : Bool) (j : ℕ) : ℂ :=
  ∑ i ∈ range A.m, (A.amp x s k j i:ℂ) * A.trig i l

def tablane (b n l i : ℕ) : CLane :=
  let f (t : ℕ) := (Lane.part b n 36 t l).sub (Lane.konst b n (2^35))
  ⟨f (A.tab i).re, f (A.tab i).im⟩

def accumulate (x : Record) (s : Bool) (k j b n l : ℕ) : ℕ → CLane
  | 0 => CPair.zero b n
  | i+1 =>
    let z := A.tablane b n l i
    (accumulate x s k j b n l i).add
      ((z.scale (A.readAmp x s k j i)).sub (z.scale (2^24)))

def waveLane (x : Record) (b n l k : ℕ) (s : Bool) (j : ℕ) : CLane :=
  if j < A.d then A.accumulate x s k j b n l A.m else CPair.zero b n

def priceLane (x : Record) (b n l k : ℕ) (s : Bool) : Lane :=
  (Lane.part b n 23 x.fee (A.address s k + l)).scale (2^38)

def block (x : Record) (n l k : ℕ) :=
  priceCheck A.width n (2^16) A.h x.mix (A.waveLane x A.width n l k)
    (A.priceLane x A.width n l k)

theorem tablane_rep {b : ℕ} (hb : 0 < b) (n l i : ℕ) :
    CRep b n (A.tablane b n l i) (fun a => A.trig i (l+a)) := by
  have e (t : ℕ) := (Rep.part b n 36 t l).sub (Rep.konst hb n (2^35))
  refine ⟨(e _).congr ?_,(e _).congr ?_⟩
  · intro a _
    norm_num [trig,cosine]
  · intro a _
    norm_num [trig,sine]

theorem accumulate_rep {b : ℕ} (hb : 0 < b) (x : Record) (s : Bool) (k j n l t : ℕ) :
    CRep b n (A.accumulate x s k j b n l t)
      (fun a => ∑ i ∈ range t, (A.amp x s k j i:ℂ) * A.trig i (l+a)) := by
  induction t with
  | zero =>
    rw [accumulate]
    exact (CRep.zero hb n).congr (by intros; simp)
  | succ i ih =>
    have h := A.tablane_rep hb n l i
    rw [accumulate]
    refine (ih.add ((h.scale _).sub (h.scale _))).congr ?_
    intro a _
    simp only [sum_range_succ,amp,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_pow,Complex.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat,sub_mul]

theorem wave_rep {b : ℕ} (hb : 0 < b) (x : Record) (n l k : ℕ) (s : Bool) (j : ℕ) :
    CRep b n (A.waveLane x b n l k s j) (fun i => A.wave x k (l+i) s j) := by
  rw [waveLane]
  split
  · exact A.accumulate_rep hb x s k j n l A.m
  · rename_i hj
    refine (CRep.zero hb n).congr ?_
    intro i _
    norm_num [wave,amp,readAmp,hj]

theorem price_rep (x : Record) (b n l k : ℕ) (s : Bool) :
    Rep b n (A.priceLane x b n l k s) (fun i => A.price x s k (l+i)) := by
  refine ((Rep.part b n 23 x.fee (A.address s k + l)).scale (2^38)).congr ?_
  intro i _
  norm_num [price,add_assoc]

theorem block_ok {x : Record} {n l k : ℕ} (hn : 0 < n) (hc : A.block x n l k = true)
    {i : ℕ} (hi : i < n) :
    Prices ((A.h:ℝ)/5) (A.wave x k (l+i)) (fun s => A.price x s k (l+i)) := by
  have hb : 0 < A.width := by unfold width; split <;> decide
  exact priceCheck_ok (Y := fun j s => A.price x s k (l+j))
    (p := fun j => A.wave x k (l+j)) hb hn (by decide : 0 < 2^16)
    (A.wave_rep hb x n l k) (A.price_rep x A.width n l k) hc i hi

def strip (x : Record) (k : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => strip x k j && A.block x 16 (j*16) k

def row (x : Record) (k : ℕ) :=
  A.strip x k (A.N/32) && A.block x 1 (A.N/2) k

def check (x : Record) := A.row x 0 && A.row x 1 && A.row x 2

theorem strip_ok {x : Record} {k t : ℕ} (h : A.strip x k t = true) {l : ℕ} (hl : l < t*16) :
    Prices ((A.h:ℝ)/5) (A.wave x k l) (fun s => A.price x s k l) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [strip,Bool.and_eq_true] at h
    by_cases he : l < t*16
    · exact ih h.1 he
    · rw [show l = t*16+(l-t*16) by omega]
      exact A.block_ok (by decide) h.2 (by omega)

theorem check_ok {x : Record} (ht : A.N / 2 = A.N / 32 * 16) (h : A.check x = true)
    {k l : ℕ} (hk : k < 3) (hl : l ≤ A.N/2) :
    Prices ((A.h:ℝ)/5) (A.wave x k l) (fun s => A.price x s k l) := by
  simp only [check,Bool.and_eq_true] at h
  have hc : A.row x k = true := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  rw [row,Bool.and_eq_true] at hc
  rcases hl.eq_or_lt with h'|h'
  · rw [h']
    exact A.block_ok (by decide) hc.2 (i := 0) (by decide)
  exact A.strip_ok hc.1 (by omega)

end Grid
end MaxTerm513.Packed
end
