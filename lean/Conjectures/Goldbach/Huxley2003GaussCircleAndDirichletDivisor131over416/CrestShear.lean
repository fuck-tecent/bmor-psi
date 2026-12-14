import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.CrestSharp

/-!
Same-denominator alias control. For each nonzero shear l, put d=q|l|.
The active horizontal difference is t√q(√(b+d)-√b)+constant modulo one.
The fourth derivative of the original square-root phase controls the
third derivative of this difference by the mean value theorem. Cubic
Weyl descent plus triangular-kernel majorization bounds all b in each
complete stripe, without imposing any residue class on b. Zero shear
is precisely diagonal. The nonzero determinant-entry contribution is
the separate off-axis RiderMoment bound.
-/

/- VisorDamp2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Visor

variable {B t q X M R : ℝ} {d l r n : ℕ}


/-- X is the desired gain on a complete b interval of length ≍B.
We permit generous absolute slack, and will only invoke Weyl for X≥ 10²⁰. -/
structure Damp (B t q X M : ℝ) (d : ℕ) : Prop where
  bulk : 1≤ B
  time : 0< t
  lead : 0< q
  gain : 0< X
  sample : X≤ M
  size : X^2≤ B
  jump : 1≤ d
  short : (d:ℝ)≤ B/32
  ceiling : X^14*t^2*q*d^2≤ 10^120*B^7
  floor : X^4*B^3≤ 10^40*t^2*q*d^2

def cut (X : ℝ) := X/10^20
def amplitude (n : ℕ) (t q R : ℝ) := n*t*Real.sqrt q/(2*Real.sqrt R)
def strength (n : ℕ) (t q R : ℝ) (d : ℕ) := amplitude n t q R/(32*R^3)*d

namespace Damp
variable (g : Damp B t q X M d)
include g

theorem lower (h1 : B/16≤ R) : 0< R := by linarith only [g.bulk,h1]

theorem strength_pos (h1 : B/16≤ R) (hn : 1≤ n) : 0< strength n t q R d := by
  have hh := g.lower h1
  have ht := g.time
  have hq := g.lead
  have hd := g.jump
  unfold strength amplitude
  positivity

theorem normalized (h1 : B/16≤ R) (n : ℕ) :
    (strength n t q R d)^2*(64^2*R^7)=(n:ℝ)^2*t^2*q*d^2 := by
  have hr := g.lower h1
  unfold strength amplitude
  rw [mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt g.lead.le,
    mul_pow (2:ℝ),Real.sq_sqrt hr.le]
  field_simp;ring

theorem front (h1 : B/16≤ R) (hn : 1≤ n) (hu : (n:ℝ)≤ cut X) :
    strength n t q R d*(cut X)^6≤ 1 := by
  have hr := g.lower h1
  have hx := g.gain
  have hq := g.lead
  have hl := g.strength_pos h1 hn
  have hB := g.bulk
  have hc : 0< cut X := by unfold cut;positivity
  apply le_of_sq_le_sq _ zero_le_one
  apply le_of_mul_le_mul_right _ (show 0< 64^2*R^7 by positivity)
  rw [mul_pow,←pow_mul,mul_right_comm, g.normalized h1]
  calc
    _ ≤ (cut X)^2*t^2*q*(d:ℝ)^2*(cut X)^(6*2) := by gcongr
    _ = (X^14*t^2*q*(d:ℝ)^2)/(10^20)^14 := by unfold cut;ring
    _ ≤ 10^120*(16*R)^7/(10^20)^14 :=
      div_le_div_of_nonneg_right
        (g.ceiling.trans (by gcongr;linarith only [h1])) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,one_pow,one_mul]
      linarith only [show 0≤ R^7 by positivity]

theorem rear (h1 : B/16≤ R) (h2 : R≤ 64*B) (hn : 1≤ n) :
    (cut X)^2≤ 32*R^2*strength n t q R d := by
  have hr := g.lower h1
  have hB := g.bulk
  have hq := g.lead
  have hl := g.strength_pos h1 hn
  have he : 4*(cut X)^4*R^3≤(n:ℝ)^2*t^2*q*d^2 := by
    calc
      _ ≤ 4*(cut X)^4*(64*B)^3 := by gcongr
      _ = (4*64^3)/(10^20)^4*(X^4*B^3) := by unfold cut;ring
      _ ≤ (4*64^3)/(10^20)^4*(10^40*t^2*q*(d:ℝ)^2) :=
        mul_le_mul_of_nonneg_left g.floor (by positivity)
      _ = ((4*64^3)/(10^20)^4*10^40)*t^2*q*(d:ℝ)^2 := by ring
      _ ≤ _ := by
        have hc : (4*64^3)/(10^20)^4*10^40≤(n:ℝ)^2 :=
          (by norm_num : (4*64^3:ℝ)/(10^20)^4*10^40≤ 1).trans
            (one_le_pow₀ (by exact_mod_cast hn))
        gcongr
  rw [←g.normalized h1 n] at he
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0< 4*R^3 by positivity)
  linarith only [he]

end Damp

end Visor
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- VisorCubic2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Visor

variable {B t q X M R : ℝ} {d l r n : ℕ}


def chord (t q : ℝ) (d : ℕ) (z : ℝ) (b : ℕ) :=
  t*Real.sqrt q*(Real.sqrt ((b:ℝ)+d)-Real.sqrt b)+z

def kernel (n : ℕ) (t q R : ℝ) (x : ℝ) :=
  2*amplitude n t q R*Real.sqrt R*Real.sqrt (x+0)

theorem kernel_eq (n : ℕ) (t q R : ℝ) (h : 0< R) (x : ℝ) :
    kernel n t q R x=n*t*Real.sqrt q*Real.sqrt x := by
  rw [kernel,amplitude,add_zero]
  field_simp

theorem shift_freq (l r n : ℕ) (t q R : ℝ) (hr : 0< R) (d : ℕ) (z : ℝ) :
    ‖freq (Icc l r) (chord t q d z) n‖ =
    ‖oscFront (deltaStep (kernel n t q R) d) l r‖ := by
  have he : freq (Icc l r) (chord t q d z) n =
      e (n*z)*oscFront (deltaStep (kernel n t q R) d) l r := by
    rw [freq,oscFront,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [←e_add,deltaStep,kernel_eq _ _ _ _ hr,kernel_eq _ _ _ _ hr,chord]
    congr 1;ring
  rw [he,norm_mul,norm_e,one_mul]

namespace Damp
variable (g : Damp B t q X M d)
include g

theorem qualified (hh : 1≤ cut X) (h1 : B/16≤ R) :
    16≤ R ∧ cut X^2 ≤ R := by
  have hs := g.size
  rw [cut] at hh ⊢
  have hx : 10^20≤ X := by linarith only [hh]
  have h2 := pow_le_pow_left₀ (by norm_num) hx 2
  constructor <;> linarith only [h2,hs,h1]

theorem cubic (hh : 1≤ cut X) (h1 : B/16≤ R) (h2 : R≤ 64*B)
    (hl : R/8≤ l) (hr : (r:ℝ)+d≤ 2*R)
    (hn : 1≤ n) (hu : (n:ℝ)≤ cut X) (z : ℝ) :
    ‖freq (Icc l r) (chord t q d z) n‖ ≤ 10^11*B/cut X := by
  have hc := zero_lt_one.trans_le hh
  have hr0 := g.lower h1
  have hb := g.bulk
  by_cases hlr : l≤ r
  swap
  · rw [freq,Icc_eq_empty_of_lt (not_le.mp hlr),sum_empty,norm_zero]
    positivity
  have hl0 : 1≤ l := by
    have hh : (0:ℝ)< l := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast hh
  have hq := g.lead
  have ht := g.time
  have ha : 0< amplitude n t q R := by unfold amplitude;positivity
  have hjet : OscJet 4 (kernel n t q R) l (r+d)
      (amplitude n t q R/(32*R^3)) := by
    exact sqrt_jet4 hl0 le_rfl ha hr0 (by simpa only [add_zero] using hl)
      (by simpa only [add_zero,Nat.cast_add] using hr)
  have hj := shift_jet g.jump (show l+d≤ r+d by omega) hjet
  rw [Nat.add_sub_cancel] at hj
  rw [shift_freq l r n t q R hr0]
  have hw := g.qualified hh h1
  refine (cubic_descent hl0 hlr (by linarith only [hr,Nat.cast_nonneg (α:=ℝ) d] : (r:ℝ)≤ 2*R)
    hw.1 hh hw.2 (g.strength_pos h1 hn) (g.front h1 hn hu) (g.rear h1 h2 hn) hj).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [h2,hb]) hc.le

theorem prefix_bound (hh : 1≤ cut X) (h1 : B/16≤ R) (h2 : R≤ 64*B)
    (hl : R/8≤ l) (hr : (r:ℝ)+d≤ 2*R) (z : ℝ) :
    Prefix (Icc l r) (chord t q d z) ⌊cut X⌋₊ (10^11*B/cut X) := by
  intro L hL hL'
  refine (norm_sum_le _ _).trans ?_
  have hs (n) (hn : n ∈ Icc 1 L) :
      ‖freq (Icc l r) (chord t q d z) n‖ ≤ 10^11*B/cut X := by
    obtain ⟨hn,hu⟩ := mem_Icc.mp hn
    exact g.cubic hh h1 h2 hl hr hn
      ((Nat.cast_le.mpr (hu.trans hL')).trans (Nat.floor_le (by linarith only [hh]))) z
  exact (sum_le_sum hs).trans_eq (by simp [Nat.card_Icc,nsmul_eq_mul])

theorem stripe (hh : 1≤ cut X) (h1 : B/16≤ R) (h2 : R≤ 64*B)
    (hl : R/8≤ l) (hr : (r:ℝ)+d≤ 2*R) (z : ℝ) :
    ((near (Icc l r) (chord t q d z) (1/M)).card:ℝ) ≤ 10^33*B/X := by
  have hx := g.gain
  have hm := hx.trans_le g.sample
  have hb := g.bulk
  have hk : 1≤⌊cut X⌋₊ := Nat.le_floor (by simpa using hh)
  have hl' := Nat.lt_floor_add_one (cut X)
  have hk' : (1:ℝ)≤⌊cut X⌋₊ := by exact_mod_cast hk
  have hs : ((Icc l r).card:ℝ)≤ 130*B := by
    have hc : (Icc l r).card ≤ r+1 := by rw [Nat.card_Icc];omega
    have hc' : ((Icc l r).card:ℝ)≤((r+1:ℕ):ℝ) := Nat.cast_le.mpr hc
    push_cast at hc'
    linarith only [hc',hr,Nat.cast_nonneg (α:=ℝ) d,h2,hb]
  refine (near_bound _ _ hk (by positivity) (g.prefix_bound hh h1 h2 hl hr z)
    (by positivity)).trans ?_
  have h3 : ((Icc l r).card:ℝ)/⌊cut X⌋₊ ≤ 260*B/cut X := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul hs (by linarith only [hl',hk'] : cut X≤ 2*⌊cut X⌋₊)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h4 : ((Icc l r).card:ℝ) * (1/M) ≤ 130*B/X := by
    rw [←mul_div_assoc,mul_one]
    exact div_le_div₀ (by positivity) hs hx g.sample
  have h5 : 10^11*B/cut X=10^31*B/X := by unfold cut;ring
  rw [h5,show 260*B/cut X=260*10^20*B/X by unfold cut;ring] at *
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [h3,h4,show 0≤ B*X⁻¹ by positivity]

end Damp

end Visor
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- VisorRow -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Visor

variable {B t q X M R : ℝ} {d l r n : ℕ}


theorem band_cover {x y : ℝ} (h0 : 0≤ x) (h : x≤ y) (n : ℕ) (hy : y≤ x*2^n) :
    ∃ j ∈ range (n+1),x*2^j≤ y ∧ y≤ 2*(x*2^j) := by
  induction n with
  | zero => exact ⟨0,mem_range.mpr (by decide),by simpa only [pow_zero,mul_one] using h,
      by simp only [pow_zero,mul_one] at *;linarith only [h0,h,hy]⟩
  | succ n ih =>
    by_cases hh : y≤ x*2^n
    · obtain ⟨j,hj,h1,h2⟩ := ih hh
      exact ⟨j,mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _)),h1,h2⟩
    exact ⟨n,mem_range.mpr (by omega),(not_le.mp hh).le,by rw [pow_succ] at hy;linarith only [hy]⟩

def zone (B : ℝ) (j : ℕ) := (B/32)*2^j
def stripes (B t q M : ℝ) (d : ℕ) (z : ℝ) (j : ℕ) :=
  near (Icc ⌈zone B j⌉₊ ⌊2*zone B j⌋₊) (chord t q d z) (1/M)

theorem Damp.row (g : Damp B t q X M d) {J : Finset ℕ} {z : ℝ}
    (hh : ∀ b ∈ J, B/32≤ b ∧ (b:ℝ)≤ 32*B ∧ distToInt (chord t q d z b)≤ 1/M) :
    (J.card:ℝ) ≤ 10^35*B/X := by
  have hx := g.gain
  have hb := g.bulk
  by_cases hh' : 1≤ cut X
  swap
  · have hj : J ⊆ range (⌊32*B⌋₊+1) := fun b h => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor (hh _ h).2.1))
    have h1 := card_le_card hj
    rw [card_range] at h1
    have h2 : (J.card:ℝ) ≤ 33*B := by
      have h3 : (J.card:ℝ) ≤ ((⌊32*B⌋₊+1:ℕ):ℝ) := Nat.cast_le.mpr h1
      push_cast at h3
      linarith only [h3,Nat.floor_le (by positivity : 0≤ 32*B),hb]
    rw [cut] at hh'
    rw [le_div_iff₀ hx]
    exact (mul_le_mul h2 (by linarith only [hh'] : X≤ 10^20) hx.le
      (by positivity)).trans (by linarith only [hb])
  let S := fun j : ℕ => stripes B t q M d z j
  have hj : J ⊆ (range 11).biUnion S := by
    intro b h
    obtain ⟨h1,h2,h3⟩ := hh b h
    obtain ⟨j,hj,h4,h5⟩ := band_cover (by positivity) h1 10 (by norm_num;linarith only [h2])
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.ceil_le.mpr h4,Nat.le_floor h5⟩,h3⟩⟩
  have hs (j) (hj : j ∈ range 11) : ((S j).card:ℝ) ≤ 10^33*B/X := by
    have h1 : B/32 ≤ zone B j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : zone B j ≤ 32*B :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤ 2)
        (show j≤ 10 from Nat.le_of_lt_succ (mem_range.mp hj))) (show 0≤ B/32 by positivity)).trans_eq
          (by ring)
    have h0 : 0< zone B j := lt_of_lt_of_le (by positivity) h1
    refine g.stripe (R:=2*zone B j) hh' (by linarith only [h1])
      (by linarith only [h2]) ?_ ?_ z
    · linarith only [Nat.le_ceil (zone B j),h0]
    linarith only [Nat.floor_le (by positivity : 0≤ 2*zone B j),h1,g.short,h0]
  have h4 : J.card ≤ ∑ j ∈ range 11,(S j).card := (card_le_card hj).trans card_biUnion_le
  refine ((Nat.cast_le (α:=ℝ)).mpr h4).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  field_simp
  norm_num


end Visor
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- VisorGuard -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

variable {D R t X M E T β : ℝ} {J : Finset Rider} {W : Finset Duo} {p : Duo}


structure Guard (D R t X M E : ℝ) : Prop where
  dim : 1≤ D
  size : 1≤ R
  time : 0< t
  gain : 0< X
  spread : 0< E
  sample : X≤ M
  slim : X^2≤ D*R
  short : 64*E≤ D
  ceiling : 8*X^14*t^2*E^2≤ 10^120*D^7*R^4
  floor : X^4*D^3≤ 10^40*t^2

theorem Guard.damp (g : Guard D R t X M E) {q : ℤ} {d : ℕ}
    (hq : R≤ q) (hq' : (q:ℝ)≤ 2*R) (h1 : R≤ d) (h2 : (d:ℝ)≤ E*q) :
    Visor.Damp (D*R) t q X M d := by
  have hR := g.size
  have hD := g.dim
  have hq0 : (0:ℝ)< q := lt_of_lt_of_le (by positivity) hq
  have he := g.spread
  have h3 : (d:ℝ)≤ E*(2*R) := h2.trans (mul_le_mul_of_nonneg_left hq' he.le)
  refine ⟨one_le_mul_of_one_le_of_one_le hD hR,g.time,hq0,g.gain,g.sample,g.slim,
    by exact_mod_cast hR.trans h1,?_,?_,?_⟩
  · linarith only [h3,mul_le_mul_of_nonneg_right g.short (show 0≤ R by positivity)]
  · calc
      _ ≤ X^14*t^2*(2*R)*(E*(2*R))^2 := by gcongr
      _ = 8*X^14*t^2*E^2*R^3 := by ring
      _ ≤ 10^120*D^7*R^4*R^3 := mul_le_mul_of_nonneg_right g.ceiling (by positivity)
      _ = _ := by ring
  calc
    _ = X^4*D^3*(R*R^2) := by ring
    _ ≤ 10^40*t^2*((q:ℝ)*(d:ℝ)^2) :=
      mul_le_mul g.floor (by gcongr) (by positivity) (by positivity)
    _ = _ := by ring

def drift (t β : ℝ) (p : Duo) :=
  t*(Real.sqrt p.2.level-Real.sqrt p.1.level)+β*((p.2.b:ℝ)-p.1.b)

theorem drift_swap (t β : ℝ) (p : Duo) : drift t β p.swap= -drift t β p := by
  simp only [drift,Prod.fst_swap,Prod.snd_swap];ring

def facing (J : Finset Rider) (t β M E : ℝ) (p : Duo) : Prop :=
  p.1 ∈ J ∧ p.2 ∈ J ∧ p.1.q=p.2.q ∧
  (∃ l : ℤ,0< l ∧ (l:ℝ)≤ E ∧ p.2.b=l*p.1.q+p.1.b) ∧
  distToInt (drift t β p)≤ 1/M

def shiftId (p : Duo) := (p.2.b-p.1.b)/p.1.q

theorem facing.step' (h : facing J t β M E p) (hp : 0< p.1.q) :
    0< shiftId p ∧ (shiftId p:ℝ)≤ E ∧ p.2.b=shiftId p*p.1.q+p.1.b := by
  obtain ⟨_,_,_,⟨l,h1,h2,h3⟩,_⟩ := h
  have he : shiftId p=l := by
    rw [shiftId,h3,add_sub_cancel_right,Int.mul_ediv_cancel _ hp.ne']
  rw [he]
  exact ⟨h1,h2,h3⟩

theorem facing.chord (h : facing J t β M E p)
    (hb : 0≤ p.1.b) {q : ℤ} {d : ℕ} (hq : 0< q)
    (he : p.1.q=q) (hd : p.2.b=(d:ℤ)+p.1.b) :
    distToInt (Visor.chord t q d (β*d) p.1.b.toNat)≤ 1/M := by
  have h1 : (0:ℝ)≤ q := by exact_mod_cast hq.le
  have h2 : (((p.1.b.toNat:ℕ)):ℝ)=(p.1.b:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hb]
  have hh : drift t β p = Visor.chord t q d (β*d) p.1.b.toNat := by
    rw [drift,level,level,←h.2.2.1,he,hd,Visor.chord,h2,Real.sqrt_mul h1,Real.sqrt_mul h1]
    rw [Int.cast_add,Int.cast_natCast,add_comm (d:ℝ)]
    ring
  exact hh ▸ h.2.2.2.2


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- VisorForward2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

variable {D R t X M E T β : ℝ} {J : Finset Rider} {W : Finset Duo} {p : Duo}


theorem Fleet.forward_slice (h : Fleet D R J) (g : Guard D R t X M E)
    (hw : ∀ p ∈ W,facing J t β M E p) {q l : ℤ}
    (hf : ∀ p ∈ W,p.1.q=q)
    (hs : ∀ p ∈ W,shiftId p=l) :
    (W.card:ℝ) ≤ 10^35*(D*R)/X := by
  have hd := g.dim
  have hr := g.size
  have he := g.spread
  have hx := g.gain
  have hd' := zero_lt_one.trans_le hd
  have hr' := zero_lt_one.trans_le hr
  rcases W.eq_empty_or_nonempty with hem|⟨p,hp⟩
  · rw [hem,card_empty,Nat.cast_zero];positivity
  have hq : R≤ q := by rw [←hf p hp];exact (h.mark _ (hw p hp).1).qlo
  have hq' : (q:ℝ)≤ 2*R := by rw [←hf p hp];exact (h.mark _ (hw p hp).1).qhi
  have hq0 : 0< q := by exact_mod_cast hr'.trans_le hq
  have step (y) (hy : y ∈ W) : 0< l ∧ (l:ℝ)≤ E ∧ y.2.b=l*q+y.1.b := by
    have hh := (hw y hy).step' (by rw [hf y hy];exact hq0)
    rwa [hs y hy,hf y hy] at hh
  have hl := (step p hp).1
  have hl' := (step p hp).2.1
  let d := (l*q).toNat
  have hm : (d:ℤ)=l*q := Int.toNat_of_nonneg (by positivity)
  have hm' : (d:ℝ)=l*(q:ℝ) := by rw [←Int.cast_natCast,hm,Int.cast_mul]
  have h1 : R≤(d:ℝ) := by
    rw [hm']
    exact hq.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hl))
  have h2 : (d:ℝ)≤ E*q := by rw [hm'];exact mul_le_mul_of_nonneg_right hl' (by positivity)
  have h3 := g.damp hq hq' h1 h2
  let b := fun y : Duo => y.1.b.toNat
  have h4 (y) (hy : y ∈ W) : 0≤ y.1.b := by
    exact_mod_cast ((h.mark _ (hw y hy).1).bpos hr' hd').le
  have h5 (y) (hy : y ∈ W) : (b y:ℤ)=y.1.b := Int.toNat_of_nonneg (h4 y hy)
  have hi : Set.InjOn b W := by
    intro y hy z hz hb
    have hb' : y.1.b=z.1.b := by rw [←h5 y hy,hb,h5 z hz]
    have he := (hf y hy).trans (hf z hz).symm
    refine Prod.ext (h.inj _ (hw y hy).1 _ (hw z hz).1 he hb')
      (h.inj _ (hw y hy).2.1 _ (hw z hz).2.1 ?_ ?_)
    · rw [←(hw y hy).2.2.1,←(hw z hz).2.2.1,he]
    rw [(step y hy).2.2,(step z hz).2.2,hb']
  rw [←card_image_of_injOn hi]
  refine h3.row (z:=β*d) ?_
  intro k hk
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
  have hy' := h.mark _ (hw y hy).1
  have h6 : (b y:ℝ)=(y.1.b:ℝ) := by rw [←Int.cast_natCast,h5 y hy]
  refine ⟨by rw [h6];exact hy'.blo,by rw [h6,←mul_assoc];exact hy'.bhi,
    (hw y hy).chord (h4 y hy) hq0 (hf y hy) ?_⟩
  rw [hm,(step y hy).2.2]

theorem Fleet.forward (h : Fleet D R J) (g : Guard D R t X M E)
    (hw : ∀ p ∈ W,facing J t β M E p) :
    (W.card:ℝ) ≤ 10^36*D*R^2*E/X := by
  have hd := g.dim
  have hr := g.size
  have he := g.spread
  have hx := g.gain
  let Q := fun p : Duo => p.1.q
  have hc : ((W.image Q).card:ℝ) ≤ 5*R :=
    (pack_int_image Q (by positivity : 0≤ 2*R) (fun p hp => by
      have m := h.mark _ (hw p hp).1
      rw [abs_of_pos (m.qpos (by positivity))]
      exact m.qhi)).trans (by linarith only [hr])
  refine le_trans (b:=5*R*(E*(10^35*(D*R)/X))) ?_ ?_
  swap
  · field_simp
    norm_num
  refine pack_fibers Q (by positivity) hc ?_
  intro V hv q _ hf
  have h1 (y) (hy : y ∈ V) : 0< shiftId y ∧ (shiftId y:ℝ)≤ E := by
    have hm := h.mark _ (hw y (hv hy)).1
    have hq : 0< y.1.q := by exact_mod_cast hm.qpos (by positivity)
    have h2 := (hw y (hv hy)).step' hq
    exact ⟨h2.1,h2.2.1⟩
  have h2 : ((V.image shiftId).card:ℝ)≤ E := by
    have ht : V.image shiftId ⊆ Icc (1:ℤ) ⌊E⌋ := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨(h1 y hy).1,Int.le_floor.mpr (h1 y hy).2⟩
    have hl := card_le_card ht
    rw [Int.card_Icc] at hl
    have hh : 0≤⌊E⌋ := Int.floor_nonneg.mpr he.le
    have h3 : ((V.image shiftId).card:ℤ)≤⌊E⌋ := by omega
    exact (Int.cast_le.mpr h3 : (((V.image shiftId).card:ℤ):ℝ)≤_).trans (Int.floor_le E)
  refine pack_fibers shiftId (by positivity) h2 ?_
  intro U hu l _ hs
  exact h.forward_slice g (fun _ h => hw _ (hv (hu h))) (fun _ h => hf _ (hu h)) hs


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- VisorLock2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Rider

variable {D R t X M E T β : ℝ} {J : Finset Rider} {W : Finset Duo} {p : Duo}


structure Close (J : Finset Rider) (t β M E T R : ℝ) (p : Duo) : Prop where
  fst : p.1 ∈ J
  snd : p.2 ∈ J
  level : |p.2.level-p.1.level|≤ E*R^2
  plane : |((motion p).r:ℝ)|≤ T
  axis : p.1.q=p.2.q → distToInt (drift t β p)≤ 1/M

theorem Close.orient (c : Close J t β M E T R p) (h : Fleet D R J)
    (hr : (motion p).r=0) :
    facing J t β M E p ∨ facing J t β M E p.swap ∨ p.1=p.2 := by
  have hD := zero_lt_one.trans_le h.hD
  have hR : 0< R := by linarith only [h.hR]
  let b := (motion p).b
  have h1 := h.mark _ c.fst
  have h2 := h.mark _ c.snd
  obtain ⟨hu,hv,hw⟩ := on_bound h1 h2 hR rfl hr
    (T:=E*R^2/D) (by rw [mul_div_cancel₀ _ hD.ne']; exact c.level)
  have h3 : |(b:ℝ)|≤ E := hw.trans_eq (by field_simp)
  have hx := rel_top h1.unimod p.2
  have hy := rel_bot h1.unimod p.2
  change (motion p).q*p.1.q+(motion p).r*p.1.b=p.2.q at hx
  change b*p.1.q+(motion p).s*p.1.b=p.2.b at hy
  change (motion p).q=1 at hu
  change (motion p).s=1 at hv
  rw [hu,one_mul,hr,zero_mul,add_zero] at hx
  rw [hv,one_mul] at hy
  rcases lt_trichotomy 0 b with hb|hb|hb
  · exact Or.inl ⟨c.fst,c.snd,hx,⟨b,hb, (le_abs_self _).trans h3,hy.symm⟩,c.axis hx⟩
  · rw [←hb,zero_mul,zero_add] at hy
    exact Or.inr (Or.inr (h.inj _ c.fst _ c.snd hx hy))
  · refine Or.inr (Or.inl ⟨c.snd,c.fst,hx.symm,⟨-b,neg_pos.mpr hb,?_,?_⟩,?_⟩)
    · rw [Int.cast_neg]; exact (neg_le_abs _).trans h3
    · simp only [Prod.fst_swap,Prod.snd_swap]
      rw [←hy,←hx]
      ring
    rw [drift_swap,distToInt_neg]
    exact c.axis hx

theorem Fleet.parallel (h : Fleet D R J) (g : Guard D R t X M E)
    (hw : ∀ p ∈ W,Close J t β M E T R p) (h0 : ∀ p ∈ W,(motion p).r=0) :
    (W.card:ℝ) ≤ 132*D*R^2+2*10^36*D*R^2*E/X := by
  classical
  let F := fun p => facing J t β M E p
  let Y := W.filter F
  let Z := W.filter (fun p => F p.swap)
  have h1 : W ⊆ J.diag ∪ (Y ∪ Z) := by
    intro p hp
    rcases (hw p hp).orient h (h0 p hp) with hc|hc|hc
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hp,hc⟩))))
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,hc⟩))))
    exact mem_union.mpr (Or.inl (mem_diag.mpr ⟨(hw p hp).fst,hc⟩))
  have h2 : W.card≤ J.card+(Y.card+Z.card) := by
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    rw [diag_card]
    exact Nat.add_le_add le_rfl (card_union_le Y Z)
  have h3 : (Y.card:ℝ)≤ 10^36*D*R^2*E/X :=
    h.forward (β:=β) g (fun _ hp => (mem_filter.mp hp).2)
  have h4 : (Z.card:ℝ)≤ 10^36*D*R^2*E/X := by
    rw [←card_image_of_injective Z Prod.swap_injective]
    refine h.forward (β:=β) g ?_
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hp).2
  have h5 := (Nat.cast_le (α:=ℝ)).mpr h2
  push_cast at h5
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [h3,h4,h5,h.card]

theorem Fleet.locked (h : Fleet D R J) (g : Guard D R t X M E)
    (hw : ∀ p ∈ W,Close J t β M E T R p) (hT : 0≤ T) (ht : E*R^2≤ D*T) :
    (W.card:ℝ) ≤ 132*D*R^2+2*10^36*D*R^2*E/X+7500000*D^2*T^2 := by
  let p := fun y : Duo => (motion y).r=0
  rw [←card_filter_add_card_filter_not (s:=W) p,Nat.cast_add]
  refine add_le_add (h.parallel (T:=T) (β:=β) g
    (fun y hy => hw y (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2))
    (h.off hT ?_ (fun _ hy => (mem_filter.mp hy).2))
  intro y hy
  have hc := hw y (mem_filter.mp hy).1
  exact ⟨hc.fst,hc.snd,hc.level.trans ht,hc.plane⟩

theorem Fleet.recurrence {κ : Type*} [DecidableEq κ] {S : Finset κ}
    (h : Fleet D R J) (g : Guard D R t X M E)
    (hT : 0≤ T) (ht : E*R^2≤ D*T) (ξ : Rider → κ) (hξ : ∀ x ∈ J,ξ x ∈ S)
    (hc : ∀ x ∈ J,∀ y ∈ J,ξ x=ξ y → Close J t β M E T R (x,y)) :
    repeats J S ξ ≤ 132*D*R^2+2*10^36*D*R^2*E/X+7500000*D^2*T^2 := by
  rw [pack_pairs J ξ hξ]
  refine h.locked (β:=β) g ?_ hT ht
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact hc _ ha _ hb he


end Rider
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
