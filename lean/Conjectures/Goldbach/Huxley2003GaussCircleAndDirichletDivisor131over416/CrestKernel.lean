import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr


noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


/-- A finite sampling plane whose labels are orthogonal inside a prescribed
alias-free region. No completeness of the characters is required. -/
structure Plane (X Γ : Type*) [AddCommGroup Γ] where
  P : Finset X
  tone : Γ → X → ℂ
  good : Γ → Prop
  size : 1 ≤ P.card
  unit : ∀ n p, ‖tone n p‖=1
  zero : ∀ p,tone 0 p = 1
  add : ∀ n m p,tone (n+m) p=tone n p*tone m p
  orth : ∀ n m, good n → good m → n≠m →
    ∑ p ∈ P,tone n p * conj (tone m p) = 0

namespace Plane
variable (g : Plane X Γ)

theorem norm (n : Γ) (p : X) : g.tone n p * conj (g.tone n p)=1 := by
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,g.unit]

theorem neg (n : Γ) (p : X) : g.tone (-n) p=conj (g.tone n p) := by
  apply mul_left_cancel₀ (show g.tone n p ≠ 0 by
    intro h;simpa [h] using g.unit n p)
  rw [←g.add,add_neg_cancel,g.zero,g.norm]

theorem sub (n m : Γ) (p : X) : g.tone (n-m) p=g.tone n p * conj (g.tone m p) := by
  rw [sub_eq_add_neg,g.add,g.neg]

open scoped Classical in
theorem basis {n m : Γ} (hn : g.good n) (hm : g.good m) :
    ∑ p ∈ g.P,g.tone n p * conj (g.tone m p)=if n=m then (g.P.card:ℂ) else 0 := by
  split
  · subst m;simp [g.norm]
  exact g.orth n m hn hm ‹_›

inductive Band (S : Γ → Prop) : (X → ℂ) → Prop
| atom (ξ : Γ) (hs : S ξ) : Band S (g.tone ξ)
| empty : Band S 0
| plus {f h : X → ℂ} : Band S f → Band S h → Band S (f+h)
| scale (c : ℂ) {f : X → ℂ} : Band S f → Band S (fun p => c*f p)

namespace Band
variable {g : Plane X Γ} {S T R : Γ → Prop} {f h : X → ℂ}
theorem mono (hf : g.Band S f) (hs : ∀ ξ,S ξ → T ξ) : g.Band T f := by
  induction hf with
  | atom ξ hx => exact atom ξ (hs ξ hx)
  | empty => exact empty
  | plus _ _ u v => exact plus u v
  | scale c _ v => exact scale c v

theorem sum {ι : Type*} {A : Finset ι} {w : ι → X → ℂ}
    (hw : ∀ i ∈ A,g.Band S (w i)) :
    g.Band S (fun p => ∑ i ∈ A,w i p) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using! (empty : g.Band S 0)
  | @insert i A hi ih =>
    simpa only [sum_insert hi,Pi.add_def] using
      (plus (hw i (mem_insert_self _ _)) (ih (fun k hk => hw k (mem_insert_of_mem hk))))

theorem prod (hf : g.Band S f) (hh : g.Band T h) (ht : ∀ x,S x → ∀ y,T y → R (x-y)) :
    g.Band R (fun p => f p * conj (h p)) := by
  induction hf with
  | atom ξ hx =>
    induction hh with
    | atom η hy => simpa only [←g.sub] using (atom (g:=g) (S:=R) (ξ-η) (ht ξ hx η hy))
    | empty => simpa using! (empty : g.Band R 0)
    | plus _ _ u v => simpa only [Pi.add_apply,map_add,mul_add,Pi.add_def] using plus u v
    | scale c _ v =>
      simpa only [map_mul,mul_left_comm,mul_assoc] using scale (conj c) v
  | empty => simpa using! (empty : g.Band R 0)
  | plus _ _ u v => simpa only [Pi.add_apply,add_mul,Pi.add_def] using plus u v
  | scale c _ v => simpa only [mul_assoc] using scale c v

theorem orth (hf : g.Band S f) (hh : g.Band T h) (hs : ∀ x,S x → g.good x)
    (ht : ∀ y,T y → g.good y) (hd : ∀ x,S x → ¬T x) :
    ∑ p ∈ g.P,f p * conj (h p) = 0 := by
  induction hf with
  | atom ξ hx =>
    induction hh with
    | atom η hy => exact g.orth ξ η (hs ξ hx) (ht η hy) (fun he => hd ξ hx (he.symm ▸ hy))
    | empty => simp
    | plus _ _ u v => simp only [Pi.add_apply,map_add,mul_add,sum_add_distrib,u,v,add_zero]
    | scale c _ v =>
      simp only [map_mul,mul_left_comm (g.tone ξ _) (conj c),←Finset.mul_sum,v,mul_zero]
  | empty => simp
  | plus _ _ u v => simp only [Pi.add_apply,add_mul,sum_add_distrib,u,v,add_zero]
  | scale c _ v => simp only [mul_assoc,←Finset.mul_sum,v,mul_zero]

end Band
end Plane

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


namespace Plane
variable (g : Plane X Γ)

def wave (T : Finset Γ) (p q : X) :=
  ∑ ξ ∈ T,g.tone ξ p * conj (g.tone ξ q)
def mask (a : Γ) (C B : Finset Γ) (p q : X) :=
  g.tone a p * conj (g.tone a q) * g.wave C p q * conj (g.wave B p q)

theorem mask_sum (a : Γ) (C B : Finset Γ) (p q : X) :
    g.mask a C B p q = ∑ b ∈ B,∑ c ∈ C,
      g.tone (a+c-b) p * conj (g.tone (a+c-b) q) := by
  rw [mask,wave,wave,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  simp only [g.sub,g.add,map_mul,starRingEnd_apply,star_star]
  ring

theorem mask_abs (a : Γ) (C B : Finset Γ) (p q : X) :
    ‖g.mask a C B p q‖ = ‖g.wave C p q‖*‖g.wave B p q‖ := by
  simp only [mask,norm_mul,RCLike.norm_conj,g.unit,one_mul]

theorem mask_square (C : Finset Γ) (p q : X) :
    g.mask 0 C C p q = ((‖g.wave C p q‖^2:ℝ):ℂ) := by
  simp only [mask,g.zero,map_one,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def project (a : Γ) (C B : Finset Γ) (f : X → ℂ) (p : X) :=
  ∑ q ∈ g.P,g.mask a C B p q*f q

def coef (f : X → ℂ) (ξ : Γ) := ∑ q ∈ g.P,f q * conj (g.tone ξ q)

theorem project_sum (a : Γ) (C B : Finset Γ) (f : X → ℂ) (p : X) :
    g.project a C B f p = ∑ b ∈ B,∑ c ∈ C,
      g.coef f (a+c-b) * g.tone (a+c-b) p := by
  simp only [project,mask_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [coef,Finset.sum_mul]
  exact sum_congr rfl fun q _ => by ring

theorem project_band {a : Γ} {C B : Finset Γ} {S : Γ → Prop} {f : X → ℂ}
    (hs : ∀ b ∈ B,∀ c ∈ C,S (a+c-b)) :
    g.Band S (g.project a C B f) := by
  rw [show g.project a C B f = (fun p => ∑ b ∈ B,∑ c ∈ C,
      g.coef f (a+c-b) * g.tone (a+c-b) p) from funext (g.project_sum a C B f)]
  exact Band.sum (fun b hb => Band.sum (fun c hc =>
    Band.scale _ (Band.atom _ (hs b hb c hc))))

theorem project_tone {a ξ : Γ} {C B : Finset Γ}
    (hg : ∀ b ∈ B,∀ c ∈ C,g.good (a+c-b))
    (hξ : g.good ξ) (hb : ∀ b ∈ B,ξ-a+b ∈ C) (p : X) :
    g.project a C B (g.tone ξ) p = g.P.card*(B.card:ℂ)*g.tone ξ p := by
  classical
  rw [project_sum]
  calc
    _ = ∑ _ ∈ B, (g.P.card:ℂ)*g.tone ξ p := by
      refine sum_congr rfl fun b h => ?_
      rw [sum_eq_single_of_mem (ξ-a+b) (hb _ h)]
      · rw [show a+(ξ-a+b)-b=ξ by abel,coef,g.basis hξ hξ,ite_eq_left rfl]
      intro c hc hne
      have hh : ξ≠a+c-b := by
        intro he;apply hne;rw [he];abel
      rw [coef,g.basis hξ (hg _ h _ hc),ite_eq_right hh,zero_mul]
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

theorem project_add (a : Γ) (C B : Finset Γ) (f k : X → ℂ) :
    g.project a C B (f+k) = g.project a C B f + g.project a C B k := by
  funext p;simp only [project,Pi.add_apply,mul_add,sum_add_distrib]

theorem project_id {a : Γ} {C B : Finset Γ} {f : X → ℂ}
    (hg : ∀ b ∈ B,∀ c ∈ C,g.good (a+c-b))
    (hf : g.Band (fun ξ => g.good ξ ∧ ∀ b ∈ B,ξ-a+b ∈ C) f)
    (p : X) :
    g.project a C B f p = g.P.card*(B.card:ℂ)*f p := by
  induction hf with
  | atom ξ hs => exact g.project_tone hg hs.1 hs.2 p
  | empty => simp [project]
  | plus _ _ u v => rw [project_add,Pi.add_apply,u,v,Pi.add_apply,mul_add]
  | @scale c f _ u =>
    rw [mul_left_comm,←u]
    unfold project
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring

theorem wave_energy {T : Finset Γ} (h0 : g.good 0)
    (hg : ∀ b ∈ T,∀ c ∈ T,g.good (c-b)) (p : X) :
    ∑ q ∈ g.P,‖g.wave T p q‖^2 = g.P.card*(T.card:ℝ) := by
  have he := g.project_tone (a:=0) (C:=T) (B:=T) (by simpa) h0
    (fun b hb => by simpa using hb) p
  apply Complex.ofReal_injective
  simpa only [project,mask_square,g.zero,mul_one,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast] using he

end Plane


end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


structure Screen (g : Plane X Γ) where
  a : Γ
  B : Finset Γ
  C : Finset Γ
  size : 1≤ B.card
  sub : B⊆C
  cost : C.card≤ 256*B.card
  center : g.good 0
  shift : ∀ b ∈ B,∀ c ∈ C,g.good (a+c-b)
  ext : ∀ b ∈ C,∀ c ∈ C,g.good (c-b)

namespace Screen
variable {g : Plane X Γ} (k : Screen g)

def scale := (g.P.card:ℝ)*k.B.card
def ratio := (k.C.card:ℝ)/k.B.card
def kept (ξ : Γ) := g.good ξ ∧ ∀ b ∈ k.B, ξ-k.a+b ∈ k.C
def hull (ξ : Γ) := ∃ b ∈ k.B,∃ c ∈ k.C, ξ=k.a+c-b
def diff (ξ : Γ) := ∃ b ∈ k.C,∃ c ∈ k.C, ξ=c-b

theorem scale_pos : 0< k.scale := by
  have h1 := g.size
  have h2 := k.size
  unfold scale;positivity

theorem cheap : k.ratio ≤ 256 := by
  have hb := k.size
  exact (div_le_iff₀ (by positivity : (0:ℝ)< k.B.card)).mpr (by exact_mod_cast k.cost)

theorem diff_safe (ξ : Γ) (h : k.diff ξ) : g.good ξ := by
  obtain ⟨b,hb,c,hc,rfl⟩ := h
  exact k.ext _ hb _ hc

theorem hull_safe (ξ : Γ) (h : k.hull ξ) : g.good ξ := by
  obtain ⟨b,hb,c,hc,rfl⟩ := h
  exact k.shift _ hb _ hc

def pass (f : X → ℂ) (p : X) := (k.scale:ℂ)⁻¹ * g.project k.a k.C k.B f p
def heat (f : X → ℝ) (p : X) :=
  (∑ q ∈ g.P, ‖g.wave k.C p q‖^2*f q)/k.scale

theorem pass_band (f : X → ℂ) : g.Band k.hull (k.pass f) :=
  Plane.Band.scale _ (g.project_band (fun b hb c hc => ⟨b,hb,c,hc,rfl⟩))

theorem pass_id {f : X → ℂ} (hf : g.Band k.kept f) : k.pass f=f := by
  funext p
  rw [pass,g.project_id k.shift hf]
  have he : (k.scale:ℂ)=(g.P.card:ℂ)*k.B.card := by unfold scale;push_cast;rfl
  rw [←he,inv_mul_cancel_left₀ (by exact_mod_cast k.scale_pos.ne')]

theorem pass_add (f h : X → ℂ) : k.pass (f+h) = k.pass f+k.pass h := by
  funext p
  simp only [pass,g.project_add,Pi.add_apply,mul_add]

theorem pass_sq (f : X → ℂ) (p : X) : ‖k.pass f p‖^2 ≤ k.heat (fun q => ‖f q‖^2) p := by
  have hs := k.scale_pos
  have hb : ∀ b ∈ k.B,∀ c ∈ k.B,g.good (c-b) := fun b h c u => k.ext b (k.sub h) c (k.sub u)
  let A := fun q => ‖g.wave k.C p q‖*‖f q‖
  let D := fun q => ‖g.wave k.B p q‖
  have hh : ‖g.project k.a k.C k.B f p‖ ≤ ∑ q ∈ g.P, A q * D q := by
    unfold Plane.project
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun q _ => ?_)
    rw [norm_mul,g.mask_abs];unfold A D;exact le_of_eq (by ring)
  have he := (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    (sum_mul_sq_le_sq_mul_sq g.P A D)
  unfold A D at he
  simp only [mul_pow,g.wave_energy k.center hb p] at he
  rw [pass,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hs.le,heat]
  change ‖g.project k.a k.C k.B f p‖^2 ≤ _ * k.scale at he
  field_simp
  rwa [mul_comm k.scale]

theorem heat_mono {f h : X → ℝ} (hf : ∀ p ∈ g.P,f p ≤ h p) (p : X) :
    k.heat f p ≤ k.heat h p := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (hf _ hq) (sq_nonneg _)) k.scale_pos.le

theorem heat_nn {f : X → ℝ} (hf : ∀ p ∈ g.P,0≤ f p) (p : X) :
    0≤ k.heat f p :=
  div_nonneg (sum_nonneg fun _ hq => mul_nonneg (sq_nonneg _) (hf _ hq)) k.scale_pos.le

theorem heat_const (r : ℝ) (p : X) :
    k.heat (fun _ => r) p = k.ratio*r := by
  have hs := g.size
  have hb := k.size
  rw [heat,←Finset.sum_mul,g.wave_energy k.center k.ext p,scale,ratio]
  field_simp

theorem heat_sub (f h : X → ℝ) (p : X) :
    k.heat (f-h) p = k.heat f p-k.heat h p := by
  simp only [heat,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

theorem heat_add (f h : X → ℝ) (p : X) :
    k.heat (f+h) p = k.heat f p+k.heat h p := by
  simp only [heat,Pi.add_apply,mul_add,sum_add_distrib,add_div]

theorem heat_sum (f : X → ℝ) :
    ∑ p ∈ g.P,k.heat f p = k.ratio * ∑ p ∈ g.P,f p := by
  have he (p q : X) : ‖g.wave k.C p q‖=‖g.wave k.C q p‖ := by
    have hh : g.wave k.C p q = conj (g.wave k.C q p) := by
      simp only [Plane.wave,map_sum,map_mul,starRingEnd_apply,star_star,mul_comm]
    rw [hh,RCLike.norm_conj]
  simp only [heat,div_eq_mul_inv,←Finset.sum_mul]
  rw [sum_comm,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [show ∀ p,‖g.wave k.C p q‖=‖g.wave k.C q p‖ from fun p => he p q]
  rw [←div_eq_mul_inv]
  exact k.heat_const _ _

end Screen

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


namespace Screen
variable {g : Plane X Γ} (k l : Screen g)

open scoped Classical in
def taps (ξ : Γ) := k.C.filter (fun b => ξ+b ∈ k.C)
def gain (ξ : Γ) := (k.taps ξ).card/(k.B.card:ℝ)

theorem budget (ξ : Γ) : 0≤ k.gain ξ ∧ k.gain ξ≤ 256 := by
  classical
  refine ⟨by unfold gain;positivity,le_trans ?_ k.cheap⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (by positivity)

theorem zero_of_not_diff {ξ : Γ} (hx : ¬k.diff ξ) : k.gain ξ=0 := by
  classical
  have he : k.taps ξ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    exact hx ⟨b,h1,ξ+b,h2,by abel⟩
  rw [gain,he,card_empty,Nat.cast_zero,zero_div]

theorem eigen {ξ : Γ} (hξ : g.good ξ) (p : X) :
    (∑ q ∈ g.P, ((‖g.wave k.C p q‖^2:ℝ):ℂ)*g.tone ξ q) =
      (k.scale:ℂ)*k.gain ξ*g.tone ξ p := by
  classical
  simp_rw [←g.mask_square]
  change g.project 0 k.C k.C (g.tone ξ) p = _
  rw [g.project_sum]
  have hb (b) (hb : b ∈ k.C) :
      (∑ c ∈ k.C, g.coef (g.tone ξ) (0+c-b)*g.tone (0+c-b) p) =
      if ξ+b ∈ k.C then (g.P.card:ℂ)*g.tone ξ p else 0 := by
    by_cases hy : ξ+b ∈ k.C
    · rw [ite_eq_left hy,sum_eq_single_of_mem _ hy]
      · rw [zero_add,add_sub_cancel_right,Plane.coef,g.basis hξ hξ,ite_eq_left rfl]
      intro c hc hne
      have hx : ξ≠c-b := by intro he;apply hne;rw [he];abel
      rw [zero_add,Plane.coef,g.basis hξ (k.ext _ hb _ hc),ite_eq_right hx,zero_mul]
    rw [ite_eq_right hy]
    refine sum_eq_zero fun c hc => ?_
    have hx : ξ≠c-b := by intro he;apply hy;rw [he,sub_add_cancel];exact hc
    rw [zero_add,Plane.coef,g.basis hξ (k.ext _ hb _ hc),ite_eq_right hx,zero_mul]
  rw [sum_congr rfl hb,←sum_filter,sum_const,nsmul_eq_mul]
  change ((k.taps ξ).card:ℂ)*_ = _
  have hB := k.size
  have hB' : (k.B.card:ℂ)≠0 := by exact_mod_cast (show k.B.card≠0 by omega)
  unfold scale gain
  push_cast
  field_simp [hB']

theorem heat_coef (f : X → ℝ) {ξ : Γ} (hξ : g.good ξ) :
    g.coef (fun p => (k.heat f p:ℂ)) ξ = k.gain ξ*g.coef (fun p => (f p:ℂ)) ξ := by
  have hs : (k.scale:ℂ)≠0 := by exact_mod_cast k.scale_pos.ne'
  apply mul_left_cancel₀ hs
  unfold Plane.coef
  simp only [Finset.mul_sum,heat,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [show ∀ a b : ℂ,(k.scale:ℂ)*(a/k.scale*b)=a*b from
    fun a b => by field_simp,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have he (p : X) : ‖g.wave k.C p q‖=‖g.wave k.C q p‖ := by
    have hh : g.wave k.C p q = conj (g.wave k.C q p) := by
      simp only [Plane.wave,map_sum,map_mul,starRingEnd_apply,star_star,mul_comm]
    rw [hh,RCLike.norm_conj]
  have hx := congrArg (fun t : ℂ => conj t*(f q:ℂ)) (k.eigen hξ q)
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul] at hx
  simp_rw [he]
  convert hx using 1
  · refine sum_congr rfl fun _ _ => ?_
    ring
  ring

def pair (f h : X → ℝ) := ∑ p ∈ g.P,k.heat f p * l.heat h p

theorem pair_spectrum (f : X → ℝ) :
    k.scale*k.pair l f f =
      ∑ b ∈ k.C,∑ c ∈ k.C,l.gain (c-b)*‖g.coef (fun p => (f p:ℂ)) (c-b)‖^2 := by
  let F : X → ℂ := fun p => (f p:ℂ)
  have he (p : X) : (k.scale:ℂ)*k.heat f p =
      ∑ b ∈ k.C,∑ c ∈ k.C, g.coef F (c-b)*g.tone (c-b) p := by
    have hs : (k.scale:ℂ)≠0 := by exact_mod_cast k.scale_pos.ne'
    have hh := g.project_sum 0 k.C k.C F p
    simp only [Plane.project,g.mask_square,zero_add] at hh
    rw [←hh,heat,Complex.ofReal_div,mul_div_cancel₀ _ hs]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,F]
  have hf (b) (hb : b ∈ k.C) (c) (hc : c ∈ k.C) :
      (∑ p ∈ g.P,g.coef F (c-b)*g.tone (c-b) p*l.heat f p) =
        (((l.gain (c-b)*‖g.coef F (c-b)‖^2):ℝ):ℂ) := by
    have hx := congrArg (fun t : ℂ => g.coef F (c-b)*conj t)
      (l.heat_coef f (k.ext b hb c hc))
    have ht : (∑ p ∈ g.P,g.coef F (c-b)*g.tone (c-b) p*l.heat f p) =
        g.coef F (c-b)*conj (g.coef (fun p => (l.heat f p:ℂ)) (c-b)) := by
      have cy : conj (g.coef (fun p => (l.heat f p:ℂ)) (c-b)) =
          ∑ p ∈ g.P,(l.heat f p:ℂ)*g.tone (c-b) p := by
        simp only [Plane.coef,map_sum,map_mul,Complex.conj_ofReal]
        simp only [starRingEnd_apply,star_star]
      rw [cy,Finset.mul_sum]
      refine sum_congr rfl fun _ _ => ?_;ring
    rw [ht,hx,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.sq_norm,←Complex.mul_conj]
    unfold F;ring
  apply Complex.ofReal_injective
  rw [pair,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  simp only [Complex.ofReal_mul,←mul_assoc,he,Finset.sum_mul]
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm,Complex.ofReal_sum]
  exact sum_congr rfl (hf b hb)

theorem pair_positive (f : X → ℝ) : 0≤ k.pair l f f := by
  apply nonneg_of_mul_nonneg_right _ k.scale_pos
  rw [pair_spectrum]
  exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (l.budget _).1 (sq_nonneg _))

end Screen

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

noncomputable section
open Finset Filter

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp

namespace Crest

open scoped ComplexConjugate

variable {X Γ : Type*} [AddCommGroup Γ]


def truncate (r : ℝ) (f : X → ℂ) := fun p => if r<‖f p‖ then f p else 0
def power (f : X → ℂ) := fun p => ‖f p‖^2

theorem trim_le (r : ℝ) (f : X → ℂ) (p : X) :
    power (truncate r f) p ≤ power f p := by
  unfold power truncate
  split
  · exact le_rfl
  rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)];positivity

theorem trim_half {r : ℝ} (f : X → ℂ) (p : X) :
    power (f-truncate r f) p ≤ r^2 := by
  unfold power truncate
  simp only [Pi.sub_apply]
  split
  · simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)];positivity
  rw [sub_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt ‹_›) _

theorem trim_mass {r : ℝ} (hr : 0< r) (f : X → ℂ) (p : X) :
    r^2*power (truncate r f) p ≤ ‖f p‖^4 := by
  unfold power truncate
  split
  · rename_i hx
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hx.le 2) (sq_nonneg _)).trans_eq
      (by ring)
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero];positivity

namespace Screen
variable {g : Plane X Γ} (k l : Screen g)

theorem trim_bound {r : ℝ} (hr : 0≤ r) {f : X → ℂ} (hf : g.Band k.kept f) (p : X) :
    ‖f p-k.pass (truncate r f) p‖ ≤ 16*r := by
  have he : k.pass (f-truncate r f)+k.pass (truncate r f)=f := by
    rw [←k.pass_add,sub_add_cancel,k.pass_id hf]
  have hh : f p-k.pass (truncate r f) p = k.pass (f-truncate r f) p := by
    rw [sub_eq_iff_eq_add];exact congrFun he.symm _
  rw [hh]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  refine (k.pass_sq _ _).trans ((k.heat_mono (h:=fun _ => r^2)
    (fun q _ => trim_half f q) _).trans ?_)
  rw [heat_const]
  linarith only [mul_le_mul_of_nonneg_right k.cheap (sq_nonneg r)]

theorem polar (f h : X → ℝ) :
    k.pair l f h + k.pair l h f ≤ k.pair l f f + k.pair l h h := by
  have hh := k.pair_positive l (f-h)
  simp only [pair,heat_sub,sub_mul,mul_sub,sum_sub_distrib] at hh
  unfold pair
  linarith only [hh]

theorem left_mono {f h F : X → ℝ} (hf : ∀ p ∈ g.P, f p ≤ F p)
    (hh : ∀ p ∈ g.P,0≤ h p) :
    k.pair l f h ≤ k.pair l F h :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (k.heat_mono hf p) (l.heat_nn hh p)

theorem right_mono {f h H : X → ℝ} (hh : ∀ p ∈ g.P,h p ≤ H p)
    (hf : ∀ p ∈ g.P,0≤ f p) :
    k.pair l f h ≤ k.pair l f H :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (l.heat_mono hh p) (k.heat_nn hf p)

theorem polar_positive {f h : X → ℝ} (hf : ∀ p ∈ g.P,0≤ f p)
    (hh : ∀ p ∈ g.P,0≤ h p) :
    k.pair l f h ≤ k.pair l f f + k.pair l h h := by
  have h0 : 0 ≤ k.pair l h f :=
    sum_nonneg fun p _ => mul_nonneg (k.heat_nn hh p) (l.heat_nn hf p)
  exact (le_add_of_nonneg_right h0).trans (k.polar l f h)

theorem diagonal_charge {f F : X → ℝ} {d : ℝ} (hd : 0≤ d)
    (hf : ∀ p ∈ g.P,0≤ f p) (hF : ∀ p ∈ g.P,f p≤ F p) :
    k.pair l f f ≤ 131072*d*(∑ p ∈ g.P,f p) +
      k.pair l (F-fun _ => d) (F-fun _ => d) := by
  let D := fun _ : X => d
  have h1 : k.pair l D f = k.ratio*l.ratio*d*(∑ p ∈ g.P,f p) := by
    unfold pair D
    simp only [heat_const,←mul_sum,heat_sum]
    ring
  have h2 : k.pair l f D = k.ratio*l.ratio*d*(∑ p ∈ g.P,f p) := by
    unfold pair D
    simp only [heat_const,←sum_mul,heat_sum]
    ring
  have h3 : k.pair l (F-D) f = k.pair l F f-k.pair l D f :=
    by simp only [pair,heat_sub,sub_mul,sum_sub_distrib]
  have h4 : k.pair l f (F-D) = k.pair l f F-k.pair l f D :=
    by simp only [pair,heat_sub,mul_sub,sum_sub_distrib]
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul k.cheap l.cheap
    (by unfold ratio;positivity) (by norm_num)) (mul_nonneg hd (sum_nonneg hf))
  change _ ≤ _ + k.pair l (F-D) (F-D)
  linarith only [k.polar l f (F-D),k.left_mono l hF hf,k.right_mono l hF hf,h1,h2,h3,h4,hs]

end Screen

end Crest
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
