import Mathlib
import Conjectures.Erdos.P588.Part011

/-
Part of the port of ThVerg/open-math-agents pull request 275920 (commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P588.
-/


section SourceEmbedding

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

namespace FiniteRank
open Arrays

variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}

structure Model (A : Site → Fin 4 → Label) (m : Label → ℝ) (k : ℕ) (R : Label → V) : Prop where
  regular : ∀ i, (R i).1 ≠ 0
  faithful : Function.Injective (point ∘ R)
  bound : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), maxCollinear P ≤ k ∧ ∀ i, point (R i) ∈ P
  pairs : ∀ i j : Fin 4, i ≠ j → Function.Injective fun e => (A e i,A e j)
  linear : ∀ e r, R (A e r) =
    (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1)

theorem GraphPatch.unique_pair {P : GraphPatch F L a} (hp : P.Straight)
    {e f : (EuclideanSpace ℝ (Fin 2))} (he : e ∈ F.centers) (hf : f ∈ F.centers)
    {i j : Fin 4} (hi : i ≠ j) (hu : port F i e = port F i f) (hv : port F j e = port F j f) :
    e = f := by
  have hh (z) (hz : z ∈ F.centers) (i : Fin 4) :
      (P.loc z).2 = P.slope (port F i z) 0 * (P.loc z).1 + P.graph (port F i z) 0 := by
    obtain ⟨hl,ht⟩ := P.through z hz i
    exact ht.symm.trans (hp _ hl _ (P.horiz _ hz)).2
  have h₁ := hh e he i
  have h₂ := hh e he j
  rw [hu] at h₁
  rw [hv] at h₂
  have ht := P.pos.trans_le (P.transverse f hf f hf i j hi)
  rw [(hp _ (P.through f hf i).1 _ (P.horiz _ hf)).1,
      (hp _ (P.through f hf j).1 _ (P.horiz _ hf)).1] at ht
  have hx : (P.loc e).1 = (P.loc f).1 := by
    apply mul_left_cancel₀ (abs_pos.mp ht)
    linear_combination -h₁ + h₂ + hh f hf i - hh f hf j
  exact P.inj he hf (Prod.ext hx (by rw [h₁,hx,hh f hf i]))

theorem Blowup.unique_pair (B : Blowup S A X m) (hs : ∀ n, (S.patch n).Straight)
    {i j : Fin 4} (hi : i ≠ j) : Function.Injective fun e => (A e i,A e j) := by
  intro e f heq
  by_contra hn
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    ((B.sepSite e f hn).and ((B.site e).and ((B.site f).and ((B.through e i).and
      ((B.through e j).and ((B.through f i).and (B.through f j))))))).exists
  apply h₀
  exact GraphPatch.unique_pair (hs n) h₁ h₂ hi
    (by rw [h₃,h₅,show A e i = A f i from congrArg Prod.fst heq])
    (by rw [h₄,h₆,show A e j = A f j from congrArg Prod.snd heq])

theorem combo (ht : ∀ e, Function.Injective (m ∘ A e)) (x y z : V)
    {u v w : Label → ℝ} (hu : u ∈ redrawings A m) (hv : v ∈ redrawings A m)
    (hw : w ∈ redrawings A m)
    (hr : ∀ i, R i = u i • x + v i • y + w i • z) (e : Site) (r : Fin 4) :
    R (A e r) = (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1) := by
  rw [hr,hr,hr,weight_eq ht hu,weight_eq ht hv,weight_eq ht hw]
  module

theorem Blowup.frame_coefs (B : Blowup S A X m) (n : ℕ)
    (hb : Liftable A m (B.newM n) (B.newH n)) (x y z : V)
    (f : Label → V)
    (hf : ∀ l, f l = x + (S.patch n).slope (B.i l n) 0 • y +
      (S.patch n).graph (B.i l n) 0 • z) :
    ∃ b ∈ redrawings A m, (∀ l, b l ≠ 0) ∧
      B.newM n*b ∈ redrawings A m ∧ B.newH n*b ∈ redrawings A m ∧ ∀ l, b l • f l =
      b l • (x + (B.origin n).2 • z) +
      (B.newM n*b) l • (y - (B.origin n).1 • z) +
      (B.newH n*b) l • (B.scale n • z) := by
  obtain ⟨u,hu,hn,hm,hh⟩ := hb
  refine ⟨u,hu,hn,hm,hh,?_⟩
  intro l
  have he : (S.patch n).graph (B.i l n) 0 =
      B.newH n l * B.scale n - B.newM n l * (B.origin n).1 + (B.origin n).2 := by
    rw [newH,div_mul_cancel₀ _ (B.positive _).ne',newM]
    ring
  rw [hf,he,Pi.mul_apply,Pi.mul_apply,show (S.patch n).slope (B.i l n) 0 = B.newM n l from rfl]
  module

theorem Blowup.model [Fintype Site] [Fintype Label] (B : Blowup S A X m)
    (hr : S.Real k) (hu : ∀ i, ∃ e r, A e r = i) (hi : Incident A X m h)
    (hg : GeneratedOne A X m h) (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∃ R : Label → V, Model A m k R := by
  have hs : ∀ n, (S.patch n).Straight := fun n => (hr n).straight
  have hl := exact_projection hi hg B.newX B.newM B.newH B.loc
    (B.newM_limit hs hu) (B.newH_limit hs hu hi) (B.realized hs)
  have he : ∀ᶠ n in U, Function.Injective (fun i => B.i i n) := by
    have hh (i j) : ∀ᶠ n in U, B.i i n = B.i j n → i = j := by
      by_cases h : i = j
      · exact .of_forall fun _ _ => h
      · exact (B.sepLabel i j h).mono fun _ hn he => (hn he).elim
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with n hn
    exact fun i j => hn i j
  obtain ⟨n,hL,hj,hl⟩ := (hl.and (he.and (eventually_all.mpr B.label))).exists
  obtain ⟨x,y,z,hh⟩ := (hr n).projects
  choose t hn he using (fun i => hh _ (hl i))
  let f (i : Label) := represent (t i) (B.i i n)
  obtain ⟨b,hb,hb',hm,hh',hb''⟩ := B.frame_coefs n hL x y z f he
  let R (i : Label) := b i • f i
  have hp (i : Label) : point (R i) = B.i i n := by
    unfold R f
    rw [rep_smul,
      point_rep (mul_ne_zero (hb' _) (hn _))]
  refine ⟨R,fun i => mul_ne_zero (hb' _) (hn _),?_,⟨(S.fam n).points,(hr n).cap,?_⟩,
    fun _ _ he => B.unique_pair hs he,combo ht _ _ _ hb hm hh' hb''⟩
  · intro i j h
    apply hj
    exact (hp i).symm.trans (h.trans (hp j))
  · intro i
    rw [hp]
    exact (S.patch n).subset (hl i)

end FiniteRank
end FourLines
end
end SourceEmbedding

section SourceCounterexample

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

namespace FiniteRank
open Arrays

variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}

structure Setting (S : Patches L a δ) (k : ℕ) (r : ℝ) : Prop where
  planar : S.Real k
  alg : IsAlgebraic ℚ r
  pos : 0 < r
  small : r < 1
  ratio : ∀ n, ∀ e ∈ (S.fam n).centers, (S.patch n).ratio e = r

variable {r : ℝ}

theorem Setting.model [Fintype Site] [Fintype Label] (hS : Setting S k r)
    (B : Blowup S A X m) (hu : ∀ i, ∃ e r, A e r = i) (hi : Incident A X m h)
    (hg : GeneratedOne A X m h) (ht : ∀ e, Function.Injective (m ∘ A e)) :
    (∃ R : Label → V, Model A m k R) ∧ ∀ e, cr A m e = r := by
  refine ⟨B.model hS.planar hu hi hg ht,?_⟩
  intro e
  obtain ⟨n,he,hn⟩ := ((B.site e).and
    (B.transferred (fun n => (hS.planar n).straight) hu hi hg ht)).exists
  exact (hn e).1.symm.trans (hS.ratio _ _ he)

open Sweep Rooted
variable {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}

theorem Setting.models (hS : Setting S k r) (g : Regular T v ν) :
    ∀ᶠ n in U, let w := rootView ν n
      (∃ R : ↥(T.keep w) → V, Model (T.role w) (T.m w) k R) ∧
        ∀ e, cr (T.role w) (T.m w) e = r := by
  let s := g.survey.mono U_le
  filter_upwards [g.rigid,s.scale] with n hn hs
  exact hS.model (T.blowup _ hs s.geo.origin_zero) hn.frame.used (T.incident _)
    hn.affine hn.frame.transverse

def Impossible : Prop :=
  ∀ {L a δ : ℝ} {S : Patches L a δ} {k : ℕ} {r : ℝ}, Setting S k r →
    ∀ {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
      {P : B.Physical D} {d : ℕ} {v : B.Decoration d} {T : Cut P G} {ν : ℕ → ℕ},
      Regular T v ν → False

theorem impossible_implies (h : Impossible) : Plane.SingleRatio := by
  apply from_charts
  intro k r ha hb hc L a δ S hs hr
  obtain ⟨_,_,_,_,_,_,_,_,hg⟩ := regular_exists S
  exact h (show Setting S k r from ⟨hs,ha,hb,hc,hr⟩) hg

end FiniteRank
end FourLines
end
end SourceCounterexample

section SourceInfinity

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

namespace FiniteRank
open Arrays

variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}

namespace Infinity

variable {u v t x y z r : ℝ} {a b c d : V}

theorem third (hv : v ≠ 0) (hw : 1-u ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hr : u*(1-v)/(v*(1-u)) = r)
    (he : (1-v)*x+v*y = 0) (hh : z = (1-u)*x+u*y)
    (h : c = (1-u) • a + u • b) :
    x⁻¹ • a + (-r) • (y⁻¹ • b) = (1-r) • (z⁻¹ • c) := by
  have hc : u*y = -r*((1-u)*x) := by
    have := (div_eq_iff (mul_ne_zero hv hw)).mp hr
    apply mul_left_cancel₀ hv
    linear_combination u*he - x*this
  have hz' : z = (1-r)*((1-u)*x) := by rw [hh,hc]; ring
  have h₀ : (1-r)*z⁻¹*(1-u) = x⁻¹ := by field_simp; linarith
  have h₁ : (1-r)*z⁻¹*u = -r*y⁻¹ := by
    field_simp
    linear_combination (1-r)*hc + r*hz'
  rw [h,smul_smul,smul_smul,smul_add,smul_smul,smul_smul,h₀,h₁]

theorem first (hv : v ≠ 0) (hw : 1-u ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hr : u*(1-v)/(v*(1-u)) = r)
    (he : y = u*x) (hh : z = v*x)
    (h : c = (1-u) • a + u • b) (h' : d = (1-v) • a + v • b) :
    z⁻¹ • d + (-r) • (y⁻¹ • c) = (1-r) • (x⁻¹ • b) := by
  have h₀ : z⁻¹*(1-v) = r*y⁻¹*(1-u) := by
    have := (div_eq_iff (mul_ne_zero hv hw)).mp hr
    field_simp
    rw [he,hh]
    linear_combination x*this
  have h₁ : z⁻¹*v = x⁻¹ := by field_simp; linarith
  have h₂ : y⁻¹*u = x⁻¹ := by field_simp; linarith
  rw [h,h',smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,h₀,h₁,h₂]
  module

def i : Fin 4 → Fin 4 := ![3,2,1,0]
def j : Fin 4 → Fin 4 := ![2,3,0,1]
def l : Fin 4 → Fin 4 := ![1,0,3,2]

theorem apart (w : Fin 4) :
    i w ≠ j w ∧ i w ≠ w ∧ j w ≠ w ∧ l w ≠ w := by revert w; decide

def Exactly (A : Site → Fin 4 → Label) (y : Label → ℝ) (w : Fin 4) (e : Site) : Prop :=
  y (A e w) = 0 ∧ ∀ j, j ≠ w → y (A e j) ≠ 0

def scaled (R : Label → V) (y : Label → ℝ) (a : Label) := (y a)⁻¹ • R a

theorem as_equation (hR : Model A m k R) (ht : ∀ e, Function.Injective (m ∘ A e))
    {y : Label → ℝ} (hy : y ∈ redrawings A m)
    {w : Fin 4} {e : Site} (hr : cr A m e = r) (he : Exactly A y w e) :
    scaled R y (A e (i w)) + (-r) • scaled R y (A e (j w)) =
      (1-r) • scaled R y (A e (l w)) := by
  let u := weight A m e 2
  let v := weight A m e 3
  have hv : v ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ((ht e).ne (by decide : (3:Fin 4) ≠ 0)))
      (sub_ne_zero.mpr ((ht e).ne (by decide : (1:Fin 4) ≠ 0)))
  have hw : 1-u ≠ 0 := by
    intro he
    have hu := weight_mul ht e 2
    rw [show weight A m e 2 = 1 from (sub_eq_zero.mp he).symm,one_mul] at hu
    exact (ht e).ne (by decide : (2:Fin 4) ≠ 1) (sub_left_inj.mp hu)
  have hc : u*(1-v)/(v*(1-u)) = r := hr
  have hd : (1-v)*(1-(1-u))/((1-u)*(1-(1-v))) = r := by
    rw [sub_sub_cancel,sub_sub_cancel,mul_comm (1-v),mul_comm (1-u),hc]
  have h₁ : y (A e 2) = (1-u)*y (A e 0) + u*y (A e 1) := by
    rw [weight_eq ht hy e 2]; unfold u; ring
  have h₂ : y (A e 3) = (1-v)*y (A e 0) + v*y (A e 1) := by
    rw [weight_eq ht hy e 3]; unfold v; ring
  have hc' : R (A e 2) = (1-(1-u)) • R (A e 1) + (1-u) • R (A e 0) := by
    rw [sub_sub_cancel,add_comm]
    exact hR.linear e 2
  have hd' : R (A e 3) = (1-(1-v)) • R (A e 1) + (1-v) • R (A e 0) := by
    rw [sub_sub_cancel,add_comm]
    exact hR.linear e 3
  have hv' : 1-(1-v) ≠ 0 := by rwa [sub_sub_cancel]
  obtain ⟨h₀,hn⟩ := he
  fin_cases w
  · change y (A e 0) = 0 at h₀
    exact first (x := y (A e 1)) (y := y (A e 2)) (z := y (A e 3)) (a := R (A e 0)) hv hw (hn 1 (by decide)) (hn 2 (by decide))
      (hn 3 (by decide)) hc (by simpa only [h₀,mul_zero,zero_add] using h₁)
      (by simpa only [h₀,mul_zero,zero_add] using h₂) (hR.linear e 2) (hR.linear e 3)
  · change y (A e 1) = 0 at h₀
    exact first (x := y (A e 0)) (y := y (A e 3)) (z := y (A e 2)) (a := R (A e 1)) hw hv' (hn 0 (by decide)) (hn 3 (by decide))
      (hn 2 (by decide)) hd (by simpa only [h₀,mul_zero,add_zero] using h₂)
      (by simpa only [h₀,mul_zero,add_zero] using h₁) hd' hc'
  · change y (A e 2) = 0 at h₀
    exact third (x := y (A e 1)) (y := y (A e 0)) (z := y (A e 3)) hw hv' (hn 1 (by decide)) (hn 0 (by decide)) (hn 3 (by decide))
      hd (by rw [sub_sub_cancel,add_comm,← h₁,h₀])
      (by rw [sub_sub_cancel,add_comm,← h₂]) hd'
  · change y (A e 3) = 0 at h₀
    exact third (x := y (A e 0)) (y := y (A e 1)) (z := y (A e 2)) hv hw (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide))
      hc (by rw [← h₂,h₀]) h₁ (hR.linear e 2)

end Infinity

end FiniteRank
end FourLines
end
end SourceInfinity

section SourceAtom

open Finset Filter EuclideanGeometry FourLines.Count
open scoped Classical
noncomputable section
namespace FourLines
open Homogeneous FiniteRank

namespace FiniteRank
open Arrays

variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}

namespace Infinity

variable {E : Finset Site} {P : Finset (EuclideanSpace ℝ (Fin 2))} {y : Label → ℝ} {w : Fin 4} {r : ℝ}

theorem scaled_point {i : Label} (hy : y i ≠ 0) : point (scaled R y i) = point (R i) :=
  by simp [point,scaled,smul_smul,hy]

theorem scaled_inj (hR : Model A m k R) {i j : Label} (hi : y i ≠ 0) (hj : y j ≠ 0)
    (he : scaled R y i = scaled R y j) : i = j :=
  hR.faithful (show point (R i) = point (R j) by
    rw [← scaled_point hi,← scaled_point hj,he])

theorem scaled_rep (hR : Model A m k R) (hp : ∀ i, point (R i) ∈ P)
    {f : Site → Label} (hy : ∀ e ∈ E, y (f e) ≠ 0) :
    Represents P (E.image (scaled R y ∘ f)) := by
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mul_ne_zero (inv_ne_zero (hy e he)) (hR.regular _)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    rw [Function.comp_apply,scaled_point (hy e he)]
    exact hp _
  · intro x hx z hz he
    obtain ⟨e,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hv,rfl⟩ := mem_image.mp hz
    simp only [Function.comp_apply,scaled_point (hy _ hu),scaled_point (hy _ hv)] at he
    exact congrArg (scaled R y) (hR.faithful he)

theorem image_bound [Fintype Label] (E : Finset Site) (g : Label → V) (f : Site → Label) :
    (E.image (g ∘ f)).card ≤ Fintype.card Label := by
  rw [← image_image]
  exact card_image_le.trans (card_le_univ _)

theorem one_role (k : ℕ) {r : ℝ} (hr : 0 < r) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Site Label : Type*} [Fintype Label] (E : Finset Site)
      (A : Site → Fin 4 → Label) (m : Label → ℝ) (R : Label → V)
      (y : Label → ℝ) (w : Fin 4), Fintype.card Label ≤ n →
      Model A m k R → (∀ e, Function.Injective (m ∘ A e)) → y ∈ redrawings A m →
      (∀ e, cr A m e = r) → (∀ e ∈ E, Exactly A y w e) → (E.card:ℝ) < δ*(n:ℝ)^2 := by
  filter_upwards [finite_coefficients k hd {(-r,1-r)}] with n hn
  intro Site Label _ E A m R y w hc hR ht hy hg he
  obtain ⟨P,hP,hp⟩ := hR.bound
  let f (z : Fin 4) (e : Site) := A e z
  have hb (z : Fin 4) := (image_bound E (scaled R y) (f z)).trans hc
  obtain ⟨h₁,h₂,h₃,_⟩ := apart w
  refine hn E P _ _ _ (hb (i w)) (hb (j w)) (hb (l w))
    (scaled_rep hR hp (fun e hu => (he e hu).2 _ h₂)) hP ?_ ?_
  · intro e hu g hv heq
    apply hR.pairs _ _ h₁
    exact Prod.ext (scaled_inj hR ((he _ hu).2 _ h₂) ((he _ hv).2 _ h₂)
      (congrArg Prod.fst heq)) (scaled_inj hR ((he _ hu).2 _ h₃) ((he _ hv).2 _ h₃)
      (congrArg Prod.snd heq))
  · intro e hu
    exact ⟨_,mem_singleton_self _,neg_ne_zero.mpr hr.ne',as_equation hR ht hy (hg e) (he _ hu)⟩

end Infinity

end FiniteRank
end FourLines
end
end SourceAtom

section SourceCapture

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] {J : Type*} [Finite J]

theorem freq_sub {α : Type*} [Fintype α] {p q : α → Prop} (hp : ∀ x, q x → p x) :
    freq (fun x => p x ∧ ¬q x) = freq p - freq q := by
  unfold freq
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases h : q x
  · simp [gate,h,hp _ h]
  · simp [gate,h]

theorem capture (A : J → ℕ → Mask Ω) (h : ∀ i j k, j ≤ k → ∀ n x, A i k n x → A i j n x)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ (∀ᶠ n in U, Q (ν n) n) ∧
      ∀ i, Typical (fun r : Root Ω => (∀ j, ∀ᶠ n in U, A i j n (r n)) →
        ∀ᶠ n in U, A i (ν n) n (r n)) := by
  let c (i : J) (j : ℕ) := limit (fun n => freq (A i j n))
  have hc (i : J) (j : ℕ) : Tendsto (fun n => freq (A i j n)) U (𝓝 (c i j)) :=
    limit_nonneg (fun _ => freq_nonneg _) (fun _ => freq_le _)
  let m (i : J) := ⨅ j, c i j
  have hb (i : J) : BddBelow (Set.range (c i)) := ⟨0,by
    rintro _ ⟨j,rfl⟩
    exact ge_of_tendsto' (hc _ _) (fun _ => freq_nonneg _)⟩
  have hg (j : ℕ) : ∀ᶠ n in U, Q j n ∧ ∀ i, m i - dyad j < freq (A i j n) := by
    refine (hQ j).and (eventually_all.mpr fun i => ?_)
    exact (hc i j).eventually (lt_mem_nhds
      ((sub_lt_self _ (dyad_pos j)).trans_le (ciInf_le (hb i) j)))
  obtain ⟨ν,hν,hν'⟩ := slow _ hg
  refine ⟨ν,hν,hν'.mono fun _ hn => (hn _ le_rfl).1,?_⟩
  intro i ε he
  obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt
    (show (⨅ j, c i j) < m i + ε/3 from lt_add_of_pos_right _ (by positivity))
  refine ⟨fun n x => A i j n x ∧ ¬ A i (ν n) n x,?_,?_⟩
  · filter_upwards [hν',hν.eventually (eventually_ge_atTop j),
      (hc i j).eventually (gt_mem_nhds hj),
      (dyad_zero.comp hν).eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))]
      with n hn hj' ht hd
    rw [freq_sub (h i j _ hj' n)]
    change dyad (ν n) < ε/3 at hd
    linarith [(hn _ le_rfl).2 i]
  · intro r hr hr'
    exact (hr.and (hr' j)).mono fun _ hn => by_contra fun h => hn.1 ⟨hn.2,h⟩

end Arrays
end FourLines.FiniteRank
end
end SourceCapture

section SourceTag

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

abbrev Row (d : ℕ) := (Fin d → ℝ) →ₗ[ℝ] ℝ
abbrev Space (d : ℕ) := Submodule ℝ (Fin d → ℝ)

def MaximalList (G : Schedule D.tests) (d : ℕ) : Prop :=
  ¬∃ C : Rooted S, ∃ u : C.Decoration (d+1), ListData G C u

def Block (D : S.Data) (v : B.Decoration d) (f : Row d) (H : Space d) : Prop :=
  (∀ l, B.live D l → f (v l) = 0 ∨ f (v l) = 1) ∧
  (∀ p, B.chosen D p → ∀ i j, f (v (B.atRole p i)) = f (v (B.atRole p j))) ∧
  (∃ p, B.chosen D p ∧ f (v (B.atRole p 0)) = 1) ∧
  (∀ l, B.live D l → f (v l) = 1 → v l ∈ H)

structure MinimalBlock (G : Schedule D.tests) (v : B.Decoration d) (f : Row d)
    (H : Space d) : Prop where
  data : ListData G B v
  maximal : MaximalList G d
  block : Block D v f H
  least : ∀ (C : Rooted S) (u : C.Decoration d) (g : Row d) (W : Space d),
    ListData G C u → Block D u g W → Module.finrank ℝ H ≤ Module.finrank ℝ W

theorem maximal_list (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ListData G B v ∧ MaximalList G d := by
  obtain ⟨m,hm⟩ := Sweep.uniform_dimension G
  let A := fun n => ∃ B : Rooted S, ∃ v : B.Decoration n, ListData G B v
  have hmax {n} (h : A n) : n ≤ m := by
    obtain ⟨_,v,hv⟩ := h
    exact hm hv.root.rich v hv.regular hv.redraws hv.spans
  obtain ⟨B,hB⟩ := first_list G
  have h₂ : A 2 := ⟨B,_,hB⟩
  let V := (range (m+1)).filter A
  have hh (n) : n ∈ V ↔ A n := ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax h)),h⟩⟩
  have hv : V.Nonempty := ⟨2,(hh _).mpr h₂⟩
  let d := V.max' hv
  obtain ⟨B,v,h⟩ := (hh d).mp (Finset.max'_mem _ _)
  exact ⟨d,B,v,h,fun he =>
    (Nat.lt_succ_self d).not_ge (Finset.le_max' _ _ ((hh _).mpr he))⟩

theorem minimal_block (G : Schedule D.tests) :
    ∃ d : ℕ, ∃ B : Rooted S, ∃ v : B.Decoration d, ∃ f : Row d, ∃ H : Space d,
      MinimalBlock G v f H := by
  obtain ⟨d,B,v,h,hm⟩ := maximal_list G
  let R (b : ℕ) := ∃ (C : Rooted S) (u : C.Decoration d) (g : Row d) (W : Space d),
      ListData G C u ∧ Block D u g W ∧ Module.finrank ℝ W = b
  have hR : ∃ b, R b := by
    obtain ⟨j,hj⟩ := h.one
    let f : Row d := LinearMap.proj j
    have hu (p) (hp : B.chosen D p) (i) : f (v (B.atRole p i)) = 1 :=
      hj _ (h.root.rich.good.chosen_live hp _)
    have h₀ := h.root.chosen
    exact ⟨_,B,v,f,⊤,h,⟨fun l hl => Or.inr (hj _ hl),
      fun p hp i j => (hu p hp i).trans (hu p hp j).symm,
      ⟨B.center,h₀,hu _ h₀ _⟩,fun _ _ _ => Submodule.mem_top⟩,rfl⟩
  obtain ⟨C,u,g,W,hc,hb,hw⟩ := Nat.find_spec hR
  refine ⟨d,C,u,g,W,hc,hm,hb,?_⟩
  intro B' w f H hd ht
  rw [hw]
  exact Nat.find_min' hR ⟨B',w,f,H,hd,ht,rfl⟩

theorem MaximalList.linear (hm : MaximalList G d) (h : ListData G B v)
    {g : B.Carrier → ℝ} (hg : B.Measured D (extended v g))
    (hr : ∀ p : B.Node, B.chosen D p → detTest (B.slope ∘ B.atRole p)
      (g ∘ B.atRole p) = 0) :
    ∃ f : Row d, ∀ l, B.live D l → g l = f (v l) := by
  have he : ∃ θ : Fin d → ℝ, ∀ l, B.live D l → g l = ∑ j, v l j * θ j := by
    by_contra ht
    exact hm ⟨B,extended v g,h.root,hg,extendedRedraws h.redraws hr,extended_spans h.spans ht,
      extended_preserves h.one,extended_preserves h.slope⟩
  obtain ⟨θ,hθ⟩ := he
  refine ⟨{ toFun := fun x => ∑ j, x j * θ j
            map_add' := by intro x y; simp [add_mul,sum_add_distrib]
            map_smul' := by intro r x; simp [mul_sum,mul_assoc] },hθ⟩

end FourLines.FiniteRank
end
end SourceTag

section SourceAtomLaw

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

theorem row_redraw (h : B.Redraws D v) (f : Row d) (p : B.Node) (hp : B.chosen D p) :
    detTest (B.slope ∘ B.atRole p) (f ∘ v ∘ B.atRole p) = 0 := by
  let u := B.slope ∘ B.atRole p
  funext i
  have he : (u 1 - u i) • v (B.atRole p 0) + (u i - u 0) • v (B.atRole p 1) +
      (u 0 - u 1) • v (B.atRole p i) = 0 := by
    funext j
    exact congrFun (h p hp j) i
  have h' := congrArg f he
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero] at h'
  exact h'

theorem Sweep.Cut.row_finite (T : Cut P G) (w : View) (h : B.Redraws D v) (f : Row d) :
    (fun l : T.keep w => f (v l.val)) ∈ redrawings (T.role w) (T.m w) := by
  rw [redraw_iff]
  intro e
  exact row_redraw h f e.val (T.mem_marks.mp e.property).2.1

def Binary (D : S.Data) (g : B.Carrier → ℝ) :=
  ∀ l, B.live D l → g l = 0 ∨ g l = 1

variable {g : B.Carrier → ℝ}

theorem bit_rigid {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : |x-y| < 1) :
    x = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | norm_num at h

theorem Sweep.Regular.repeat_bits (h : Regular T v ν)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    {p : B.Node} (hp : B.chosen D p) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in U, ∃ E : Finset B.Node,
      γ * (n:ℝ)^2 ≤ E.card ∧ ∀ b ∈ E,
        b ∈ T.marks (rootView ν n) ∧ ∀ i, g (B.atRole b i) = g (B.atRole p i) := by
  let O : Set (Fin 4 → Feature (d+1)) :=
    {x | ∀ i, |(x i).1 0 - g (B.atRole p i)| < 1}
  have ho : IsOpen O := by
    unfold O
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hh : P.feature (Rooted.extended v g) ∘ B.atRole p ∈ O := by
    intro i
    change |g (B.atRole p i) - g (B.atRole p i)| < 1
    simp
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨γ,hγ,he⟩ := T.recurrent (h.survey.mono U_le) Z (P.measured hg) hp ho hh
  refine ⟨γ,hγ,?_⟩
  filter_upwards [he] with n hn
  obtain ⟨E,hc,hE⟩ := hn
  refine ⟨E,hc,fun b hu => ⟨(hE b hu).1,fun i => ?_⟩⟩
  have hch := (T.mem_marks.mp (hE b hu).1).2.1
  exact bit_rigid (hb _ (P.good.chosen_live hch i)) (hb _ (P.good.chosen_live hp i))
    ((hE b hu).2 i)

theorem Sweep.Regular.keep_count (h : Regular T v ν) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ n in U,
      Fintype.card ↥(T.keep (rootView ν n)) ≤ M*n := by
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨C,hC,hc⟩ := (h.survey.mono U_le).count Z T.K
  obtain ⟨M,hM⟩ := exists_nat_gt C
  refine ⟨M,Nat.cast_pos.mp (hC.trans hM),?_⟩
  filter_upwards [hc] with n hn
  rw [Fintype.card_coe]
  apply le_trans (card_le_card (filter_subset _ _))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact hn.trans (mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg _))

theorem scale_quadratic {γ : ℝ} (hγ : 0 < γ) {M : ℕ} (hm : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε*((M*n:ℕ):ℝ)^2 = γ*(n:ℝ)^2 := by
  refine ⟨γ/(M:ℝ)^2,by positivity,fun n => ?_⟩
  rw [Nat.cast_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem grow_multiple {M : ℕ} (hm : 0 < M) :
    Tendsto (fun n => M*n) U atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hm) (tendsto_id.mono_left U_le)

theorem Sweep.Regular.no_isolated (h : Regular T v ν) (hS : Setting S k r)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    {p : B.Node} (hp : B.chosen D p) (j : Fin 4) (f : Row d)
    (hf : ∀ b, B.chosen D b → (∀ i, g (B.atRole b i) = g (B.atRole p i)) →
      f (v (B.atRole b j)) = 0 ∧ ∀ i, i ≠ j → f (v (B.atRole b i)) ≠ 0) : False := by
  obtain ⟨γ,hγ,he⟩ := h.repeat_bits hg hb hp
  obtain ⟨M,hm,hc⟩ := h.keep_count
  obtain ⟨ε,hε,hε'⟩ := scale_quadratic hγ hm
  obtain ⟨n,hs,hh,hn,⟨⟨R,hR⟩,hr⟩,E,hE,hE'⟩ :=
    ((grow_multiple hm).eventually (Infinity.one_role k hS.pos hε) |>.and
      (hc.and (h.rigid.and ((hS.models h).and he)))).exists
  let w := rootView ν n
  let U' := (univ : Finset ↥(T.marks w)).filter (fun b => b.val ∈ E)
  have ha : E.card ≤ U'.card := by
    have hsub : E ⊆ U'.image Subtype.val := fun e he =>
      mem_image.mpr ⟨⟨e,(hE' _ he).1⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    exact (card_le_card hsub).trans card_image_le
  have hu := hs U' _ _ _ _ j hh hR hn.frame.transverse
    (T.row_finite w h.list.redraws f) hr (by
      intro b hb'
      exact hf _ (T.mem_marks.mp b.property).2.1 (hE' _ (mem_filter.mp hb').2).2)
  rw [hε'] at hu
  exact hu.not_ge (hE.trans (Nat.cast_le.mpr ha))

theorem row_constant {u y : Fin 4 → ℝ} (ht : Function.Injective u)
    (hy : detTest u y = 0) {i j : Fin 4} (hi : i ≠ j) (he : y i = y j) (b : Fin 4) :
    y b = y i := by
  let t (r : Fin 4) := (u r-u 0)/(u 1-u 0)
  have hc : u 0 ≠ u 1 := ht.ne (by decide)
  have hn : t i ≠ t j := by
    intro h
    exact hi (ht (sub_left_inj.mp ((div_left_inj' (sub_ne_zero.mpr hc.symm)).mp h)))
  have hh (r) : y r = y 0 + t r*(y 1-y 0) := detTest_join hy hc r
  have hz : y 1 - y 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_zero]
    linarith only [hh i,hh j,he]
  rw [hh b,hh i,hz,mul_zero,mul_zero]

theorem Sweep.Regular.all_or_none (h : Regular T v ν) (hS : Setting S k r)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    (f : Row d) (he : ∀ p : B.Node, B.chosen D p → ∀ i j, g (B.atRole p i) = 1 →
      (g (B.atRole p j) = 1 ↔ f (v (B.atRole p j)) = 0)) :
    ∀ p : B.Node, B.chosen D p → ∀ i j, g (B.atRole p i) = g (B.atRole p j) := by
  intro p hp
  have hp' (i) (hi : g (B.atRole p i) = 1) (j) : g (B.atRole p j) = 1 := by
    by_contra hn
    have hu (b) (hch : B.chosen D b)
        (hh : ∀ i, g (B.atRole b i) = g (B.atRole p i)) :
        f (v (B.atRole b i)) = 0 ∧ ∀ l, l ≠ i → f (v (B.atRole b l)) ≠ 0 := by
      have hh' := he b hch i
      have hb' := (hh i).trans hi
      have h₀ := (hh' i hb').mp hb'
      refine ⟨h₀,?_⟩
      intro l hl hzero
      have heq : f (v (B.atRole b j)) = f (v (B.atRole b l)) :=
        row_constant (Cut.injective_role P b) (row_redraw h.list.redraws f b hch)
          hl (hzero.trans h₀.symm) j
      exact hn ((hh j).symm.trans ((hh' j hb').mpr (heq.trans hzero)))
    exact h.no_isolated hS hg hb hp i f hu
  intro i j
  rcases hb _ (P.good.chosen_live hp i) with hi|hi
  · rcases hb _ (P.good.chosen_live hp j) with hj|hj
    · exact hi.trans hj.symm
    · exact (hp' j hj i).trans hj.symm
  · exact hi.trans (hp' i hi j).symm

end FourLines.FiniteRank
end
end SourceAtomLaw

section SourceTagLift

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

variable {f y : Row d} {H : Space d}

def CloseZero (v : B.Decoration d) (f y : Row d) (l : B.Carrier) (j : ℕ) :=
  f (v l) = 1 ∧ |y (v l)| < dyad j

theorem flag_mono {l : B.Carrier} {j b : ℕ} (hj : j ≤ b) (h : CloseZero v f y l b) :
    CloseZero v f y l j := by
  refine ⟨h.1,h.2.trans_le ?_⟩
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

def Tag (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :=
  gate (f (v l) = 1 ∧ y (v l) = 0)

def steps (v : B.Decoration d) (f y : Row d) (ν : ℕ → ℕ) (n : ℕ) (p : B.Node) (i : Fin 4) :=
  gate (CloseZero v f y (B.atRole p i) (ν n))

theorem tag_bits (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    Tag v f y l = 0 ∨ Tag v f y l = 1 := by unfold Tag gate;split <;> simp

theorem tag_eq (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    Tag v f y l = 1 ↔ f (v l) = 1 ∧ y (v l) = 0 := by simp [Tag,gate]

theorem tag_bound (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    |Tag v f y l| ≤ 1 := by rcases tag_bits v f y l with h|h <;> rw [h] <;> norm_num

theorem step_bound (v : B.Decoration d) (f y : Row d) (ν : ℕ → ℕ) (n : ℕ) (p : B.Node)
    (i : Fin 4) : |steps v f y ν n p i| ≤ 1 := by unfold steps gate;split <;> norm_num

def Detect (B : Rooted S) (v : B.Decoration d) (f y : Row d) (q : ℕ → Index) (ν : ℕ → ℕ) :=
  ∀ (x : Index) (i : Fin 4),
    (∀ j, ∀ᶠ n in U, CloseZero v f y (B.atRole (B.lookup (q n + x)) i) j) →
      ∀ᶠ n in U, CloseZero v f y (B.atRole (B.lookup (q n + x)) i) (ν n)

theorem detected (v : B.Decoration d) (f y : Row d) (J : ℕ)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ (∀ᶠ n in U, Q (ν n) n) ∧
      Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
        Detect B v f y (Window.centers J t) ν) := by
  let A (i : Fin 4) (j : ℕ) : Mask (Window.Cells J) :=
    fun n a => CloseZero v f y (B.atRole (B.lookup (Window.decode J n a)) i) j
  obtain ⟨ν,hν,hν',hc⟩ := capture A (fun _ _ _ h _ _ => flag_mono h) Q hQ
  refine ⟨ν,hν,hν',?_⟩
  have ht := Typical.all (fun x : Index =>
    Typical.all (fun i => (hc i).move ((Window.plane J).translate x)))
  apply ht.mono
  intro t hh hi x i hu
  have h := hh x i (by
    intro j
    filter_upwards [hu j,Window.shift J hi x] with n hn he
    unfold A move
    rw [he]
    exact hn)
  filter_upwards [h,Window.shift J hi x] with n hn he
  unfold A move at hn
  rwa [he] at hn

variable {q : ℕ → Index}

theorem Rooted.Transport.copied (h : Transport B B' G q) (p : B'.Node) :
    ∀ᶠ n in U, B.lookup (q n + p) = B.copyNode q p n := by
  filter_upwards [h.copy p] with n hn
  rw [← hn,lookup,dif_pos (B.copyNode q p n).property]

theorem rowContinuous (f : Row d) : Continuous f := f.continuous_of_finiteDimensional

theorem bit_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u U (𝓝 a))
    (hb : ∀ᶠ n in U, u n = 0 ∨ u n = 1) :
    (a = 0 ∨ a = 1) ∧ ∀ᶠ n in U, u n = a := by
  rcases Ultrafilter.eventually_or.mp hb with ha|ha
  · have he : a = 0 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
    exact ⟨Or.inl he,he.symm ▸ ha⟩
  · have he : a = 1 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
    exact ⟨Or.inr he,he.symm ▸ ha⟩

theorem Rooted.Transport.transfers_tag (h : Transport B B' G q)
    (hu : Tendsto ν U atTop) (hc : Detect B v f y q ν) (hw : OldLimit B B' D q v w)
    (hb : Block D v f H) (p : B'.Node) (i : Fin 4) (hl : B'.live D (B'.atRole p i)) :
    ∀ᶠ n in U, steps v f y ν n (B.copyNode q p n) i = Tag w f y (B'.atRole p i) := by
  let l := B'.atRole p i
  let L' (n : ℕ) := B.atRole (B.copyNode q p n) i
  have hf : Tendsto (fun n => f (v (L' n))) U (𝓝 (f (w l))) :=
    ((rowContinuous f).tendsto _).comp (hw p i hl)
  have hy : Tendsto (fun n => |y (v (L' n))|) U (𝓝 |y (w l)|) :=
    (((rowContinuous y).tendsto _).comp (hw p i hl)).abs
  have h₀ := (bit_limit hf ((h.copy_live p i).mp hl |>.mono fun n hn => hb.1 _ hn)).2
  by_cases ht : f (w l) = 1 ∧ y (w l) = 0
  · have hc' := hc p i (by
      intro j
      have hh := hy.eventually (gt_mem_nhds (show |y (w l)| < dyad j by
        rw [ht.2,abs_zero]; exact dyad_pos _))
      filter_upwards [hh,h₀,h.copied p] with n hn he hq
      rw [hq]
      exact ⟨he.trans ht.1,hn⟩)
    filter_upwards [hc',h.copied p] with n hn hq
    rw [hq] at hn
    exact (gate_of hn).trans (gate_of ht).symm
  · have hh : ∀ᶠ n in U, ¬ CloseZero v f y (L' n) (ν n) := by
      by_cases he : f (w l) = 1
      · have hy' : 0 < |y (w l)| := abs_pos.mpr (fun h => ht ⟨he,h⟩)
        have hk := (dyad_zero.comp hu).eventually_lt hy hy'
        exact hk.mono fun n hn hh => (not_lt_of_ge hn.le hh.2)
      · exact h₀.mono fun _ hn hh => he (hn.symm.trans hh.1)
    exact hh.mono fun _ hn => (gate_of_not hn).trans (gate_of_not ht).symm

end FourLines.FiniteRank
end
end SourceTagLift

section SourceMaximal

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

variable {f y : Row d} {H : Space d} {q : ℕ → Index}

theorem Rooted.ListData.translate (h : ListData G B v) (J : ℕ) :
    Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
      (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J t n)) →
      ∃ (B' : Rooted S) (w : B'.Decoration d), Transport B B' G (Window.centers J t) ∧
        OldLimit B B' D (Window.centers J t) v w ∧ ListData G B' w ∧ Covers B B' D v w) := by
  let V : ℕ → B.Assignment d := fun _ p i => v (B.atRole p i)
  obtain ⟨M,hM,hm⟩ := h.measured.bounded
  have he := h.root.rich.good.recorded (V := V) J hM (fun _ _ _ _ => hm _ _)
  apply ((h.root.transport J).and (he.and (h.measured.recapture J))).mono
  rintro t ⟨hs,ht,hr⟩ hi hp
  obtain ⟨B',H⟩ := hs hi hp
  obtain ⟨w,hw,hw'⟩ := H.old_limit hm
  have hv := H.measured (V := V) (v := w) hw hi ht ⟨_,hM,hw'⟩
  have hc := H.cover (hr hi) (w := w) hw
  exact ⟨B',w,H,hw,⟨H.target,hv,H.old_redraw hw h.redraws,hc.spans h.spans,
    H.old_one hw h.one,H.old_slope hw h.slope⟩,hc⟩

theorem Rooted.Transport.old_block (h : Transport B B' G q)
    (hu : OldLimit B B' D q v w) (hb : Block D v f H) :
    Binary D (f ∘ w) ∧
    (∀ p, B'.chosen D p → ∀ i j, f (w (B'.atRole p i)) = f (w (B'.atRole p j))) ∧
    (∀ l, B'.live D l → f (w l) = 1 → w l ∈ H) := by
  have ht (p : B'.Node) (i) (hl : B'.live D (B'.atRole p i)) :=
    (rowContinuous f).continuousAt.tendsto.comp (hu p i hl)
  have he (l) (hl : B'.live D l) :
      (f (w l) = 0 ∨ f (w l) = 1) ∧ (f (w l) = 1 → w l ∈ H) := by
    let p := (B'.rep l).1
    let i := (B'.rep l).2
    have hh : B'.atRole p i = l := B'.carrier_rep l
    have hh' : B'.live D (B'.atRole p i) := hh.symm ▸ hl
    have ht' := (h.copy_live p i).mp hh'
    obtain ⟨ha,hc⟩ := bit_limit (ht p i hh') (ht'.mono fun _ hn => hb.1 _ hn)
    rw [← hh]
    refine ⟨ha,fun hf => ?_⟩
    exact (H.closed_of_finiteDimensional).mem_of_tendsto (hu p i hh')
      ((ht'.and hc).mono fun _ hn => hb.2.2.2 _ hn.1 (hn.2.trans hf))
  refine ⟨fun l hl => (he l hl).1,?_,fun l hl => (he l hl).2⟩
  intro p hp i j
  have hl := h.target.rich.good.chosen_live hp
  exact tendsto_nhds_unique_of_eventuallyEq (ht p i (hl i)) (ht p j (hl j))
    (((h.copy_chosen p).mp hp).mono fun _ hn => hb.2.1 _ hn i j)

theorem Rooted.ListData.translate_tagged (h : ListData G B v) (hb : Block D v f H)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) (y : Row d) (J : ℕ) :
    ∃ ν : ℕ → ℕ, (∀ᶠ n in U, Q (ν n) n) ∧
      Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
        (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J t n)) →
        ∃ (B' : Rooted S) (w : B'.Decoration d),
          Transport B B' G (Window.centers J t) ∧
          OldLimit B B' D (Window.centers J t) v w ∧ ListData G B' w ∧
          B'.Measured D (Rooted.extended w (Tag w f y)) ∧
          ∀ i, ∀ᶠ n in U, steps v f y ν n (B.lookup (Window.centers J t n)) i =
            Tag w f y (B'.atRole B'.center i)) := by
  obtain ⟨ν,hν,hν',hc⟩ := detected v f y J Q hQ
  obtain ⟨M,_,hm⟩ := h.measured.bounded
  have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have ht := h.root.rich.good.recorded J hM (stackBound (step_bound v f y ν) hm)
  refine ⟨ν,hν',?_⟩
  apply ((h.translate J).and (hc.and ht)).mono
  rintro t ⟨ha,hc',ht'⟩ hi he
  obtain ⟨C,w,H',hw,hl,_⟩ := ha hi he
  have hu := H'.transfers_tag hν (hc' hi) hw hb
  have hh : NewLimit B C D (Window.centers J t) (steps v f y ν) (Tag w f y) :=
    fun p i hi => tendsto_const_nhds.congr' ((hu p i hi).mono fun _ hn => hn.symm)
  obtain ⟨K,hK,hk⟩ := hl.measured.bounded
  have hp : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,w,H',hw,hl,H'.measured (stacked_limit hw hh) hi ht'
    ⟨_,hp,extendedBound (tag_bound w f y) hk⟩,?_⟩
  intro i
  filter_upwards [hu C.center i (hl.root.rich.good.chosen_live hl.root.chosen i),
    H'.copied C.center] with n hn hq
  have h₀ : C.center.val = 0 := rfl
  rw [h₀,add_zero] at hq
  rwa [hq]

end FourLines.FiniteRank
end
end SourceMaximal

section SourceDiffuse

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

variable {f y : Row d} {H : Space d} {q : ℕ → Index}

theorem Rooted.Transport.make_block (tr : Transport B B' G q) (hS : Setting S k r)
    (hu : OldLimit B B' D q v w) (hb : Block D v f H) (hw : ListData G B' w)
    (hm : MaximalList G d) (hg : B'.Measured D (Rooted.extended w (Tag w f y)))
    {i : Fin 4} (hi : Tag w f y (B'.atRole B'.center i) = 1) :
    ∃ h : Row d, Block D w h (H ⊓ LinearMap.ker y) := by
  obtain ⟨P,T,ν,hR⟩ := regular_of_list hw (hw.reproduces hm)
  obtain ⟨_,hc,he⟩ := tr.old_block hu hb
  have ht : Binary D (Tag w f y) := fun l _ => tag_bits w f y l
  have hall := hR.all_or_none hS hg ht y (by
    intro p hp a b ha
    rw [tag_eq]
    have ha' := (tag_eq _ _ _ _).mp ha
    rw [hc p hp b a,ha'.1]
    simp)
  have hr (p) (hp : B'.chosen D p) :
      detTest (B'.slope ∘ B'.atRole p) (Tag w f y ∘ B'.atRole p) = 0 := by
    funext j
    rw [detTest_eq,Pi.zero_apply]
    simp only [Function.comp_apply]
    rw [hall _ hp j 0,hall _ hp 1 0]
    ring
  obtain ⟨h,hh⟩ := hm.linear hw hg hr
  refine ⟨h,?_,?_,⟨B'.center,hw.root.chosen,?_⟩,?_⟩
  · intro l hl
    rw [← hh _ hl]
    exact ht _ hl
  · intro p hp i j
    rw [← hh _ (P.good.chosen_live hp i),← hh _ (P.good.chosen_live hp j),hall _ hp i j]
  · rw [← hh _ (P.good.chosen_live hw.root.chosen 0),hall _ hw.root.chosen 0 i,hi]
  · intro l hl ha
    obtain ⟨h₁,h₂⟩ := (tag_eq w f y l).mp ((hh _ hl).trans ha)
    exact ⟨he l hl h₁,LinearMap.mem_ker.mpr h₂⟩

def closeMarks (D : S.Data) (v : B.Decoration d) (f y : Row d) (i : Fin 4)
    (J j n : ℕ) : Finset Index :=
  (box (0,0) (J*n)).filter fun x => observed S.plane B.root D.markedCells x ∧
    CloseZero v f y (B.atRole (B.lookup x) i) j

theorem MinimalBlock.diffuse (h : MinimalBlock G v f H) (hS : Setting S k r)
    (hy : ¬ H ≤ LinearMap.ker y) (i : Fin 4) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in U,
      ((closeMarks D v f y i J j n).card:ℝ) < ε*(n:ℝ)^2 := by
  by_contra! hbad
  let Q (j n : ℕ) := ε*(n:ℝ)^2 ≤ ((closeMarks D v f y i J j n).card:ℝ)
  have hh (j) : ∀ᶠ n in U, Q j n := hbad j
  obtain ⟨ν,hν,hv⟩ := h.data.translate_tagged h.block Q hh y J
  let E (n) := closeMarks D v f y i J (ν n) n
  have hp : Window.Populous J E :=
    ⟨.of_forall fun _ => filter_subset _ _,ε,he,hν⟩
  obtain ⟨t,ht,hi,hx⟩ := hp.select hv
  obtain ⟨C,w,tr,hu,hw,hg,hθ⟩ := ht hi (hx.mono fun _ hn => (mem_filter.mp hn).2.1)
  have hb : Tag w f y (C.atRole C.center i) = 1 := by
    obtain ⟨n,hn,hs⟩ := (hx.and (hθ i)).exists
    exact hs.symm.trans (gate_of (mem_filter.mp hn).2.2)
  obtain ⟨z,hz⟩ := tr.make_block hS hu h.block hw h.maximal hg hb
  exact (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hy)).not_ge
    (h.least C w z _ hw hz)

end FourLines.FiniteRank
end
end SourceDiffuse

section SourceDefects

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open scoped BigOperators
open Average Patches.Data

variable (Z : B.Routing) (G)

theorem flaw_limit (i : B.Incident) (j : ℕ) (t : ℤ) :
    Tendsto (fun n => flaws G j n ((S.shift n ^ t) (B.flag i n))) U
      (𝓝 (gate (B.bad G j (Z.point i t).val))) := by
  let p := Z.point i t
  apply (gate_limit (fun n => badCells G j n (S.atIndex B.root p n))).congr'
  filter_upwards [Z.follows_zpow i t,p.property] with n hn hp
  rw [← hn]
  exact congrArg gate (propext (and_iff_right hp))

def flawWeight (i : B.Incident) (j : ℕ) (t : ℤ) :=
  gate (B.bad G j (Z.point i t).val)

theorem flaw_counts (hc : Clean G B.root) (i : B.Incident) :
    ∀ᶠ j in atTop, ∀ k : ℕ,
    (∑ t ∈ range (k+1), flawWeight G Z i j (t:ℤ)) ≤ dyad j * (k+1) ∧
    (∑ t ∈ range (k+1), flawWeight G Z i j (-(t:ℤ))) ≤ dyad j * (k+1) := by
  obtain ⟨hp,hm⟩ := hc i.1.val i.1.2 i.2
  filter_upwards [hp,hm] with j hj hj'
  intro k
  have he (f : ℕ → ℝ) (hh : (𝔼 t ∈ range (k+1), f t) ≤ dyad j) :
      ∑ t ∈ range (k+1), f t ≤ dyad j * (k+1) := by
    rw [expect_eq_sum_div_card, card_range,Nat.cast_succ,div_le_iff₀ (by positivity)] at hh
    exact hh
  constructor
  · apply he
    refine le_of_tendsto (f := fun n => shift (S.shift n) (k+1) (flaws G j n)
      (B.flag i n)) ?_ (hj (k+1))
    apply tendsto_average
    intro t
    simpa only [flawWeight, zpow_natCast] using flaw_limit G Z i j t
  · apply he
    refine le_of_tendsto (f := fun n => shift ((S.shift n)⁻¹) (k+1) (flaws G j n)
      (B.flag i n)) ?_ (hj' (k+1))
    apply tendsto_average
    intro t
    simpa only [flawWeight, zpow_neg, zpow_natCast, inv_pow] using flaw_limit G Z i j (-(t:ℤ))

theorem flaw_segment (hc : Clean G B.root) (i : B.Incident) :
    ∀ᶠ j in atTop, ∀ k : ℕ,
    (∑ t ∈ segment k, flawWeight G Z i j t) ≤ 2 * dyad j * (k+1) := by
  filter_upwards [flaw_counts G Z hc i] with j hj
  intro k
  let f := flawWeight G Z i j
  let X := (range (k+1)).image (fun t : ℕ => (t:ℤ))
  let Y := (range (k+1)).image (fun t : ℕ => -(t:ℤ))
  have hs : segment k ⊆ X ∪ Y := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    rcases le_total 0 t with hh|hh
    · apply mem_union_left; apply mem_image.mpr; exact ⟨t.toNat,mem_range.mpr (by omega),by omega⟩
    · apply mem_union_right; apply mem_image.mpr; exact ⟨(-t).toNat,mem_range.mpr (by omega),by omega⟩
  have nn (t) : 0 ≤ f t := gate_nonneg _
  apply (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => nn t)).trans
  have he : ∑ t ∈ X ∪ Y, f t + ∑ t ∈ X ∩ Y, f t = ∑ t ∈ X, f t + ∑ t ∈ Y, f t := sum_union_inter
  have ht := sum_nonneg (s := X ∩ Y) (fun t _ => nn t)
  have hx : ∑ t ∈ X, f t ≤ dyad j * (k+1) := by
    unfold X
    rw [sum_image (by intro a _ b _ he; simp at he; exact he)]
    exact (hj k).1
  have hy : ∑ t ∈ Y, f t ≤ dyad j * (k+1) := by
    unfold Y
    rw [sum_image (by intro a _ b _ he; simp at he; exact he)]
    exact (hj k).2
  change (∑ t ∈ X ∪ Y, f t) ≤ _
  linarith only [he,ht,hx,hy]

end FourLines.FiniteRank
end
end SourceDefects

section SourceDamage

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

theorem fixed_node (ν : ℕ → ℕ) {K : ℕ} (hK : 0 < K) (p : B.Node) :
    ∀ᶠ n in atTop, p ∈ (rootView ν n).nodes B K := by
  filter_upwards [eventually_ge_atTop (reach p.val)] with n hn
  apply mem_nodes.mpr
  apply box_mono (hn.trans (Nat.le_mul_of_pos_left n hK))
  simpa only [rootView,zero_add] using reach_mem 0 p.val

theorem fixed_inner (s : Survey P G atTop (rootView ν)) (p : B.Node) :
    ∀ᶠ n in atTop, len2 ((rootView ν n).site P p) < 1 := by
  have ht : Tendsto (fun n : ℕ => P.scaledRank 0 n p.val) atTop (𝓝 0) := by
    simpa only [Physical.scaledRank,zero_smul,Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const
        (P.A (indexReal (p.val - 0)))
  have ht' := ht.norm.eventually (gt_mem_nhds (show ‖(0:Pt)‖ < 1/4 by norm_num))
  filter_upwards [ht', fixed_node ν (by decide : 0 < 1) p,
    s.accurate 1 (1/4) (by norm_num)] with n hn hp ha
  have h : ‖(rootView ν n).site P p‖ ≤ 1/2 := by
    have hh := (norm_le_l1 _).trans (ha.site p (Or.inl (mem_nodes.mp hp)))
    exact (norm_le_norm_sub_add _ (P.scaledRank 0 n p.val)).trans
      ((add_le_add hh hn.le).trans (by norm_num))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at hx hy
  unfold len2
  linarith

theorem damage_bound (Z : B.Routing) {w : View} {i : B.Incident}
    (hR : 0 < w.R) (hi : i.1 ∈ w.nodes B T.K) :
    ((T.damaged w (B.carrier i)).card:ℝ) ≤
      ∑ t ∈ segment (stepBound L T.K T.K * w.R), flawWeight G Z i w.j t := by
  unfold flawWeight
  rw [gate_sum]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (f := Z.point i))
  apply card_le_card
  intro p hp
  obtain ⟨hp',hh⟩ := mem_filter.mp hp
  obtain ⟨hn,hb⟩ := mem_bad.mp hp'
  obtain ⟨t,rfl⟩ := through_orbit Z hh
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨travel_box Z hR hi hn,hb⟩,rfl⟩

theorem Sweep.Cut.K_pos (T : Cut P G) : 0 < T.K :=
  lt_of_lt_of_le (Nat.succ_pos _) T.big

theorem Sweep.Regular.damages (h : Regular T v ν) (l : B.Carrier) :
    ∀ᶠ n in atTop, ((T.damaged (rootView ν n) l).card:ℝ) ≤ T.c * n := by
  obtain ⟨Z⟩ := P.good.routing
  let i := B.rep l
  let M := stepBound L T.K T.K
  have hs : ∀ᶠ j in atTop, 2 * dyad j * ((M:ℝ)+1) ≤ T.c := by
    have ht := (dyad_zero.const_mul 2).mul_const ((M:ℝ)+1)
    rw [mul_zero,zero_mul] at ht
    exact ht.eventually (ge_mem_nhds T.density)
  filter_upwards [h.survey.late.eventually hs, h.survey.late.eventually
    (flaw_segment G Z h.list.root.clean i),fixed_node ν T.K_pos i.1,
    eventually_gt_atTop 0] with n hn hf hi hp
  have hd := damage_bound (T := T) (i := i) Z hp hi
  rw [show B.carrier i = l from B.carrier_rep l] at hd
  apply (hd.trans (hf (M*n))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n))
  rw [Nat.cast_mul,mul_assoc (2 * _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact_mod_cast hp)
    (mul_nonneg (by norm_num) (dyad_pos _).le)

theorem Sweep.Regular.fixed_active (h : Regular T v ν) {l : B.Carrier} (hl : B.live D l) :
    ∀ᶠ n in atTop, l ∈ (rootView ν n).active G B T.K := by
  let i := B.rep l
  filter_upwards [fixed_node ν T.K_pos i.1, h.survey.late.eventually
    (h.list.root.rich.tail i.1.val)] with n hi hn
  exact mem_active.mpr ⟨hl,i,B.carrier_rep l,hi,hn⟩

theorem Sweep.Regular.fixed_keep (h : Regular T v ν) {l : B.Carrier} (hl : B.live D l) :
    ∀ᶠ n in atTop, l ∈ T.keep (rootView ν n) := by
  let i := B.rep l
  have he : B.incident l i.1 := ⟨i.2,B.carrier_rep l⟩
  filter_upwards [h.fixed_active hl, h.damages l, fixed_inner h.survey i.1] with n ha hd hi
  refine (T.mem_keep).mpr ⟨ha,?_,fun hr => hd.not_gt (T.mem_removed.mp hr).2⟩
  exact (radius2_le ((rootView ν n).site_incident P he)).trans_lt (hi.trans_le T.lower)

theorem Sweep.Regular.fixed_marks (h : Regular T v ν) {p : B.Node} (hp : B.chosen D p) :
    ∀ᶠ n in atTop, p ∈ T.marks (rootView ν n) := by
  have hk : ∀ᶠ n in atTop, ∀ i, B.atRole p i ∈ T.keep (rootView ν n) :=
    eventually_all.mpr fun i => h.fixed_keep (P.good.chosen_live hp i)
  filter_upwards [fixed_node ν T.K_pos p, fixed_inner h.survey p,hk] with n hn hi ha
  exact T.mem_marks.mpr ⟨hn,hp,(hi.le.trans T.lower).trans (le_add_of_nonneg_right
    (by unfold Sweep.margin; positivity)),ha⟩

end FourLines.FiniteRank
end
end SourceDamage

section SourceKernels

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

abbrev Attribute (m : ℕ) := Fin m → ℝ

def probe (c b : ℝ) (x : Pt) : ℝ := Sweep.cutoff (b⁻¹ • (x - (0,c)))

theorem probe_cont (c b : ℝ) : Continuous (probe c b) :=
  continuous_cutoff.comp (by fun_prop)

theorem probe_nn (c b : ℝ) (x : Pt) : 0 ≤ probe c b x := cutoff_nonneg _

theorem probe_off (c : ℝ) (hb : 0 < b) : Off (probe c b) (4*b + |c|) := by
  intro x hx
  apply off_cutoff
  have he : ‖((0,c):Pt)‖ = |c| := by simp [Prod.norm_def]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,le_div_iff₀ hb]
  linarith only [norm_sub_norm_le x ((0,c):Pt),hx,he]

theorem probe_one {c : ℝ} (hb : 0 < b) {x : Pt} (hx : ‖x - (0,c)‖ ≤ 3*b) :
    probe c b x = 1 := by
  apply cutoff_one
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,div_le_iff₀ hb]

theorem probe_integral (c b : ℝ) : (∫ x, probe c b x) = b^2 * ∫ x, Sweep.cutoff x := by
  unfold probe
  rw [integral_sub_right_eq_self (fun x : Pt => Sweep.cutoff (b⁻¹ • x)) (0,c),
    Measure.integral_comp_inv_smul,show Module.finrank ℝ Pt = 2 by
      rw [Module.finrank_prod,Module.finrank_self],abs_of_nonneg (sq_nonneg _),smul_eq_mul]

def readAt (D : S.Data) (v : B.Decoration d) (i : Fin 4)
    (g : Attribute d → ℝ) (p : B.Node) := if B.chosen D p then g (v (B.atRole p i)) else 0

def readingMean (D : S.Data) (v : B.Decoration d) (i : Fin 4) (g : Attribute d → ℝ) :=
  spatialMean (B.cells (readAt D v i g))

theorem lawAt (P : B.Physical D) (hv : P.Generic v) (i : Fin 4)
    {g : Attribute d → ℝ} (hg : Continuous g) :
    Homogeneous (B.cells (readAt D v i g)) (readingMean D v i g) := by
  obtain ⟨c,hc,_⟩ := hv.marks (fun x => g (x i).1) (by fun_prop)
  change Homogeneous (B.cells (readAt D v i g)) c at hc
  rwa [readingMean,mean_value hc.1]

def UnitTest {E : Type*} [TopologicalSpace E] (g : E → ℝ) :=
  Continuous g ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 1

theorem readAt_nn (D : S.Data) (v : B.Decoration d) (i : Fin 4)
    {g : Attribute d → ℝ} (hg : UnitTest g) (p : B.Node) : 0 ≤ readAt D v i g p := by
  unfold readAt
  split
  · exact (hg.2 _).1
  · exact le_rfl

theorem cells_read (D : S.Data) (v : B.Decoration d) (i : Fin 4)
    {g : Attribute d → ℝ} (hg : UnitTest g) (p : Index) :
    |B.cells (readAt D v i g) p| ≤ 1 := by
  apply cells_bound zero_le_one _ p
  intro a
  rw [abs_of_nonneg (readAt_nn D v i hg a),readAt]
  split
  · exact (hg.2 _).2
  · exact zero_le_one

def probeSum (u : View) (P : B.Physical D) (v : B.Decoration d) (i : Fin 4)
    (g : Attribute d → ℝ) (J : ℕ) (c b : ℝ) :=
  ∑ p ∈ u.nodes B J, readAt D v i g p * probe c b (u.pos P p)

theorem Sweep.Survey.probe_limit (s : Survey P G F Y) (hv : P.Generic v) (i : Fin 4)
    {g : Attribute d → ℝ} (hg : UnitTest g) (c : ℝ) (hb : 0 < b)
    (hj : aperture P.A (4*b + |c|) ≤ J) :
    Tendsto (fun j => probeSum (Y j) P v i g J c b / ((Y j).R:ℝ)^2) F
      (𝓝 (jac P.A * readingMean D v i g * (b^2 * ∫ x, Sweep.cutoff x))) := by
  have h := s.scales.physical_limit P (cells_read D v i hg) (lawAt P hv i hg.1)
    (probe_cont c b) (probe_off c hb) hj
  simp only [node_amount,probe_integral] at h
  exact h

end FourLines.FiniteRank
end
end SourceKernels

section SourceStrips

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

theorem Sweep.Survey.near_center (s : Survey P G F Y) (c : ℝ) (hb : 0 < b) :
    ∀ᶠ i in F, ∀ p : B.Node, ‖(Y i).site P p - (0,c)‖ ≤ b →
      p ∈ (Y i).nodes B (aperture P.A (4*b + |c|)) ∧ probe c b ((Y i).pos P p) = 1 := by
  let M := ⌈2*(b+|c|)⌉₊
  filter_upwards [s.pos,s.accurate M b hb] with i hr ha
  intro p hp
  have he : ‖((0,c):Pt)‖ = |c| := by simp [Prod.norm_def]
  have hs : ‖(Y i).site P p‖ ≤ b + |c| :=
    (norm_le_norm_sub_add _ ((0,c):Pt)).trans (add_le_add hp he.le)
  have hl : l1 ((Y i).site P p) ≤ M :=
    (l1_le_norm _).trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (Nat.le_ceil _))
  have hh : ‖(Y i).site P p - (Y i).pos P p‖ ≤ b :=
    (norm_le_l1 _).trans (ha.site p (.inr hl))
  rw [norm_sub_rev] at hh
  have h₁ : ‖(Y i).pos P p‖ ≤ 4*b + |c| :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add hh hs).trans (by linarith))
  refine ⟨mem_nodes.mpr (scaledRank_le hr h₁),probe_one hb ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh hp).trans
    (by linarith))

def binWidth (L b t : ℝ) := (L+b+1)*t

theorem binWidth_pos (hL : 0 < L) (hb : 0 < b) (ht : 0 < t) : 0 < binWidth L b t :=
  mul_pos (by positivity) ht

theorem in_bin {c : ℝ} (hb : 0 < b) (ht : 0 < t) {l : B.Carrier} {p : B.Node}
    (ho : |u.off P l-c| ≤ b*t) (hp : B.incident l p) (hx : |(u.site P p).1| ≤ t) :
    ‖u.site P p - (0,c)‖ ≤ binWidth L b t := by
  have hL := (S.patch 0).L_pos
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,max_le_iff]
  unfold binWidth
  constructor
  · exact hx.trans (le_mul_of_one_le_left ht.le (by linarith))
  rw [u.site_incident P hp,add_sub_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (B.slope_bound _) hx (abs_nonneg _) hL.le) ho).trans
    (by linarith)

def strip (u : View) (G : Schedule D.tests) (P : B.Physical D) (v : B.Decoration d)
    (K : ℕ) (i : Fin 4) (g : Attribute d → ℝ) (c b t : ℝ) :=
  ∑ l ∈ lines u G B K i, if |u.off P l-c| ≤ b*t then g (v l) else 0

def testSum (u : View) (P : B.Physical D) (v : B.Decoration d)
    (i : Fin 4) (g : Attribute d → ℝ) (c z : ℝ) :=
  probeSum u P v i g (aperture P.A (4*z+|c|)) c z

theorem Sweep.Survey.strip_test (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (c b t : ℝ), 0 < b → 0 < t → t ≤ 1 → ∀ᶠ j in F,
      ∀ (i : Fin 4) (g : Attribute d → ℝ), UnitTest g →
        a₀*t*(Y j).R * strip (Y j) G P v K i g c b t ≤
          testSum (Y j) P v i g c (binWidth L b t) := by
  obtain ⟨a₀,ha₀,hsel⟩ := s.selected Z K
  refine ⟨a₀,ha₀,?_⟩
  intro c b t hb ht ht'
  let z := binWidth L b t
  let N := aperture P.A (4*z+|c|)
  filter_upwards [hsel t ht ht',s.near_center c (binWidth_pos (S.patch 0).L_pos hb ht)]
    with j hj hq
  intro i g hg
  let w := Y j
  let W := fun (p : B.Node) => readAt D v i g p * probe c z (w.pos P p)
  have hn (p) : 0 ≤ W p := mul_nonneg (readAt_nn D v i hg _) (probe_nn _ _ _)
  apply le_trans (b := ∑ l ∈ lines w G B K i, ∑ p ∈ w.through N l, W p)
  · rw [strip,mul_sum]
    apply sum_le_sum
    intro l hl
    split
    · rename_i ho
      obtain ⟨V,hV,hv⟩ := hj _ (mem_lines.mp hl).1 0 (by norm_num)
      have hd (p) (hp : p ∈ V) : p ∈ w.through N l ∧ W p = g (v l) := by
        obtain ⟨hp',hi,hx⟩ := hv _ hp
        rw [sub_zero] at hx
        obtain ⟨hp'',he⟩ := hq p (in_bin hb ht ho hi hx)
        refine ⟨mem_through.mpr ⟨hp'',hi⟩,?_⟩
        have hr : B.atRole p i = l := by
          rw [← (mem_lines.mp hl).2]
          exact B.incident_role hi
        unfold W readAt w
        rw [if_pos hp',hr,he,mul_one]
      apply (mul_le_mul_of_nonneg_right hV (hg.2 _).1).trans
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun p hp => (hd p hp).2.ge)).trans
        (sum_le_sum_of_subset_of_nonneg (fun p hp => (hd p hp).1) (fun p _ _ => hn p))
    rw [mul_zero]
    exact sum_nonneg (fun p _ => hn p)
  rw [lines,sum_through w N _ i (fun _ p => W p)]
  exact sum_le_sum fun p _ => by split <;> first | exact le_rfl | exact hn p

def areaFactor (P : B.Physical D) (b : ℝ) :=
  jac P.A * (L+b+1)^2 * ∫ x, Sweep.cutoff x

theorem area_pos (P : B.Physical D) (hb : 0 < b) : 0 < areaFactor P b := by
  have hh : 0 < ∫ x, Sweep.cutoff x :=
    integral_pos_of_integrable_nonneg_nonzero continuous_cutoff
      (continuous_cutoff.integrable_of_hasCompactSupport off_cutoff.compact)
      cutoff_nonneg (by rw [cutoff_one (z := 0) (by simp)]; norm_num)
  exact mul_pos (mul_pos (jac_pos _) (pow_pos (add_pos (add_pos (S.patch 0).L_pos
    hb) one_pos) _)) hh

theorem Sweep.Survey.strips (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (K : ℕ) (i : Fin 4) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ (I : Finset ℝ) (g : ℝ → Attribute d → ℝ), (∀ c, UnitTest (g c)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in F,
        (∑ c ∈ I, strip (Y j) G P v K i (g c) c b t) <
          (C*t*(∑ c ∈ I, readingMean D v i (g c)) + ε)*(Y j).R := by
  obtain ⟨a₀,h₀,hstrip⟩ := s.strip_test (v := v) Z K
  let C := areaFactor P b / a₀
  refine ⟨C,div_pos (area_pos P hb) h₀,?_⟩
  intro t ht ht' I g hg ε he
  let z := binWidth L b t
  let m := ∑ c ∈ I, readingMean D v i (g c)
  have hz : 0 < z := binWidth_pos (S.patch 0).L_pos hb ht
  have hlim : Tendsto (fun j => (∑ c ∈ I, testSum (Y j) P v i (g c) c z) / ((Y j).R:ℝ)^2) F
      (𝓝 (a₀*t*(C*t*m))) := by
    have hh := tendsto_finsetSum I (fun c _ => s.probe_limit hv i (hg c) c hz le_rfl)
    simp only [← sum_div,← sum_mul,← mul_sum] at hh
    unfold testSum
    convert hh using 2
    unfold C areaFactor m z binWidth
    field_simp
  have hs : ∀ᶠ j in F, ∀ c ∈ I,
      a₀*t*(Y j).R * strip (Y j) G P v K i (g c) c b t ≤
        testSum (Y j) P v i (g c) c z :=
    (eventually_all_finset I).mpr (fun c _ => (hstrip c b t hb ht ht').mono fun _ hj =>
      hj i (g c) (hg c))
  filter_upwards [s.pos,hs,hlim.eventually (gt_mem_nhds
    (show a₀*t*(C*t*m) < a₀*t*(C*t*m+ε) from
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) (mul_pos h₀ ht)))] with j hR hs' hh
  have hR' : 0 < ((Y j).R:ℝ) := by exact_mod_cast hR
  have h₁ := (sum_le_sum hs').trans_lt ((div_lt_iff₀ (pow_pos hR' 2)).mp hh)
  rw [← mul_sum] at h₁
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos h₀ ht) hR').le
  exact h₁.trans_eq (by unfold m; ring)

end FourLines.FiniteRank
end
end SourceStrips

section SourcePartition

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

theorem partition_attribute {a : Attribute d → ℝ} (ha : Continuous a) (R : ℝ)
    (ht : 0 < t) :
    ∃ (I : Finset ℝ) (g : ℝ → Attribute d → ℝ), (∀ c, UnitTest (g c)) ∧
      (∀ x, (∑ c ∈ I, g c x) ≤ 1) ∧ (∀ x, ‖x‖ ≤ R → (∑ c ∈ I, g c x) = 1) ∧
      ∀ c x, 0 < g c x → |a x - c| ≤ t := by
  obtain ⟨I,hI⟩ := ((isCompact_closedBall (0 : Attribute d) R).image ha).elim_finite_subcover
    (fun c : ℝ => Metric.ball c (t/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos ht)⟩)
  let w (c : ℝ) (x : Attribute d) := if c ∈ I then max 0 (t - |a x - c|) else 0
  let z (x : Attribute d) := max (t/2) (∑ c ∈ I, w c x)
  let g (c : ℝ) (x : Attribute d) := w c x / z x
  have hw (c : ℝ) : Continuous (w c) := by
    unfold w
    split <;> fun_prop
  have hn (c x) : 0 ≤ w c x := by unfold w; split; exact le_max_left _ _;exact le_rfl
  have hz (x) : 0 < z x := (half_pos ht).trans_le (le_max_left _ _)
  have hc : Continuous z := by unfold z; fun_prop
  refine ⟨I,g,?_,?_,?_,?_⟩
  · intro c
    refine ⟨(hw c).div hc (fun x => (hz x).ne'),fun x =>
      ⟨div_nonneg (hn c x) (hz x).le,(div_le_one (hz x)).mpr ?_⟩⟩
    by_cases h : c ∈ I
    · exact (single_le_sum (f := fun b => w b x) (fun _ _ => hn _ _) h).trans (le_max_right _ _)
    · rw [show w c x = 0 by simp [w,h]]
      exact (hz _).le
  · intro x
    unfold g
    rw [← sum_div,div_le_one (hz x)]
    exact le_max_right _ _
  · intro x hx
    obtain ⟨c,hc'⟩ := Set.mem_iUnion.mp (hI (Set.mem_image_of_mem a
      (show x ∈ Metric.closedBall (0 : Attribute d) R by simpa using hx)))
    obtain ⟨hm,hc''⟩ := Set.mem_iUnion.mp hc'
    rw [Metric.mem_ball, Real.dist_eq] at hc''
    have hp : t/2 ≤ ∑ c ∈ I, w c x := by
      apply le_trans _ (single_le_sum (f := fun b => w b x) (fun _ _ => hn _ _) hm)
      unfold w
      rw [if_pos hm]
      exact le_max_of_le_right (by linarith)
    unfold g
    rw [← sum_div,div_eq_iff (hz x).ne',one_mul]
    exact (max_eq_right hp).symm
  intro c x h
  have hh := (div_pos_iff_of_pos_right (hz x)).mp h
  unfold w at hh
  split at hh
  · exact (sub_pos.mp ((lt_max_iff.mp hh).resolve_left (lt_irrefl _))).le
  · exact (lt_irrefl _ hh).elim

theorem reading_sum (P : B.Physical D) (hv : P.Generic v) (i : Fin 4)
    {I : Finset ℝ} {g : ℝ → Attribute d → ℝ} (hg : ∀ c, UnitTest (g c))
    (h : ∀ x, (∑ c ∈ I, g c x) ≤ 1) :
    (∑ c ∈ I, readingMean D v i (g c)) ≤ 3 := by
  have ht := tendsto_finsetSum I (fun c _ => box_limit (cells_read D v i (hg c))
    (lawAt P hv i (hg c).1).1)
  simp only [← sum_div,← mul_sum] at ht
  have hn : 4*(∑ c ∈ I, readingMean D v i (g c)) ≤ cap 1 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity),sum_comm]
    have hb := box_card_le 1 hn 0
    rw [one_mul,← mul_one ((box 0 n).card:ℝ),← nsmul_eq_mul,← sum_const] at hb
    apply le_trans _ hb
    apply sum_le_sum
    intro p _
    unfold cells
    split
    · unfold readAt
      split
      · exact h _
      · simp
    · simp
  norm_num [cap] at hn
  linarith

theorem Sweep.Survey.offset_diffuse (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (K : ℕ) (i : Fin 4) {a₁ : Attribute d → ℝ} (ha : Continuous a₁) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in F,
      (((lines (Y j) G B K i).filter fun l =>
        |(Y j).off P l - a₁ (v l)| ≤ t).card:ℝ) < ε*(Y j).R := by
  obtain ⟨C,hC,h⟩ := s.strips Z hv K i (by norm_num : (0:ℝ) < 2)
  let t := min 1 (ε/2/(3*C))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (3*C) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨M,hM,hm⟩ := hv.bounded
  obtain ⟨I,g,hg,hi,hu,hs⟩ := partition_attribute ha M ht
  have hm' := reading_sum P hv i hg hi
  refine ⟨t,ht,?_⟩
  filter_upwards [h t ht (min_le_left _ _) I g hg (ε/2) (half_pos he)] with j hj
  apply lt_of_le_of_lt _ (hj.trans_le (mul_le_mul_of_nonneg_right
    (by nlinarith only [ht',mul_le_mul_of_nonneg_left hm' (mul_pos hC ht).le]) (Nat.cast_nonneg _)))
  unfold strip
  rw [← gate_sum,sum_comm]
  apply sum_le_sum
  intro l _
  have hn (c : ℝ) : 0 ≤ if |(Y j).off P l-c| ≤ 2*t then g c (v l) else 0 := by
    split; exact (hg c).2 _ |>.1; exact le_rfl
  by_cases hh : |(Y j).off P l - a₁ (v l)| ≤ t
  · rw [gate_of hh,← hu (v l) ((pi_norm_le_iff_of_nonneg hM.le).mpr (hm l))]
    apply sum_le_sum
    intro c _
    split
    · exact le_rfl
    rename_i h'
    apply le_of_not_gt
    intro hp
    apply h'
    exact (abs_sub_le _ (a₁ (v l)) _).trans ((add_le_add hh (hs c _ hp)).trans_eq (two_mul _).symm)
  rw [gate_of_not hh]
  exact sum_nonneg fun c _ => hn c

end FourLines.FiniteRank
end
end SourcePartition

section SourceLowMass

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f y : Row d} {H : Space d}

def lowCut (f y : Row d) (j : ℕ) (x : Attribute d) :=
  max 0 (min 1 (min (f x) (2 - 2*|y x|/dyad j)))

theorem low_unit (f y : Row d) (j : ℕ) : UnitTest (lowCut f y j) := by
  refine ⟨?_,fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have hf := rowContinuous f
  have hy := rowContinuous y
  unfold lowCut
  fun_prop

theorem low_one {j : ℕ} {x : Attribute d} (hf : f x = 1) (hy : |y x| ≤ dyad j/2) :
    lowCut f y j x = 1 := by
  have hh : 2*|y x|/dyad j ≤ 1 := (div_le_one (dyad_pos _)).mpr (by linarith)
  simp [lowCut,hf,min_eq_left (show 1 ≤ 2-2*|y x|/dyad j by linarith)]

theorem low_read (h : MinimalBlock G v f H) (i : Fin 4) (y : Row d) (j : ℕ) (x : Index) :
    B.cells (readAt D v i (lowCut f y j)) x ≤
      gate (observed S.plane B.root D.markedCells x ∧
        CloseZero v f y (B.atRole (B.lookup x) i) j) := by
  by_cases ha : S.active (S.atIndex B.root x)
  · let p : B.Node := ⟨x,ha⟩
    have hl : B.lookup x = p := dif_pos ha
    rw [hl,show x = p.val from rfl,B.cells_node,readAt]
    split
    · rename_i hp
      let l := B.atRole p i
      by_cases hg : 0 < lowCut f y j (v l)
      · have hh : 0 < min 1 (min (f (v l)) (2 - 2*|y (v l)|/dyad j)) :=
          (lt_max_iff.mp hg).resolve_left (lt_irrefl _)
        obtain ⟨hf,hy⟩ := lt_min_iff.mp (lt_min_iff.mp hh).2
        have hf' : f (v l) = 1 :=
          (h.block.1 l (h.data.root.rich.good.chosen_live hp i)).resolve_left hf.ne'
        have hy' : |y (v l)| < dyad j := by
          have ht := (div_lt_iff₀ (dyad_pos j)).mp (sub_pos.mp hy)
          linarith only [ht]
        erw [gate_of (And.intro ((B.observed_at D.chosen p).mpr hp)
          (show CloseZero v f y l j from ⟨hf',hy'⟩))]
        exact ((low_unit f y j).2 _).2
      exact (le_of_not_gt hg).trans (gate_nonneg _)
    · exact gate_nonneg _
  rw [cells,dif_neg ha]
  exact gate_nonneg _

theorem count_gate {α : Type*} (A : α → Prop) [DecidablePred A] (X : Finset α) :
    ((X.filter A).card:ℝ) = ∑ x ∈ X, gate (A x) := by
  rw [gate_sum]
  congr 2
  ext x
  simp

theorem MinimalBlock.low_mass (h : MinimalBlock G v f H) (hS : Setting S k r)
    (P : B.Physical D) (hy : ¬ H ≤ LinearMap.ker y) (i : Fin 4) (he : 0 < ε) :
    ∃ j : ℕ, readingMean D v i (lowCut f y j) ≤ ε := by
  obtain ⟨j,hj⟩ := h.diffuse hS hy i 1 he
  have hg := low_unit f y j
  have hv := P.measured h.data.measured
  have ht := box_limit (cells_read D v i hg) (lawAt P hv i hg.1).1
  have hh : 4 * readingMean D v i (lowCut f y j) ≤ ε := by
    apply le_of_tendsto (ht.mono_left U_le)
    filter_upwards [hj,(eventually_gt_atTop 0).filter_mono U_le] with n hn hp
    unfold closeMarks at hn
    rw [one_mul,count_gate] at hn
    rw [div_le_iff₀ (by positivity)]
    exact (sum_le_sum (fun p _ => low_read h i y j p)).trans hn.le
  exact ⟨j,by linarith⟩

theorem MinimalBlock.attribute_diffuse (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G F Y) (Z : B.Routing) (hy : ¬ H ≤ LinearMap.ker y)
    (K : ℕ) (i : Fin 4) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in F,
      (((lines (Y j) G B K i).filter fun l =>
        f (v l) = 1 ∧ |y (v l)| ≤ t).card:ℝ) < ε*(Y j).R := by
  let b := (1+L) * Sweep.reach P.A K
  have hb : 0 < b := mul_pos (add_pos one_pos (S.patch 0).L_pos) (reach_pos _ _)
  have hv := P.measured h.data.measured
  obtain ⟨C,hC,hh⟩ := s.strips Z hv K i hb
  obtain ⟨m,hm⟩ := h.low_mass hS P hy i (show 0 < ε/2/C by positivity)
  have hc := (le_div_iff₀ hC).mp hm
  let g := lowCut f y m
  have hg := low_unit f y m
  refine ⟨dyad m/2,half_pos (dyad_pos m),?_⟩
  have hs := hh 1 one_pos le_rfl {0} (fun _ => g) (fun _ => hg) (ε/2) (half_pos he)
  filter_upwards [s.off_bound K,hs] with j hj ht
  rw [sum_singleton,sum_singleton,mul_one] at ht
  unfold g at ht
  have hmid : C * readingMean D v i (lowCut f y m) + ε / 2 ≤ ε := by linarith only [hc]
  apply lt_of_le_of_lt _ (ht.trans_le (mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg _)))
  unfold strip
  rw [count_gate]
  apply sum_le_sum
  intro l hl
  rw [sub_zero,mul_one,if_pos (hj l (mem_lines.mp hl).1)]
  by_cases ha : f (v l) = 1 ∧ |y (v l)| ≤ dyad m/2
  · rw [gate_of ha,low_one ha.1 ha.2]
  rw [gate_of_not ha]
  exact (hg.2 _).1

end FourLines.FiniteRank
end
end SourceLowMass

section SourceUniformHyper

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {X : Finset α} {x : α → E}

def HyperSmall (X : Finset α) (x : α → E) (M : ℝ) :=
  ∀ y : E →ₗ[ℝ] ℝ, y ≠ 0 → ((X.filter fun l => y (x l) = 0).card:ℝ) < M

theorem HyperSmall.mono {M N : ℝ} (h : HyperSmall X x M) {Z : Finset α}
    (hz : Z ⊆ X) (hm : M ≤ N) : HyperSmall Z x N :=
  fun y hy => lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hz)))
    ((h y hy).trans_le hm)

theorem HyperSmall.unique {M : ℝ} (h : HyperSmall X x M) {Z : Finset α}
    (hz : Z ⊆ X) (hm : M ≤ Z.card)
    {y : E →ₗ[ℝ] ℝ} (hy : ∀ l ∈ Z, y (x l) = 0) : y = 0 := by
  by_contra hn
  exact (h y hn).not_ge (hm.trans (Nat.cast_le.mpr (card_le_card
    (fun l hl => mem_filter.mpr ⟨hz hl,hy l hl⟩))))

variable [FiniteDimensional ℝ E]

theorem uniform_hyperplane {Z : ι → Finset α} {W : ι → α → E} {M : ι → ℝ}
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, ∀ l ∈ Z i, ‖W i l‖ ≤ C)
    (ht : ∀ y : E →ₗ[ℝ] ℝ, y ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in F,
        (((Z i).filter fun l => |y (W i l)| ≤ t).card:ℝ) < M i) :
    ∀ᶠ i in F, HyperSmall (Z i) (W i) (M i) := by
  obtain ⟨C,hC,hb'⟩ := hb
  let S := Metric.sphere (0 : E →L[ℝ] ℝ) 1
  have hr (y : S) : (y.val : E →ₗ[ℝ] ℝ) ≠ 0 := by
    intro he
    have hh : y.val = 0 := by ext x; exact DFunLike.congr_fun he x
    have hp := y.property
    simp [S,hh] at hp
  choose t hp hh using fun y : S => ht _ (hr y)
  let A (y : S) := Metric.ball y.val (t y/C)
  obtain ⟨I,hI⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).elim_finite_subcover A
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.mpr
      ⟨⟨y,hy⟩,Metric.mem_ball_self (div_pos (hp _) hC)⟩)
  filter_upwards [hb',(eventually_all_finset I).mpr (fun y _ => hh y)] with i hi hu
  intro y hy
  let a := LinearMap.toContinuousLinearMap y
  have ha : a ≠ 0 := fun h => hy (LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp h)
  let b := ‖a‖⁻¹ • a
  have h₁ : b ∈ S := by
    rw [show S = Metric.sphere 0 1 from rfl,Metric.mem_sphere,dist_zero_right]
    rw [show b = ‖a‖⁻¹ • a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr ha)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  obtain ⟨y',h'⟩ := Set.mem_iUnion.mp (hI h₁)
  obtain ⟨hm,hc⟩ := Set.mem_iUnion.mp h'
  have he : ‖b - y'.val‖ * C < t y' := (lt_div_iff₀ hC).mp (by
    rw [← dist_eq_norm]; exact hc)
  apply lt_of_le_of_lt _ (hu y' hm)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',hz⟩ := mem_filter.mp hl
  have hz' : b (W i l) = 0 := by
    change ‖a‖⁻¹ * y (W i l) = 0
    rw [hz,mul_zero]
  have hw := (b - y'.val).le_opNorm (W i l)
  rw [sub_apply,hz',zero_sub,norm_neg,Real.norm_eq_abs] at hw
  exact mem_filter.mpr ⟨hl',hw.trans ((mul_le_mul_of_nonneg_left (hi l hl')
    (norm_nonneg _)).trans he.le)⟩

end General

end FourLines.FiniteRank
end
end SourceUniformHyper

section SourceMinimal

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

abbrev LiftSpace (H : Space d) := H × ℝ

def restrictAttr (H : Space d) : Attribute d →ₗ[ℝ] H :=
  (H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr H.injective_subtype)).choose

theorem restrict_coe {H : Space d} (x : H) : restrictAttr H x.val = x := by
  have he : restrictAttr H ∘ₗ H.subtype = LinearMap.id :=
    (H.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr H.injective_subtype)).choose_spec
  exact DFunLike.congr_fun he x

theorem attr_coe {H : Space d} {x : Attribute d} (hx : x ∈ H) :
    (restrictAttr H x).val = x :=
  congrArg Subtype.val (restrict_coe (H := H) ⟨x,hx⟩)

def localLift (P : B.Physical D) (v : B.Decoration d) (H : Space d) (u : View)
    (l : B.Carrier) : LiftSpace H :=
  (restrictAttr H (v l),u.off P l)

def tagged (v : B.Decoration d) (f : Row d) (X : Finset B.Carrier) :=
  X.filter fun l => f (v l) = 1

variable {f : Row d} {H : Space d}

theorem split_row (y : LiftSpace H →ₗ[ℝ] ℝ) (hy : y ≠ 0) :
    ∃ (z : Row d) (b : ℝ), (b = 0 → ¬ H ≤ LinearMap.ker z) ∧
      ∀ (x : Attribute d) (t : ℝ), y (restrictAttr H x,t) = z x + b*t := by
  let z := (y.comp (LinearMap.inl ℝ H ℝ)).comp (restrictAttr H)
  let b := y (0,1)
  have he (x : Attribute d) (t : ℝ) : y (restrictAttr H x,t) = z x + b*t := by
    rw [show (restrictAttr H x,t) = ((restrictAttr H x,0):LiftSpace H) + t • ((0,1):LiftSpace H)
      by simp,map_add,map_smul,smul_eq_mul,mul_comm t]
    rfl
  refine ⟨z,b,?_,he⟩
  intro hb hu
  apply hy
  apply LinearMap.ext
  rintro ⟨x,t⟩
  have hz : z x.val = 0 := LinearMap.mem_ker.mp (hu x.property)
  change y (x,t) = 0
  simpa only [restrict_coe,hz,hb,zero_mul,zero_add] using he x.val t

theorem MinimalBlock.local_role (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (i : Fin 4) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f (lines (Y j) G B K i))
      (localLift P v H (Y j)) (ε*(Y j).R) := by
  have hv := P.measured h.data.measured
  apply uniform_hyperplane
  · obtain ⟨C,hC,hc⟩ := hv.bounded
    let A := (1+L) * Sweep.reach P.A K
    refine ⟨max C A,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [s.off_bound K] with j hj
    intro l hl
    obtain ⟨hl',hh⟩ := mem_filter.mp hl
    have hl'' := (mem_lines.mp hl').1
    have hu := h.block.2.2.2 l (mem_active.mp hl'').1 hh
    have hb : ‖restrictAttr H (v l)‖ ≤ C := by
      change ‖(restrictAttr H (v l)).val‖ ≤ C
      rw [attr_coe hu]
      exact (pi_norm_le_iff_of_nonneg hC.le).mpr (hc l)
    exact max_le_max hb ((Real.norm_eq_abs _).trans_le (hj _ hl''))
  intro y hy
  obtain ⟨z,b,hb,hyz⟩ := split_row y hy
  by_cases hz : b = 0
  · obtain ⟨t,ht,hu⟩ := h.attribute_diffuse hS s Z (hb hz) K i he
    refine ⟨t,ht,?_⟩
    filter_upwards [hu] with j hj
    apply lt_of_le_of_lt _ hj
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨hl',h'⟩ := mem_filter.mp hl
    obtain ⟨hl'',hl'''⟩ := mem_filter.mp hl'
    rw [localLift,hyz,hz,zero_mul,add_zero] at h'
    exact mem_filter.mpr ⟨hl'',hl''',h'⟩
  have hc : Continuous (fun x => -z x / b) := (rowContinuous z).neg.div_const _
  obtain ⟨t,ht,hu⟩ := s.offset_diffuse Z hv K i hc he
  refine ⟨|b| * t,mul_pos (abs_pos.mpr hz) ht,?_⟩
  filter_upwards [hu] with j hj
  apply lt_of_le_of_lt _ hj
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',h'⟩ := mem_filter.mp hl
  rw [localLift,hyz] at h'
  refine mem_filter.mpr ⟨(mem_filter.mp hl').1,?_⟩
  rw [← mul_le_mul_iff_right₀ (abs_pos.mpr hz),← abs_mul,mul_sub,mul_div_cancel₀ _ hz,
    sub_neg_eq_add,add_comm]
  exact h'

theorem MinimalBlock.local_small (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f ((Y j).active G B K))
      (localLift P v H (Y j)) (ε*(Y j).R) := by
  filter_upwards [eventually_all.mpr (fun i =>
    h.local_role hS s Z K i (show 0 < ε/4 by positivity))] with j hj
  intro y hy
  let z := localLift P v H (Y j)
  let A := (Y j).active G B K
  let X := (tagged v f A).filter fun l => y (z l) = 0
  have ht (i : Fin 4) : ((roleSet B X i).card:ℝ) < ε/4*(Y j).R := by
    apply lt_of_le_of_lt _ (hj i y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_roleSet.mp hl
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_lines.mpr ⟨h₅,h₂⟩,h₆⟩,h₄⟩
  have hp := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)
  have hc := Sweep.role_sum X (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hp hc
  change (X.card:ℝ) < _
  rw [hc]
  exact hp.trans_eq (by push_cast; ring)

end FourLines.FiniteRank
end
end SourceMinimal

section SourceGlobalShape

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

open Arrays Rooted Sweep

variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ} {r : ℝ}

open MeasureTheory

variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}

variable {f : Row d} {H : Space d}

def globalLift (P : B.Physical D) (v : B.Decoration d) (H : Space d)
    (l : B.Carrier) : LiftSpace H :=
  (restrictAttr H (v l), P.offset l)

def backHeight (H : Space d) (i j : Fin d) (a b c : ℝ) :
    LiftSpace H →ₗ[ℝ] LiftSpace H where
  toFun x := (x.1, x.2*c - x.1.val i * a + x.1.val j * b)
  map_add' x y := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add,Prod.fst_add,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' t x := by
    refine Prod.ext rfl ?_
    change t*x.2*c - (t*x.1.val i)*a + (t*x.1.val j)*b = t*(x.2*c - x.1.val i*a + x.1.val j*b)
    ring

theorem MinimalBlock.back (h : MinimalBlock G v f H) (hu : 0 < P.scale u.q u.R) :
    ∃ T : LiftSpace H →ₗ[ℝ] LiftSpace H, Function.Surjective T ∧
      ∀ l, B.live D l → f (v l) = 1 →
        T (localLift P v H u l) = globalLift P v H l := by
  obtain ⟨i,hi⟩ := h.data.slope
  obtain ⟨j,hj⟩ := h.data.one
  let a := (P.origin u.q).1
  let b := (P.origin u.q).2
  let c := P.scale u.q u.R
  refine ⟨backHeight H i j a b c,?_,?_⟩
  · rintro ⟨x,t⟩
    refine ⟨(x, (t+x.val i*a-x.val j*b)/c),Prod.ext rfl ?_⟩
    change (t+x.val i*a-x.val j*b)/c*c - x.val i*a + x.val j*b = t
    rw [div_mul_cancel₀ _ hu.ne']
    ring
  intro l hl h₁
  refine Prod.ext rfl ?_
  change ((P.offset l + B.slope l * a - b)/c)*c -
    (restrictAttr H (v l)).val i*a + (restrictAttr H (v l)).val j*b = P.offset l
  rw [div_mul_cancel₀ _ hu.ne',attr_coe (h.block.2.2.2 l hl h₁),hi _ hl,hj _ hl]
  ring

theorem MinimalBlock.global_small (h : MinimalBlock G v f H) (hS : Setting S k r)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f ((Y j).active G B K)) (globalLift P v H)
      (ε*(Y j).R) := by
  filter_upwards [h.local_small hS s Z K he,s.scale] with j hj hu
  obtain ⟨A,hA,hA'⟩ := h.back hu
  intro y hy
  have hn : y.comp A ≠ 0 := by
    intro he
    apply hy
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := hA x
    exact DFunLike.congr_fun he z
  apply lt_of_le_of_lt _ (hj _ hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',hz⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hl'
  exact mem_filter.mpr ⟨hl',by rw [LinearMap.comp_apply,hA' l (mem_active.mp h₁).1 h₂,hz]⟩

end FourLines.FiniteRank
end
end SourceGlobalShape

section SourceSlice

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

structure Slice (A : Site → Fin 4 → Label) where
  ok : Label → Prop
  together : ∀ e i j, ok (A e i) → ok (A e j)

namespace Slice
variable (s : Slice A)

abbrev Labels := {l // s.ok l}
abbrev Marks := {e // s.ok (A e 0)}

def role (e : s.Marks) (i : Fin 4) : s.Labels :=
  ⟨A e.val i,s.together e.val 0 i e.property⟩

def expand (g : s.Labels → ℝ) (l : Label) := if h : s.ok l then g ⟨l,h⟩ else 0

theorem on_label (g : s.Labels → ℝ) (l : s.Labels) : s.expand g l.val = g l :=
  dif_pos l.property

theorem restrict_redraw {g : Label → ℝ} (hg : g ∈ redrawings A m) :
    (fun l : s.Labels => g l.val) ∈ redrawings s.role (fun l => m l.val) := by
  apply redraw_iff.mpr
  intro e
  exact redraw_iff.mp hg e.val

theorem expand_redraw {g : s.Labels → ℝ}
    (hg : g ∈ redrawings s.role (fun l => m l.val)) : s.expand g ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  by_cases h : s.ok (A e 0)
  · let z : s.Marks := ⟨e,h⟩
    rw [show s.expand g ∘ A e = g ∘ s.role z from funext (fun i => s.on_label g (s.role z i))]
    exact redraw_iff.mp hg z
  have he : s.expand g ∘ A e = 0 := funext fun i =>
    dif_neg (mt (s.together e i 0) h)
  rw [he,map_zero]

theorem expand_affine {f g : s.Labels → ℝ}
    (hg : AffineSection s.role (fun e => X e.val) (fun l => m l.val) f g) :
    AffineSection A X m (s.expand f) (s.expand g) := by
  intro e
  by_cases h : s.ok (A e 0)
  · let z : s.Marks := ⟨e,h⟩
    refine Eq.trans ?_ (hg z)
    congr 1
    funext i
    exact congrArg₂ (· + ·) (s.on_label f (s.role z i))
      (congrArg (· * (X e).1) (s.on_label g (s.role z i)))
  have he (k : s.Labels → ℝ) (i) : s.expand k (A e i) = 0 :=
    dif_neg (mt (s.together e i 0) h)
  simp only [he,zero_mul,zero_add]
  exact map_zero _

theorem generated (hg : GeneratedOne A X m h) :
    GeneratedOne s.role (fun e => X e.val) (fun l => m l.val) (fun l => h l.val) := by
  intro f g hfg
  obtain ⟨a,ha,b,hb,c,hc,h₁,h₂⟩ := hg _ _ (s.expand_affine hfg)
  refine ⟨_,s.restrict_redraw ha,_,s.restrict_redraw hb,_,s.restrict_redraw hc,?_,?_⟩
  · funext i
    exact (s.on_label f i).symm.trans (congrFun h₁ i.val)
  funext i
  exact (s.on_label g i).symm.trans (congrFun h₂ i.val)

end Slice

def evaluate (x : Label → E) : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (Label → ℝ) where
  toFun y l := y (x l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Realization (A : Site → Fin 4 → Label) (m : Label → ℝ) (x : Label → E) : Prop where
  span : Function.Injective (evaluate x)
  redraw : ∀ y, evaluate x y ∈ redrawings A m

def CompleteLift (A : Site → Fin 4 → Label) (m : Label → ℝ) (x : Label → E) : Prop :=
  redrawings A m ≤ (evaluate x).range

theorem eval_linear {d : ℕ} {u : Label → Attribute d}
    {i : Fin d} (hi : ∀ l, u l i = 1) :
    evalOn u 1 ≤ (evaluate u).range := by
  apply Slope.linear_le
  · exact ⟨LinearMap.proj i,funext hi⟩
  · exact fun j => ⟨LinearMap.proj j,rfl⟩

theorem linear_read {d : ℕ} {u : Label → Attribute d}
    {i : Fin d} (hi : ∀ l, u l i = 1) {z : Label → ℝ} (hz : z ∈ evalOn u 1) :
    ∃ y : Row d, ∀ l, y (u l) = z l := by
  obtain ⟨y,hy⟩ := eval_linear hi hz
  exact ⟨y,congrFun hy⟩

end FourLines.FiniteRank
end
end SourceSlice

section SourceRefit

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

namespace Refit

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {l : Filter ι}

theorem split (D : E →ₗ[ℝ] F) (J : W →ₗ[ℝ] E) (h : D.ker ≤ J.range) :
    ∃ (R : F →ₗ[ℝ] E) (Q : E →ₗ[ℝ] W), ∀ e, R (D e) + J (Q e) = e := by
  obtain ⟨R,hR⟩ := Correction.pseudoinverse D
  obtain ⟨A,hA⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have he (e) : ((LinearMap.id : E →ₗ[ℝ] E) - R.comp D) e ∈ J.range :=
    h (LinearMap.mem_ker.mpr (by
      rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,hR,sub_self]))
  refine ⟨R,A.comp (((LinearMap.id : E →ₗ[ℝ] E) - R.comp D).codRestrict J.range he),fun e => ?_⟩
  let z : J.range := ⟨_,he e⟩
  have hh : J (A z) = e - R (D e) := congrArg Subtype.val (LinearMap.congr_fun hA z)
  exact (congrArg (R (D e) + ·) hh).trans (add_sub_cancel _ _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

theorem near_injective (A : ι → E →ₗ[ℝ] E)
    (h : ∀ x, Tendsto (fun n => A n x) l (𝓝 x)) :
    ∀ᶠ n in l, Function.Injective (A n) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : ∀ᶠ n in l, IsUnit (LinearMap.toContinuousLinearMap (A n)) :=
    (Correction.op_limit A h).eventually (Units.isOpen.eventually_mem isUnit_one)
  filter_upwards [hu] with n hn
  intro a b he
  let C := (A n).toContinuousLinearMap
  have hi := congrArg (fun g : E => Ring.inverse C g) he
  change (Ring.inverse C * C) a = (Ring.inverse C * C) b at hi
  rwa [Ring.inverse_mul_cancel C hn,one_apply_eq_self,one_apply_eq_self] at hi

variable [FiniteDimensional ℝ F]

theorem persist (D : E →ₗ[ℝ] F) (J : W →ₗ[ℝ] E) (h : D.ker ≤ J.range)
    (A : ι → E →ₗ[ℝ] F) (ha : ∀ x, Tendsto (fun n => A n x) l (𝓝 (D x)))
    (B : ι → W →ₗ[ℝ] E)
    (hb : ∀ᶠ n in l, Function.Injective (B n) ∧ (B n).range ≤ (A n).ker)
    {x : E} (hx : x ∈ D.ker) :
    ∃ z : ι → E, Tendsto z l (𝓝 x) ∧ ∀ᶠ n in l, z n ∈ (A n).ker := by
  obtain ⟨R,Q,hQ⟩ := split D J h
  let T (n) := R.comp (A n) + J.comp Q
  have hh (e) : Tendsto (fun n => T n e) l (𝓝 e) := by
    have hu := ((R.continuous_of_finiteDimensional.tendsto _).comp (ha e)).add_const (J (Q e))
    rw [hQ] at hu
    exact hu
  obtain ⟨z,hz,he⟩ := Correction.solve_near_id T hh (fun _ => x) x tendsto_const_nhds
  refine ⟨z,hz,?_⟩
  obtain ⟨y,hy⟩ := h hx
  filter_upwards [hb,he,near_injective T hh] with n hn he' hi
  have hc (w) : T n (B n w) = J (Q (B n w)) := by
    have hk : A n (B n w) = 0 := LinearMap.mem_ker.mp (hn.2 ⟨w,rfl⟩)
    simp only [T, LinearMap.add_apply,LinearMap.comp_apply,hk,map_zero,zero_add]
  have hin : Function.Injective (Q.comp (B n)) := by
    intro w w' hw
    exact hn.1 (hi ((hc w).trans ((congrArg J hw).trans (hc w').symm)))
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hin y
  have hw' : B n w = z n := hi ((hc w).trans
    ((congrArg J hw).trans (hy.trans he'.symm)))
  exact hn.2 ⟨w,hw'⟩

end Refit

end FourLines.FiniteRank
end
end SourceRefit

section SourceApproach

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

def constraints (A : Site → Fin 4 → Label) (m : Label → ℝ) :
    (Label → ℝ) →ₗ[ℝ] (Site → Fin 4 → ℝ) where
  toFun z e := detTest (m ∘ A e) (z ∘ A e)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' t x := funext fun e => map_smul (detTest (m ∘ A e)) t (x ∘ A e)

theorem ker_constraints : (constraints A m).ker = redrawings A m := by
  ext f
  rw [LinearMap.mem_ker,funext_iff,redraw_iff]
  rfl

variable {ι : Type*} {l : Filter ι} {u : ι → Label → ℝ} {a : Label → ℝ}

theorem constraint_limit (A : Site → Fin 4 → Label)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) (g : Label → ℝ) :
    Tendsto (fun n => constraints A (u n) g) l (𝓝 (constraints A m g)) := by
  apply tendsto_pi_nhds.mpr
  intro e
  apply tendsto_pi_nhds.mpr
  intro r
  exact ((((hu (A e 1)).sub (hu (A e r))).mul_const (g (A e 0))).add
    (((hu (A e r)).sub (hu (A e 0))).mul_const (g (A e 1)))).add
    (((hu (A e 0)).sub (hu (A e 1))).mul_const (g (A e r)))

def whereMeet (A : Site → Fin 4 → Label) (m h : Label → ℝ) (e : Site) : ℝ × ℝ :=
  let x := (h (A e 0) - h (A e 1))/(m (A e 1) - m (A e 0))
  (x,m (A e 0)*x+h (A e 0))

theorem whereMeet_eq (ht : ∀ e, Function.Injective (m ∘ A e)) (hi : Incident A X m h)
    (e : Site) : whereMeet A m h e = X e := by
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have he : (h (A e 0) - h (A e 1))/(m (A e 1)-m (A e 0)) = (X e).1 := by
    apply (div_eq_iff hn).mpr
    linear_combination hi e 1 - hi e 0
  unfold whereMeet
  simp only [he]
  exact Prod.ext rfl (hi e 0).symm

theorem meet_incident (ht : ∀ e, Function.Injective (m ∘ A e))
    (hh : h ∈ redrawings A m) : Incident A (whereMeet A m h) m h := by
  intro e r
  have hh' := weight_eq ht hh e r
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  unfold weight at hh'
  simp only [whereMeet,hh']
  field_simp
  ring

theorem meet_limit (ht : ∀ e, Function.Injective (m ∘ A e)) (hi : Incident A X m h)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i)))
    {z : ι → Label → ℝ} (hz : Tendsto z l (𝓝 h)) (e : Site) :
    Tendsto (fun n => whereMeet A (u n) (z n) e) l (𝓝 (X e)) := by
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have h := tendsto_pi_nhds.mp hz
  have hx := ((h (A e 0)).sub (h (A e 1))).div ((hu (A e 1)).sub (hu (A e 0))) hn
  rw [← whereMeet_eq ht hi e]
  exact hx.prodMk_nhds (((hu (A e 0)).mul hx).add (h (A e 0)))

variable [FiniteDimensional ℝ E] [Fintype Site] [Fintype Label]

theorem CompleteLift.refit {x : Label → E} (hc : CompleteLift A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e))
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) (w : ι → Label → E)
    (hw : ∀ᶠ n in l, Realization A (u n) (w n)) :
    ∀ᶠ n in l, ∃ b ∈ redrawings A m, (∀ i, b i ≠ 0) ∧ u n * b ∈ redrawings A m := by
  have ha : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e) := by
    have hh : ∀ᶠ n in l, ∀ e i j, i ≠ j → u n (A e i) ≠ u n (A e j) := by
      refine eventually_all.mpr fun e => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hj : i = j
      · exact .of_forall fun _ h => (h hj).elim
      filter_upwards [((hu (A e i)).sub (hu (A e j))).eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (show m (A e i) ≠ m (A e j) from (ht e).ne hj)))] with n hn
      exact fun _ => sub_ne_zero.mp hn
    exact hh.mono fun _ h e i j he => by_contra fun hn => h e i j hn he
  have hb : ∀ᶠ n in l, Function.Injective (evaluate (w n)) ∧
      (evaluate (w n)).range ≤ (constraints A (u n)).ker := by
    filter_upwards [hw] with n hn
    rw [ker_constraints]
    exact ⟨hn.span,fun _ ⟨z,hz⟩ => hz ▸ hn.redraw z⟩
  obtain ⟨z,hz,hz'⟩ := Refit.persist (constraints A m) (evaluate x)
    (by rw [ker_constraints];exact hc) (fun n => constraints A (u n))
    (constraint_limit A hu) (fun n => evaluate (w n)) hb (x := h)
    (by rw [ker_constraints];exact redraw_offset _ _ _ _ hi)
  have hy : ∀ᶠ n in l, Incident A (whereMeet A (u n) (z n)) (u n) (z n) := by
    filter_upwards [ha,hz'] with n ht' hh
    rw [ker_constraints] at hh
    exact meet_incident ht' hh
  filter_upwards [exact_projection hi hg _ u z (meet_limit ht hi hu hz) hu
    (tendsto_pi_nhds.mp hz) hy] with n hn
  obtain ⟨b,hb,hb',hv,_⟩ := hn
  exact ⟨b,hb,hb',hv⟩

end FourLines.FiniteRank
end
end SourceApproach

section SourceTransition

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

variable {u b : Label → ℝ} {x w : Label → E}

theorem twist_redraw (hu : ∀ e, Function.Injective (u ∘ A e))
    (hb : b ∈ redrawings A m) (hh : u*b ∈ redrawings A m)
    {g : Label → ℝ} (hg : g ∈ redrawings A u) : g*b ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  let r := (g (A e 1)-g (A e 0))/(u (A e 1)-u (A e 0))
  let t := g (A e 0)-r*u (A e 0)
  have he : (g*b) ∘ A e = (t • b + r • (u*b)) ∘ A e := by
    funext j
    have hc := weight_eq hu hg e j
    unfold weight at hc
    simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,r]
    rw [hc]
    ring
  rw [he]
  exact redraw_iff.mp (Submodule.add_mem _ (Submodule.smul_mem _ _ hb)
    (Submodule.smul_mem _ _ hh)) e

def weightedRead (w : Label → E) (b : Label → ℝ) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (Label → ℝ) where
  toFun y := evaluate w y * b
  map_add' _ _ := by rw [map_add,add_mul]
  map_smul' t y := by rw [map_smul,smul_mul_assoc];rfl

theorem weightedRead_injective (hw : Function.Injective (evaluate w))
    (hb : ∀ l, b l ≠ 0) : Function.Injective (weightedRead w b) := by
  intro y z he
  apply hw
  funext l
  exact mul_right_cancel₀ (hb l) (congrFun he l)

variable [FiniteDimensional ℝ E]

theorem same_chart (hx : Function.Injective (evaluate x)) (hw : Function.Injective (evaluate w))
    (hb : ∀ l, b l ≠ 0) (hh : (weightedRead w b).range ≤ (evaluate x).range) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ i, T (x i) = b i • w i := by
  obtain ⟨L,hL⟩ := (evaluate x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let G := L.comp (weightedRead w b)
  have hg (y) : evaluate x (G y) = weightedRead w b y := by
    obtain ⟨z,hz⟩ := hh (show weightedRead w b y ∈ (weightedRead w b).range from ⟨_,rfl⟩)
    change evaluate x (L (weightedRead w b y)) = _
    rw [← hz,show L (evaluate x z) = z from LinearMap.congr_fun hL z]
  have hi : Function.Injective G := by
    intro y z he
    exact weightedRead_injective hw hb ((hg y).symm.trans ((congrArg (evaluate x) he).trans (hg z)))
  let R := LinearEquiv.ofBijective G ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let J := Module.evalEquiv ℝ E
  let T := (J.trans R.dualMap).trans J.symm
  refine ⟨T,fun i => J.injective ?_⟩
  change J (J.symm (R.dualMap (J (x i)))) = _
  rw [J.apply_symm_apply]
  apply LinearMap.ext
  intro y
  change G y (x i) = y (b i • w i)
  rw [map_smul,smul_eq_mul,mul_comm]
  exact congrFun (hg y) i

variable [Fintype Site] [Fintype Label] {ι : Type*} {l : Filter ι}

theorem CompleteLift.projective (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) {u : ι → Label → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) {w : ι → Label → E}
    (hw : ∀ᶠ n in l, Realization A (u n) (w n))
    (hin : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e)) :
    ∀ᶠ n in l, ∃ (T : E ≃ₗ[ℝ] E) (b : Label → ℝ),
      (∀ i, b i ≠ 0) ∧ ∀ i, T (x i) = b i • w n i := by
  filter_upwards [hc.refit hi hg ht hu w hw,hw,hin] with n hn hn' hj
  obtain ⟨b,hb,hb',hb''⟩ := hn
  have hh : (weightedRead (w n) b).range ≤ (evaluate x).range := by
    rintro _ ⟨y,rfl⟩
    exact hc (twist_redraw hj hb hb'' (hn'.redraw y))
  obtain ⟨T,hT⟩ := same_chart hx.span hn'.span hb' hh
  exact ⟨T,b,hb',hT⟩

end FourLines.FiniteRank
end
end SourceTransition

section SourceScalars

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

open Module

theorem deriv_alg (D : Gauge.Der) {z : ℝ} (hz : IsAlgebraic ℚ z) : D z = 0 := by
  have hn := (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval ℚ z)
  have he := D.map_aeval (minpoly ℚ z) z
  rw [minpoly.aeval,D.map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn

theorem redraw_of_weights (ht : ∀ e, Function.Injective (m ∘ A e)) {z : Label → ℝ}
    (hz : ∀ e r, z (A e r) =
      (1-weight A m e r)*z (A e 0) + weight A m e r*z (A e 1)) :
    z ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  funext r
  rw [detTest_eq,Pi.zero_apply]
  simp only [Function.comp_apply]
  have hn : m (A e 1)-m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  rw [hz e r]
  unfold weight
  field_simp
  ring

def Calibrated (A : Site → Fin 4 → Label) (m s : Label → ℝ) :=
  (∀ i, s i ≠ 0) ∧ ∀ e r, IsAlgebraic ℚ (scaledV A m s e r) ∧
    IsAlgebraic ℚ (scaledW A m s e r)

theorem Calibrated.deriv {s : Label → ℝ} (hs : Calibrated A m s)
    (ht : ∀ e, Function.Injective (m ∘ A e)) (D : Gauge.Der)
    {g : Label → ℝ} (hg : g ∈ redrawings A m) :
    (fun i => s i * D (g i / s i)) ∈ redrawings A m := by
  apply redraw_of_weights ht
  intro e r
  have he : g (A e r) / s (A e r) =
      scaledV A m s e r * (g (A e 0) / s (A e 0)) +
      scaledW A m s e r * (g (A e 1) / s (A e 1)) := by
    rw [weight_eq ht hg e r,scaledV,scaledW]
    have hn := hs.1
    field_simp [hn]
    ring
  obtain ⟨hl,hr⟩ := hs.2 e r
  rw [he,map_add,D.leibniz,D.leibniz,deriv_alg D hl,deriv_alg D hr,smul_zero,smul_zero,
    (add_zero),add_zero,smul_eq_mul,smul_eq_mul,scaledV,scaledW]
  have hn := hs.1
  field_simp [hn]

variable {x : Label → E} {s : Label → ℝ}

theorem span_of_injective (hx : Function.Injective (evaluate x)) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra hn
  obtain ⟨y,hy,hz⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  apply hy
  exact hx (funext fun i => LinearMap.mem_ker.mp (hz (Submodule.subset_span
    (Set.mem_range_self i))))

theorem basis_in_range [FiniteDimensional ℝ E] (hx : Function.Injective (evaluate x)) :
    ∃ B : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, ∃ l, B i = x l := by
  obtain ⟨T,ht,he,hi⟩ := exists_linearIndependent ℝ (Set.range x)
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : T → E)) := by
    rw [Subtype.range_coe,he,span_of_injective hx]
  let B := Basis.mk hi hs
  let e := B.indexEquiv (finBasis ℝ E)
  refine ⟨B.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  obtain ⟨l,hl⟩ := ht (e.symm i).property
  exact ⟨l,(Basis.mk_apply hi hs _).trans hl.symm⟩

theorem span_rescaled (hx : Function.Injective (evaluate x)) (hs : ∀ i, s i ≠ 0) :
    Function.Injective (evaluate fun i => s i • x i) := by
  intro y z he
  apply hx
  funext i
  have hh : y (s i • x i) = z (s i • x i) := congrFun he i
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ (hs i) hh

variable [FiniteDimensional ℝ E]

theorem CompleteLift.algebraic (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∃ (C : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ)) (s : Label → ℝ),
      (∀ i, s i ≠ 0) ∧ ∀ l i, IsAlgebraic ℚ (C (s l • x l) i) := by
  obtain ⟨s,hs,hh⟩ := algebraic_weights hi hg ht
  have hs' (l) := inv_ne_zero (hs l)
  have hc' : Calibrated A m s := ⟨hs,hh⟩
  obtain ⟨B,hB⟩ := basis_in_range (span_rescaled hx.span hs')
  refine ⟨B.equivFun,_,hs',fun l i => ?_⟩
  let g := evaluate x (B.coord i)
  have he (j) : B.equivFun ((s j)⁻¹ • x j) i = g j / s j := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rfl
  rw [he]
  apply algebraic_of_deriv
  intro D
  obtain ⟨y,hy⟩ := hc (hc'.deriv ht D (hx.redraw (B.coord i)))
  have hy' (j) : y (x j) = s j * D (g j / s j) := congrFun hy j
  have hz : y = 0 := by
    apply B.ext
    intro j
    obtain ⟨a,ha⟩ := hB j
    change y (B j) = 0
    rw [ha,map_smul,hy',← he,← ha,B.equivFun_self]
    split <;> simp
  have h₀ := hy' l
  rw [hz,LinearMap.zero_apply] at h₀
  exact (mul_eq_zero.mp h₀.symm).resolve_left (hs l)

end FourLines.FiniteRank
end
end SourceScalars

section SourceTemplate

open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace FourLines.FiniteRank

variable {Site Label : Type*} {A : Site → Fin 4 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]

open Module

abbrev TabCoord (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  Fin (finrank ℝ E) → ℝ

def Uses (U : Finset ℝ) (C : E ≃ₗ[ℝ] TabCoord E) (x : E) :=
  ∃ t : ℝ, t ≠ 0 ∧ ∀ i, C (t • x) i ∈ U

def HasTable (U : Finset ℝ) (x : Label → E) (Z : Finset Label) :=
  ∃ C : E ≃ₗ[ℝ] TabCoord E, ∀ l ∈ Z, Uses U C (x l)

theorem HasTable.mono {U V : Finset ℝ} {x : Label → E} {Z Y : Finset Label}
    (h : HasTable U x Z) (hu : U ⊆ V) (hy : Y ⊆ Z) : HasTable V x Y := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun l hl => ?_⟩
  obtain ⟨t,ht,he⟩ := hC _ (hy hl)
  exact ⟨t,ht,fun i => hu (he i)⟩

theorem HasTable.image {U : Finset ℝ} {α : Type*} {x : Label → E} {Z : Finset Label}
    (h : HasTable U x Z) (f : Label → α) (y : α → E)
    (hy : ∀ l ∈ Z, x l = y (f l)) : HasTable U y (Z.image f) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  rw [← hy l hl]
  exact hC l hl

theorem HasTable.transfer {U : Finset ℝ} {x y : Label → E} {Z : Finset Label}
    (h : HasTable U x Z) (T : E ≃ₗ[ℝ] E) (b : Label → ℝ)
    (hb : ∀ i, b i ≠ 0) (he : ∀ i, T (x i) = b i • y i) : HasTable U y Z := by
  obtain ⟨C,hC⟩ := h
  refine ⟨T.symm.trans C,fun i hi => ?_⟩
  obtain ⟨t,ht,hu⟩ := hC i hi
  refine ⟨t*b i,mul_ne_zero ht (hb _),fun j => ?_⟩
  rw [mul_smul,← he i,← map_smul,LinearEquiv.trans_apply,T.symm_apply_apply]
  exact hu j

def algebraicTable (n : ℕ) := (range n).image algebraic_list.choose

theorem algebraicTable_alg (n : ℕ) (u : ℝ) (hu : u ∈ algebraicTable n) :
    IsAlgebraic ℚ u := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  exact (algebraic_list.choose_spec _).mpr ⟨k,rfl⟩

theorem tables_mono : Monotone algebraicTable :=
  fun _ _ h => image_mono _ (range_mono h)

theorem alg_eventually {u : ℝ} (h : IsAlgebraic ℚ u) :
    ∀ᶠ n in atTop, u ∈ algebraicTable n := by
  obtain ⟨k,hk⟩ := (algebraic_list.choose_spec u).mp h
  filter_upwards [eventually_gt_atTop k] with n hn
  exact mem_image.mpr ⟨k,mem_range.mpr hn,hk⟩

variable [FiniteDimensional ℝ E] [Fintype Label] {x : Label → E}

theorem CompleteLift.tables (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∀ᶠ n in atTop, HasTable (algebraicTable n) x univ := by
  obtain ⟨C,s,hs,hh⟩ := hc.algebraic hx hi hg ht
  filter_upwards [eventually_all.mpr (fun l =>
    eventually_all.mpr (fun i => alg_eventually (hh l i)))] with n hn
  exact ⟨C,fun l _ => ⟨s l,hs l,hn l⟩⟩

variable [Fintype Site]

theorem CompleteLift.moving_tables {ι : Type*} {l : Filter ι}
    (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) {u : ι → Label → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) {w : ι → Label → E}
    (hw : ∀ᶠ n in l, Realization A (u n) (w n))
    (hin : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e))
    {j : ι → ℕ} (hj : Tendsto j l atTop) :
    ∀ᶠ n in l, HasTable (algebraicTable (j n)) (w n) univ := by
  filter_upwards [hc.projective hx hi hg ht hu hw hin,
    hj.eventually (hc.tables hx hi hg ht)] with n hn hj'
  obtain ⟨T,b,hb,he⟩ := hn
  exact hj'.transfer T b hb he

end FourLines.FiniteRank
end
end SourceTemplate
