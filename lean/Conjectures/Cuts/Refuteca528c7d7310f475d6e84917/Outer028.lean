import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer025
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer027

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src256

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt Filter
open scoped Classical

variable {σ I D E U R J : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  {s b K : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype U] {L : I → ℕ}
  {lo hi Y hp ep e : ℝ} {h : ℝ × ℝ}

structure Frame (R : Type) [CommRing R] (P : Profile σ s) (D U : Type)
    [Fintype D] [Fintype U] (L : I → ℕ) (b : ℕ) (lo hi Y : ℝ) (K : ℕ)
    (hp ep : ℝ) (h : ℝ × ℝ) (e : ℝ) where
  source : U → Level σ s lo
  target : U → Level σ s hi
  source_even : EvenFibers source
  target_even : EvenFibers target
  pre : Matrix U U R
  pre_works : Works P (Box.val ∘ source) (Box.val ∘ target) pre hp ep
  enclose : ∀ {x : D → G σ s ℤ} {u : I → D → G σ s ℤ}, Masks s L x u Y K →
    Nonempty (Encloses R P (Box.val ∘ target) L b x u h e)

namespace Frame
variable (F : Frame R P D U L b lo hi Y K hp ep h e)

def src := Box.val ∘ F.source
def dst := Box.val ∘ F.target

def run (M : Matrix U U R) := M * F.pre

theorem design {M : Matrix U U R} {k : ℝ} (hM : Design M k) :
    Design (F.run M) (hp + k) := F.pre_works.toDesign.trans hM

omit [IsDomain R] in
theorem models {S : Type} [CommRing S] {f : R →+* S} {M N : Matrix U U R}
    (hm : Models f M N) : Models f (F.run M) (F.run N) :=
  (Models.exact' (A:=F.pre) rfl).trans hm

omit [IsDomain R] in
theorem splits :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (M : J → Matrix U U R) (t : ℝ),
      (∀ j, Sends f (P.view g F.dst) (P.view (g*tau (z j)) F.dst) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (t*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.run (M j)).map f) := by
  filter_upwards [F.pre_works.sends] with p hc
  intro _ f g z M t hm
  exact common_prefix_map f (R:=F.pre) (S:=M) (hc f g) hm

variable {x : D → G σ s ℤ} {u : I → D → G σ s ℤ} {H r k : ℝ}

def lift {x : J → D → G σ s ℤ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (M : J → Matrix D D R) (j : J) := F.run ((c j).run (M j))

theorem lift_design {x : J → D → G σ s ℤ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (M : J → Matrix D D R) (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.lift c M j) (hp + (H+k+H)) := F.design ((c j).design (hm j))

omit [IsDomain R] in
theorem lift_splits [Finite J] {x : J → D → G σ s ℤ}
    (c : ∀ j, Jacket R P F.dst (x j) H r) (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v (x j)) (P.view (v*tau (z j)) (x j)) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((r+t+r)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.lift c M j).map f) := by
  filter_upwards [F.splits (J:=J),eventually_all.mpr (fun j => (c j).sends)] with p hu hv
  intro _ f g z t hm
  exact hu f g z (fun j => (c j).run (M j)) (r+t+r) fun j => hv j f g _ _ _ (hm j)

omit [IsDomain R] in
theorem lift_models {J' : Type} {x : J → D → G σ s ℤ} {x' : J' → D → G σ s ℤ}
    {H' r' : ℝ} (c : ∀ j, Jacket R P F.dst (x j) H r)
    (c' : ∀ j, Jacket R P F.dst (x' j) H' r')
    (M : J → Matrix D D R) (M' : J' → Matrix D D R) {j : J} {j' : J'} {ℓ : ℕ}
    (hs : (c j).Simulates (c' j') ℓ b)
    {S : Type} [CommRing S] {f : R →+* S} (hf : (ℓ:S)^b = 0) (hm : Models f (M' j') (M j)) :
    Models f (F.lift c' M' j') (F.lift c M j) :=
  F.models (hs.model hf hm)

variable (c : Encloses R P F.dst L b x u h e)

def truth (M : J → Matrix D D R) : J → Matrix U U R :=
  F.lift (x:=fun _ => x) (fun _ => c.actual) M

def auxiliary (l : J → I) (M : J → Matrix D D R) : J → Matrix U U R :=
  F.lift (x:=fun j => u (l j)) (fun j => c.proxy (l j)) M

theorem truth_design (M : J → Matrix D D R) (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.truth c M j) (hp + (h.1+k+h.1)) := F.design (c.actual.design (hm j))

theorem auxiliary_design (l : J → I) (M : J → Matrix D D R)
    (hm : ∀ j, Design (M j) k) (j : J) :
    Design (F.auxiliary c l M j) (hp + (h.2+k+h.2)) := F.design ((c.proxy (l j)).design (hm j))

omit [IsDomain R] in
theorem truth_splits [Finite J] (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v x) (P.view (v*tau (z j)) x) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((e+t+e)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst) (fun j => (F.truth c M j).map f) :=
  F.lift_splits (x:=fun _ => x) (fun _ => c.actual) M

omit [IsDomain R] in
theorem auxiliary_splits [Finite J] (l : J → I) (M : J → Matrix D D R) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : R →+* ZMod p)
      (g : Wig σ s p) (z : J → W p s (ZMod p)) (t : ℝ),
      (∀ j (v : Wig σ s p), Sends f (P.view v (u (l j))) (P.view (v*tau (z j)) (u (l j))) (M j) t) →
      SplitLeak (ep*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        ((e+t+e)*Fintype.card U*Fintype.card (BIndex σ s p P.q P.a))
        (P.view g F.src) (fun j => P.view (g*tau (z j)) F.dst)
        (fun j => (F.auxiliary c l M j).map f) :=
  F.lift_splits (x:=fun j => u (l j)) (fun j => c.proxy (l j)) M

omit [IsDomain R] in
theorem comparison {J' : Type} (l : J' → I) (M : J → Matrix D D R)
    (M' : J' → Matrix D D R) {j : J} {j' : J'} {S : Type} [CommRing S] {f : R →+* S}
    (hf : (L (l j'):S)^b = 0) (hm : Models f (M' j') (M j)) :
    Models f (F.auxiliary c l M' j') (F.truth c M j) :=
  F.models ((c.sim (l j')).model hf hm)

end Frame

namespace Window
variable [CharZero R] {w : Window P} {T Z : ℝ} {d₀ d₁ d₂ : ℕ}
  {h₀ h₁ v : ℝ × ℝ} {r₀ r₁ r : ℝ}

def price (w : Window P) (k : ℝ) (v : ℝ × ℝ) := (k,k) + w.arm v
def leak (w : Window P) (t T Y Z r : ℝ) := t + w.toll T Y Z r

theorem make_frame (D : Type) [Fintype D] (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (a : (simple R P).Shuttle (box : Level σ s lo → Γ σ s)
      (box : Level σ s hi → Γ σ s) h₀ r₀ d₀)
    (b₀ : (simple R P).Shuttle (box : Level σ s hi → Γ σ s)
      (box : w.H → Γ σ s) h₁ r₁ d₁)
    (c : (w.route R L).Shuttle (box : Level σ s T → Γ σ s)
      (box : Level σ s Z → Γ σ s) v r d₂)
    (hd₀ : d₀ ∣ Fintype.card (Deck E D w.Pad)) (hd₁ : d₁ ∣ Fintype.card (Deck E D w.Pad))
    (hd₂ : d₂ ∣ Fintype.card E) :
    Nonempty (Frame R P D (Deck E D w.Pad) L w.b lo hi Y K h₀.1 r₀
      (w.price h₁.1 v) (w.leak r₁ T Y Z r)) := by
  obtain ⟨src,hsrc⟩ := EvenFibers.exists_of_dvd (a.left.trans hd₀)
  obtain ⟨dst,hdst⟩ := EvenFibers.exists_of_dvd (a.right.trans hd₀)
  obtain ⟨start,hstart⟩ := EvenFibers.exists_of_dvd (c.left.trans hd₂)
  obtain ⟨stop,hstop⟩ := EvenFibers.exists_of_dvd (c.right.trans hd₂)
  have buf : EvenFibers (fun j : Deck E D w.Pad => j.2.2) := EvenFibers.snd.comp EvenFibers.snd
  obtain ⟨p,hp⟩ := simple_works (a.ride hd₀ hsrc hdst)
  obtain ⟨p₁,hp₁⟩ := simple_works (b₀.ride hd₁ hdst buf)
  obtain ⟨p₂,hp₂⟩ := simple_works (b₀.symm.ride hd₁ buf hdst)
  refine ⟨⟨src,dst,hsrc,hdst,p,hp,?_⟩⟩
  intro x u h
  obtain ⟨o,ho⟩ := shells hr ht ht' hs hy hy' h hstop (c.ride hd₂ hstart hstop)
  choose j hj using ho
  exact ⟨⟨o.jacket.layout hp₁ hp₂,fun i => (j i).jacket.layout hp₁ hp₂,
    fun i => Jacket.layout_simulates _ _ (hj i).simulates hp₁ hp₂⟩⟩

end Window
end Singmaster.Transport
end

end Src256

section Src257

noncomputable section
namespace Singmaster.Transport.Schedule
open Singmaster.Graph Real Filter

def ratio (s : ℕ) := 1 + 1/(8*(s:ℝ))
def lambda (σ : Type) [Fintype σ] (s : ℕ) := 1/(1000*(s:ℝ)*W₀ σ s)
def lo (σ : Type) [Fintype σ] (s : ℕ) (B : ℝ) := B/(2*W₀ σ s)
def hi (σ : Type) [Fintype σ] (s j : ℕ) (B : ℝ) := ratio s^j * lo σ s B

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s j : ℕ} [NeZero s]
  {B : ℝ}

theorem ratio_gt (s : ℕ) [NeZero s] : 1 < ratio s := by
  have := NeZero.pos s
  exact lt_add_of_pos_right _ (by positivity)

theorem lambda_pos (σ : Type) [Fintype σ] (s : ℕ) [NeZero s] : 0 < lambda σ s := by
  have := NeZero.pos s
  have := slot_card_pos (σ:=σ) (s:=s)
  unfold lambda W₀
  positivity

omit [DecidableEq σ] in
theorem lo_ge (h : 2*(W₀ σ s:ℝ) ≤ B) : 1 ≤ lo σ s B := by
  have : 0 < W₀ σ s := slot_card_pos
  exact (one_le_div (by positivity)).mpr h

theorem alphabet (h : 2*(W₀ σ s:ℝ) ≤ B) (j : ℕ) :
    log (Fintype.card (Level σ s (lo σ s B))) ≤ B ∧
    log (Fintype.card (Level σ s (hi σ s j B))) ≤ ratio s^j * B := by
  have hw : (0:ℝ) < W₀ σ s := by exact_mod_cast (slot_card_pos (σ:=σ) (s:=s))
  have hu : 2*(W₀ σ s:ℝ)*lo σ s B = B := by
    unfold lo; field_simp
  refine ⟨log_alphabet (lo_ge h) hu.le,log_alphabet ?_ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ratio_gt s).le) (lo_ge h)
  · unfold hi
    rw [mul_left_comm,show 2*↑(Fintype.card (Slot σ s))*lo σ s B = B from hu]

def Available (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B C μ X Aq C' H : ℝ) : Prop :=
  ∀ (P : Profile σ s), P.a = a → H / Aq ≤ P.q → (P.q:ℝ) ≤ Aq * H →
  ∀ b : ℕ, 0 < b → (b:ℝ) ≤ exp (-9*X) * P.q →
  ∀ (R D I : Type) [CommRing R] [IsDomain R] [CharZero R] [Fintype D] [Nonempty D]
    (L : I → ℕ), (∀ i, 0 < L i) → (∀ i, (L i).Coprime Gm.c₀) →
    (∀ i, log (L i) ≤ exp (-399*X) * H) →
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ C' * H + log (Fintype.card D) ∧
      Nonempty (Frame R P D U L b (lo σ s B) (hi σ s j B)
        (μ * H / 2) (radius (exp (-380 * X) * H))
        (exp (-200*X) * P.q * H) (exp (-lambda σ s * B))
        (C * μ * P.q * H, exp (-200*X) * P.q * H) (exp (-κ*B)/4))

def Ready (Gm : Geometry σ s) (a κ : ℝ) (j : ℕ) (B C : ℝ) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ᶠ X : ℝ in atTop,
    ∀ Aq : ℝ, 1 ≤ Aq → ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ H : ℝ in atTop,
      Available Gm a κ j B C μ X Aq C' H

end Singmaster.Transport.Schedule
end

end Src257

section Src258

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real StackBound
open scoped Classical

variable {K I A σ U : Type} [Field K] (lab : I → A) (ord : I → σ →₀ ℕ)

def compatible (i : I) (a : I × I × I × I) : Prop :=
  lab a.1 = lab i ∧ lab a.2.1 = lab i ∧ lab a.2.2.1 = lab i ∧ lab a.2.2.2 = lab i ∧
  ord a.1 + ord a.2.1 + ord a.2.2.1 + ord a.2.2.2 = 4 • ord i

def restrictedIdeal (W : I → U → K) :
    I × U × (I × I × I × I) → K :=
  fun (i,u,a) => if compatible lab ord i a then W i u else 0

def sharedEntry (W : I → U → K) (j : I) :
    I × U × (I × I × I × I) → K :=
  fun (i,u,a) => if i = j ∧ a = (j,j,j,j) then W i u else 0

def coreL (l G t : ℝ) (L : Layout Plane U) (I : Type) :=
  (Layout.atom (coords l G t .M) I).prod (L.prod (cornerL l G t I I I I))

variable (P : PlanePrice (trivAV K)) {l G t : ℝ}

lemma sharedEntry_blocks (l G t : ℝ) (L : Layout Plane U) (W : I → U → K) :
    IsBlock (rect l G t) (coreL l G t L I) (sharedEntry W) := by
  rintro s hs i j ⟨a,u,r⟩ ⟨b,v,r'⟩ h hi hj
  obtain ⟨ha,hr⟩ : a = i ∧ r = (i,i,i,i) := by
    by_contra he; simp [sharedEntry,he] at hi
  obtain ⟨hb,hr'⟩ : b = j ∧ r' = (j,j,j,j) := by
    by_contra he; simp [sharedEntry,he] at hj
  subst a b r r'
  simp only [rect,Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact h.2.2.1 rfl
  · exact h.1 rfl
  · exact h.2.2.2.2.1 rfl
  · exact h.2.2.2.2.2 rfl
  · exact h.2.2.2.1 rfl

variable [Finite U] [Fintype I] [Fintype σ]

theorem ideal_face (l G t : ℝ) (L : Layout Plane U) (W : I → U → K)
    (hinj : Function.Injective (fun i => (lab i,ord i))) :
    P.val (coreL l G t L I) (∑ i, sharedEntry W i) ≤
      P.val (coreL l G t L I) (restrictedIdeal lab ord W) := by
  let T := restrictedIdeal lab ord W
  let F := coreL l G t L I
  let a (j : Fin 4) (x : I × U × (I × I × I × I)) :=
    ![ord x.2.2.1,ord x.2.2.2.1,ord x.2.2.2.2.1,ord x.2.2.2.2.2] j
  let q (x : I × U × (I × I × I × I)) := ord x.1
  let z := coords l G t
  let d := ![z .L, z .L', z .T', z .T]
  have hq : F.At (z .M) q := fun x y h => congrArg ord (h.1 rfl)
  have ha (j : Fin 4) : F.At (d j) (a j) := by
    intro x y h
    fin_cases j
    · exact congrArg ord (h.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.2.1 rfl)
    · exact congrArg ord (h.2.2.2.2.2 rfl)
  have hs (x) (hx : T x ≠ 0) : ∑ j, a j x = Fintype.card (Fin 4) • q x := by
    have hh : compatible lab ord x.1 x.2.2 := by
      by_contra he
      exact hx (ite_eq_right he)
    simpa [Fin.sum_univ_four,q,a] using hh.2.2.2.2
  have ht := val_equal_orders P F T (z .M) d q a hq ha hs
  have eq : (∑ i, sharedEntry W i) = (fun x => if ∀ j, a j x = q x then T x else 0) := by
    funext ⟨i,u,b,c,e,f⟩
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · by_cases h : (b,c,e,f) = (i,i,i,i)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        simp [T,sharedEntry,q,a,Fin.forall_fin_succ,restrictedIdeal,compatible, add_assoc]
        intro hn
        exact (hn (by abel)).elim
      · have hn : (b,c,e,f) ≠ (i,i,i,i) := h
        simp only [sharedEntry,h,and_false,ite_false,T,restrictedIdeal]
        split
        · rename_i he
          split
          · rename_i hc
            have hb := hinj (Prod.ext hc.1 (he 0))
            have hc' := hinj (Prod.ext hc.2.1 (he 1))
            have he' := hinj (Prod.ext hc.2.2.1 (he 2))
            have hf := hinj (Prod.ext hc.2.2.2.1 (he 3))
            exact False.elim (hn (Prod.ext hb (Prod.ext hc' (Prod.ext he' hf))))
          · rfl
        · rfl
    · intro j _ h
      simp [sharedEntry,Ne.symm h]
    · simp
  rw [eq]
  convert ht using 2
  funext x
  congr 1

theorem ideal_shared [Nonempty I] (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    (L : Layout Plane U) (W : I → U → K)
    (hinj : Function.Injective (fun i => (lab i,ord i))) {b : ℝ}
    (hW : ∀ i, (b : WithBot ℝ) ≤ P.val L (W i)) :
    ↑(b + (l+G+t) * log (Fintype.card I)) ≤
      P.val (coreL l G t L I) (restrictedIdeal lab ord W) := by
  rw [←width_rect hl hG ht]
  refine le_trans (shared_lower P (rect_nonempty ..)
    (sharedEntry_blocks _ _ _ L W) ?_) (ideal_face lab ord P _ _ _ L W hinj)
  intro i
  refine (hW i).trans (P.val_le_of_pull (f := fun x => (i,x,(i,i,i,i))) ?_ ?_)
  · intro _ _ _ h
    exact ⟨fun _ => rfl,h,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro x
    simp [sharedEntry]

variable {α D E δ : Type} [Finite α] [Finite D] [Fintype E] [Finite δ]
  [Nonempty α] [Nonempty D] [Nonempty δ]

theorem ideal_lower [Nonempty I] (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    {f : D → α} {g : E → δ} (B : I → Matrix E D K)
    (hinj : Function.Injective (fun i => (lab i,ord i)))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ i, HasLeftInv (B i))
    {d n X : ℝ} (hd : d - n ≤ log (Fintype.card I))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*d - t^2*X - (l+G+t)*n) ≤
      P.val (coreL l G t (carry l G t α D E δ) I)
        (restrictedIdeal lab ord (fun i => maskCarrier f g (B i))) := by
  refine le_trans (WithBot.coe_le_coe.mpr ?_) (ideal_shared lab ord P hl hG.le ht
    _ _ hinj (fun i => mask_lower P hl hG t hf hg hc (hr i)))
  have h1 := mask_loss hG (log_natCast_nonneg _) (log_natCast_nonneg _) hx hy l t (log (Nat.card D))
  linarith only [h1,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ l+G+t)]

end Singmaster.Price
end

end Src258

section Src259

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real StackBound
open scoped Classical
variable {K R A H J I U σ α D E δ : Type} [Field K] [CommRing R]

lemma dual_rows [Finite A] [Fintype H] [Fintype J] (v : A → H → J → K)
    (hv : LinearIndependent K (fun q : A × H => v q.1 q.2)) :
    ∃ q : A → H → J → K, ∀ b i a h,
      (∑ j, v a h j * q b i j) = if b = a ∧ i = h then 1 else 0 := by
  let := Fintype.ofFinite A
  let B : Matrix J (A × H) K := fun j ah => v ah.1 ah.2 j
  have h : Function.Injective (Matrix.toLin' B) := Matrix.mulVec_injective_iff.mpr hv
  obtain ⟨Q,hQ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr h)
  have hh : Q.toMatrix' * B = 1 := by
    simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hQ
  refine ⟨fun b i j => Q.toMatrix' (b,i) j,?_⟩
  intro b i a t
  have he := congrArg (fun Z : Matrix (A × H) (A × H) K => Z (b,i) (a,t)) hh
  change (Q.toMatrix' * B) (b,i) (a,t) = (1 : Matrix (A × H) (A × H) K) (b,i) (a,t) at he
  rw [Matrix.mul_apply] at he
  simpa [Matrix.one_apply,B,mul_comm] using he

variable [Fintype H] [Fintype J]

private lemma collapse_three (v : A → H → J → K) (q : A → H → J → K)
    (hq : ∀ b i a h, (∑ j, v a h j * q b i j) = if b = a ∧ i = h then 1 else 0)
    (a b c d : A) (u w x : H) (k : H → H → H → K) :
    (∑ j : J × J × J, (∑ r : H, ∑ s : H, ∑ t : H, k r s t *
       (v a r j.1 * v a s j.2.1 * v a t j.2.2)) *
       (q b u j.1 * q c w j.2.1 * q d x j.2.2)) =
    if b = a ∧ c = a ∧ d = a then k u w x else 0 := by
  have he (j : J × J × J) :
      (∑ r : H, ∑ s : H, ∑ t : H, k r s t * (v a r j.1 * v a s j.2.1 * v a t j.2.2)) *
       (q b u j.1 * q c w j.2.1 * q d x j.2.2) =
      ∑ z : H × H × H, k z.1 z.2.1 z.2.2 *
        ((v a z.1 j.1 * q b u j.1) *
        (v a z.2.1 j.2.1 * q c w j.2.1) *
        (v a z.2.2 j.2.2 * q d x j.2.2)) := by
    simp only [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro h _
    apply Finset.sum_congr rfl; intro t _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  have hf (z : H × H × H) :
      (∑ j : J × J × J, k z.1 z.2.1 z.2.2 *
        ((v a z.1 j.1 * q b u j.1) *
        (v a z.2.1 j.2.1 * q c w j.2.1) *
        (v a z.2.2 j.2.2 * q d x j.2.2))) =
      if (u,w,x) = z then (if b=a ∧ c=a ∧ d=a then k u w x else 0) else 0 := by
    rcases z with ⟨i,h,t⟩
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,hq,Prod.mk.injEq]
    split_ifs <;> simp_all only [mul_one,mul_zero] <;> grind
  simp_rw [hf]
  simp

def idealZero (U : Type) (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (ord : H → σ →₀ ℕ) (v : A → H → J → R) :
    Tag U (A × H) × (α × D × E × δ) × (J × J × J × (A × H)) → R :=
  stack 0 (fun t x => maskCarrier f g (B t.1) x.1 *
    ∑ h₁, ∑ h₂, ∑ h₃,
      if x.2.2.2.2.1 = t.1 ∧
        ord h₁ + ord h₂ + ord h₃ + ord x.2.2.2.2.2 = ord t.2
      then v t.1 h₁ x.2.1 * v t.1 h₂ x.2.2.1 * v t.1 h₃ x.2.2.2.1 else 0)

def zeroL (l G t : ℝ) (U A H J α D E δ : Type) :=
  stackL ((carry l G t α D E δ).prod (cornerL l G t J J J (A × H)))
    (coords l G t .M) U (A × H)

variable [Finite U] [Finite A] [Finite α] [Finite D] [Finite δ]

theorem ideal_restrict [Finite E] (l G t : ℝ) (U : Type) [Finite U]
    (f : D → α) (g : E → δ) (B : A → Matrix E D K) (ord : H → σ →₀ ℕ)
    (v : A → H → J → K) (hv : LinearIndependent K (fun q : A × H => v q.1 q.2))
    (lab : I → A) (small full : I → H)
    (h4 : ∀ i, ord (full i) = 4 • ord (small i)) :
    (zeroL l G t U A H J α D E δ).Res (idealZero U f g B ord v)
      (coreL l G t (carry l G t α D E δ) I)
      (restrictedIdeal lab (ord ∘ small) (fun i => maskCarrier f g (B (lab i)))) := by
  obtain ⟨q,hq⟩ := dual_rows v hv
  let p := coords l G t
  let C := coreL l G t (carry l G t α D E δ) I
  let N := (Layout.atom (p .L) J).prod ((Layout.atom (p .L') J).prod (Layout.atom (p .T') J))
  let r (y : (I × (α × D × E × δ) × (I × I × I × I)) × (J × J × J)) :
      Tag U (A × H) × (α × D × E × δ) × (J × J × J × (A × H)) :=
    (some (.inr (lab y.1.1,full y.1.1)),y.1.2.1,
      (y.2.1,y.2.2.1,y.2.2.2,lab y.1.2.2.2.2.2,small y.1.2.2.2.2.2))
  have hr : (C.prod N).Local (zeroL l G t U A H J α D E δ) r := by
    intro s x y h
    exact ⟨fun he => congrArg (fun i => (some (.inr (lab i,full i)) : Tag U (A × H))) (h.1.1 he),h.1.2.1,
      h.2.1,h.2.2.1,h.2.2.2,fun he =>
      congrArg (fun i => (lab i,small i)) (h.1.2.2.2.2.2 he)⟩
  let φ (i : I) (j : J) := q (lab i) (small i) j
  have h₁ : (C.prod N).At (p .L) (fun u => φ u.1.2.2.1 u.2.1) :=
    fun x y h => congrArg₂ φ (h.1.2.2.1 rfl) (h.2.1 rfl)
  have h₂ : (C.prod N).At (p .L') (fun u => φ u.1.2.2.2.1 u.2.2.1) :=
    fun x y h => congrArg₂ φ (h.1.2.2.2.1 rfl) (h.2.2.1 rfl)
  have h₃ : (C.prod N).At (p .T') (fun u => φ u.1.2.2.2.2.1 u.2.2.2) :=
    fun x y h => congrArg₂ φ (h.1.2.2.2.2.1 rfl) (h.2.2.2 rfl)
  have hr' := Layout.res_pull_contract (idealZero U f g B ord v) hr
    ((h₁.pure.mul h₂.pure).mul h₃.pure)
  convert hr' using 1
  funext ⟨i,w,b,c,d,e⟩
  let k (u x y : H) : K := if lab e = lab i ∧
    ord u + ord x + ord y + ord (small e) = ord (full i) then 1 else 0
  have hc := collapse_three v q hq (lab i) (lab b) (lab c) (lab d)
    (small b) (small c) (small d) k
  calc
    _ = maskCarrier f g (B (lab i)) w *
        (if lab b = lab i ∧ lab c = lab i ∧ lab d = lab i
          then k (small b) (small c) (small d) else 0) := by
      simp [restrictedIdeal,compatible,k,h4,mul_ite,← ite_and,and_assoc]
      congr 1
    _ = _ := by
      rw [← hc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      rintro ⟨j₁,j₂,j₃⟩ _
      simp [k,idealZero,stack,φ,r,ite_mul,mul_assoc]

omit [Finite A] [Finite α] [Finite D] [Finite δ] [Fintype J] in
theorem idealZero_map {R' : Type} [CommRing R'] (u : R →+* R')
    (U : Type) (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (ord : H → σ →₀ ℕ) (v : A → H → J → R) :
    u ∘ idealZero U f g B ord v =
      idealZero U f g (fun a => (B a).map u) ord (fun a h j => u (v a h j)) := by
  funext ⟨i,x⟩
  rcases i with _ | (i|i) <;> simp [idealZero,stack,map_sum,apply_ite u]

variable [Fintype I] [Nonempty I] [Fintype σ] [Nonempty α] [Nonempty D] [Nonempty δ]

theorem idealZero_lower [Fintype E] (P : PlanePrice (trivAV K)) {l G t : ℝ}
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    (U : Type) [Finite U] {f : D → α} {g : E → δ} (B : A → Matrix E D K)
    (ord : H → σ →₀ ℕ) (v : A → H → J → K)
    (hv : LinearIndependent K (fun q : A × H => v q.1 q.2))
    (lab : I → A) (small full : I → H)
    (h4 : ∀ i, ord (full i) = 4 • ord (small i))
    (hinj : Function.Injective (fun i => (lab i,ord (small i))))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ a, HasLeftInv (B a))
    {d n X : ℝ} (hd : d - n ≤ log (Fintype.card I))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*d - t^2*X - (l+G+t)*n) ≤
      P.val (zeroL l G t U A H J α D E δ) (idealZero U f g B ord v) :=
  (ideal_lower lab (ord ∘ small) P hl hG ht (B ∘ lab) hinj hf hg hc
    (fun i => hr (lab i)) hd hx hy).trans
    (P.val_le_of_res (ideal_restrict l G t U f g B ord v hv lab small full h4))

end Singmaster.Price
end

end Src259

section Src260

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Probes Real StackBound
variable {k r : ℕ} {U : Fin 2 → ℕ}

def smallIdx (h : Idx k (r/4)) : Idx k r :=
  fun i => ⟨(h i).val,by have := (h i).isLt; omega⟩

def fullIdx (h : Idx k (r/4)) : Idx k r :=
  fun i => ⟨4 * (h i).val,by have := (h i).isLt; omega⟩

lemma four_small (h : Idx k (r/4)) :
    multi (fullIdx (r := r) h) = 4 • multi (smallIdx (r := r) h) := by
  ext i
  simp [Finsupp.smul_apply,fullIdx,smallIdx]

lemma small_inj : Function.Injective (@smallIdx k r) := by
  intro h g he
  funext i
  exact Fin.ext (congrArg (@Fin.val (r+1)) (congrFun he i))

lemma card_quarter (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Dir U k r) ≤ 4^(k+5) * Fintype.card (Dir U k (r/4)) := by
  rw [card_dir,card_dir,mul_left_comm (4 ^ _),← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma log_quarter (hU : ∀ i, 0 < U i) (k r : ℕ) {n : ℝ}
    (hn : ((k:ℝ)+5) * log 4 ≤ n) :
    log (Fintype.card (Dir U k r)) - n ≤ log (Fintype.card (Dir U k (r/4))) := by
  have hp (r : ℕ) : 0 < Fintype.card (Dir U k r) := by
    rw [card_dir]
    exact Nat.mul_pos (Nat.mul_pos (hU _) (hU _)) (by positivity)
  have hh := log_le_log (show 0 < (Fintype.card (Dir U k r) : ℝ) by exact_mod_cast hp r)
    (Nat.cast_le (α := ℝ) |>.mpr (card_quarter U k r))
  push_cast at hh
  rw [log_mul (by positivity) (by exact_mod_cast (hp (r/4)).ne'),log_pow] at hh
  push_cast at hh
  linarith only [hn,hh]

variable {K α D E δ J : Type} [Field K] [Finite α] [Finite D] [Fintype E] [Finite δ]
  [Nonempty α] [Nonempty D] [Nonempty δ] [Fintype J]

theorem idealZero_dir (P : PlanePrice (trivAV K)) {l G t : ℝ}
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ t)
    (U' : Type) [Finite U'] {f : D → α} {g : E → δ}
    (B : Labels U → Matrix E D K) (v : Labels U → Idx k r → J → K)
    (hv : LinearIndependent K (fun q : Dir U k r => v q.1 q.2))
    (hf : Balanced f) (hg : Balanced g) (hc : Nat.card D = Nat.card E)
    (hr : ∀ a, HasLeftInv (B a)) (hU : ∀ i, 0 < U i)
    {n X : ℝ} (hn : ((k:ℝ)+5) * log 4 ≤ n)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X) :
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
        (l+G+t)*log (Fintype.card (Dir U k r)) - t^2*X - (l+G+t)*n) ≤
      P.val (zeroL l G t U' (Labels U) (Idx k r) J α D E δ)
        (idealZero U' f g B multi v) := by
  have hne : Nonempty (Dir U k (r/4)) :=
    ⟨fun i => ⟨0,hU i⟩,fun _ => 0⟩
  refine idealZero_lower P hl hG ht U' B multi v hv
    (I := Dir U k (r/4)) Prod.fst (fun i => smallIdx i.2) (fun i => fullIdx i.2)
    (fun i => four_small i.2) ?_ hf hg hc hr (log_quarter hU _ _ hn) hx hy
  intro a b he
  have eq := Prod.mk.inj he
  exact Prod.ext eq.1 (small_inj (multi_injective eq.2))

end Singmaster.Price
end

end Src260

section Src261

noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}

structure Listing (K : Type) [Field K] [NumberField K] (s n : ℕ) [NeZero s]
    {B : ℝ} (D : Roots.Plan (Fin (count (volume n B))) k) where
  E : Type
  α : Type
  δ : Type
  [fe : Fintype E]
  [fa : Fintype α]
  [fd : Fintype δ]
  [pe : Nonempty E]
  [pa : Nonempty α]
  [pd : Nonempty δ]
  f : E → α
  g : E → δ
  x : α → Graph.G (Fin 4) s ℤ
  y : δ → Graph.G (Fin 4) s ℤ
  truth : Labels D.U → Fin n → Matrix E E (𝓞 K)
  aux : D.Label K → Fin n → Matrix E E (𝓞 K)

instance (P : Listing K s n D) : Fintype P.E := P.fe
instance (P : Listing K s n D) : Fintype P.α := P.fa
instance (P : Listing K s n D) : Fintype P.δ := P.fd
instance (P : Listing K s n D) : Nonempty P.E := P.pe
instance (P : Listing K s n D) : Nonempty P.α := P.pa
instance (P : Listing K s n D) : Nonempty P.δ := P.pd

namespace Listing
variable (P : Listing K s n D)

def lifts (G C : ℝ) (hs : D.Splits K) : Prop :=
  Balanced (place (I:=(Fin n)) P.f) ∧ Balanced (place (I:=(Fin n)) P.g) ∧
  log (Nat.card ((Fin n) → P.α)) ≤ (volume n B) ∧ log (Nat.card ((Fin n) → P.δ)) ≤ G/2*(volume n B) ∧
  log (Nat.card ((Fin n) → P.E)) ≤ C*D.L ∧
  (∀ u, HasLeftInv ((bundle P.truth u).map (algebraMap (𝓞 K) K))) ∧
  (∀ (v : InfinitePlace K) u i j, v (↑(bundle P.truth u i j) : K) ≤ exp ((top D.L)*D.L/100)) ∧
  (∀ (v : InfinitePlace K) w i j,
    v (↑(bundle P.aux w i j) : K) ≤ exp (exp (-180*(volume n B))*((top D.L)*D.L))) ∧
  (∀ j (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j) u, ∃ μ : 𝓞 K, ∀ i r,
    bundle P.truth u i r - bundle P.aux (D.matchAt j hs v hv u) i r * μ ∈
      (v.asIdeal ^ v.e)^bits (volume n B) (top D.L))

variable {p : ℕ} [Fact p.Prime]

def entry (p q : ℕ) [Fact p.Prime] (a : ℝ) (x : P.α) :=
  sectionAt q a (castMask p (P.x x))

def exit (q c₀ : ℕ) (a : ℝ) (A : Vars k → ℤ)
    (F : 𝓞 K →+* Relay.Wp p s) (z : Vars k → 𝓞 K) (y : P.δ) :=
  sectionAt q a (tau (Journey.shift D c₀ A F z) * castMask p (P.y y))

def splits (q c₀ : ℕ) (a l r : ℝ) (A : (Fin n) → Vars k → ℤ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (F : 𝓞 K →+* Relay.Wp p s),
    let d : ℝ := Fintype.card (P.E × BIndex (Fin 4) s p q a)
    (∀ i, SplitLeak (d*exp (-l)) (d*exp (-r)) (P.entry p q a ∘ P.f)
      (fun u => P.exit q c₀ a (A i) F ((truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u) ∘ P.g)
      (fun u => (P.truth u i).map (W.base.comp F))) ∧
    (∀ i, SplitLeak (d*exp (-l)) (d*exp (-r)) (P.entry p q a ∘ P.f)
      (fun w => P.exit q c₀ a (A i) F (D.point w) ∘ P.g)
      (fun w => (P.aux w i).map (W.base.comp F)))

end Listing

def Supply (s c₀ : ℕ) [NeZero s] (γ a G C l r : ℝ)
    (A : (Fin n) → Vars k → ℤ) (hs : D.Splits K) : Prop :=
  ∃ P : Listing K s n D, P.lifts G C hs ∧ P.splits (channels γ n (top D.L)) c₀ a l r A

end Singmaster.Cuts
end

end Src261

section Src262

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]

structure Board (σ K I T D V B J A R O C : Type) [Field K] where
  route : C → Option (T × Ord σ)
  z : T → σ → K
  v : J → Poly σ K
  last : R → Poly σ K
  dst : D → A
  read : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K

abbrev Gates (K I T D V B : Type) := T → I → Matrix (D × V) (D × B) K
abbrev Face (I D B J A O C : Type) :=
  C × ((I → B) × (I → D) × (I → D) × (I → A)) × (J × J × J × ((I → B) × O))

abbrev Left (I D B J : Type) := (I → D × B) × J × J
abbrev Right (I D B J A O C : Type) := C × (I → D) × (I → A) × J × (I → B) × O

def block (N : Gates K I T D V B) (t : T) (y : I → D) (w : I → D × B) : I → V → K :=
  fun i v => N t i (y i,v) (w i)

def gate (L : I → D → Matrix V B K) (W : T → I → Matrix D D K) : Gates K I T D V B :=
  fun t i => .of fun u x => W t i u.1 x.1 * L i x.1 u.2 x.2

namespace Board
variable (P : Board σ K I T D V B J A R O C)

def front (j : J × J) := P.v j.1 * P.v j.2
def back (j : J × R) := P.v j.1 * P.last j.2

def packet (t : T) (h : Ord σ) (j k l : J) (r : R) : K :=
  jet (P.z t) h (P.v j * (P.v k * (P.v l * P.last r)))

theorem front_back (t : T) (h : Ord σ) (j k l : J) (r : R) :
    P.packet t h j k l r = ∑ ab ∈ Finset.antidiagonal h,
      jet (P.z t) ab.1 (P.front (j,k)) * jet (P.z t) ab.2 (P.back (l,r)) := by
  rw [← jet_mul]
  simp only [packet,front,back,mul_assoc]

variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]

def run (t : T) (h : Ord σ) (d : I → A) (u : I → V → K) (j k l : J) :
    (I → B) × O → K := P.read d *ᵥ wired u (P.packet t h j k l)

def image (N : Gates K I T D V B) (x : Face I D B J A O C) : K :=
  match P.route x.1 with
  | none => 0
  | some (t,h) => if x.2.1.2.2.2 = P.dst ∘ x.2.1.2.2.1 then
      P.run t h x.2.1.2.2.2
        (block N t x.2.1.2.2.1 (fun i => (x.2.1.2.1 i,x.2.1.1 i)))
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    else 0

def plane (N : Gates K I T D V B) : Matrix (Right I D B J A O C) (Left I D B J) K :=
  .of fun r x =>
    match P.route r.1 with
    | none => 0
    | some (t,h) => if r.2.2.1 = P.dst ∘ r.2.1 then
      P.run t h r.2.2.1 (block N t r.2.1 x.1) x.2.1 x.2.2 r.2.2.2.1 r.2.2.2.2
    else 0

theorem image_plane (N : Gates K I T D V B) (x : Face I D B J A O C) :
    P.image N x = P.plane N (x.1,x.2.1.2.2.1,x.2.1.2.2.2,x.2.2.2.2)
      ((fun i => (x.2.1.2.1 i,x.2.1.1 i)),x.2.2.1,x.2.2.2.1) := rfl

theorem run_zero {t : T} {h : Ord σ} {d : I → A} {u : I → V → K}
    (hz : ∀ a ≤ h, P.read d *ᵥ wired u (fun r => jet (P.z t) a (P.last r)) = 0)
    (j k l : J) : P.run t h d u j k l = 0 := by
  let Q := P.v j * P.v k * P.v l
  have he : wired u (P.packet t h j k l) =
      ∑ ab ∈ Finset.antidiagonal h,
        jet (P.z t) ab.1 Q • wired u (fun r => jet (P.z t) ab.2 (P.last r)) := by
    funext x
    have ht : P.packet t h j k l x.2 = jet (P.z t) h (Q * P.last x.2) := by
      simp only [packet,Q,mul_assoc]
    simp only [wired,ht,jet_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [run,he,Matrix.mulVec_sum]
  apply Finset.sum_eq_zero
  intro ab hab
  rw [Matrix.mulVec_smul,hz _ (antidiag_le hab).2,smul_zero]

theorem run_sum {β : Type} [Fintype β] (t : T) (h : Ord σ) (d : I → A)
    (u : I → β → V → K) (j k l : J) :
    P.run t h d (fun i v => ∑ b, u i b v) j k l =
      ∑ f : I → β, P.run t h d (fun i => u i (f i)) j k l := by
  have he : wired (fun i v => ∑ b, u i b v) (P.packet t h j k l) =
      ∑ f : I → β, wired (fun i => u i (f i)) (P.packet t h j k l) := by
    funext x
    simp only [wired,Finset.sum_apply,Fintype.prod_sum,Finset.sum_mul]
  simp only [run,he,Matrix.mulVec_sum]

theorem plane_sum {β : Type} [Fintype β] {N : Gates K I T D V B}
    {L : β → Gates K I T D V B}
    (h : ∀ t i, N t i = ∑ b, L b t i) :
    P.plane N = ∑ f : I → β, P.plane (fun t i => L (f i) t i) := by
  ext r x
  rw [Matrix.sum_apply]
  simp only [plane,Matrix.of_apply]
  cases P.route r.1 with
  | none => simp
  | some th =>
    obtain ⟨t,h'⟩ := th
    by_cases hr : r.2.2.1 = P.dst ∘ r.2.1
    · have hb : block N t r.2.1 x.1 = fun i v => ∑ b, L b t i (r.2.1 i,v) (x.1 i) := by
        funext i v
        simp only [block,h,Matrix.sum_apply]
      simp only [ite_eq_left hr,hb]
      exact congrFun (P.run_sum t h' r.2.2.1
        (fun i b v => L b t i (r.2.1 i,v) (x.1 i)) x.2.1 x.2.2 r.2.2.2.1) r.2.2.2.2 |>.trans
          (Finset.sum_apply ..)
    · simp [hr]

end Board
end Singmaster.Cuts
end

end Src262

section Src263

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

variable {σ K I T D V B J A R O C : Type} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R]
namespace Board
variable (P : Board σ K I T D V B J A R O C)

theorem run_mem {X Y : Type} (N : Gates K I T D V B) (t : T) (h : Ord σ)
    (d : I → A) (y : I → D) (l : J) (o : (I → B) × O)
    (U : Matrix X (I → D × B) K) (L : Matrix Y (J × J) K)
    (f : (I → V) → X)
    (hU : ∀ v x, U (f v) x = ∏ i, N t i (y i,v i) (x i))
    (hL : ∀ u ≤ h, (fun j => jet (P.z t) u (P.front j)) ∈ rows L) :
    (fun x : Left I D B J =>
      P.run t h d (block N t y x.1) x.2.1 x.2.2 l o) ∈ rows (U ⊗ₖ L) := by
  simp only [run,mulVec,dotProduct,wired,block,front_back,Finset.mul_sum]
  apply rows_sum
  intro v _
  apply rows_sum
  intro ab hab
  have he := rows_kron U L (f v.1) (hL ab.1 (antidiag_le hab).1)
  have hh := rows_mul _ (P.read d o v * jet (P.z t) ab.2 (P.back (l,v.2))) he
  convert hh using 1
  funext x
  rw [hU]
  ring

def whole (N : Gates K I T D V B) (i : I) : Matrix (T × D × V) (D × B) K :=
  .of fun y x => N y.1 i y.2 x

def spanAll (N : Gates K I T D V B) : Matrix (I → T × D × V) (I → D × B) K :=
  piKronecker (whole N)

def spanOne (N : Gates K I T D V B) (t : T) : Matrix (I → D × V) (I → D × B) K :=
  piKronecker (N t)

theorem plane_mem (N : Gates K I T D V B)
    {S : Finset (Ord σ)} (hp : ∀ j, (P.front j).support ⊆ S)
    (r : Right I D B J A O C) :
    (P.plane N).row r ∈ rows (spanAll N ⊗ₖ stock P.front S) := by
  change (fun x => P.plane N r x) ∈ _
  simp only [plane,of_apply]
  cases P.route r.1 with
  | none => exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t,h⟩ := th
    by_cases he : r.2.2.1 = P.dst ∘ r.2.1
    · simp only [ite_eq_left he]
      exact P.run_mem N t h r.2.2.1 r.2.1 r.2.2.2.1 r.2.2.2.2 (spanAll N) (stock P.front S)
        (fun v i => (t,r.2.1 i,v i)) (fun v x => piKronecker_apply _ _ _)
        (fun u _ => stock_mem hp _ _)
    · simp only [ite_eq_right he]
      exact Submodule.zero_mem _

def sheet (N : Gates K I T D V B) (t : T) : Matrix (Right I D B J A O C) (Left I D B J) K :=
  .of fun r x => if (P.route r.1).map Prod.fst = some t then P.plane N r x else 0

variable [Fintype T]

theorem plane_split (N : Gates K I T D V B) : P.plane N = ∑ t, P.sheet N t := by
  ext r x
  rw [Matrix.sum_apply]
  simp only [sheet,of_apply]
  cases h : P.route r.1 with
  | none => simp [plane,h]
  | some th => simp

def bank (t : T) (H : Finset (Ord σ)) : Matrix (↥H) (J × J) K :=
  .of fun i j => jet (P.z t) i.val (P.front j)

def OrderBound (H : Finset (Ord σ)) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∀ u ≤ h, u ∈ H

omit [Fintype T] in
theorem sheet_mem (N : Gates K I T D V B)
    {H : Finset (Ord σ)} (hp : P.OrderBound H) (t : T)
    (r : Right I D B J A O C) :
    (P.sheet N t).row r ∈ rows (spanOne N t ⊗ₖ P.bank t H) := by
  change (fun x => P.sheet N t r x) ∈ _
  simp only [sheet,plane,of_apply]
  cases eh : P.route r.1 with
  | none => simp only [Option.map_none,reduceCtorEq,ite_false];exact Submodule.zero_mem _
  | some th =>
    obtain ⟨t',h⟩ := th
    by_cases he : t' = t
    · subst t'
      simp only [Option.map_some,ite_true]
      by_cases ht : r.2.2.1 = P.dst ∘ r.2.1
      · simp only [ite_eq_left ht]
        exact P.run_mem N t h r.2.2.1 r.2.1 r.2.2.2.1 r.2.2.2.2 (spanOne N t) (P.bank t H)
          (fun v i => (r.2.1 i,v i)) (fun v x => piKronecker_apply _ _ _)
          (fun u hu => row_mem (P.bank t H) ⟨u,hp _ _ _ eh u hu⟩)
      · simp only [ite_eq_right ht]
        exact Submodule.zero_mem _
    · simp only [Option.map_some,Option.some.injEq,ite_eq_right he]
      exact Submodule.zero_mem _

variable [Fintype D] [Fintype B] [Fintype J] [Finite A] [Finite O] [Finite C]

theorem rank_all {N : Gates K I T D V B} {S : Finset (Ord σ)}
    (hs : ∀ j, (P.front j).support ⊆ S)
    {r : I → ℝ} (hr : ∀ i, LowRank (r i) (whole N i)) :
    LowRank ((∏ i, r i)*S.card) (P.plane N) := by
  have h := rank_of_rows (P.plane_mem N hs)
  rw [rank_kronecker] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (LowRank.piKronecker hr)
    (by exact_mod_cast (rank_le_card_height (stock P.front S)).trans_eq (Fintype.card_coe _))
    (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (LowRank.piKronecker hr))

omit [Fintype T] in
theorem rank_one {N : Gates K I T D V B} {H : Finset (Ord σ)}
    (h : P.OrderBound H) {t : T} {r : I → ℝ} (hr : ∀ i, LowRank (r i) (N t i)) :
    LowRank ((∏ i, r i)*H.card) (P.sheet N t) := by
  have hc := rank_of_rows (P.sheet_mem N h t)
  rw [rank_kronecker] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (LowRank.piKronecker hr)
    (by exact_mod_cast (rank_le_card_height (P.bank t H)).trans_eq (Fintype.card_coe _))
    (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (LowRank.piKronecker hr))

theorem rank_each {N : Gates K I T D V B} {H : Finset (Ord σ)}
    (h : P.OrderBound H) {r : I → ℝ} (hr : ∀ t i, LowRank (r i) (N t i)) :
    LowRank ((Fintype.card T:ℝ)*((∏ i, r i)*H.card)) (P.plane N) := by
  rw [plane_split]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    LowRank.sum (fun t => P.rank_one h (hr t))

end Board
end Singmaster.Cuts
end

end Src263
