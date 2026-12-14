import Mathlib.Data.Finset.Image
import Mathlib.Basic.Denumerable

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta

universe u v

inductive Tag
  | atom (n : ℕ)
  | join (a b : Tag)

namespace Tag



def modulus : ℕ := 2^89-1

def block (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  Nat.casesOn n f (fun _ => f)

def combine (x y : ℕ) : ℕ :=
  block x (block y (fun x y => (((x+y+179147)*(x+y+179147)+x) % modulus))) x y

def key : Tag → ℕ
  | atom n => n
  | join a b => combine a.key b.key

 

end Tag

 
structure Fam (C : Type u) where
  tag : Tag
  ty : C → Type
  nonempty : ∀ c, Nonempty (ty c)

namespace Fam
variable {C : Type u}

instance : CoeFun (Fam C) (fun _ => C → Type) := ⟨ty⟩

def key (A : Fam C) : ℕ := A.tag.key

def prop : Fam C := ⟨Tag.atom 103059405164568005425988794, fun _ => Prop, fun _ => ⟨True⟩⟩

def arr (A B : Fam C) : Fam C :=
  ⟨.join (Tag.atom 270426674391238669078574025) (.join A.tag B.tag),
    fun c => A c → B c, fun c => (B.nonempty c).map (fun b _ => b)⟩

end Fam


 


structure ManySortedModel (C : Type u) where
  ty : Fam C → Type
  fn (A : Fam C) (t : Tag) : (∀ c, A c) → ty A
  app : {A B : Fam C} → ty (Fam.arr (A) (B)) → ty A → ty B
  truth : ty .prop → Prop

namespace ManySortedModel

variable {C : Type u} {A B : Fam C}

instance (M : ManySortedModel C) : CoeFun (M.ty (Fam.arr (A) (B))) (fun _ => M.ty A → M.ty B) :=
  ⟨M.app⟩
instance (M : ManySortedModel C) : CoeSort (M.ty .prop) Prop := ⟨M.truth⟩

 
def std (c : C) : ManySortedModel C where
  ty X := X c
  fn _ _ f := f c
  app g x := g x
  truth p := p

def env (M : ManySortedModel C) : List (Fam C) → Type
  | [] => Unit
  | X :: Δ => M.ty X × M.env Δ

 
def Internal (M : ManySortedModel C) (p : M.ty A → Prop) : Prop :=
  ∃ q : M.ty (Fam.arr (A) (.prop)), ∀ x, (q x) ↔ p x

 
class Saturated (M : ManySortedModel C) : Prop where
  prefixes : ∀ {A : Fam C} (q : ℕ → M.ty (Fam.arr (A) (.prop))),
    (∀ n : ℕ, ∃ x, ∀ i < n, q i x) → ∃ x, ∀ i, q i x

theorem saturate (M : ManySortedModel C) [M.Saturated] {ι : Type v} [Countable ι]
    (p : ι → M.ty A → Prop) (hp : ∀ i, M.Internal (p i))
    (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, p i x) :
    ∃ x, ∀ i, p i x := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h0 =>
    obtain ⟨x, _⟩ := h ∅
    exact ⟨x, fun i => isEmptyElim i⟩
  | inr h1 =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let q := fun i => (hp (f i)).choose
    have eqn (i x) : (q i x) ↔ p (f i) x := (hp (f i)).choose_spec x
    have hfin (n : ℕ) : ∃ x, ∀ i < n, q i x := by
      obtain ⟨x, hx⟩ := h ((Finset.range n).image f)
      exact ⟨x, fun i hi => (eqn i x).2
        (hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))⟩
    obtain ⟨x, hx⟩ := Saturated.prefixes q hfin
    refine ⟨x, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := hf i
    exact (eqn j x).1 (hx j)

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
