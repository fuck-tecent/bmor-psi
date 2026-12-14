import Conjectures.Erdos.Ms19VojtaProductCount.TransportParameters
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Transport Families

section

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {ι κ : Type} [Fintype ι] [Fintype κ] {C : Setup P}

def CongruentTransport (C : Setup P) (x y : Label P → ι → Mask P) (l : ℝ) : Prop :=
  ∃ R : Label P → Matrix ι ι ℤ, (∀ i, BoundedTransport C i (x i) (y i) (R i) l) ∧
    ∀ i, red (C.modulus i) (R i) = red (C.modulus i) (R P.star)

namespace CongruentTransport

variable {x y z : Label P → ι → Mask P} {l l' : ℝ}

theorem mk {R₀ : Matrix ι ι ℤ}
    (target : BoundedTransport C P.star (x P.star) (y P.star) R₀ l)
    (helper : ∀ i, i ≠ P.star → ∃ R, BoundedTransport C i (x i) (y i) R l ∧
      red (C.modulus i) R = red (C.modulus i) R₀) :
    CongruentTransport C x y l := by
  choose R h c using helper
  refine ⟨fun i => if hi : i = P.star then R₀ else R i hi, fun i => ?_, fun i => ?_⟩
  all_goals dsimp only
  · split
    · subst i; exact target
    · exact h i _
  · by_cases hi : i = P.star
    · subst i; rfl
    · rw [dite_eq_right hi, dite_eq_left rfl, c]

theorem mono (t : CongruentTransport C x y l) (hl : l ≤ l') :
    CongruentTransport C x y l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => transport_mono (g i) hl, c⟩

theorem trans (t : CongruentTransport C x y l) (u : CongruentTransport C y z l') :
    CongruentTransport C x z (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => transport_trans (g i) (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

theorem reindex (t : CongruentTransport C x y l) (e f : κ ≃ ι) :
    CongruentTransport C (fun i => x i ∘ e) (fun i => y i ∘ f) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

theorem batch_right {x y : Label P → ι × κ → Mask P}
    (t : ∀ k : κ, CongruentTransport C (fun i j => x i (j, k)) (fun i j => y i (j, k)) l) :
    CongruentTransport C x y l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

theorem batch {x y : Label P → ι × κ → Mask P}
    (t : ∀ j : ι, CongruentTransport C (fun i k => x i (j, k)) (fun i k => y i (j, k)) l) :
    CongruentTransport C x y l := by
  have u : CongruentTransport C (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

theorem of_trip {x y : ι → Mask P} {h : ℝ}
    (t : Trip C.W x y h l) (hh : ∀ i, h ≤ l * C.rate i) :
    CongruentTransport C (fun _ => x) (fun _ => y) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun i => g.mono (hh i) le_rfl, fun _ => rfl⟩

theorem of_match (C : Setup P) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Label P → A → Mask P) :
    CongruentTransport C (fun i => f i ∘ x) (fun i => f i ∘ y) l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : CongruentTransport C (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) l := by
    refine ⟨fun _ => 1, fun i => transport_one ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    refine Nat.card_le_card_of_injective (fun j => ⟨j.1, fun h => j.2 (congrArg (f i) h)⟩) ?_
    intro _ _ h
    have eq := congrArg Subtype.val h
    exact Subtype.ext eq
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

theorem leftTranslate (t : CongruentTransport C x y l) (a : Label P → Mask P) :
    CongruentTransport C (fun i j => a i * x i j) (fun i j => a i * y i j) l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end CongruentTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end
end

-- Foldable Transport

section

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder

variable {P : ProbeParameters} {B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {C : Setup P} {f : Label P → Mask P → B → Mask P}
  {x y z : ι → Mask P} {l l' : ℝ}

def encode (f : Label P → Mask P → B → Mask P) (u : Mask P) (x : ι → Mask P) :
    Label P → ι × B → Mask P :=
  fun i jb => f i (u * x jb.1) jb.2

structure FoldableTransport (C : Setup P)
    (f : Label P → Mask P → B → Mask P) (x y : ι → Mask P) (l : ℝ) : Prop where
  forward (u : Mask P) : CongruentTransport C (encode f u x) (encode f u y) l
  backward (u : Mask P) : CongruentTransport C (encode f u y) (encode f u x) l

namespace FoldableTransport

theorem mono (t : FoldableTransport C f x y l) (hl : l ≤ l') :
    FoldableTransport C f x y l' :=
  ⟨fun u => (t.forward u).mono hl, fun u => (t.backward u).mono hl⟩

theorem symm (t : FoldableTransport C f x y l) : FoldableTransport C f y x l :=
  ⟨t.backward, t.forward⟩

theorem trans (s : FoldableTransport C f x y l) (t : FoldableTransport C f y z l') :
    FoldableTransport C f x z (l + l') := by
  refine ⟨fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldableTransport C f x y l) (e d : κ ≃ ι) :
    FoldableTransport C f (x ∘ e) (y ∘ d) l :=
  ⟨fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

private lemma batch_encoded {x y : ι × κ → Mask P} {u : Mask P}
    (t : ∀ j : ι, CongruentTransport C
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) l) :
    CongruentTransport C (encode f u x) (encode f u y) l := by
  let e := Equiv.prodAssoc ι κ B
  have v : CongruentTransport C
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) l :=
    CongruentTransport.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → Mask P}
    (t : ∀ j : ι, FoldableTransport C f (fun k => x (j, k)) (fun k => y (j, k)) l) :
    FoldableTransport C f x y l :=
  ⟨fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

theorem of_match (hm : Match x y l) : FoldableTransport C f x y l :=
  ⟨fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm
     (fun i g => f i (u * g) b),
   fun u => CongruentTransport.batch_right fun b => CongruentTransport.of_match C hm.symm
     (fun i g => f i (u * g) b)⟩

theorem leftTranslate (t : FoldableTransport C f x y l) (a : Mask P) :
    FoldableTransport C f (fun j => a * x j) (fun j => a * y j) l := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

theorem refl : FoldableTransport C f x x 0 :=
  of_match ⟨.refl _, by simp⟩

theorem batch_right {x y : ι × κ → Mask P}
    (t : ∀ k : κ, FoldableTransport C f (fun j => x (j, k)) (fun j => y (j, k)) l) :
    FoldableTransport C f x y l := by
  have u : FoldableTransport C f (x ∘ Prod.swap) (y ∘ Prod.swap) l := batch t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

theorem replicate (t : FoldableTransport C f x y l)
    {p : κ → ι} (hp : EvenFibers p) :
    FoldableTransport C f (x ∘ p) (y ∘ p) l := by
  obtain ⟨e, he⟩ := hp.exists_prod
  have u : FoldableTransport C f
      (x ∘ (Prod.fst : ι × Fin (Fintype.card κ / Fintype.card ι) → ι)) (y ∘ Prod.fst) l :=
    batch_right fun _ => t
  simpa only [Function.comp_def, he] using u.reindex e e

theorem align {p q : κ → ι} (hp : EvenFibers p) (hq : EvenFibers q) :
    FoldableTransport C f (x ∘ p) (x ∘ q) 0 := by
  obtain ⟨e, he⟩ := hp.exists_perm hq
  exact of_match ⟨e, by simp [he]⟩

end FoldableTransport
end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

end
end
end
