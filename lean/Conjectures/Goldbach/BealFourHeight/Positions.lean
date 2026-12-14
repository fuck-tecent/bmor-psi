import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Goldbach.BealFourHeight.Parameters
/-
Adapted from OpenAI/math (Apache License 2.0, https://github.com/openai/math).
Regrouped for version 4.36.0, with explicit instances and arithmetic proofs.
-/
-- Effective/Fold/IdentityTransport.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def IdTrip (P : PacketSys M) (ℓ : ℕ) (x y : ι → M) (h e : ℝ) : Prop :=
  ∃ R, Good P x y R h e ∧ ∀ [DecidableEq ι], red ℓ R = 1

namespace IdTrip

variable {P : PacketSys M} {ℓ : ℕ} {x y z : ι → M} {h e h' e' : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : Good P x y R h e) (red_eq : red ℓ R = 1) : IdTrip P ℓ x y h e := by
  refine ⟨R, good, ?_⟩
  intro d'
  obtain rfl : d = d' := Subsingleton.elim _ _
  exact red_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mono (t : IdTrip P ℓ x y h e) (hh : h ≤ h') (he : e ≤ e') :
    IdTrip P ℓ x y h' e' := by
  obtain ⟨R, ht, hr⟩ := t
  exact ⟨R, ht.mono hh he, hr⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trans (t : IdTrip P ℓ x y h e) (u : IdTrip P ℓ y z h' e') :
    IdTrip P ℓ x z (h + h') (e + e') := by
  obtain ⟨R, ht, hr⟩ := t
  obtain ⟨S, hu, hs⟩ := u
  refine ⟨S * R, ht.trans hu, ?_⟩
  intro _
  rw [red_mul, hs, hr, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem reindex (t : IdTrip P ℓ x y h e) (f : κ ≃ ι) :
    IdTrip P ℓ (x ∘ f) (y ∘ f) h e := by
  classical
  obtain ⟨R, ht, hr⟩ := t
  apply mk (ht.reindex f f)
  change (red ℓ R).submatrix f f = _
  rw [hr, Matrix.submatrix_one_equiv]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem batch {x y : ι × κ → M}
    (t : ∀ i, IdTrip P ℓ (fun k => x (i, k)) (fun k => y (i, k)) h e) :
    IdTrip P ℓ x y h e := by
  classical
  choose R ht hr using t
  have u : IdTrip P ℓ (x ∘ Prod.swap) (y ∘ Prod.swap) h e := by
    refine mk (Good.blockDiagonal ht) ?_
    rw [red_blockDiagonal, show (fun i => red ℓ (R i)) = 1 from funext fun i => hr i,
      Matrix.blockDiagonal_one]
  exact u.reindex (.prodComm _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem of_close (P : PacketSys M) (ℓ : ℕ)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdTrip P ℓ x y 0 e := by
  classical
  exact mk (Good.one P close) (red_one ℓ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem refl (P : PacketSys M) (ℓ : ℕ) (x : ι → M) :
    IdTrip P ℓ x x 0 0 :=
  of_close P ℓ (by simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem rematch (f : M → M) (m : Match x y e')
    (t : IdTrip P ℓ y (f ∘ y) h e) :
    IdTrip P ℓ x (f ∘ x) h (e + 2 * e') := by
  obtain ⟨π, hπ⟩ := m
  have back : IdTrip P ℓ ((f ∘ y) ∘ π) (f ∘ x) 0 e' := by
    apply of_close
    refine le_trans (Nat.cast_le.mpr ?_) hπ
    exact Nat.card_le_card_of_injective _
      (Subtype.impEmbedding _ _ (fun _ he he' => he (congrArg f he'.symm))).injective
  have there : IdTrip P ℓ x (y ∘ π) 0 e' := of_close P ℓ hπ
  rw [two_mul, ← add_assoc, add_comm e e']
  simpa only [zero_add, add_zero] using (there.trans (t.reindex π)).trans back

end IdTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- Effective/Fold/Padding.lean
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure Pad (p : Params) (P : PacketSys (G p.s ℤ)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : G p.s ℤ} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : G p.s ℤ} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → reduceHom p.s ℓ x = reduceHom p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (b : Pad p P L) : Fintype b.I := b.finite
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
instance (b : Pad p P L) : Nonempty b.I := b.nonempty

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- Effective/Fold/CongruentTransport.lean
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I ι κ : Type} [Fintype ι] [Fintype κ] {m : I → ℕ} {P : PacketSys G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def FamilyTrip [Mul G] (P : PacketSys G) (m : I → ℕ) (x y : Option I → ι → G)
    (h : Option I → ℝ) (l : ℝ) : Prop :=
  ∃ R : Option I → Matrix ι ι ℤ, (∀ i, Good P (x i) (y i) (R i) (h i) l) ∧
    ∀ i, red (m i) (R (some i)) = red (m i) (R none)

namespace FamilyTrip

variable {x y z : Option I → ι → G} {h k : Option I → ℝ} {l l' : ℝ}

section

variable [Mul G]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mono (t : FamilyTrip P m x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FamilyTrip P m x y k l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => (g i).mono (hh i) hl, c⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trans (t : FamilyTrip P m x y h l) (u : FamilyTrip P m y z k l') :
    FamilyTrip P m x z (h + k) (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => (g i).trans (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem reindex (t : FamilyTrip P m x y h l) (e f : κ ≃ ι) :
    FamilyTrip P m (fun i => x i ∘ e) (fun i => y i ∘ f) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem batch_right {x y : Option I → ι × κ → G}
    (t : ∀ k : κ, FamilyTrip P m (fun i j => x i (j, k)) (fun i j => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem batch {x y : Option I → ι × κ → G}
    (t : ∀ j : ι, FamilyTrip P m (fun i k => x i (j, k)) (fun i k => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  have u : FamilyTrip P m (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) h l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem of_trip {x y : ι → G} {h : ℝ} (t : Trip P x y h l) :
    FamilyTrip P m (fun _ => x) (fun _ => y) (fun _ => h) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun _ => g, fun _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem of_match (P : PacketSys G) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Option I → A → G) :
    FamilyTrip P m (fun i => f i ∘ x) (fun i => f i ∘ y) 0 l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : FamilyTrip P m (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) 0 l := by
    refine ⟨fun _ => 1, fun i => Good.one P ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    apply Nat.card_mono (s := {j | f i (x j) ≠ f i (y (e j))}) (t := {j | x j ≠ y (e j)}) (Set.toFinite _)
    intro j hj h
    exact hj (congrArg (f i) h)
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem leftTranslate [Semigroup G] (t : FamilyTrip P m x y h l) (a : Option I → G) :
    FamilyTrip P m (fun i j => a i * x i j) (fun i j => a i * y i j) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end FamilyTrip
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- Effective/Fold/FoldableTransport.lean
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {G I B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {P : PacketSys G} {m : I → ℕ} {f : Option I → G → B → G}
  {x y z : ι → G} {h k : Option I → ℝ} {l l' : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def encode [Mul G] (f : Option I → G → B → G) (u : G) (x : ι → G) :
    Option I → ι × B → G :=
  fun i jb => f i (u * x jb.1) jb.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
structure FoldRide [Mul G] (P : PacketSys G) (m : I → ℕ)
    (f : Option I → G → B → G) (x y : ι → G) (h : Option I → ℝ) (l : ℝ) : Prop where
  plain : Ride P x y (h none) l
  forward (u : G) : FamilyTrip P m (encode f u x) (encode f u y) h l
  backward (u : G) : FamilyTrip P m (encode f u y) (encode f u x) h l

namespace FoldRide

section

variable [Mul G]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem mono (t : FoldRide P m f x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FoldRide P m f x y k l' :=
  ⟨t.plain.mono (hh none) hl,
   fun u => (t.forward u).mono hh hl, fun u => (t.backward u).mono hh hl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem symm (t : FoldRide P m f x y h l) : FoldRide P m f y x h l :=
  ⟨t.plain.symm, t.backward, t.forward⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem trans (s : FoldRide P m f x y h l) (t : FoldRide P m f y z k l') :
    FoldRide P m f x z (h + k) (l + l') := by
  refine ⟨s.plain.trans t.plain, fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm h, add_comm l]
  exact (t.backward u).trans (s.backward u)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem reindex (t : FoldRide P m f x y h l) (e d : κ ≃ ι) :
    FoldRide P m f (x ∘ e) (y ∘ d) h l :=
  ⟨t.plain.reindex₂ e d,
    fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma batch_encoded {x y : ι × κ → G} {u : G}
    (t : ∀ j : ι, FamilyTrip P m
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) h l) :
    FamilyTrip P m (encode f u x) (encode f u y) h l := by
  let e := Equiv.prodAssoc ι κ B
  have v : FamilyTrip P m
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) h l :=
    FamilyTrip.batch t
  exact v.reindex e e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem batch {x y : ι × κ → G}
    (t : ∀ j : ι, FoldRide P m f (fun k => x (j, k)) (fun k => y (j, k)) h l) :
    FoldRide P m f x y h l :=
  ⟨Ride.batch fun j => (t j).plain,
   fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem of_match (hm : Match x y l) : FoldRide P m f x y 0 l :=
  ⟨Ride.of_match P hm,
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm
     (fun i g => f i (u * g) b),
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm.symm
     (fun i g => f i (u * g) b)⟩

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem leftTranslate [Semigroup G] (t : FoldRide P m f x y h l) (a : G) :
    FoldRide P m f (fun j => a * x j) (fun j => a * y j) h l := by
  refine ⟨t.plain.leftTranslate a, fun u => ?_, fun u => ?_⟩
  · unfold encode
    simp only [← mul_assoc]
    exact t.forward (u * a)
  · unfold encode
    simp only [← mul_assoc]
    exact t.backward (u * a)

end FoldRide
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- Effective/Fold/ExpansionBounds.lean
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def CanMove (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : G p.s ℤ) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def CanExpand (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
          (labelCost (p.q * B * exp A) (p.q * p.X^610))
          (2 * exp (-A / (64 * p.s))) D

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- Effective/Fold/SmallMasks.lean
section
section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.mono (hx : Tiny V x) (h : V ≤ W) : Tiny W x :=
  fun i j => (hx i j).trans (Real.exp_le_exp.mpr h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.mul (hx : Tiny V x) (hy : Tiny W y) : Tiny (s + V + W) (x * y) := by
  change BoxAux.Bound (Unitriangular.map (Int.castRingHom ℝ) (x * y)).toMatrix (s + V + W)
  rw [map_mul, Unitriangular.toMatrix_mul]
  apply BoxAux.Bound.mul hx hy

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.elem (r : Root s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (r.elem z) := by
  apply Tiny.of_entry hW
  intro q
  rw [Root.entry_elem]
  split
  · exact h
  · simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos W).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.simple (i : Fin s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (simple i z) :=
  Tiny.elem _ hW h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.central [NeZero s] {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (central s z) :=
  Tiny.elem _ hW h

end OAI.NumberTheory.ABC.Effective.Fold

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma modulus_small (ℓ : p.primes) :
    ((ℓ.val ^ p.s : ℕ) : ℝ) ≤ exp (p.X ^ 2) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (p.H ^ 100) ^ p.s := pow_le_pow_left₀ (by positivity) (p.prime_hi ℓ) _
    _ ≤ exp (p.X ^ 2) := by
      rw [← log_le_iff_le_exp (by have := p.H_pos; positivity),
        log_pow, log_pow, ← mul_assoc, mul_comm _ (↑(100 : ℕ) : ℝ), sq p.X]
      have : (↑(100 : ℕ) : ℝ) * p.s ≤ p.X := by
        calc
          _ ≤ (p.s : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (Nat.cast_nonneg _)
          _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s (by decide)).trans p.s_pow
          _ ≤ p.X := p.k_le_X
      exact mul_le_mul_of_nonneg_left p.log_H (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right this p.X_pos.le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma tiny_box {A : ℝ} (hA : A ≤ (p.s : ℝ) ^ 220) (x : Box p.s A) : Tiny p.X x.val := by
  apply Tiny.of_entry p.X_pos.le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ r.step * (p.s : ℝ) ^ 220 := by gcongr
    _ ≤ (p.s : ℝ) ^ 221 := by rw [pow_succ' _ 220]; gcongr; exact r.step_le
    _ ≤ p.X := (pow_le_pow_right₀ p.one_le_s (by decide)).trans (p.s_pow.trans p.k_le_X)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma small_mod (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod ℓ _

end OAI.NumberTheory.ABC.Effective.Params
end
end

-- Effective/Fold/Encoding.lean
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def FitsLabel (x : p.Label → G p.s ℤ) : Prop :=
  ∀ ℓ : p.primes, Tiny (p.X ^ 10) (x (some ℓ)) ∧
    reduceHom p.s ℓ (x (some ℓ)) = reduceHom p.s ℓ (x none)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def rep (x : G p.s ℤ) : p.Label → G p.s ℤ
  | none => x
  | some ℓ => reduce ℓ x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma fits_rep (x : G p.s ℤ) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono (pow_le_pow_right₀ p.one_le_X (by decide)),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def enc (i : p.Label) (x : G p.s ℤ) (j : b.I) : G p.s ℤ :=
  b.mask j * rep x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def routing : Routing (G p.s ℤ) (p.Label → ℝ) where
  ride := FoldRide P Subtype.val b.enc
  mono := FoldRide.mono
  symm := FoldRide.symm
  trans := FoldRide.trans
  reindex := FoldRide.reindex
  of_match := FoldRide.of_match
  batch := FoldRide.batch
  leftTranslate _ := FoldRide.leftTranslate

variable {x y : p.Label → G p.s ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x none = y none) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) := by
  classical
  choose R good rid using fun ℓ =>
    b.repair ℓ (hx ℓ).1 (hy ℓ).1 (by rw [(hx ℓ).2, (hy ℓ).2, h])
  refine ⟨fun i => i.elim 1 R, ?_, fun ℓ => (rid ℓ).trans (red_one ℓ.val).symm⟩
  rintro (_ | ℓ)
  · apply Good.one
    have := p.X_pos
    simp [h]
    positivity
  · exact good ℓ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

-- Effective/Fold/IntegralWord.lean
section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open OAI.LinearAlgebra
open BoxAux

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
def alphabet (s ℓ : ℕ) (W : ℝ) : Set (G s ℤ) :=
  {g | ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp W ∧ (ℓ : ℤ) ∣ t ∧ g = simple i t}

variable {s ℓ : ℕ} {W : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma elem_signed [NeZero s] (r : Root s) (d : ℤ) :
    r.elem d ∈ letters s d.natAbs ^ (8 ^ s : ℕ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Root.elem_zero]
    exact Set.one_mem_pow (one_letters ..)
  have h := elem_cost (Int.natAbs_pos.mpr hd) s r r.step_le d.natAbs
    (Nat.le_self_pow r.step_pos.ne' _)
  rw [Int.natCast_natAbs] at h
  rcases abs_choice d with he | he
  · rwa [he] at h
  · rw [he, Root.elem_neg] at h
    simpa only [inv_inv] using inv_letters_pow h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma scale_elem (c : ℤ) (r : Root s) (t : ℤ) :
    Unitriangular.scale c (r.elem t) = r.elem (c ^ r.step * t) := by
  apply entry_ext
  intro w
  change c ^ w.step * Decoder.entry (r.elem t) w = _
  rw [Root.entry_elem, Root.entry_elem]
  split
  · subst w; rfl
  · exact mul_zero _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma elem_dvd [NeZero s] (r : Root s) {z : ℤ}
    (hz : |(z : ℝ)| ≤ exp W) (hd : (ℓ : ℤ) ^ r.step ∣ z) :
    r.elem z ∈ alphabet s ℓ W ^ (8 ^ s : ℕ) := by
  obtain ⟨d, rfl⟩ := hd
  have h : Unitriangular.scale (ℓ : ℤ) '' letters s d.natAbs ⊆ alphabet s ℓ W := by
    rintro _ ⟨_, ⟨i, t, ht, rfl⟩, rfl⟩
    refine ⟨i, ℓ * t, le_trans ?_ hz, dvd_mul_right .., ?_⟩
    · simp only [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le,
        Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_self_pow r.step_pos.ne' _) ht
    · simp [simple, scale_elem]
  apply Set.pow_subset_pow_left h
  rw [← scale_elem, ← Set.image_pow]
  exact Set.mem_image_of_mem _ (elem_signed ..)

variable {x : G s ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma word_of_dvd [NeZero s] (hx : Tiny W x)
    (hd : ∀ r : Root s, (ℓ : ℤ) ^ r.step ∣ Decoder.entry x r) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  have ho : 1 ∈ alphabet s ℓ W :=
    ⟨0, 0, by simpa using (Real.exp_pos W).le, dvd_zero _, (simple_zero _).symm⟩
  rw [wordLength, mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow ho) (Box.root_card_aux s)
  exact mem_pow_card_root _ x (fun r => elem_dvd r (hx _ _) (hd r))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.word [NeZero s] (hx : Tiny W x) (h : reduceHom s ℓ x = 1) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  refine word_of_dvd hx fun r => dvd_trans (pow_dvd_pow _ r.step_le) ?_
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Decoder.entry (reduceHom s ℓ x) r = _
  rw [h, entry_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private lemma inv_word (hW : 0 ≤ W) {n : ℕ} (hx : x ∈ alphabet s ℓ W ^ n) :
    Tiny (n * (s + W)) x⁻¹ := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    rw [hx, inv_one, Nat.cast_zero, zero_mul]
    exact Tiny.of_entry le_rfl (by simp)
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z, hz, _, ⟨i, t, ht, _, rfl⟩, rfl⟩ := hx
    rw [mul_inv_rev, ← simple_neg, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (Tiny.simple i hW (by rwa [Int.cast_neg, abs_neg])).mul (ih hz)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma Tiny.inv [NeZero s] (hx : Tiny W x) (hW : 0 ≤ W) :
    Tiny (wordLength s * (s + W)) x⁻¹ :=
  inv_word hW (word_of_dvd (ℓ := 1) hx (by simp))

end OAI.NumberTheory.ABC.Effective.Fold
end
end

-- Effective/Fold/HermiteBridge.lean
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder
open Hermite Matrix

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem correct {M ι : Type} [Mul M] [Fintype ι] [DecidableEq ι]
    {P : PacketSys M} {x y : ι → M} {R : Matrix ι ι ℤ} {h l : ℝ}
    (g : Good P x y R h l) (ℓ : ℕ) [Fact ℓ.Prime]
    (unit : IsUnit (red ℓ R))
    (off : ∀ i j, y i ≠ y j → red ℓ R i j = 0) :
    IdTrip P ℓ x y (h + Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) l := by
  classical
  obtain ⟨A, inv⟩ : ∃ A, A * red ℓ R = 1 := unit.exists_left_inv

  let B : Matrix ι ι ℤ := .of fun i j => if y i = y j then ↑(A i j).val else 0
  have cancel : red ℓ B * red ℓ R = 1 := by
    ext i j
    by_cases same : y i = y j
    · rw [← inv, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases eq : y i = y k
      · simp [red, B, eq]
      · rw [off k j (fun e => eq (same.trans e.symm)), mul_zero, mul_zero]
    · rw [one_apply_ne (ne_of_apply_ne _ same), Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases eq : y i = y k
      · rw [off k j (fun e => same (eq.trans e)), mul_zero]
      · simp [red, B, eq]

  have corr : Good P y y B (Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) 0 := by
    apply Good.mk'
    · have d := congrArg det cancel
      rw [det_mul, det_one] at d
      have map : (red ℓ B).det = (Int.castRingHom (ZMod ℓ)) B.det :=
        ((Int.castRingHom (ZMod ℓ)).map_det B).symm
      intro z
      rw [map, z, map_zero, zero_mul] at d
      exact zero_ne_one d
    · intro i
      rw [Real.exp_log (by positivity)]
      have small (j) : |(B i j : ℝ)| ≤ ℓ := by
        simp only [B, of_apply]
        split
        · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
          exact_mod_cast (A i j).val_lt.le
        · simp
      refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      exact le_add_of_nonneg_left zero_le_one
    · apply Filter.Eventually.of_forall
      intro p _ a
      have z : discrepancy ((P p).F ∘ (a * y ·)) ((P p).F ∘ (a * y ·)) (red p B) = 0 := by
        ext ⟨i, v⟩ ⟨j, b⟩
        rw [discrepancy_apply, Matrix.zero_apply]
        by_cases same : y i = y j
        · simp [same]
        · simp [red, B, same]
      unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank
      rw [z]
      simp
  exact IdTrip.mk (by simpa only [add_zero] using g.trans corr)
    (show red ℓ (B * R) = 1 by rw [red_mul, cancel])

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem hermite_idTrip {s q m ν : ℕ} {a σ : ℝ}
    (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ)) (str : P.Strong a q)
    (i : Fin s) (g : G s ℤ) (t : ℤ) (ℓ : ℕ) (hl : ℓ.Prime) (hm : m ≤ ℓ) (ht : (ℓ : ℤ) ∣ t) :
    IdTrip P ℓ
      (fun j : Hermite.Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val))
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|) + Real.log (1 + (ℓ : ℝ) * m * ν))
      (10 * (s : ℝ)^3 * σ / a) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have map : red ℓ (matrix (m := m) (ν := ν) t) = matrix 0 := by
    have z : (Int.castRingHom (ZMod ℓ)) t = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ht
    rw [red, matrix_map, z]
  rw [show (ℓ : ℝ) * m * ν = ℓ * (Fintype.card (Hermite.Slot m ν) : ℝ) by simp [Hermite.Slot, mul_assoc]]
  refine correct (fit.good P str i g t) ℓ ?_ ?_
  · rw [map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    refine Hermite.det_ne_zero ?_ _
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (k.isLt.trans_le hm)] at hv
    exact Fin.ext hv
  · intro j k ne
    rw [map]
    apply fundamental_off
    intro eq
    exact ne (by rw [eq])

end OAI.NumberTheory.ABC.Effective.Fold
end
end
end
