import Mathlib
import Conjectures.Goldbach.BealValuationHeight.Rational

/-
Adapted for v4.36.0 from OpenAI/math at
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Copyright OpenAI. Apache License 2.0, see LICENSE in that work.
Source module names are retained below. Imports have been regrouped,
with explicit instances, updated lemmas and proofs.
-/

-- OAI.NumberTheory.ABC.Effective.Fold.Network
section
section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1200000 in
structure Network (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  minus : D → Box p.s start
  plus : D → Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

noncomputable instance {p P y} (e : Network p P y) : Fintype e.D := e.fin
noncomputable instance {p P y} (e : Network p P y) : DecidableEq e.D := e.dec
instance {p P y} (e : Network p P y) : Nonempty e.D := e.nonempty

end

def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ),
    P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Price.Obstruction
section
section

namespace OAI.NumberTheory.ABC.ValuationEffective.Price
open ABC

def Obstruction : Prop :=
  ∀ (p : Params) {K : Type} [Field K] [NumberField K] (d : Cost.Data K p.σ p.Label),
    Controlled p d.toLooseProbeData →
    Real.log (Fintype.card d.D) ≤ p.H ^ 3 →
    (∀ ℓ : p.primes, ∀ j, Transport.red ℓ (d.R (some ℓ) j) = Transport.red ℓ (d.R none j)) →
    (∀ f : Fin p.σ.N → p.Label, (d.restrict f).Decodable) →
    False

end OAI.NumberTheory.ABC.ValuationEffective.Price
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
section
section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport

variable {M ι κ : Type} [Mul M] [Fintype ι] [Fintype κ]

def IdTrip (P : PacketSys M) (ℓ : ℕ) (x y : ι → M) (h e : ℝ) : Prop :=
  ∃ R, Good P x y R h e ∧ ∀ [DecidableEq ι], red ℓ R = 1

namespace IdTrip

variable {P : PacketSys M} {ℓ : ℕ} {x y z : ι → M} {h e h' e' : ℝ}

theorem mk [d : DecidableEq ι] {R : Matrix ι ι ℤ}
    (good : Good P x y R h e) (red_eq : red ℓ R = 1) : IdTrip P ℓ x y h e := by
  refine ⟨R, good, ?_⟩
  intro d'
  obtain rfl : d = d' := Subsingleton.elim _ _
  exact red_eq

theorem mono (t : IdTrip P ℓ x y h e) (hh : h ≤ h') (he : e ≤ e') :
    IdTrip P ℓ x y h' e' := by
  obtain ⟨R, ht, hr⟩ := t
  exact ⟨R, ht.mono hh he, hr⟩

theorem trans (t : IdTrip P ℓ x y h e) (u : IdTrip P ℓ y z h' e') :
    IdTrip P ℓ x z (h + h') (e + e') := by
  obtain ⟨R, ht, hr⟩ := t
  obtain ⟨S, hu, hs⟩ := u
  refine ⟨S * R, ht.trans hu, ?_⟩
  intro _
  rw [red_mul, hs, hr, one_mul]

theorem reindex (t : IdTrip P ℓ x y h e) (f : κ ≃ ι) :
    IdTrip P ℓ (x ∘ f) (y ∘ f) h e := by
  classical
  obtain ⟨R, ht, hr⟩ := t
  apply mk (ht.reindex f f)
  change (red ℓ R).submatrix f f = _
  rw [hr, Matrix.submatrix_one_equiv]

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

theorem of_close (P : PacketSys M) (ℓ : ℕ)
    (close : (Nat.card {i // x i ≠ y i} : ℝ) ≤ e * Fintype.card ι) :
    IdTrip P ℓ x y 0 e := by
  classical
  exact mk (Good.one P close) (red_one ℓ)

theorem refl (P : PacketSys M) (ℓ : ℕ) (x : ι → M) :
    IdTrip P ℓ x x 0 0 :=
  of_close P ℓ (by simp)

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
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.Padding
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

def reduceHom (s ℓ : ℕ) : G s ℤ →* G s (ZMod (ℓ^s)) :=
  Unitriangular.map (Int.castRingHom _)

def reduce {s : ℕ} (ℓ : ℕ) (x : G s ℤ) : G s ℤ :=
  G.ofEntry fun r => Decoder.entry x r % (ℓ^s : ℕ)

def Tiny {s : ℕ} (W : ℝ) (x : G s ℤ) : Prop :=
  ∀ i j, |(x i j : ℝ)| ≤ exp W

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

noncomputable instance {p P L} (b : Pad p P L) : Fintype b.I := b.finite
instance {p P L} (b : Pad p P L) : Nonempty b.I := b.nonempty

abbrev Pad.mask {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : G p.s ℤ :=
  (b.box i).val

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.CongruentTransport
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold
open ABC.Transport ABC.Decoder

variable {G I ι κ : Type} [Fintype ι] [Fintype κ] {m : I → ℕ} {P : PacketSys G}

def FamilyTrip [Mul G] (P : PacketSys G) (m : I → ℕ) (x y : Option I → ι → G)
    (h : Option I → ℝ) (l : ℝ) : Prop :=
  ∃ R : Option I → Matrix ι ι ℤ, (∀ i, Good P (x i) (y i) (R i) (h i) l) ∧
    ∀ i, red (m i) (R (some i)) = red (m i) (R none)

namespace FamilyTrip

variable {x y z : Option I → ι → G} {h k : Option I → ℝ} {l l' : ℝ}

section

variable [Mul G]

theorem mono (t : FamilyTrip P m x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FamilyTrip P m x y k l' := by
  obtain ⟨_, g, c⟩ := t
  exact ⟨_, fun i => (g i).mono (hh i) hl, c⟩

theorem trans (t : FamilyTrip P m x y h l) (u : FamilyTrip P m y z k l') :
    FamilyTrip P m x z (h + k) (l + l') := by
  obtain ⟨R, g, c⟩ := t
  obtain ⟨S, g', c'⟩ := u
  refine ⟨fun i => S i * R i, fun i => (g i).trans (g' i), fun i => ?_⟩
  rw [red_mul, red_mul, c i, c' i]

theorem reindex (t : FamilyTrip P m x y h l) (e f : κ ≃ ι) :
    FamilyTrip P m (fun i => x i ∘ e) (fun i => y i ∘ f) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨fun i => (R i).submatrix f e, fun i => (g i).reindex e f,
    fun i => congrArg (·.submatrix f e) (c i)⟩

theorem batch_right {x y : Option I → ι × κ → G}
    (t : ∀ k : κ, FamilyTrip P m (fun i j => x i (j, k)) (fun i j => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  classical
  choose R g c using t
  refine ⟨fun i => Matrix.blockDiagonal fun k => R k i,
    fun i => Good.blockDiagonal fun k => g k i, fun i => ?_⟩
  rw [red_blockDiagonal, red_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun k => c k i)

theorem batch {x y : Option I → ι × κ → G}
    (t : ∀ j : ι, FamilyTrip P m (fun i k => x i (j, k)) (fun i k => y i (j, k)) h l) :
    FamilyTrip P m x y h l := by
  have u : FamilyTrip P m (fun i => x i ∘ Prod.swap) (fun i => y i ∘ Prod.swap) h l :=
    batch_right t
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)

theorem of_trip {x y : ι → G} {h : ℝ} (t : Trip P x y h l) :
    FamilyTrip P m (fun _ => x) (fun _ => y) (fun _ => h) l := by
  obtain ⟨R, g⟩ := t
  exact ⟨fun _ => R, fun _ => g, fun _ => rfl⟩

theorem of_match (P : PacketSys G) {A : Type} {x y : ι → A}
    (hm : Match x y l) (f : Option I → A → G) :
    FamilyTrip P m (fun i => f i ∘ x) (fun i => f i ∘ y) 0 l := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : FamilyTrip P m (fun i => f i ∘ x) (fun i => (f i ∘ y) ∘ e) 0 l := by
    refine ⟨fun _ => 1, fun i => Good.one P ?_, fun _ => rfl⟩
    refine le_trans (Nat.cast_le.mpr ?_) he
    exact Nat.card_le_card_of_injective
      (fun j => ⟨j.val, fun h => j.property (congrArg (f i) h)⟩)
      (fun a b h => Subtype.ext (congrArg (fun z : {t // x t ≠ y (e t)} => z.val) h))
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm

end

theorem leftTranslate [Semigroup G] (t : FamilyTrip P m x y h l) (a : Option I → G) :
    FamilyTrip P m (fun i j => a i * x i j) (fun i j => a i * y i j) h l := by
  obtain ⟨R, g, c⟩ := t
  exact ⟨R, fun i => (g i).leftTranslate (a i), c⟩

end FamilyTrip
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.FoldableTransport
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold
open ABC.Transport ABC.Decoder

variable {G I B ι κ : Type} [Fintype ι] [Fintype κ] [Fintype B]
  {P : PacketSys G} {m : I → ℕ} {f : Option I → G → B → G}
  {x y z : ι → G} {h k : Option I → ℝ} {l l' : ℝ}

def encode [Mul G] (f : Option I → G → B → G) (u : G) (x : ι → G) :
    Option I → ι × B → G :=
  fun i jb => f i (u * x jb.1) jb.2

structure FoldRide [Mul G] (P : PacketSys G) (m : I → ℕ)
    (f : Option I → G → B → G) (x y : ι → G) (h : Option I → ℝ) (l : ℝ) : Prop where
  plain : Ride P x y (h none) l
  forward (u : G) : FamilyTrip P m (encode f u x) (encode f u y) h l
  backward (u : G) : FamilyTrip P m (encode f u y) (encode f u x) h l

namespace FoldRide

section

variable [Mul G]

theorem mono (t : FoldRide P m f x y h l) (hh : h ≤ k) (hl : l ≤ l') :
    FoldRide P m f x y k l' :=
  ⟨t.plain.mono (hh none) hl,
   fun u => (t.forward u).mono hh hl, fun u => (t.backward u).mono hh hl⟩

theorem symm (t : FoldRide P m f x y h l) : FoldRide P m f y x h l :=
  ⟨t.plain.symm, t.backward, t.forward⟩

theorem trans (s : FoldRide P m f x y h l) (t : FoldRide P m f y z k l') :
    FoldRide P m f x z (h + k) (l + l') := by
  refine ⟨s.plain.trans t.plain, fun u => (s.forward u).trans (t.forward u), fun u => ?_⟩
  rw [add_comm h, add_comm l]
  exact (t.backward u).trans (s.backward u)

theorem reindex (t : FoldRide P m f x y h l) (e d : κ ≃ ι) :
    FoldRide P m f (x ∘ e) (y ∘ d) h l :=
  ⟨t.plain.reindex₂ e d,
    fun u => (t.forward u).reindex (e.prodCongr (.refl B)) (d.prodCongr (.refl B)),
    fun u => (t.backward u).reindex (d.prodCongr (.refl B)) (e.prodCongr (.refl B))⟩

private lemma batch_encoded {x y : ι × κ → G} {u : G}
    (t : ∀ j : ι, FamilyTrip P m
      (encode f u fun k => x (j, k)) (encode f u fun k => y (j, k)) h l) :
    FamilyTrip P m (encode f u x) (encode f u y) h l := by
  let e := Equiv.prodAssoc ι κ B
  have v : FamilyTrip P m
      (fun i => encode f u x i ∘ e.symm) (fun i => encode f u y i ∘ e.symm) h l :=
    FamilyTrip.batch t
  exact v.reindex e e

theorem batch {x y : ι × κ → G}
    (t : ∀ j : ι, FoldRide P m f (fun k => x (j, k)) (fun k => y (j, k)) h l) :
    FoldRide P m f x y h l :=
  ⟨Ride.batch fun j => (t j).plain,
   fun u => batch_encoded fun j => (t j).forward u,
   fun u => batch_encoded fun j => (t j).backward u⟩

theorem of_match (hm : Match x y l) : FoldRide P m f x y 0 l :=
  ⟨Ride.of_match P hm,
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm
     (fun i g => f i (u * g) b),
   fun u => FamilyTrip.batch_right fun b => FamilyTrip.of_match P hm.symm
     (fun i g => f i (u * g) b)⟩

end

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
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.ExpansionBounds
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

def CanMove (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : G p.s ℤ) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

def CanExpand (R : Routing (G p.s ℤ) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (p.s : ℝ)^56 ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s B => g.val)
          (labelCost (p.q * B * exp A) (p.q * p.X^610))
          (2 * exp (-A / (64 * p.s))) D

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
section
section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

lemma Tiny.mono (hx : Tiny V x) (h : V ≤ W) : Tiny W x :=
  fun i j => (hx i j).trans (Real.exp_le_exp.mpr h)

lemma Tiny.mul (hx : Tiny V x) (hy : Tiny W y) : Tiny (s + V + W) (x * y) := by
  change BoxAux.Bound (Unitriangular.map (Int.castRingHom ℝ) (x * y)).toMatrix (s + V + W)
  rw [map_mul, Unitriangular.toMatrix_mul]
  apply BoxAux.Bound.mul hx hy

lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

lemma Tiny.elem (r : Root s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (r.elem z) := by
  apply Tiny.of_entry hW
  intro q
  rw [Root.entry_elem]
  split
  · exact h
  · simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos W).le

lemma Tiny.simple (i : Fin s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (simple i z) :=
  Tiny.elem _ hW h

lemma Tiny.central [NeZero s] {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (central s z) :=
  Tiny.elem _ hW h

end OAI.NumberTheory.ABC.ValuationEffective.Fold

namespace OAI.NumberTheory.ABC.ValuationEffective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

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

lemma tiny_box {A : ℝ} (hA : A ≤ (p.s : ℝ) ^ 220) (x : Box p.s A) : Tiny p.X x.val := by
  apply Tiny.of_entry p.X_pos.le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ r.step * (p.s : ℝ) ^ 220 := by gcongr
    _ ≤ (p.s : ℝ) ^ 221 := by rw [pow_succ' _ 220]; gcongr; exact r.step_le
    _ ≤ p.X := (pow_le_pow_right₀ p.one_le_s (by decide)).trans (p.s_pow.trans p.k_le_X)

lemma small_mod (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod ℓ _

end OAI.NumberTheory.ABC.ValuationEffective.Params
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.Encoding
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

def FitsLabel (x : p.Label → G p.s ℤ) : Prop :=
  ∀ ℓ : p.primes, Tiny (p.X ^ 10) (x (some ℓ)) ∧
    reduceHom p.s ℓ (x (some ℓ)) = reduceHom p.s ℓ (x none)

def rep (x : G p.s ℤ) : p.Label → G p.s ℤ
  | none => x
  | some ℓ => reduce ℓ x

lemma fits_rep (x : G p.s ℤ) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono (pow_le_pow_right₀ p.one_le_X (by decide)),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

def enc (i : p.Label) (x : G p.s ℤ) (j : b.I) : G p.s ℤ :=
  b.mask j * rep x i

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

theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.IntegralWord
section
noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open OAI.LinearAlgebra
open BoxAux

def alphabet (s ℓ : ℕ) (W : ℝ) : Set (G s ℤ) :=
  {g | ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp W ∧ (ℓ : ℤ) ∣ t ∧ g = simple i t}

variable {s ℓ : ℕ} {W : ℝ}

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

private lemma scale_elem (c : ℤ) (r : Root s) (t : ℤ) :
    Unitriangular.scale c (r.elem t) = r.elem (c ^ r.step * t) := by
  apply entry_ext
  intro w
  change c ^ w.step * Decoder.entry (r.elem t) w = _
  rw [Root.entry_elem, Root.entry_elem]
  split
  · subst w; rfl
  · exact mul_zero _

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

private lemma word_of_dvd [NeZero s] (hx : Tiny W x)
    (hd : ∀ r : Root s, (ℓ : ℤ) ^ r.step ∣ Decoder.entry x r) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  have ho : 1 ∈ alphabet s ℓ W :=
    ⟨0, 0, by simpa using (Real.exp_pos W).le, dvd_zero _, (simple_zero _).symm⟩
  rw [wordLength, mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow ho) (Box.root_card_aux s)
  exact mem_pow_card_root _ x (fun r => elem_dvd r (hx _ _) (hd r))

lemma Tiny.word [NeZero s] (hx : Tiny W x) (h : reduceHom s ℓ x = 1) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  refine word_of_dvd hx fun r => dvd_trans (pow_dvd_pow _ r.step_le) ?_
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Decoder.entry (reduceHom s ℓ x) r = _
  rw [h, entry_one]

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

lemma Tiny.inv [NeZero s] (hx : Tiny W x) (hW : 0 ≤ W) :
    Tiny (wordLength s * (s + W)) x⁻¹ :=
  inv_word hW (word_of_dvd (ℓ := 1) hx (by simp))

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.HermiteBridge
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.ValuationEffective.Fold
open ABC.Transport ABC.Decoder
open Hermite Matrix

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

theorem hermite_idTrip {s q m ν : ℕ} {a σ : ℝ}
    (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ)) (str : P.Strong a q)
    (i : Fin s) (g : G s ℤ) (t : ℤ) (ℓ : ℕ) (hl : ℓ.Prime) (hm : m ≤ ℓ) (ht : (ℓ : ℤ) ∣ t) :
    IdTrip P ℓ
      (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val))
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|) + Real.log (1 + (ℓ : ℝ) * m * ν))
      (10 * (s : ℝ)^3 * σ / a) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have map : red ℓ (matrix (m := m) (ν := ν) t) = matrix 0 := by
    have z : (Int.castRingHom (ZMod ℓ)) t = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ht
    rw [red, matrix_map, z]
  rw [show (ℓ : ℝ) * m * ν = ℓ * (Fintype.card (Slot m ν) : ℝ) by simp [Hermite.Slot, mul_assoc]]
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

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end
end
end

-- OAI.NumberTheory.ABC.Effective.Fold.BoxExpansion
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Fold

open ABC Decoder Transport Expansion Real

variable (p : Params)

private lemma s_big : 1000 ≤ p.s := by
  have h : (1000 : ℝ) ≤ p.s := le_trans (by norm_num) p.s_lo
  exact_mod_cast h

private lemma X_big : 10 ≤ p.X :=
  (le_trans (by norm_num) p.s_lo).trans (p.s_le_k.trans p.k_le_X)

private lemma s_fourth : (p.s : ℝ) ^ 4 ≤ p.X :=
  (pow_le_pow_right₀ p.one_le_s (by decide : 4 ≤ 300)).trans (p.s_pow.trans p.k_le_X)

private lemma exp_control {C : ℝ} (h : C ≤ (p.s : ℝ) ^ 300) : exp C ≤ p.X :=
  (exp_le_exp.mpr h).trans (p.k_lo.trans p.k_le_X)

private lemma grid_mono {A : ℝ} (h : 1 ≤ A) : Monotone (level p.s A) :=
  fun _ _ he =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) he)
      (zero_le_one.trans h)

private lemma step_count {A : ℝ} (j : ℕ)
    (hA : 1 ≤ A) (hj : level p.s A j ≤ p.H) :
    (j : ℝ) ≤ p.X ^ 2 := by
  have hs2 : (p.s : ℝ) ^ 2 ≤ p.X :=
    (pow_le_pow_right₀ p.one_le_s (by decide)).trans (s_fourth p)
  have hden : 8 * (p.s : ℝ) + 1 ≤ p.X := by
    refine le_trans ?_ hs2
    nlinarith only [p.s_lo]
  have hr : 1 / p.X ≤ log (1 + 1 / (8 * p.s)) := calc
    _ ≤ 1 / (8 * (p.s : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hden
    _ = 1 - (1 + 1 / (8 * (p.s : ℝ)))⁻¹ := by
      have := p.s_pos
      field_simp
      ring
    _ ≤ _ := one_sub_inv_le_log_of_pos (by positivity)
  rw [sq, ← div_le_iff₀ p.X_pos]
  calc
    _ ≤ log ((1 + 1 / (8 * (p.s : ℝ))) ^ j) := by
      rw [log_pow, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ log p.H := log_le_log (by positivity)
      ((le_mul_of_one_le_right (by positivity) hA).trans hj)
    _ ≤ _ := p.log_H

private lemma box_size {C : ℝ} (hc : (p.s : ℝ) ^ 4 ≤ C) (hC : C ≤ p.H) :
    log (Fintype.card (Box p.s C)) ≤ p.X * p.H := by
  have : 4 * (p.s : ℝ) ^ 3 ≤ p.X := by
    refine le_trans ?_ (s_fourth p)
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (by positivity)
  exact (boxTheorems.log_card (s_big p) hc).trans
    (mul_le_mul this hC ((by positivity : (0 : ℝ) ≤ (p.s : ℝ) ^ 4).trans hc) p.X_pos.le)

private lemma allowance {A d : ℝ} (hA : A ≤ (p.s : ℝ) ^ 300) (hd : 1 ≤ d) :
    1 / p.X ≤ exp (-A / d) := by
  have : A / d ≤ (p.s : ℝ) ^ 300 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hd)]
    exact hA.trans (le_mul_of_one_le_right (by positivity) hd)
  rw [neg_div, exp_neg, one_div]
  exact (inv_le_inv₀ p.X_pos (exp_pos _)).mpr (exp_control p this)

private lemma sigma_floor {A C B : ℝ}
    (hA : A ≤ (p.s : ℝ) ^ 300) (hc : 1 ≤ C) (hb : 0 < B) (hB : B ≤ p.H) :
    1 / p.X ^ 510 ≤ strip p.s A * √(C / B) := by
  have hs : 1 / p.X ≤ strip p.s A := allowance p hA (by linarith only [p.s_lo])
  have hX := p.one_le_X
  have ht : 1 / p.X ^ 500 ≤ √(C / B) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, one_pow, ← pow_mul, show 500 * 2 = 1000 from rfl, ← p.H_eq]
    exact div_le_div₀ (zero_le_one.trans hc) hc hb hB
  calc
    _ ≤ 1 / p.X ^ 501 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hX (by decide))
    _ = (1 / p.X) * (1 / p.X ^ 500) := by rw [pow_succ' _ 500, one_div_mul_one_div]
    _ ≤ _ := mul_le_mul hs ht (by positivity) (exp_pos _).le

private lemma step_size {C C' : ℝ}
    (hc : (p.s : ℝ) ^ 4 ≤ C) (h : C ≤ C') (hC : C' ≤ p.H)
    {m ν : ℕ} (mp : 0 < m) (νp : 0 < ν)
    (hm : (m : ℝ) ≤ exp (C / 4)) (hν : (ν : ℝ) ≤ p.q) :
    log (Fintype.card (Box p.s C' × Box p.s C × Fin m × Fin ν)) ≤ p.X ^ 2 * p.H := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hn : log ν ≤ 4 * p.H := calc
    _ ≤ log (p.H ^ 4) := log_le_log (by positivity) (hν.trans p.q_hi)
    _ ≤ _ := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_self p.H_pos.le) (by norm_num)
  have hmin : 10 * p.H ≤ p.X * p.H :=
    mul_le_mul_of_nonneg_right (X_big p) p.H_pos.le
  have hp := p.H_pos.le
  calc
    _ ≤ p.X * p.H + (p.X * p.H + (C / 4 + 4 * p.H)) := by
      rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
      exact add_le_add (box_size p (hc.trans h) hC)
        (add_le_add (box_size p hc (h.trans hC))
          (add_le_add ((log_le_iff_le_exp (by positivity)).mpr hm) hn))
    _ ≤ 10 * (p.X * p.H) := by linarith only [hmin, h, hC, hp]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (X_big p) (mul_nonneg p.X_pos.le hp)

variable {I : Type} {R : Routing (G p.s ℤ) (Option I → ℝ)}

private lemma step (can : CanMove p R) {C C' σ h ℓ : ℝ}
    (next : C' = (1 + 1 / (8 * (p.s : ℝ))) * C) (hle : C ≤ C') (hC : C' ≤ p.H)
    (budget : Funded p.s p.σ.a C σ h ℓ) (floor : 1 / p.X ^ 510 ≤ σ) :
    ∃ D : ℕ, log D ≤ p.X ^ 2 * p.H ∧
      Routing.Shuttle R (fun g : Box p.s C => g.val) (fun g : Box p.s C' => g.val)
        (labelCost (p.q * h) (p.X * (p.q * p.X ^ 600))) (ℓ + p.X * (1 / p.X ^ 40)) D := by
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := can σ floor budget.small
  have : NeZero m := ⟨mp.ne'⟩
  have : NeZero ν := ⟨νp.ne'⟩
  have hm := nodes.trans budget.offsets
  have lines : Lines R (fun j : Fin m × Fin ν => (j.1.val : ℤ)) C
      (labelCost (charge C m ν) (p.q * p.X ^ 600))
      (10 * (p.s : ℝ) ^ 3 * σ / p.σ.a + 1 / p.X ^ 40) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans hm
    · intro i g t ht
      have r := moves i g t
      simp only [simple_add, ← mul_assoc] at r
      apply R.mono r _ le_rfl
      rintro (_ | i')
      · rw [labelCost_none, labelCost_none, charge]
        gcongr
      · exact le_rfl
  have length := boxTheorems.wordLength_le (s_big p)
  have length' : (wordLength p.s : ℝ) ≤ p.X :=
    length.trans (exp_control p (pow_le_pow_right₀ p.one_le_s (by decide)))
  have hX := p.X_pos
  have sh := word_shuttle boxTheorems (s_big p) budget.scale next lines
  refine ⟨_, ?_, sh.mono ?_ ?_⟩
  · exact step_size p budget.scale hle hC mp νp hm
      (samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny))
  · rintro (_ | i)
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_none, labelCost_none]
      exact budget.height (by positivity) length
        (by positivity) (by positivity) (by positivity) nodes samples
    · rw [Pi.smul_apply, nsmul_eq_mul, labelCost_some, labelCost_some]
      exact mul_le_mul_of_nonneg_right length' (by positivity)
  · have clean := budget.leakage (by positivity) length
    unfold fee at clean
    linear_combination clean + (1 / p.X ^ 40) * length'

private lemma path (can : CanMove p R)
    {A : ℝ} (hA : (p.s : ℝ) ^ 4 ≤ A) (j : ℕ) (hj : level p.s A j ≤ p.H)
    {σ h ℓ : ℕ → ℝ}
    (budget : ∀ i < j, Funded p.s p.σ.a (level p.s A i) (σ i) (h i) (ℓ i))
    (floor : ∀ i < j, 1 / p.X ^ 510 ≤ σ i) :
    ∃ D : ℕ, log D ≤ (j + 1 : ℝ) * (p.X ^ 2 * p.H) ∧
      Routing.Shuttle R (fun g : Box p.s A => g.val) (fun g : Box p.s (level p.s A j) => g.val)
        (labelCost (p.q * ∑ i ∈ Finset.range j, h i) (j * (p.X * (p.q * p.X ^ 600))))
        ((∑ i ∈ Finset.range j, ℓ i) + j * (p.X * (1 / p.X ^ 40))) D := by
  induction j with
  | zero =>
    rw [show level p.s A 0 = A from by simp [level]] at hj ⊢
    simp only [Nat.cast_zero, zero_add, zero_mul, one_mul,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [show labelCost (I := I) 0 0 = 0 by funext i; cases i <;> rfl]
    refine ⟨_, ?_, Routing.Shuttle.refl _ _⟩
    exact (box_size p hA hj).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ p.one_le_X (by decide)) p.H_pos.le)
  | succ j ih =>
    have hle := grid_mono p ((one_le_pow₀ p.one_le_s).trans hA) (Nat.le_succ j)
    obtain ⟨D, size, sh⟩ := ih (hle.trans hj)
      (fun i hi => budget i (Nat.lt_succ_of_lt hi))
      (fun i hi => floor i (Nat.lt_succ_of_lt hi))
    obtain ⟨D', size', sh'⟩ := step p can (level_succ p.s A j) hle hj
      (budget j (Nat.lt_succ_self _)) (floor j (Nat.lt_succ_self _))
    rw [Nat.cast_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨_, ?_, (sh.trans sh').mono ?_ ?_⟩
    · rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr sh.pos.ne')
        (Nat.cast_ne_zero.mpr sh'.pos.ne'), add_mul, one_mul]
      exact add_le_add size size'
    · rintro (_ | i)
      · rw [Pi.add_apply, labelCost_none, labelCost_none, labelCost_none, mul_add]
      · rw [Pi.add_apply, labelCost_some, labelCost_some, labelCost_some, add_mul, one_mul]
    · rw [add_mul, one_mul, add_add_add_comm]

theorem expand (can : CanMove p R) : CanExpand p R := by
  intro A j B lo hi grid hj
  subst B
  rw [← p.H_eq] at hj
  have hs : 10 ^ 6 ≤ (p.s : ℝ) := le_trans (by norm_num) p.s_lo
  have ha : p.σ.a = 1 / (p.s : ℝ) ^ 7 := rfl
  obtain ⟨σ, h, ℓ, floor, budget, height, leak⟩ :=
    scheduled_with_lower_bound (L := A) hs (a := p.σ.a) (by rw [ha]; positivity)
      (le_self_pow₀ p.one_le_s (by decide : 7 ≠ 0)) (by rw [ha, one_div_one_div])
      (by rw [← pow_mul]; exact lo) j
  have low : (p.s : ℝ) ^ 4 ≤ A := (pow_le_pow_right₀ p.one_le_s (by decide)).trans lo
  have one : 1 ≤ A := (one_le_pow₀ p.one_le_s).trans low
  have high := hi.trans (pow_le_pow_right₀ p.one_le_s (by decide : 220 ≤ 300))
  have hlev (i : ℕ) : 1 ≤ level p.s A i := le_trans
    (by simpa [level] using one) (grid_mono p one (Nat.zero_le i))
  have count := step_count p j one hj
  obtain ⟨D, size, sh⟩ := path p can low j hj budget (fun i hi' =>
    (sigma_floor p high (hlev i) (zero_lt_one.trans_le (hlev j)) hj).trans (floor i hi'))
  have hX := p.one_le_X
  refine ⟨D, size.trans ?_, sh.mono ?_ ?_⟩
  · have hcount : (j + 1 : ℝ) ≤ p.X ^ 3 := calc
      _ ≤ 2 * p.X ^ 2 := by linarith only [count, one_le_pow₀ (n := 2) hX]
      _ ≤ _ := by
        rw [pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (X_big p)) (sq_nonneg _)
    rw [p.H_eq]
    refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hX (by decide)
  · rintro (_ | i)
    · rw [labelCost_none, labelCost_none, mul_assoc]
      exact mul_le_mul_of_nonneg_left height (by positivity)
    · rw [labelCost_some, labelCost_some, mul_left_comm p.X (p.q : ℝ), mul_left_comm _ (p.q : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hX (by decide)
  · rw [two_mul]
    refine add_le_add leak (le_trans ?_ (allowance p high (by linarith only [p.s_lo])))
    refine (mul_le_mul_of_nonneg_right count (by positivity)).trans ?_
    rw [← mul_assoc, mul_one_div, ← pow_succ, div_le_div_iff₀ (by positivity) p.X_pos,
      one_mul, ← pow_succ]
    exact pow_le_pow_right₀ hX (by decide)

end OAI.NumberTheory.ABC.ValuationEffective.Fold
end

-- OAI.NumberTheory.ABC.Effective.Primes
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Params

open Real

set_option maxRecDepth 10000 in
private lemma primes_up_to (x : ℝ) (h : 10000 ≤ x) :
    3 * x ^ 90 ≤ (Nat.primeCounting ⌊x ^ 100⌋₊ : ℝ) := by
  have hx : 1 ≤ x := le_trans (by norm_num) h
  have h100 : 1 < x ^ 100 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h) (by decide)
  apply le_trans _ (Chebyshev.pi_ge' h100)
  rw [le_div_iff₀ (log_pos h100), log_pow, Nat.cast_ofNat]
  have hl := log_le_self (show 0 ≤ x from by linarith)
  have h1 : 3 * x ^ 90 * (100 * log x) ≤ 300 * x ^ 91 := by
    rw [show 300 * x ^ 91 = 3 * x ^ 90 * (100 * x) by ring]
    gcongr
  have h2 : log (x ^ 100 + 2) ≤ 3 + 100 * x := by
    calc
      _ ≤ log (3 * x ^ 100) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_self (show (0 : ℝ) ≤ 3 from by norm_num)]
  have h3 : (1/2 : ℝ) ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 from by norm_num)]
  have h4 : 10000 * x ^ 91 ≤ x ^ 100 := by
    rw [show x ^ 100 = x ^ 9 * x ^ 91 by ring]
    exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hx (by decide))) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h100.le),
    show x ≤ x ^ 91 from le_self_pow₀ hx (by decide)]

theorem primes_card (P : Params) : P.H ^ 90 ≤ (P.primes.card : ℝ) := by
  have hsub : Nat.primesLE ⌊P.H ^ 100⌋₊ ⊆ Finset.range ⌈P.H ^ 50⌉₊ ∪ P.primes := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_range]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact P.mem_primes.mpr ⟨⟨Nat.ceil_le.mp (not_lt.mp h),
      (Nat.le_floor_iff (pow_nonneg P.H_pos.le _)).mp hle⟩, hpr⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hc
  replace hc := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc
  have h : 10000 ≤ P.H :=
    (((le_trans (by norm_num) P.s_lo).trans P.s_le_k).trans P.k_le_X).trans P.X_le_H
  linarith [primes_up_to P.H h,
    Nat.ceil_lt_add_one (pow_nonneg P.H_pos.le 50),
    pow_le_pow_right₀ P.one_le_H (by decide : 50 ≤ 90),
    one_le_pow₀ (n := 90) P.one_le_H]

end OAI.NumberTheory.ABC.ValuationEffective.Params
end

-- OAI.NumberTheory.ABC.Effective.Price.Transfer
section
namespace OAI.NumberTheory.ABC.ValuationEffective.Price

open ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K X : Type} [Field K] [NumberField K] [Finite X]


private lemma log_primes {ps : Finset ℕ} (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) :
    (ps.card : ℝ) * (1 / 2) ≤ log (↑(∏ ℓ ∈ ps, ℓ)) := by
  have h : 2 ^ ps.card ≤ ∏ ℓ ∈ ps, ℓ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun ℓ hℓ => (hprimes ℓ hℓ).two_le)
  have ht : 1 / 2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private lemma abv_primes {ps : Finset ℕ} (hn : ps.Nonempty)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (v : FinPlace K) :
    ∃ ℓ : ps, v.abv (↑(∏ p ∈ ps, p)) = v.abv (ℓ.val : K) := by
  obtain ⟨ℓ, hℓ, h⟩ : ∃ ℓ ∈ ps, (v.resPrime.val ∈ ps → v.resPrime.val = ℓ) := by
    by_cases hc : v.resPrime.val ∈ ps
    · exact ⟨_, hc, fun _ => rfl⟩
    · obtain ⟨ℓ, hℓ⟩ := hn
      exact ⟨_, hℓ, fun h => (hc h).elim⟩
  refine ⟨⟨ℓ, hℓ⟩, ?_⟩
  rw [Nat.cast_prod, map_prod]
  refine Finset.prod_eq_single_of_mem ℓ hℓ (fun p hp hne => ?_)
  rw [← map_natCast (algebraMap (𝓞 K) K)]
  refine (v.abv_eq_one_iff _).mpr (fun hmem => ?_)
  obtain rfl := (v.prime_mem_iff p (hprimes p hp)).mp hmem
  exact hne (h hp)

private lemma coarse (P : ColdPrice K) (menu : HeightPrice.Menu P)
    {sites : Finset Plane} {L : Layout Plane X}
    {ps : Finset ℕ} {U : X → 𝓞 K} (V : ps → X → 𝓞 K) (A cost : ℝ)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (hcount : 10 * A ≤ ps.card)
    (hsites : sites.Nonempty) (hL : L.supp ⊆ sites)
    (hspace : 16 + 8 * log (Nat.card X) ≤ A)
    (habv : ∀ (v : Place K) x, v.abv (((algebraMap (𝓞 K) K) ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x)
    (hcost : ∀ ℓ, P.val L ((algebraMap (𝓞 K) K) ∘ V ℓ) ≤ ↑cost) :
    P.val L ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑(cost + (Flat.width sites + 1) * 300) := by
  have hA : 16 ≤ A := by linarith only [hspace, Real.log_natCast_nonneg (Nat.card X)]
  have hn : ps.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (by linarith only [hA, hcount]))

  let M : ℕ := ∏ ℓ ∈ ps, ℓ
  rw [← div_one ((Flat.width sites + 1) * 300)]
  refine menu (h := A) hsites hL zero_lt_one le_rfl (by simpa using hA)
    (by linarith only [hspace])
    ((Gauge.light_log (M : K)).add (Gauge.light_arch (-A))) ?_ ?_ ?_
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    linarith only [hA]
  · exact fun v x => (habv v x).trans (Real.exp_le_exp.mpr
      (Gauge.arch_mono v (by linarith only [hA])))
  · intro v
    cases v with
    | inf w =>
      
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero]
      refine (habv _ x).trans (Real.exp_le_exp.mpr ?_)
      have hw : Gauge.IsArch (Place.inf w) := by simp
      rw [Gauge.arch_eq hw, Gauge.arch_eq hw]
      change 4 * A ≤ log (w ↑M) + -A
      rw [w.map_natCast]
      have h : (ps.card : ℝ) * (1 / 2) ≤ log M := log_primes hprimes
      linarith only [hcount, h]
    | fin w =>
      
      obtain ⟨ℓ, e⟩ := abv_primes hn hprimes w
      refine ⟨_, hcost ℓ, fun x => ?_⟩
      rw [Gauge.arch_eq_zero (by simp), add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      obtain ⟨z, hz⟩ := hcongr ℓ x
      change w.abv ((algebraMap (𝓞 K) K) (U x) - (algebraMap (𝓞 K) K) (V ℓ x)) ≤ w.abv ↑M
      rw [← map_sub, hz, map_mul, map_natCast, map_mul]
      exact (mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one z)).trans_eq e.symm

omit [NumberField K] [Finite X] in
private lemma map_tpow (U : X → 𝓞 K) (n : ℕ) :
    (algebraMap (𝓞 K) K) ∘ tpow U n = tpow ((algebraMap (𝓞 K) K) ∘ U) n :=
  funext fun _ => map_prod _ _ _

omit [Finite X] in
private lemma dvd_tpow {R : Type} [CommRing R] {u v : X → R} {d : R}
    (h : ∀ x, d ∣ u x - v x) {n : ℕ} (y : Fin n → X) :
    d ∣ tpow u n y - tpow v n y := by
  change d ∣ ∏ i, u (y i) - ∏ i, v (y i)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl (fun i _ =>
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h (y i))))

omit [Finite X] in
private lemma abv_tpow {U : X → 𝓞 K} {A : ℝ} (v : Place K)
    (h : ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    {n : ℕ} (y : Fin n → X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ tpow U n) y) ≤ exp (Gauge.arch v (4 * (n * A))) := by
  rw [map_tpow]
  change v.abv (∏ i, ((algebraMap (𝓞 K) K) ∘ U) (y i)) ≤ _
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun i _ => h (y i))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    ← Gauge.arch_const_mul, mul_left_comm (n : ℝ)]

theorem transfer (P : ColdPrice K) (menu : HeightPrice.Menu P)
    (sites : Finset Plane) (L : Layout Plane X) (ps : Finset ℕ)
    (U : X → 𝓞 K) (V : ps → X → 𝓞 K) (A c : ℝ)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (hc : 0 < c)
    (hcount : (1 + (Flat.width sites + 1) * 300 / c) * (10 * A) ≤ (ps.card : ℝ))
    (hsites : sites.Nonempty) (hL : L.supp ⊆ sites)
    (hne : (algebraMap (𝓞 K) K) ∘ U ≠ 0)
    (hspace : 16 + 8 * log (Nat.card X) ≤ A)
    (habv : ∀ (v : Place K) x, v.abv (((algebraMap (𝓞 K) K) ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x) :
    ∃ ℓ : ps, P.real L ((algebraMap (𝓞 K) K) ∘ U) ≤ P.real L ((algebraMap (𝓞 K) K) ∘ V ℓ) + c := by
  
  let fee := (Flat.width sites + 1) * 300
  let n := ⌊fee / c⌋₊ + 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos _
  have hfee : fee < n * c := (div_lt_iff₀ hc).mp (by
    simpa [n] using Nat.lt_floor_add_one (fee / c))
  have hmany : 10 * (n * A) ≤ ps.card := by
    rw [mul_left_comm]
    have hw := P.width_nonneg sites hsites
    have h : (n : ℝ) ≤ 1 + fee / c := by
      rw [add_comm]
      simp only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
      exact Nat.floor_le (by unfold fee; positivity)
    exact (mul_le_mul_of_nonneg_right h (by
      linarith only [hspace, Real.log_natCast_nonneg (Nat.card X)])).trans hcount
  have hsize : 16 + 8 * log (Nat.card (Fin n → X)) ≤ n * A := by
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
    linear_combination (n : ℝ) * hspace + 16 * hn

  by_contra! h
  have low (ℓ : ps) :
      P.val (L.pow n) ((algebraMap (𝓞 K) K) ∘ tpow (V ℓ) n) ≤ ↑(n * (P.real L ((algebraMap (𝓞 K) K) ∘ U) - c)) := by
    rw [map_tpow, P.val_tpow, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact nsmul_le_nsmul_right ((P.val_le_real ..).trans
      (WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr (h ℓ).le))) _
  have high := coarse P menu (U := tpow U n) (fun ℓ => tpow (V ℓ) n)
    (n * A) (n * (P.real L ((algebraMap (𝓞 K) K) ∘ U) - c))
    hprimes hmany hsites ((L.supp_pow n).trans hL) hsize
    (fun v => abv_tpow v (habv v))
    (fun ℓ => dvd_tpow (hcongr ℓ))
    low
  rw [map_tpow, P.val_tpow, P.val_eq_real _ hne, ← WithBot.coe_nsmul,
    WithBot.coe_le_coe, nsmul_eq_mul] at high
  unfold fee at hfee
  linarith only [high, hfee]

end OAI.NumberTheory.ABC.ValuationEffective.Price
end
