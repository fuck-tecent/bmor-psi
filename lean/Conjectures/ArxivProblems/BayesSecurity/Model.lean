import Mathlib

/- Copyright 2026 The Formal Conjectures Authors. Apache License 2.0, see LICENSE.
   Adapted for Goldbach from BitstringEncoding, Complexity and BayesianSecurityGames
   in google-deepmind/formal-conjectures at 3bc39c3ca064f803f3c959ece04039846e6b3b33.
   Only the encodings and game definitions used below are retained. -/

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with a decoding map `g`. -/
abbrev ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/- ## Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/- ## Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/- ## Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A dependent pair is encoded as a self-delimiting block for the first component followed by
the encoding of the second, as for `Prod`. -/
instance {γ : α → Type*} [BitstringEncoding α] [∀ a, BitstringEncoding (γ a)] :
    BitstringEncoding (Σ a, γ a) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input := (undelimit input).bind fun p =>
    (bitDecode p.1).bind fun a => (bitDecode p.2 : Option (γ a)).map fun b => ⟨a, b⟩
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- Encoding a bitstring uses one self-delimiting three-bit block per bit. -/
@[simp] theorem length_bitEncode_bitstring (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    exact congrArg (fun n : ℕ => n + 3) ih

/-- The exact size of the verifier input formed by an instance and its certificate. -/
theorem length_bitEncode_prod_bitstring (x w : List Bool) :
    (bitEncode (x, w)).length = 6 * x.length + 3 * w.length + 1 := by
  change (delimit (bitEncode x) ++ bitEncode w).length = _
  rw [List.length_append, length_delimit, length_bitEncode_bitstring, length_bitEncode_bitstring]
  omega

instance : BitstringEncoding ℤ :=
  ofLeftInverse (fun n : ℤ => (n.toNat, (-n).toNat))
    (fun p => some ((p.1 : ℤ) - (p.2 : ℤ))) (fun n => congrArg some (by dsimp only; omega))

/-- `ℚ` is encoded as its (reduced) numerator-denominator pair. -/
instance : BitstringEncoding ℚ :=
  ofLeftInverse (fun q : ℚ => (q.num, q.den))
    (fun p => some ((p.1 : ℚ) / (p.2 : ℚ))) (fun q => by simp [Rat.num_div_den])

end BitstringEncoding
end BitstringEncodings

open Computability Turing

namespace ComplexityTheory

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

end ComplexityTheory

open ComplexityTheory

namespace Arxiv.BayesGames

/-- The payoffs at an uncovered target and at a covered target, in that order. -/
abbrev PayoffPair := ℚ × ℚ

/-- The resource count, defender payoff table, and list of attacker types.
Each type gives its prior probability and its payoff table in target order. -/
abbrev GameInput := ℕ × List PayoffPair × List (ℚ × List PayoffPair)

/-- Defender coverage marginals and one target distribution per attacker type. -/
abbrev EquilibriumOutput := List ℚ × List (List ℚ)

namespace GameInput

/-- The number of targets. -/
def numTargets (g : GameInput) : ℕ := g.2.1.length

/-- The number of attacker types. -/
def numTypes (g : GameInput) : ℕ := g.2.2.length

/-- The defender payoffs at a target. -/
def defenderPayoff (g : GameInput) (t : Fin g.numTargets) : PayoffPair := g.2.1.get t

/-- The prior probability of an attacker type. -/
def prior (g : GameInput) (θ : Fin g.numTypes) : ℚ := (g.2.2.get θ).1

/-- The attacker payoff table for one type. -/
def attackerPayoffs (g : GameInput) (θ : Fin g.numTypes) : List PayoffPair := (g.2.2.get θ).2

/-- The attacker payoffs at a target. A missing entry is possible only for an invalid game. -/
def attackerPayoff (g : GameInput) (θ : Fin g.numTypes) (t : Fin g.numTargets) : PayoffPair :=
  (g.attackerPayoffs θ)[t.val]?.getD (0, 0)

/-- The game has at least one target for the attacker to choose, a valid resource count and
prior, and complete payoff tables with the required monotonicity under coverage. -/
def Valid (g : GameInput) : Prop :=
  0 < g.numTargets ∧ g.1 ≤ g.numTargets ∧
  (∑ θ : Fin g.numTypes, g.prior θ) = 1 ∧
  (∀ t : Fin g.numTargets, (g.defenderPayoff t).1 ≤ (g.defenderPayoff t).2) ∧
  ∀ θ : Fin g.numTypes, 0 ≤ g.prior θ ∧ (g.attackerPayoffs θ).length = g.numTargets ∧
    ∀ t : Fin g.numTargets, (g.attackerPayoff θ t).2 ≤ (g.attackerPayoff θ t).1

/-- For a valid game, the profile is feasible and each player's strategy is a best response.
Each attacker type assigns positive probability only to targets that maximize its expected
payoff. We impose this even at zero prior, since those choices have no effect on the defender's
payoff. The defender's payoff is linear in coverage, so it suffices to check that shifting
coverage between any two targets cannot improve it. -/
def IsBayesNash (g : GameInput) (e : EquilibriumOutput) : Prop :=
  let coverage (t : Fin g.numTargets) := e.1[t.val]?.getD 0
  let row (θ : Fin g.numTypes) := e.2[θ.val]?.getD []
  let attackProb (θ : Fin g.numTypes) (t : Fin g.numTargets) := (row θ)[t.val]?.getD 0
  let attackUtility (θ : Fin g.numTypes) (t : Fin g.numTargets) :=
    let (uncovered, covered) := g.attackerPayoff θ t
    (1 - coverage t) * uncovered + coverage t * covered
  let coverageGain (t : Fin g.numTargets) :=
    let (uncovered, covered) := g.defenderPayoff t
    (∑ θ : Fin g.numTypes, g.prior θ * attackProb θ t) * (covered - uncovered)
  e.1.length = g.numTargets ∧ e.2.length = g.numTypes ∧
  (∑ t, coverage t) = (g.1 : ℚ) ∧
  (∀ t, 0 ≤ coverage t ∧ coverage t ≤ 1) ∧
  (∀ θ, (row θ).length = g.numTargets ∧ (∑ t, attackProb θ t) = 1 ∧
    ∀ t, 0 ≤ attackProb θ t) ∧
  (∀ θ t s, 0 < attackProb θ t → attackUtility θ s ≤ attackUtility θ t) ∧
  (∀ t s, 0 < coverage t → coverage s < 1 → coverageGain s ≤ coverageGain t)

end GameInput

def Solvable : Prop :=
  ∃ solve : GameInput → EquilibriumOutput,
    IsPolyTime solve ∧ ∀ g : GameInput, g.Valid → g.IsBayesNash (solve g)

end Arxiv.BayesGames
