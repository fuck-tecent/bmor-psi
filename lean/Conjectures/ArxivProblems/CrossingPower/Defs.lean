import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal5
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPriceMask

/-!
# Core Characteristic-p Definitions and Elementary Lemmas (`Defs`)

Self-contained definitions and small proved helpers shared across the
characteristic-p tensor-price pipeline (`FpCrossingRule`, `FpSquare`,
`shortEntry`, `FpLocalRule`, `FpSpanned`, `FpDecoder`, `FpThin`,
`FpCanExpand`, `FpPatchRule`, `bundleMod`, `FpCompression`,
`FpHasCompression`, `ExpZero`, `FpPhaseA`, `FpPhaseB`,
`FpCatalogCorrect`, `fpExtendGate`, `fpTariff`, `fp_accept`,
`fp_joint_shrink`).
-/

noncomputable section
open scoped BigOperators Classical Pointwise
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace CharPTensorPrice

variable {p : ℕ} [Fact p.Prime]

abbrev Fp := ZMod p

def ExpZero {s : Diagonal.Scale} (A : Diagonal.Soup s) : Prop :=
  ∀ r, A.exp r = 0

def FpCrossingRule (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ D : ℕ, 0 < D → ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Diagonal.Crossing.Term w),
      r ≤ 2^(w/D) ∧
      (∀ i, (t i).e = 0) ∧
      (∀ i x a b, |(t i).t₁ x a b| < p) ∧
      (∀ i x a b, |(t i).t₂ x a b| < p) ∧
      (∀ i x a b, |(t i).t₃ x a b| < p) ∧
      (∀ i x a b, |(t i).t₄ x a b| < p) ∧
      ∀ x₁ x₂ x₃ x₄,
        (if x₁ = x₃ ∧ x₂ = x₄ then (1 : ZMod p) else 0) =
          ∑ i, ((t i).contract x₁ x₂ x₃ x₄ : ZMod p)

namespace FpSquare
variable (K : Type) [Field K]
abbrev bridge (a b : Fin 4) := (Raw.edge K a b (Fin 2)).obj
abbrev side₁ := bridge K 0 1 * bridge K 2 3
abbrev side₂ := bridge K 0 3 * bridge K 2 1
abbrev cross := ((Raw.edge K (0 : Fin 4) 2 (Fin 2)).prod
  (Raw.edge K (1 : Fin 4) 3 (Fin 2))).obj
abbrev stock : Set (Obj K (Fin 4)) := {side₁ K, side₂ K}
lemma bridge_ne {a b : Fin 4} : bridge K a b ≠ 0 := Raw.edge_ne _ _ _ _
lemma buy (h : ∀ q : Price K (Fin 4), ¬ WireGeometry.NonTree q.d) :
    AsymptoticSpan (cross K) (stock K) := by
  have live : Live (stock K) :=
    ⟨side₁ K, .inl rfl, mul_ne_zero (bridge_ne K) (bridge_ne K)⟩
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross K} (stock K)
    (Set.finite_singleton _) ?_ ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross K, rfl, mul_ne_zero (bridge_ne K) (bridge_ne K)⟩
  rintro q _ (rfl : _ = cross K)
  have pair (a b c d : Fin 4) : q (bridge K a b * bridge K c d) =
      q.d a b + q.d c d := q.mul (bridge_ne K) (bridge_ne K)
  have g : q (cross K) ≤ max (q (side₁ K)) (q (side₂ K)) := by
    unfold cross side₁ side₂
    rw [Raw.prod_obj, pair, pair, pair]
    exact le_of_not_gt fun e => h q ⟨0, 2, 1, 3, e⟩
  rcases le_max_iff.mp g with g | g
  · exact ⟨side₁ K, .inl rfl, g⟩
  · exact ⟨side₂ K, .inr rfl, g⟩
end FpSquare

lemma shortEntry (c : ℝ) (x : ZMod p) : ShortEntry c x := by
  intro hn
  let _ := hn
  have hp : (p : ZMod p) = 0 := by simp
  have hz : p = 0 := (Nat.cast_eq_zero.mp hp)
  exact False.elim ((Fact.out : p.Prime).ne_zero hz)

/-- A finite-field local rule, with the existing port and message types. -/
structure FpLocalRule (p : ℕ) where
  state : Type
  [finite : Finite state]
  msg : state → Diagonal.Port → ℕ × ℕ
  wt : state → ZMod p

instance instFiniteFpLocalRuleState {p : ℕ} (r : FpLocalRule p) : Finite r.state :=
  r.finite

/-- Copies are labelled states, never duplicated Soup multiset rows. -/
def FpLocalRule.copies (r : FpLocalRule p) : Diagonal.LocalRule where
  state := (a : r.state) × Fin (r.wt a).val
  msg a := r.msg a.1
  wt _ := 1

lemma FpLocalRule.copies_weight (r : FpLocalRule p)
    (a : r.state) : (∑ _ : Fin (r.wt a).val, (1 : ZMod p)) = r.wt a := by
  simp

/-- Exact replacement specification, with every local state narrow and exponent zero. -/
def FpCanExpand (p K w : ℕ) [Fact p.Prime] : Prop :=
  ∀ {V : Type} [Finite V], Nat.card V ≤ K →
    ∀ (G : Diagonal.Map V) (r : V → Diagonal.LocalRule),
      (∀ v, (r v).Small w) → ∀ {s : ℕ}, 0 < s →
      ∀ leg : Fin s → Diagonal.Dart V, Function.Injective leg →
      (∀ i, G.flip (leg i) = leg i) →
      ∃ (c : ℕ) (t : Fin c → Diagonal.Patch.Piece s),
        c ≤ 2^(2*w) ∧ (∀ i, (t i).e = 0) ∧
        (∀ i v, ((t i).rule v).Small (1000*w)) ∧
        ∀ x, (G.partition r leg x : ZMod p) = ∑ i, ((t i).eval x : ZMod p)

def FpPatchRule (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ K : ℕ, ∀ᶠ w : ℕ in atTop, FpCanExpand p K w

open Diagonal in
/-- No real-valued approximation or dyadic exponent occurs in this bundle. -/
def bundleMod {D I : Type} [Fintype I] {b : I → ℕ}
    (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) : ZMod p :=
  ∑ c : ∀ i, (U i).Cfg (x i),
    if G.Accept 0 (∑ i, (U i).cost (c i).rows) then
      ∏ i, ((U i).weight (c i).rows : ZMod p) else 0

open Diagonal in
structure FpCompression (p : ℕ) [Fact p.Prime]
    (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  gate : CostGate D
  slope_zero : ∀ d, gate.slope d = 0
  limit : ∀ d, |gate.limit d| ≤ s.D
  tau_limit : gate.limit gate.τ = 0
  kit : ∀ a, Kit (b a) D
  tiny : ∀ a, Grammar.Tiny (kit a) (s.B (t+100)) (s.B 1)
  tau_zero : ∀ a r, (kit a).charge r gate.τ = 0
  exact_value : ∀ {I : Type} [Fintype I] (a : I → A),
    (∑ i, b (a i) ≤ s.N * s.B z) →
    ∀ x : ∀ i, Fin (b (a i)) → Bool,
      (∏ i, ((S (a i)).value (x i) : ZMod p)) =
        bundleMod (fun i => kit (a i)) gate x
  bounds : ∀ {I : Type} [Fintype I] (a : I → A),
    (∑ i, b (a i) ≤ s.N * s.B z) →
    ∀ (x : ∀ i, Fin (b (a i)) → Bool)
      (c : ∀ i, (kit (a i)).Cfg (x i)),
      gate.Accept 0 (∑ i, (kit (a i)).cost (c i).rows) →
        ∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1

instance instFiniteFpCompressionD {p : ℕ} [Fact p.Prime]
    {s : Diagonal.Scale} {z t : ℕ} {A : Type} {b : A → ℕ}
    {S : ∀ a, Diagonal.Slab (b a)}
    (C : FpCompression p s z t S) : Finite C.D :=
  C.finite

open Diagonal in
def FpHasCompression (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ m z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)),
        (∀ a, 0 < b a) → (∀ a, (S a).Small (s.B m) (s.B t)) →
        Nonempty (FpCompression p s z t S)

def FpPhaseA (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ T : ℕ, ∀ s : Diagonal.Scale, T ≤ s.T →
    ∀ F : Diagonal.Host s, F.Fast →
      ∃ A : Diagonal.Soup s, A.SmallA ∧ A.FastA ∧ ExpZero A ∧
        ∀ x, (F.pinCounts x 0 : ZMod p) = (A.pinCounts x 0 : ZMod p)

def FpPhaseB (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ T : ℕ, ∀ s : Diagonal.Scale, T ≤ s.T →
    ∀ A : Diagonal.Soup s, A.SmallA → A.FastA → ExpZero A →
      ∃ B : Diagonal.Soup s, B.SmallB ∧ B.FastB ∧ ExpZero B ∧
        ∀ x, (A.pinCounts x 0 : ZMod p) = (B.pinCounts x 0 : ZMod p)

section StageDefs
open Diagonal Diagonal.Patch Diagonal.Crossing Diagonal.Grammar

/-- Slice span over the prime field. No signed-integer coefficient condition. -/
def FpSpanned {w s : ℕ} (τ : Bdy w s → ZMod p)
    (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ rep : Label d → Bdy w s, ∀ x, ∃ c : Label d → ZMod p,
    ∀ z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * c i

/-- A tree of local tables, mirroring the existing Decoder's graph. -/
inductive FpDecoder {w s d : ℕ} :
    List (Fin s) → (Bdy w s → Label d → ZMod p) → Prop
  | leaf (i : Fin s) (g : Msg w → Label d → ZMod p) :
      FpDecoder [i] (fun x j => g (x i) j)
  | fork {l r : List (Fin s)} (h : l.Disjoint r)
      {L R : Bdy w s → Label d → ZMod p}
      (hl : FpDecoder l L) (hr : FpDecoder r R)
      (g : Label d → Label d → Label d → ZMod p) :
      FpDecoder (l ++ r) (fun x k => ∑ i, ∑ j, L x i * R x j * g i j k)

def FpThin {w s : ℕ} (τ : Bdy w s → ZMod p)
    (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ZMod p),
    FpDecoder l M ∧
      ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

/-- Fully typed catalog invariant using the structural Catalog and integer rules. -/
structure FpCatalogCorrect {b : ℕ} {D : Type}
    {rate K : ℕ} (U : Diagonal.Grammar.CutDeck b D rate K) {E : Type}
    (A : U.Catalog E) where
  exp_zero : ∀ d i, (A.alt d i).e = 0
  exact_value : ∀ d y, (d.value y : ZMod p) =
    ∑ i : A.J d, ((A.alt d i).value y : ZMod p)

/-- A zero-slope extension retaining old acceptance and adding one volume bound. -/
def fpExtendGate {D : Type} (G : CostGate D) (N : ℕ) : CostGate (D ⊕ Fin 4) where
  slope := fun _ => 0
  limit := Sum.elim G.limit (fun i => if i.val = 0 then (N : ℤ) else 0)
  τ := .inr 1

def fpTariff {D : Type} (old : D → ℤ) (mass : ℕ) : D ⊕ Fin 4 → ℤ :=
  Sum.elim old (fun i => if i.val = 0 then (mass : ℤ) else 0)

theorem fp_accept {D : Type} (G : CostGate D) (N mass : ℕ) (old : D → ℤ) :
    (fpExtendGate G N).Accept 0 (fpTariff old mass) ↔
      G.Accept 0 old ∧ mass ≤ N := by
  constructor
  · intro h
    refine ⟨fun d => ?_, ?_⟩
    · simpa [CostGate.Accept, fpExtendGate, fpTariff] using h (.inl d)
    · have ht := h (.inr 0)
      simpa [fpExtendGate, fpTariff] using ht
  · rintro ⟨ho, hm⟩ d
    cases d with
    | inl d => simpa [fpExtendGate, fpTariff] using ho d
    | inr i =>
      fin_cases i <;> simp_all [fpExtendGate, fpTariff]

/-- A single public arithmetic inequality closes the shrink calculation. -/
theorem fp_joint_shrink {a K N old new terms legs : ℕ}
    (_ha : 0 < a)
    (hlocal : 4*a*new ≤ old + 4*a*K*terms + (12*a)*legs)
    (hold : old ≤ N) (hterm : 4*a*K*terms ≤ N)
    (hlegs : (12*a)*legs ≤ old) : a*new ≤ N := by
  nlinarith

end StageDefs

end CharPTensorPrice
