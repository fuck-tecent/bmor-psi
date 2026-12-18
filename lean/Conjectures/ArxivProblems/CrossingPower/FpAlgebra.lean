import Conjectures.ArxivProblems.CrossingPower.Defs

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime]

 theorem finite_field_family_proved {X T : Type} [Fintype X] [Fintype T]
    (φ : X → T → ZMod p) :
    ∃ (r : ℕ) (rep : Fin r → X), r ≤ Fintype.card T ∧
      ∀ x, ∃ c : Fin r → ZMod p,
        ∀ t, φ x t = ∑ i, φ (rep i) t * c i := by
  classical
  by_cases hx : IsEmpty X
  · letI := hx
    exact ⟨0, Fin.elim0, Nat.zero_le _, fun x => isEmptyElim x⟩
  obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent (ZMod p) (Set.range φ)
  letI : Fintype B := Fintype.ofFinite B
  choose a ha using fun b : B => hB b.property
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B, a ∘ e.symm, ?_, fun x => ?_⟩
  · simpa using hli.fintype_card_le_finrank
  have hx : φ x ∈ Submodule.span (ZMod p) (Set.range (fun b : B => (b : T → ZMod p))) := by
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span (Set.mem_range_self x)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hx
  refine ⟨c ∘ e.symm, fun t => ?_⟩
  have he := congrFun hc t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [← he]
  symm
  exact Fintype.sum_equiv e.symm _ _ fun i => by simp [Function.comp_def, ha, mul_comm]

namespace FpLocalRule
 theorem copies_card (r : FpLocalRule p) : Nat.card r.copies.state ≤ p * Nat.card r.state := by
  classical
  letI := Fintype.ofFinite r.state
  change Nat.card ((a : r.state) × Fin (r.wt a).val) ≤ _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin]
  calc
    ∑ a, (r.wt a).val ≤ ∑ _ : r.state, p := Finset.sum_le_sum fun a _ => (ZMod.val_lt (r.wt a)).le
    _ = _ := by simp [mul_comm]
 theorem copies_wt (r : FpLocalRule p) (a : r.copies.state) : |r.copies.wt a| ≤ 1 := by
  simp [copies]
 theorem copies_small (r : FpLocalRule p) {k w : ℕ}
    (hc : Nat.card r.state ≤ 2^k)
    (hf : ∀ a i, (r.msg a i).1 < 2^w)
    (hs : ∀ a i, (r.msg a i).2 < 2^w) :
    r.copies.Small (max w (k + Nat.clog 2 p)) := by
  have hp : p ≤ 2^(Nat.clog 2 p) := Nat.le_pow_clog (by decide) _
  refine ⟨?_, fun a i => (hf a.1 i).trans_le ?_, fun a i => (hs a.1 i).trans_le ?_, copies_wt r⟩
  · calc
      Nat.card r.copies.state ≤ p * Nat.card r.state := copies_card r
      _ ≤ 2^(Nat.clog 2 p) * 2^k := Nat.mul_le_mul hp hc
      _ = 2^(k + Nat.clog 2 p) := by rw [← pow_add, Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  · exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  · exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
end FpLocalRule
end CharPTensorPrice

namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime]
open Diagonal

/-- The finite field partition sum used before integer state copying. -/
def fpPartition {V I : Type} [Finite V] (G : Map V) (r : V → FpLocalRule p)
    (leg : I → Dart V) (x : I → ℕ × ℕ) : ZMod p :=
  ∑ᶠ a : ∀ v, (r v).state,
    if G.Matched leg x (fun d => (r d.1).msg (a d.1) d.2)
    then ∏ᶠ v, (r v).wt (a v) else 0

/-- Copy indices are summed within the fiber of each original state assignment. -/
theorem sum_copies {V : Type} [Fintype V] (r : V → FpLocalRule p)
    [∀ v, Fintype (r v).state]
    (P : (∀ v, (r v).state) → Prop) :
    (∑ a : ∀ v, ((a : (r v).state) × Fin ((r v).wt a).val),
      if P (fun v => (a v).1) then (1 : ZMod p) else 0) =
    ∑ a : ∀ v, (r v).state, if P a then ∏ v, (r v).wt (a v) else 0 := by
  classical
  let e : (∀ v, ((a : (r v).state) × Fin ((r v).wt a).val)) ≃
      ((a : ∀ v, (r v).state) × (∀ v, Fin ((r v).wt (a v)).val)) :=
    { toFun := fun a => ⟨fun v => (a v).1, fun v => (a v).2⟩
      invFun := fun a v => ⟨a.1 v, a.2 v⟩
      left_inv := fun a => rfl
      right_inv := fun a => by cases a; rfl }
  calc
    _ = ∑ a, if P a.1 then (1 : ZMod p) else 0 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a
  · simp only [h, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_pi, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro v _
    simp
  · simp [h]

theorem copies_partition {V I : Type} [Finite V] (G : Map V) (r : V → FpLocalRule p)
    (leg : I → Dart V) (x : I → ℕ × ℕ) :
    (G.partition (fun v => (r v).copies) leg x : ZMod p) = fpPartition G r leg x := by
  classical
  letI := Fintype.ofFinite V
  letI : ∀ v, Fintype (r v).state := fun v => Fintype.ofFinite _
  simp only [Map.partition, FpLocalRule.copies, LocalRule.messages, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    Finset.prod_const_one, Int.cast_one,
    fpPartition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  convert sum_copies r (fun a => G.Matched leg x (fun d => (r d.1).msg (a d.1) d.2)) using 1 <;> rfl

/-- A slab with copied local states and unchanged graph and terminals. -/
def copiesSlab {V : Type} [Finite V] {b : ℕ} (G : Map V)
    (terminal : V → Option (Fin b)) (panel : G.Panel terminal)
    (r : V → FpLocalRule p) (bit : ∀ v, (r v).state → Bool) : Slab b where
  V := V
  G := G
  terminal := terminal
  panel := panel
  rule v := (r v).copies
  bit v a := bit v a.1

theorem copies_slab_value {V : Type} [Finite V] {b : ℕ} (G : Map V)
    (terminal : V → Option (Fin b)) (panel : G.Panel terminal)
    (r : V → FpLocalRule p) (bit : ∀ v, (r v).state → Bool) (x : Fin b → Bool) :
    ((copiesSlab G terminal panel r bit).value x : ZMod p) =
      ∑ᶠ a : ∀ v, (r v).state,
        if G.Match (fun d => (r d.1).msg (a d.1) d.2) ∧
            (∀ v i, terminal v = some i → bit v (a v) = x i)
        then ∏ᶠ v, (r v).wt (a v) else 0 := by
  classical
  letI := Fintype.ofFinite V
  letI : ∀ v, Fintype (r v).state := fun v => Fintype.ofFinite _
  simp only [Slab.value, copiesSlab, FpLocalRule.copies, LocalRule.messages, finsum_eq_sum_of_fintype,
    finprod_eq_prod_of_fintype, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    FpLocalRule.copies, LocalRule.messages, Finset.prod_const_one, Int.cast_one]
  convert sum_copies r (fun a => G.Match (fun d => (r d.1).msg (a d.1) d.2) ∧
    (∀ v i, terminal v = some i → bit v (a v) = x i)) using 1
  all_goals
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp_all [LocalRule.messages]
  all_goals
    rename_i h₁ h₂
    first | exact h₂ h₁.1 | exact h₁ h₂.1
end CharPTensorPrice
namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime]
open Diagonal Diagonal.Patch

def liftRule (r : LocalRule) : FpLocalRule p where
  state := r.state
  msg := r.msg
  wt a := r.wt a

def copyNetwork {V : Type} (A : Network V) : Network V where
  graph := A.graph
  rule v := (liftRule (p := p) (A.rule v)).copies

theorem copyNetwork_good {V : Type} {A : Network V} {l}
    (h : A.Good l) : (copyNetwork (p := p) A).Good l :=
  ⟨h.nodup, h.stub, h.disk, h.preconn⟩

theorem copyNetwork_legal_iff {V : Type} (A : Network V) (l x)
    (a : (copyNetwork (p := p) A).States) :
    (copyNetwork (p := p) A).Legal l a x ↔ A.Legal l (fun v => (a v).1) x :=
  ⟨fun h => ⟨h.flip, h.boundary⟩, fun h => ⟨h.flip, h.boundary⟩⟩
theorem copyNetwork_eval {V : Type} [Finite V] (A : Network V) (l x) :
    ((copyNetwork (p := p) A).eval l x : ZMod p) = (A.eval l x : ZMod p) := by
  classical
  letI := Fintype.ofFinite V
  letI : ∀ v, Fintype (A.rule v).state := fun v => Fintype.ofFinite _
  letI : ∀ v, Fintype (liftRule (p := p) (A.rule v)).state := fun v => Fintype.ofFinite _
  simp only [Network.eval]
  simp only [copyNetwork_legal_iff]
  simp only [copyNetwork, Network.States, FpLocalRule.copies, liftRule,
    finsum_eq_sum_of_fintype, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    Network.weight, finprod_eq_prod_of_fintype, Finset.prod_const_one,
    Int.cast_one, Int.cast_prod]
  convert sum_copies (fun v => liftRule (p := p) (A.rule v)) (fun a => A.Legal l a x) using 1 <;> rfl
end CharPTensorPrice








