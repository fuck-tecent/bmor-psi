import Conjectures.ArxivProblems.CrossingPower.Defs

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar

namespace CharPTensorPrice
variable {p : ℕ} [Fact p.Prime]

/-- Integer refinement preserves the finite-field bundle exactly. -/
theorem project_bundleMod {D I : Type} [Fintype I] {b : I → ℕ}
    {U L : ∀ i, Kit (b i) D} (p_ref : ∀ i, (U i).Refines (L i))
    (G : CostGate D) (x : ∀ i, Fin (b i) → Bool) :
    bundleMod (p := p) U G x = bundleMod (p := p) L G x := by
  unfold bundleMod
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p_ref i).bijective (x i))) _ _ (fun c => ?_)
  simp

/-- A zero-exponent gate and the record invariant it requires. -/
structure FpGateOK {b : ℕ} {D : Type} (U : Kit b D)
    (G : CostGate D) (dim Z : ℕ) : Prop where
  finite : Finite D
  dimension : Nat.card D ≤ dim
  limit : ∀ d, |G.limit d| ≤ Z
  slope_zero : ∀ d, G.slope d = 0
  tau_limit : G.limit G.τ = 0
  tau_zero : ∀ r, U.charge r G.τ = 0

theorem refines_tau_zero {b : ℕ} {D : Type} {U L : Kit b D}
    (h : U.Refines L) (τ : D) (hz : ∀ r, L.charge r τ = 0) :
    ∀ r, U.charge r τ = 0 := by
  intro r
  rw [← h.charge r]
  exact hz _

theorem refines_gateOK {b : ℕ} {D : Type} {U L : Kit b D}
    {G : CostGate D} {dim Z : ℕ} (h : U.Refines L)
    (hg : FpGateOK L G dim Z) : FpGateOK U G dim Z :=
  ⟨hg.finite, hg.dimension, hg.limit, hg.slope_zero, hg.tau_limit,
    refines_tau_zero h G.τ hg.tau_zero⟩

theorem tau_cost_zero {b : ℕ} {D : Type} {U : Kit b D}
    {G : CostGate D} (hz : ∀ r, U.charge r G.τ = 0)
    (m : Multiset U.R) : U.cost m G.τ = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [Knit.cost]
  | cons r m ih => simpa [Knit.cost, hz] using ih

theorem bundle_exponent_zero {D I : Type} [Fintype I] {b : I → ℕ}
    (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (hz : ∀ i r, (U i).charge r G.τ = 0)
    (x : ∀ i, Fin (b i) → Bool) (c : ∀ i, (U i).Cfg (x i)) :
    G.exponent 0 (∑ i, (U i).cost (c i).rows) = 0 := by
  simp [CostGate.exponent, tau_cost_zero (hz _)]

/-- The reset wrapper reuses the integer theorem without changing its hypotheses. -/
theorem reset_bundleMod {D I : Type} [Finite D] [HasPanelCert] [Fintype I]
    {b : I → ℕ} {U : ∀ i, Kit (b i) D} {rate K w Z n e : ℕ}
    (h : ∀ i, Well (U i) K w Z n) (hw : 4 ≤ w)
    (hb : ∀ i, b i ≤ n) (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w)
    (G : CostGate D) :
    ∃ L : ∀ i, CutDeck (b i) D rate K,
      (∀ i, Nonempty ((L i).full.Refines (U i))) ∧
      (∀ i, Ready (L i) w Z n) ∧
      ∀ x, bundleMod (p := p) (fun i => (L i).full) G x =
        bundleMod (p := p) U G x := by
  choose L hr hready using fun i => reset (h i) hw (hb i) sep hsep hc
  exact ⟨L, hr, hready, fun x => project_bundleMod
    (fun i => Classical.choice (hr i)) G x⟩

theorem reset_tau_zero {b : ℕ} [NeZero b] {D : Type} [Finite D] {U : Kit b D}
    {rate K w Z n : ℕ} (r : Reset U rate K w Z n)
    (τ : D) (hz : ∀ a, U.charge a τ = 0) :
    ∀ a, r.deck.full.charge a τ = 0 :=
  refines_tau_zero r.refines τ hz

/-- Reset simultaneously preserves readiness, exact values and the dummy coordinate. -/
theorem reset_with_gate {b : ℕ} {D : Type} [Finite D] [HasPanelCert]
    {U : Kit b D} {rate K w Z n e dim S : ℕ} {G : CostGate D}
    (h : Well U K w Z n) (hw : 4 ≤ w) (hb : b ≤ n)
    (sep : SepScheme n rate K) (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w)
    (hg : FpGateOK U G dim S) :
    ∃ L : CutDeck b D rate K,
      Nonempty (L.full.Refines U) ∧ Ready L w Z n ∧
      FpGateOK L.full G dim S := by
  obtain ⟨L, ⟨hr⟩, hready⟩ := reset h hw hb sep hsep hc
  exact ⟨L, ⟨hr⟩, hready, refines_gateOK hr hg⟩

/-- Disintegrating a full bundle over structural configurations works over ZMod. -/
theorem deck_bundleMod {D I : Type} [Fintype I] {b : I → ℕ}
    (L : ∀ i, Deck (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) :
    bundleMod (p := p) (fun i => (L i).full) G x =
      ∑ c : ∀ i, (L i).Cfg (x i),
        if G.Accept 0 (bill c) then ∏ i, ((L i).weight (c i) : ZMod p) else 0 := by
  unfold bundleMod
  rw [sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype, Int.cast_sum]
  rw [Fintype.prod_sum]
  by_cases ha : G.Accept 0 (bill c)
  · rw [ite_eq_left ha]
    apply Finset.sum_congr rfl
    intro u _
    have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
      simpa using congrArg (fun c => (L i).cost c.rows) (u i).2.symm
    simp only [bill, hc] at ha
    simp only [ha, ↓reduceIte]
  · rw [ite_eq_right ha]
    apply Finset.sum_eq_zero
    intro u _
    have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
      simpa using congrArg (fun c => (L i).cost c.rows) (u i).2.symm
    simp only [bill, hc] at ha
    exact ite_eq_right ha

end CharPTensorPrice


