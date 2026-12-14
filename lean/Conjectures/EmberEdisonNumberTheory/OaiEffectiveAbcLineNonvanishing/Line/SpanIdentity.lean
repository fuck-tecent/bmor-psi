import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.GenericSpan
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.DerivativeBound
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.ValuativeCriterion
import Mathlib.Algebra.Order.Monoid.Prod

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/SpanIdentity.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Span

open OAI.RingTheory ABC.Witt MvPolynomial

section

variable {σ : Type} {s T p : ℕ} [NeZero s]
variable {K : Type} [Field K]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

 
private lemma at_scale (H : DerivativeBound σ s T p)
    [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {t : Γ} (ht : 0 ≤ t)
    (v : LogValuation (WP σ s K) Γ)
    (base : ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0)
    (upper : ∀ i : σ × Fin s, p ^ (s - 1 - i.2.val) • v (X i) ≤ ↑t)
    {f : WP σ s K} (hf : f ≠ 0)
    (deg : Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f) :
    ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
      0 ≤ v (invDeriv p m f) + ↑t := by
  let P := p ^ (s - 1)
  let t' : Γ ×ₗ ℤ := toLex (t, 1)
  have pos : 0 < t' := Prod.Lex.lt_iff'.mpr ⟨ht, fun _ => Int.zero_lt_one⟩
  let scale : Γ →+o Γ ×ₗ ℤ :=
    { toFun := fun x => toLex (P • x, 0)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add]; rfl
      monotone' := fun _ _ h => Prod.Lex.toLex_mono ⟨nsmul_le_nsmul_right h _, le_rfl⟩ }
  let v' := v.map scale
  have base' {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v' (rename (fun i => (i, 0)) g) = 0 := by
    rw [v.map_apply, base hg, ← WithBot.coe_zero, WithBot.map_coe, map_zero, WithBot.coe_zero]
  have upper' (i : σ × Fin s) : v' (X i) ≤ ↑(p ^ i.2.val • t') := by
    have bound := upper i
    rw [v.map_apply]
    generalize v (X i) = z at bound
    cases z with
    | bot => exact bot_le
    | coe z =>
      rw [← WithBot.coe_nsmul, WithBot.coe_le_coe] at bound
      have fst : P • z ≤ p ^ i.2.val • t := by
        have e : p ^ i.2.val * p ^ (s - 1 - i.2.val) = P := by
          unfold P
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← e, mul_smul]
        exact nsmul_le_nsmul_right bound _
      rw [WithBot.map_coe, WithBot.coe_le_coe]
      exact Prod.Lex.le_iff'.mpr ⟨fst, fun _ => nsmul_nonneg (show (0 : ℤ) ≤ 1 by decide) _⟩
  obtain ⟨m, hm, hv⟩ := H _ pos v' base' upper' _ hf deg
  refine ⟨m, hm, ?_⟩
  rw [v.map_apply] at hv
  generalize v (invDeriv p m f) = z at hv
  cases z with
  | bot => simp at hv
  | coe z =>
    rw [WithBot.map_coe, ← WithBot.coe_add, WithBot.coe_nonneg] at hv
    have fst : 0 ≤ P • z + P • t := Prod.Lex.monotone_fst _ _ hv
    have ne : P ≠ 0 := pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero
    rw [← smul_add, nsmul_nonneg_iff ne] at fst
    rwa [← WithBot.coe_add, WithBot.coe_nonneg]

end

 
theorem identity {σ : Type} [Fintype σ] {s T p : ℕ} [NeZero s]
    (h : DerivativeBound σ s T p) : Identity σ s T p := by
  intro _ K _ _ _ y G f hf deg mem S
  have hp := (Fact.out (p := p.Prime)).one_lt
  apply Exists.elim (packed_of_hit (base σ s K) G ?_ hp S)
  · rintro n ⟨a, ha, eq⟩
    exact ⟨n, a, fun e => ha (Subtype.ext e), a.property, eq⟩
  intro Γ _ _ _ v hv
  have vb {g : MvPolynomial σ K} (hg : g ≠ 0) :
      v (rename (fun i => (i, 0)) g) = 0 := by
    refine hv ⟨_, ⟨g, rfl⟩⟩ (fun e => hg ?_)
    exact rename_injective (fun i => (i, (0 : Fin s))) (by simp [Function.Injective])
      (by rw [map_zero]; exact congrArg Subtype.val e)
  have vy : v (X (y, 0)) = 0 := by
    simpa only [rename_X] using vb (X_ne_zero y)
  let weight (i : σ × Fin s) := p ^ (s - 1 - i.2.val) • v (X i)
  have : Nonempty (σ × Fin s) := ⟨(y, 0)⟩
  obtain ⟨j, hj⟩ := Finite.exists_max weight
  have nonneg : 0 ≤ weight j := by
    simpa only [weight, vy, smul_zero] using hj (y, 0)
  obtain ⟨t, ht⟩ := WithBot.ne_bot_iff_exists.mp
    ((show (⊥ : WithBot Γ) < 0 by simp).trans_le nonneg).ne'
  rw [← ht, WithBot.coe_nonneg] at nonneg
  rw [← ht] at hj
  obtain ⟨m, hm, ge⟩ := at_scale h nonneg v vb hj hf deg
  obtain ⟨n, hn⟩ := mem m hm j
  refine ⟨_, hn, ?_⟩
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow, vy, smul_zero, zero_add, add_comm]
  rw [ht] at ge
  exact ge

end OAI.NumberTheory.ABC.Effective.Line.Span
