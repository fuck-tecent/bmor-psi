import Mathlib
/-
Copyright (c) 2026 Claudiu G. Pop, George C. Rad, George C. Țurcaș. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claudiu G. Pop, George C. Rad, George C. Țurcaș
-/
/- Adapted from DavenportProject/Transfer/Augmentation.lean and Transfer/Olson.lean,
revision 5f1aed343b3ee6f0262c163262cdaa61bbf8a78d of CiprianRad/Davenport_Project.
This module retains the upper-bound arguments and exposes their nonempty zero-sum conclusion. -/

namespace GoldbachOlsonCoordinateProof

open Finset MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}

/-!
Nilpotency of the augmentation ideal of `𝔽_p[H]` for a finite abelian `p`-group `H`

Let `H = ∏ᵢ ZMod (p ^ aᵢ)` and `M = ∑ᵢ (p ^ aᵢ - 1)`. In the group algebra
`𝔽_p[H] = AddMonoidAlgebra (ZMod p) H`, put `Yᵢ = X^{eᵢ} - 1`. Then `Yᵢ ^ p ^ aᵢ = 0`,
every `X^h - 1` lies in the ideal `I = (Y₁, …, Y_r)`, and `I ^ n = 0` for `n > M`. In
particular any product of more than `M` elements of the form `X^h - 1` vanishes.
-/

/-- The generator `Yᵢ = X^{eᵢ} - 1` of the augmentation ideal, where `eᵢ = Pi.single i 1`. -/
noncomputable def augY (p : ℕ) (a : ι → ℕ) (i : ι) :
    AddMonoidAlgebra (ZMod p) ((i : ι) → ZMod (p ^ a i)) :=
  AddMonoidAlgebra.single (Pi.single i 1) 1 - 1

/-- The ideal `(Y₁, …, Y_r)` of `𝔽_p[H]`, which is the augmentation ideal. -/
noncomputable def augIdeal (p : ℕ) (a : ι → ℕ) :
    Ideal (AddMonoidAlgebra (ZMod p) ((i : ι) → ZMod (p ^ a i))) :=
  Ideal.span (Set.range (augY p a))

omit [Fact p.Prime] [Fintype ι] in
theorem augY_mem_augIdeal (i : ι) : augY p a i ∈ augIdeal p a :=
  Ideal.subset_span ⟨i, rfl⟩

local instance charP_addMonoidAlgebra :
    CharP (AddMonoidAlgebra (ZMod p) ((i : ι) → ZMod (p ^ a i))) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p

omit [Fintype ι] in
theorem augY_pow_eq_zero (i : ι) : augY p a i ^ (p ^ a i) = 0 := by
  rw [augY, sub_pow_char_pow, AddMonoidAlgebra.single_pow, one_pow, one_pow]
  have h : (p ^ a i) • (Pi.single i (1 : ZMod (p ^ a i)) : (i : ι) → ZMod (p ^ a i)) = 0 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h, ← AddMonoidAlgebra.one_def, sub_self]

/-- A product of `augY`'s with more than `M` factors vanishes (pigeonhole). -/
theorem prod_augY_eq_zero {κ : Type*} [Fintype κ] (g : κ → ι)
    (hn : ∑ i, (p ^ a i - 1) < Fintype.card κ) : ∏ k, augY p a (g k) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, p ^ a i ≤ (Finset.univ.filter (fun k => g k = i)).card := by
    by_contra h
    push Not at h
    have hcard : Fintype.card κ = ∑ i, (Finset.univ.filter (fun k => g k = i)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    have : ∑ i, (Finset.univ.filter (fun k => g k = i)).card ≤ ∑ i, (p ^ a i - 1) :=
      sum_le_sum fun i _ => Nat.le_sub_one_of_lt (h i)
    omega
  rw [← prod_filter_mul_prod_filter_not univ (fun k => g k = i)]
  have : ∏ k ∈ {k | g k = i}, augY p a (g k) = augY p a i ^ (Finset.univ.filter (fun k => g k = i)).card := by
    rw [← prod_const]
    exact prod_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [this, ← Nat.add_sub_cancel' hi, pow_add, augY_pow_eq_zero, zero_mul, zero_mul]

theorem augIdeal_pow_eq_bot {n : ℕ} (hn : ∑ i, (p ^ a i - 1) < n) :
    augIdeal p a ^ n = ⊥ := by
  rw [augIdeal, Ideal.span, Submodule.span_pow, Submodule.span_eq_bot]
  intro x hx
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
  rw [Fin.prod_ofFn]
  choose g hg using fun k => (f k).2
  simp_rw [← hg]
  exact prod_augY_eq_zero g (by simpa using hn)

omit [Fintype ι] in
theorem single_sub_one_mem_augIdeal [Finite ι] (h : (i : ι) → ZMod (p ^ a i)) :
    AddMonoidAlgebra.single h 1 - 1 ∈ augIdeal p a := by
  cases nonempty_fintype ι
  let S : Set ((i : ι) → ZMod (p ^ a i)) :=
    {g | AddMonoidAlgebra.single g 1 - 1 ∈ augIdeal p a}
  have hclosed {g g' : (i : ι) → ZMod (p ^ a i)} (hg : g ∈ S) (hg' : g' ∈ S) :
      g + g' ∈ S := by
    change AddMonoidAlgebra.single g 1 - 1 ∈ augIdeal p a at hg
    change AddMonoidAlgebra.single g' 1 - 1 ∈ augIdeal p a at hg'
    change AddMonoidAlgebra.single (g + g') 1 - 1 ∈ augIdeal p a
    have hsum : AddMonoidAlgebra.single (g + g') (1 : ZMod p) - 1 =
        AddMonoidAlgebra.single g 1 * (AddMonoidAlgebra.single g' 1 - 1) +
        (AddMonoidAlgebra.single g 1 - 1) := by
      rw [mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
      abel
    rw [hsum]
    exact add_mem (Ideal.mul_mem_left _ _ hg') hg
  have hzero : (0 : (i : ι) → ZMod (p ^ a i)) ∈ S := by
    simp [S, ← AddMonoidAlgebra.one_def]
  let T : AddSubmonoid ((i : ι) → ZMod (p ^ a i)) :=
    ⟨⟨S, hclosed⟩, hzero⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hdecomp : h = ∑ i, (h i).val • (Pi.single i 1 : (i : ι) → ZMod (p ^ a i)) := by
    funext j
    have : NeZero (p ^ a j) := ⟨pow_ne_zero _ hp⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  have hmem : h ∈ T := by
    rw [hdecomp]
    exact sum_mem fun i _ => nsmul_mem (show Pi.single i 1 ∈ T from augY_mem_augIdeal i) _
  exact hmem

omit [DecidableEq ι] in
/-- Any product of more than `M = ∑ᵢ (p ^ aᵢ - 1)` elements of the form `X^h - 1` in
`𝔽_p[∏ᵢ ZMod (p ^ aᵢ)]` vanishes. -/
theorem prod_single_sub_one_eq_zero {κ : Type*} (s : Finset κ)
    (g : κ → (i : ι) → ZMod (p ^ a i)) (hs : ∑ i, (p ^ a i - 1) < s.card) :
    ∏ j ∈ s, (AddMonoidAlgebra.single (g j) (1 : ZMod p) - 1) = 0 := by
  classical
  have hmem : ∏ j ∈ s, (AddMonoidAlgebra.single (g j) (1 : ZMod p) - 1) ∈
      ∏ _j ∈ s, augIdeal p a :=
    Ideal.prod_mem_prod fun j _ => single_sub_one_mem_augIdeal (g j)
  rwa [prod_const, augIdeal_pow_eq_bot hs, Ideal.mem_bot] at hmem
end

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {a : Fin r → ℕ}

/-- Every sequence of length `M + 1` in `∏ᵢ ZMod (p ^ aᵢ)` has a zero set. -/
theorem exists_isZeroSet (u : Fin (∑ i, (p ^ a i - 1) + 1) → (i : Fin r) → ZMod (p ^ a i)) :
    ∃ E : Finset _, E.Nonempty ∧ ∑ j ∈ E, u j = 0 := by
  classical
  by_contra hne
  have h0 : ∏ j ∈ (univ : Finset (Fin (∑ i, (p ^ a i - 1) + 1))),
      (AddMonoidAlgebra.single (u j) (1 : ZMod p) - 1) = 0 :=
    prod_single_sub_one_eq_zero (a := a) univ u (by simp)
  have hexp : ∀ j, AddMonoidAlgebra.single (u j) (1 : ZMod p) - 1 =
      AddMonoidAlgebra.single (u j) 1 + AddMonoidAlgebra.single 0 (-1) := by
    intro j
    rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, sub_eq_add_neg]
  simp_rw [hexp] at h0
  rw [prod_add] at h0
  simp_rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single] at h0
  have hc := congrArg (fun x => AddMonoidAlgebra.coeff x 0) h0
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, sum_const_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_apply',
    Finsupp.single_apply, add_zero] at hc
  rw [sum_eq_single (∅ : Finset _)] at hc
  · simp at hc
  · intro t _ ht
    have hsum : ¬ ∑ i ∈ t, u i = 0 := fun hsum => hne ⟨t, nonempty_iff_ne_empty.mpr ht, hsum⟩
    simp [hsum]
  · simp

end GoldbachOlsonCoordinateProof


theorem Conjectures.Goldbach.Olson1969DavenportConstantPGroups : (letI := Classical.propDecidable;
∀ (p r : ℕ) (e : Fin r → ℕ),
  Nat.Prime p → 1 ≤ r → (∀ i : Fin r, 1 ≤ e i) →
  let M : ℕ := 1 + Finset.sum Finset.univ (fun i : Fin r => p ^ (e i) - 1);
  ∀ (a : Fin M → (∀ i : Fin r, ZMod (p ^ (e i)))),
    ∃ I : Finset (Fin M), I.Nonempty ∧
      ∀ i : Fin r, Finset.sum I (fun k => a k i) = 0) := by
  classical
  dsimp only
  intro p r e hp _ _ a
  letI : Fact p.Prime := ⟨hp⟩
  have bridge {L : ℕ} (hL : L = (∑ i, (p ^ e i - 1)) + 1)
      (u : Fin L → (i : Fin r) → ZMod (p ^ e i)) :
      ∃ I : Finset (Fin L), I.Nonempty ∧ ∀ i, ∑ k ∈ I, u k i = 0 := by
    subst L
    obtain ⟨I, hI, hz⟩ :=
      GoldbachOlsonCoordinateProof.exists_isZeroSet u
    exact ⟨I, hI, fun i => by simpa [Finset.sum_apply] using congrFun hz i⟩
  exact bridge (Nat.add_comm _ _) a
