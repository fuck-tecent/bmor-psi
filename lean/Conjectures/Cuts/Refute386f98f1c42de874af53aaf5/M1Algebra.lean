import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra.ChainComplex

/-!
# Module M1: Algebra, Parity Handshake Certificate, Cellular Chain Complex and Schanuel

Owner: Builder A.
Imports: ONLY `Core` and private helper `M1Algebra.ChainComplex`.
Provides:
1. `parity_certificate_idempotent`: char-2 parity handshake + root protection -> nontrivial idempotent.
2. `torsion_free_of_ker_d2_eq_zero`: cellular chain complex exactness + Schanuel twice -> torsion-free.
3. `ulift_refute_kaplansky_idempotents`: `ULift` universe bridge to the exact target refutation.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ParityHelpers

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_invol {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinvol : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hemp : s = ∅
    · subst hemp
      simp only [Finset.card_empty] at hn
      subst hn
      exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ s := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let s' := (s.erase x).erase (f x)
      have hfx_er : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_er
        omega
      have hlt : s'.card < n := by omega
      have hs'_sub : s' ⊆ s := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hys : y ∈ s := hs'_sub hy
        have hy_ne_fx : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hys⟩⟩
        · intro heq
          apply hy_ne_x
          have := congrArg f heq
          rw [hinvol y hys, hinvol x hx] at this
          exact this
        · intro heq
          apply hy_ne_fx
          have := congrArg f heq
          rw [hinvol y hys] at this
          exact this
      have hev' : Even s'.card :=
        ih s'.card hlt s' hmem'
          (fun y hy => hinvol y (hs'_sub hy))
          (fun y hy => hne y (hs'_sub hy)) rfl
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma zmod2_cast_of_even {n : ℕ} (h : Even n) : (n : ZMod 2) = 0 := by
  rcases h with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination k * h2

private lemma zmod2_cast_of_odd {n : ℕ} (h : Odd n) : (n : ZMod 2) = 1 := by
  rcases h with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination k * h2

/-- Pick a path from base `r` to `x` whenever they lie in the same component, with `[]` at `r`. -/
private noncomputable def pathFromBase {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) (r x : V) : List (SignedLetter S) :=
  letI := Classical.dec (SameComponent Γ r x)
  if x = r then []
  else if h : SameComponent Γ r x then
    Classical.choose (show ∃ w, Γ.follow r w = some x by
      rcases h with ⟨_, w, _, hw⟩; exact ⟨w, hw⟩)
  else []

private lemma pathFromBase_self {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) (r : V) :
    pathFromBase Γ r r = [] := by
  unfold pathFromBase
  simp

private lemma follow_pathFromBase {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) {r x : V}
    (h : SameComponent Γ r x) :
    Γ.follow r (pathFromBase Γ r x) = some x := by
  unfold pathFromBase
  by_cases h1 : x = r
  · subst h1
    simp
  · simp only [h1, ↓reduceIte, h, ↓reduceDIte]
    exact Classical.choose_spec (show ∃ w, Γ.follow r w = some x by
      rcases h with ⟨_, w, _, hw⟩; exact ⟨w, hw⟩)

private lemma evalWord_pathFromBase_step {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) {r x y : V} {l : SignedLetter S}
    (hx : SameComponent Γ r x) (hstep : Γ.step x l = some y) :
    evalWord Γ (pathFromBase Γ r x) * evalLetter Γ l = evalWord Γ (pathFromBase Γ r y) := by
  have hy : SameComponent Γ r y := sameComponent_trans Γ hx (sameComponent_of_step Γ hstep)
  have hfx := follow_pathFromBase Γ hx
  have hfy := follow_pathFromBase Γ hy
  have hfy_inv := Γ.follow_invWord r y (pathFromBase Γ r y) hfy
  have hclosed : Γ.follow r (pathFromBase Γ r x ++ [l] ++ invWord (pathFromBase Γ r y)) = some r := by
    rw [Γ.follow_append, Γ.follow_append, hfx]
    simp [hstep, hfy_inv]
  have hev := evalWord_closed_eq_one Γ r _ hclosed
  rw [evalWord_append, evalWord_append, evalWord_singleton, evalWord_invWord] at hev
  exact mul_inv_eq_one.mp hev

/-- Coefficient of `g` in `(∑ x ∈ A, single (fA x) 1) * (∑ y ∈ Y, single (fY y)⁻¹ 1)`. -/
private lemma coeff_sum_single_mul {V G : Type} [Group G] [DecidableEq V] [DecidableEq G]
    (A Y : Finset V) (fA fY : V → G) (g : G) :
    ((∑ x ∈ A, MonoidAlgebra.single (fA x) (1 : ZMod 2)) *
      (∑ y ∈ Y, MonoidAlgebra.single (fY y)⁻¹ (1 : ZMod 2))).coeff g =
      (((A ×ˢ Y).filter (fun p => fA p.1 * (fY p.2)⁻¹ = g)).card : ZMod 2) := by
  rw [Finset.sum_mul]
  have hmul : ∀ x ∈ A,
      MonoidAlgebra.single (fA x) (1 : ZMod 2) *
        (∑ y ∈ Y, MonoidAlgebra.single (fY y)⁻¹ (1 : ZMod 2)) =
      ∑ y ∈ Y, MonoidAlgebra.single (fA x * (fY y)⁻¹) (1 : ZMod 2) := by
    intro x _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [Finset.sum_congr rfl hmul]
  have hcoeff_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → MonoidAlgebra (ZMod 2) G),
      (∑ i ∈ s, F i).coeff g = ∑ i ∈ s, (F i).coeff g := by
    intro ι s F
    have h1 : (∑ i ∈ s, F i).coeff = ∑ i ∈ s, (F i).coeff := by simp
    rw [h1, finsupp_finset_sum_apply]
  rw [hcoeff_sum]
  simp_rw [hcoeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  split_ifs <;> simp

end ParityHelpers

/-- Char-2 parity handshake certificate (`a b = 1`, `a c = 0`, `c ≠ 0` => nontrivial idempotent `b a`). -/
theorem parity_certificate_idempotent {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V)
    (hnoLoop : ∀ x l, Γ.step x l ≠ some x)
    (xA xB : V)
    (hdiff : ¬ SameComponent Γ xA xB)
    (hEvenA : Even (Γ.outLabels xA).card)
    (hOddAA : ∀ x x' : V, SameComponent Γ xA x → SameComponent Γ xA x' →
      (x, x') ≠ (xA, xA) → Odd ((Γ.outLabels x ∩ Γ.outLabels x').card))
    (hOddAB : ∀ x y : V, SameComponent Γ xA x → SameComponent Γ xB y →
      Odd ((Γ.outLabels x ∩ Γ.outLabels y).card))
    (hRootB : RootProtected Γ xB) :
    ∃ e : MonoidAlgebra (ZMod 2) (ConeGroup Γ), IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  classical
  have _ := hnoLoop
  have _ := hdiff
  let G := ConeGroup Γ
  let A : Finset V := Finset.univ.filter (fun x => SameComponent Γ xA x)
  let B : Finset V := Finset.univ.filter (fun y => SameComponent Γ xB y)
  let gA : V → G := fun x => evalWord Γ (pathFromBase Γ xA x)
  let hB : V → G := fun y => evalWord Γ (pathFromBase Γ xB y)
  have hgA_root : gA xA = 1 := by simp [gA, pathFromBase_self]
  have hhB_root : hB xB = 1 := by simp [hB, pathFromBase_self]
  -- Handshake lemma on `U_g = {(x, y) ∈ A × Y | gA x * (fY y)⁻¹ = g}`
  have handshake : ∀ (rY : V) (g : G),
      let Y : Finset V := Finset.univ.filter (fun y => SameComponent Γ rY y)
      let fY : V → G := fun y => evalWord Γ (pathFromBase Γ rY y)
      let Ug := (A ×ˢ Y).filter (fun p => gA p.1 * (fY p.2)⁻¹ = g)
      Even (∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card) := by
    intro rY g Y fY Ug
    let E : Finset ((V × V) × SignedLetter S) :=
      (Ug ×ˢ (Finset.univ : Finset (SignedLetter S))).filter
        (fun q => q.2 ∈ Γ.outLabels q.1.1 ∩ Γ.outLabels q.1.2)
    have hE_card : E.card = ∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card := by
      have hbi : E.card = ∑ p ∈ Ug,
          ((Finset.univ : Finset (SignedLetter S)).filter
            (fun l => l ∈ Γ.outLabels p.1 ∩ Γ.outLabels p.2)).card := by
        simp only [E, Finset.card_filter, Finset.sum_product]
      rw [hbi]
      refine Finset.sum_congr rfl ?_
      intro p _
      congr 1
      ext l
      simp
    rw [← hE_card]
    let inv : (V × V) × SignedLetter S → (V × V) × SignedLetter S := fun q =>
      match Γ.step q.1.1 q.2, Γ.step q.1.2 q.2 with
      | some x', some y' => ((x', y'), invLetter q.2)
      | _, _ => q
    have hE_step : ∀ q ∈ E, ∃ x' y', Γ.step q.1.1 q.2 = some x' ∧ Γ.step q.1.2 q.2 = some y' := by
      intro q hq
      have hl : q.2 ∈ Γ.outLabels q.1.1 ∩ Γ.outLabels q.1.2 := (Finset.mem_filter.mp hq).2
      rw [Finset.mem_inter, LabeledGraph.outLabels, LabeledGraph.outLabels,
        Finset.mem_filter, Finset.mem_filter] at hl
      rcases Option.isSome_iff_exists.mp hl.1.2 with ⟨x', hx'⟩
      rcases Option.isSome_iff_exists.mp hl.2.2 with ⟨y', hy'⟩
      exact ⟨x', y', hx', hy'⟩
    refine even_card_of_fpf_invol E inv ?_ ?_ ?_
    · intro q hq
      rcases hE_step q hq with ⟨x', y', hx', hy'⟩
      have hqU : q.1 ∈ Ug := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hqAY : q.1 ∈ A ×ˢ Y := (Finset.mem_filter.mp hqU).1
      have hqProd : gA q.1.1 * (fY q.1.2)⁻¹ = g := (Finset.mem_filter.mp hqU).2
      have hcompA : SameComponent Γ xA q.1.1 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hqAY).1).2
      have hcompY : SameComponent Γ rY q.1.2 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hqAY).2).2
      have hcompA' : SameComponent Γ xA x' :=
        sameComponent_trans Γ hcompA (sameComponent_of_step Γ hx')
      have hcompY' : SameComponent Γ rY y' :=
        sameComponent_trans Γ hcompY (sameComponent_of_step Γ hy')
      have hgA' : gA q.1.1 * evalLetter Γ q.2 = gA x' :=
        evalWord_pathFromBase_step Γ hcompA hx'
      have hfY' : fY q.1.2 * evalLetter Γ q.2 = fY y' :=
        evalWord_pathFromBase_step Γ hcompY hy'
      have hprod' : gA x' * (fY y')⁻¹ = g := by
        rw [← hgA', ← hfY', mul_inv_rev, mul_assoc, ← mul_assoc (evalLetter Γ q.2),
          mul_inv_cancel, one_mul, hqProd]
      have hx_back : Γ.step x' (invLetter q.2) = some q.1.1 := Γ.step_symm _ _ _ hx'
      have hy_back : Γ.step y' (invLetter q.2) = some q.1.2 := Γ.step_symm _ _ _ hy'
      have hinv_eq : inv q = ((x', y'), invLetter q.2) := by simp [inv, hx', hy']
      rw [hinv_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hprod'⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompA'⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompY'⟩
      · rw [Finset.mem_inter, LabeledGraph.outLabels, LabeledGraph.outLabels,
          Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by rw [hx_back]; rfl⟩,
          ⟨Finset.mem_univ _, by rw [hy_back]; rfl⟩⟩
    · intro q hq
      rcases hE_step q hq with ⟨x', y', hx', hy'⟩
      have hx_back : Γ.step x' (invLetter q.2) = some q.1.1 := Γ.step_symm _ _ _ hx'
      have hy_back : Γ.step y' (invLetter q.2) = some q.1.2 := Γ.step_symm _ _ _ hy'
      simp [inv, hx', hy', hx_back, hy_back]
    · intro q hq
      rcases hE_step q hq with ⟨x', y', hx', hy'⟩
      intro heq
      have hl : (inv q).2 = q.2 := congrArg Prod.snd heq
      simp only [inv, hx', hy'] at hl
      exact invLetter_ne_self q.2 hl
  let a : MonoidAlgebra (ZMod 2) G := ∑ x ∈ A, MonoidAlgebra.single (gA x) (1 : ZMod 2)
  let b : MonoidAlgebra (ZMod 2) G := ∑ x ∈ A, MonoidAlgebra.single (gA x)⁻¹ (1 : ZMod 2)
  let c : MonoidAlgebra (ZMod 2) G := ∑ y ∈ B, MonoidAlgebra.single (hB y)⁻¹ (1 : ZMod 2)
  -- Show `a * c = 0`
  have hac : a * c = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum_single_mul]
    let Ug := (A ×ˢ B).filter (fun p => gA p.1 * (hB p.2)⁻¹ = g)
    have hev : Even (∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card) := handshake xB g
    have h0 : ((∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ℕ) : ZMod 2) = 0 :=
      zmod2_cast_of_even hev
    rw [Nat.cast_sum] at h0
    have hones : ∑ p ∈ Ug, ((Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ZMod 2) =
        ∑ _p ∈ Ug, (1 : ZMod 2) := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hpAB : p ∈ A ×ˢ B := (Finset.mem_filter.mp hp).1
      have h1 : SameComponent Γ xA p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpAB).1).2
      have h2 : SameComponent Γ xB p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpAB).2).2
      exact zmod2_cast_of_odd (hOddAB p.1 p.2 h1 h2)
    rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
    exact h0
  -- Show `a * b = 1`
  have hab : a * b = 1 := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [coeff_sum_single_mul]
    let Ug := (A ×ˢ A).filter (fun p => gA p.1 * (gA p.2)⁻¹ = g)
    have hev : Even (∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card) := handshake xA g
    have h0 : ((∑ p ∈ Ug, (Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ℕ) : ZMod 2) = 0 :=
      zmod2_cast_of_even hev
    rw [Nat.cast_sum] at h0
    by_cases hg : g = 1
    · subst hg
      rw [MonoidAlgebra.coeff_one_one]
      have hxA_mem : (xA, xA) ∈ Ug := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameComponent_refl Γ xA⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameComponent_refl Γ xA⟩
        · simp [hgA_root]
      rw [← Finset.add_sum_erase _ _ hxA_mem] at h0
      have hfirst : ((Γ.outLabels xA ∩ Γ.outLabels xA).card : ZMod 2) = 0 := by
        rw [Finset.inter_self]
        exact zmod2_cast_of_even hEvenA
      have hrest : ∑ p ∈ Ug.erase (xA, xA), ((Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ZMod 2) =
          ((Ug.erase (xA, xA)).card : ZMod 2) := by
        have hones : ∀ p ∈ Ug.erase (xA, xA),
            ((Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ZMod 2) = 1 := by
          intro p hp
          have hne : p ≠ (xA, xA) := (Finset.mem_erase.mp hp).1
          have hpAA : p ∈ A ×ˢ A := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
          have h1 : SameComponent Γ xA p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpAA).1).2
          have h2 : SameComponent Γ xA p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hpAA).2).2
          exact zmod2_cast_of_odd (hOddAA p.1 p.2 h1 h2 hne)
        rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hfirst, zero_add, hrest] at h0
      have hcard : Ug.card = (Ug.erase (xA, xA)).card + 1 :=
        (Finset.card_erase_add_one hxA_mem).symm
      rw [hcard, Nat.cast_add, Nat.cast_one, h0, zero_add]
    · have hone_g : (1 : MonoidAlgebra (ZMod 2) G).coeff g = 0 := by
        change (MonoidAlgebra.single (1 : G) (1 : ZMod 2)).coeff g = 0
        rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        simp [Ne.symm hg]
      rw [hone_g]
      have hones : ∑ p ∈ Ug, ((Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ZMod 2) =
          (Ug.card : ZMod 2) := by
        have h1 : ∀ p ∈ Ug, ((Γ.outLabels p.1 ∩ Γ.outLabels p.2).card : ZMod 2) = 1 := by
          intro p hp
          have hpAA : p ∈ A ×ˢ A := (Finset.mem_filter.mp hp).1
          have hprod : gA p.1 * (gA p.2)⁻¹ = g := (Finset.mem_filter.mp hp).2
          have hne : p ≠ (xA, xA) := by
            intro heq
            rw [heq, hgA_root, inv_one, mul_one] at hprod
            exact hg hprod.symm
          have hcomp1 : SameComponent Γ xA p.1 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hpAA).1).2
          have hcomp2 : SameComponent Γ xA p.2 :=
            (Finset.mem_filter.mp (Finset.mem_product.mp hpAA).2).2
          exact zmod2_cast_of_odd (hOddAA p.1 p.2 hcomp1 hcomp2 hne)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hones] at h0
      exact h0
  -- Show `c ≠ 0` by evaluating `c.coeff 1 = 1` using `hRootB`
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hc1 : c.coeff 1 = 0 := by rw [hc0]; rfl
    have hcoeff_sum : c.coeff 1 = ∑ y ∈ B, (MonoidAlgebra.single (hB y)⁻¹ (1 : ZMod 2)).coeff 1 := by
      have h1 : c.coeff = ∑ y ∈ B, (MonoidAlgebra.single (hB y)⁻¹ (1 : ZMod 2)).coeff := by
        simp [c]
      rw [h1, finsupp_finset_sum_apply]
    have hxB_mem : xB ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameComponent_refl Γ xB⟩
    rw [hcoeff_sum, Finset.sum_eq_single xB] at hc1
    · rw [hhB_root, inv_one, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc1
      simp at hc1
    · intro y hy hyne
      have hcomp : SameComponent Γ xB y := (Finset.mem_filter.mp hy).2
      have hne1 : hB y ≠ 1 := hRootB y (pathFromBase Γ xB y) (follow_pathFromBase Γ hcomp) hyne
      have hinv_ne1 : (hB y)⁻¹ ≠ 1 := by
        intro h
        exact hne1 (inv_eq_one.mp h)
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp [hinv_ne1]
    · intro h; exact False.elim (h hxB_mem)
  -- Put `e = b * a`: nontrivial idempotent
  refine ⟨b * a, ?_, ?_, ?_⟩
  · change (b * a) * (b * a) = b * a
    calc
      (b * a) * (b * a) = b * (a * b) * a := by rw [mul_assoc, mul_assoc, ← mul_assoc a]
      _ = b * 1 * a := by rw [hab]
      _ = b * a := by rw [mul_one]
  · intro he0
    have h10 : (1 : MonoidAlgebra (ZMod 2) G) = 0 := by
      calc
        (1 : MonoidAlgebra (ZMod 2) G) = (a * b) * (a * b) := by rw [hab, mul_one]
        _ = a * (b * a) * b := by rw [mul_assoc, mul_assoc, ← mul_assoc b]
        _ = a * 0 * b := by rw [he0]
        _ = 0 := by simp
    have hcoeff := congrArg (fun x : MonoidAlgebra (ZMod 2) G => x.coeff 1) h10
    rw [MonoidAlgebra.coeff_one_one, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  · intro he1
    apply hc_ne
    calc
      c = 1 * c := (one_mul c).symm
      _ = (b * a) * c := by rw [he1]
      _ = b * (a * c) := mul_assoc b a c
      _ = b * 0 := by rw [hac]
      _ = 0 := mul_zero b

/-- Exactness of `0 → C₂ → C₁ → C₀ → ℤ → 0` combined with Schanuel's Lemma twice
    shows that `ker ∂₂ = 0` implies `ConeGroup Γ` is torsion-free. -/
theorem torsion_free_of_ker_d2_eq_zero {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V)
    (hker : ∀ z : Chain2 Γ, d2 Γ z = 0 → z = 0) :
    ∀ g : ConeGroup Γ, IsOfFinOrder g → g = 1 :=
  torsion_free_of_ker_d2_eq_zero_aux Γ hker

/-- Universe-lifting bridge from a `Type 0` counterexample over `ZMod 2` to arbitrary
    universes `u_1, u_2`. -/
theorem ulift_refute_kaplansky_idempotents.{u_1, u_2}
    {G : Type} [Group G]
    (htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (he : ∃ e : MonoidAlgebra (ZMod 2) G, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) :
    ¬ (∀ (K : Type u_1) [Field K] (H : Type u_2) [Group H],
      (∀ g : H, IsOfFinOrder g → g = 1) →
      ∀ a : MonoidAlgebra K H, IsIdempotentElem a → a = 0 ∨ a = 1) := by
  intro hAll
  rcases he with ⟨e, hidem, hne0, hne1⟩
  let K : Type u_1 := ULift.{u_1} (ZMod 2)
  let H : Type u_2 := ULift.{u_2} G
  let upK : ZMod 2 →+* K :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let downK : K →+* ZMod 2 :=
    { toFun := ULift.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let upH : G →* H :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let downH : H →* G :=
    { toFun := ULift.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let Φ : MonoidAlgebra (ZMod 2) G →+* MonoidAlgebra K H :=
    MonoidAlgebra.liftNCRingHom
      (MonoidAlgebra.singleOneRingHom.comp upK)
      ((MonoidAlgebra.of K H).comp upH)
      (fun r g => by
        change MonoidAlgebra.single (1 : H) (upK r) * MonoidAlgebra.single (upH g) (1 : K) =
          MonoidAlgebra.single (upH g) (1 : K) * MonoidAlgebra.single (1 : H) (upK r)
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          one_mul, mul_one, mul_one, one_mul])
  let Ψ : MonoidAlgebra K H →+* MonoidAlgebra (ZMod 2) G :=
    MonoidAlgebra.liftNCRingHom
      (MonoidAlgebra.singleOneRingHom.comp downK)
      ((MonoidAlgebra.of (ZMod 2) G).comp downH)
      (fun r g => by
        change MonoidAlgebra.single (1 : G) (downK r) * MonoidAlgebra.single (downH g) (1 : ZMod 2) =
          MonoidAlgebra.single (downH g) (1 : ZMod 2) * MonoidAlgebra.single (1 : G) (downK r)
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          one_mul, mul_one, mul_one, one_mul])
  have hΨΦ : ∀ x : MonoidAlgebra (ZMod 2) G, Ψ (Φ x) = x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g r =>
      have h1 : Φ (MonoidAlgebra.single g r) = MonoidAlgebra.single (ULift.up g) (ULift.up r) := by
        simp [Φ, upK, upH, MonoidAlgebra.single_mul_single]
      have h2 : Ψ (MonoidAlgebra.single (ULift.up g) (ULift.up r)) = MonoidAlgebra.single g r := by
        simp [Ψ, downK, downH, MonoidAlgebra.single_mul_single]
      rw [h1, h2]
  have hΦ_inj : Function.Injective Φ := fun x y h => by
    have := congrArg Ψ h
    rwa [hΨΦ, hΨΦ] at this
  have htfH : ∀ g : H, IsOfFinOrder g → g = 1 := by
    intro g hg
    have hdown : IsOfFinOrder (downH g) := by
      rcases isOfFinOrder_iff_pow_eq_one.mp hg with ⟨n, hn, hpow⟩
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [← map_pow, hpow, map_one]
    have h1 : g.down = 1 := htf g.down hdown
    cases g
    exact congrArg ULift.up h1
  have hidem' : IsIdempotentElem (Φ e) := by
    change Φ e * Φ e = Φ e
    rw [← map_mul, hidem]
  rcases hAll K H htfH (Φ e) hidem' with h0 | h1
  · exact hne0 (hΦ_inj (h0.trans (map_zero Φ).symm))
  · exact hne1 (hΦ_inj (h1.trans (map_one Φ).symm))

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M1Algebra
