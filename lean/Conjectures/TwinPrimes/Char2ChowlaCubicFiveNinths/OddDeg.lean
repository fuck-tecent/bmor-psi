import Conjectures.TwinPrimes.Char2ChowlaCubicFiveNinths.Moments

/-
Ported from CappuChira/fq-char2-full-chowla-collapse and
CappuChira/fq-char2-chowla-monodromy (MIT License, Copyright (c) 2026 CappuChira).
-/

namespace Char2Chowla.Part18b2

open Finset Polynomial

section WalshToDefectBridge

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

omit [Fintype E] in
private lemma eq_of_add_zero {a b : E} (h : a + b = 0) : a = b :=
  (Char2Chowla.Part17b.add_eq_zero_iff_eq a b).mp h

private lemma rt2_ne_zero {z : E} (hz : z ≠ 0) : (Part2.frobEquiv E).symm z ≠ 0 := by
  intro h0
  apply hz
  rw [← Part2.frobEquiv_symm_sq z, h0]
  ring

omit [Fintype E] in
private lemma artin_schreier_eq_iff (z γ : E) :
    z ^ 2 + z = γ ^ 2 + γ ↔ z = γ ∨ z = γ + 1 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hfac : (z + γ) * (z + γ + 1) = (z ^ 2 + z) + (γ ^ 2 + γ) := by
    calc (z + γ) * (z + γ + 1)
        = (z ^ 2 + z) + (γ ^ 2 + γ) + 2 * (z * γ) := by ring
      _ = (z ^ 2 + z) + (γ ^ 2 + γ) := by rw [h2E, zero_mul, add_zero]
  constructor
  · intro hz
    have h0 : (z + γ) * (z + γ + 1) = 0 := by
      rw [hfac, hz, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; exact eq_of_add_zero h1
    · right
      have h2' : z + (γ + 1) = 0 := by linear_combination h2
      exact eq_of_add_zero h2'
  · rintro (rfl | rfl)
    · rfl
    · calc (γ + 1) ^ 2 + (γ + 1) = γ ^ 2 + γ + 2 * (γ + 1) := by ring
        _ = γ ^ 2 + γ := by rw [h2E, zero_mul, add_zero]

-- The half-space `{y : tr y = 0}` has cardinality `|E| / 2`.
omit [CharP E 2] in
lemma two_mul_card_ker_tr (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) :
    2 * (Finset.univ.filter (fun y : E => tr y = 0)).card = Fintype.card E := by
  set A := Finset.univ.filter (fun y : E => tr y = 0)
  set B := Finset.univ.filter (fun y : E => ¬ (tr y = 0))
  have htot : A.card + B.card = Fintype.card E := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun y : E => tr y = 0)
    rwa [Finset.card_univ] at h
  have hsign : (A.card : ℤ) = (B.card : ℤ) := by
    have hsum0 : (∑ y : E, Part2.signZ2 (tr (1 * y))) = 0 := by
      rw [Part2.sum_signZ2_mul tr htr_ne 1]
      simp
    simp only [one_mul] at hsum0
    have hsp : (∑ y : E, Part2.signZ2 (tr y)) =
        (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) +
          (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold Part2.signZ2
      by_cases h : tr y = 0 <;> simp [h]
    have hA' : (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) = (A.card : ℤ) := by
      rw [Finset.sum_boole]
    have hB' : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) = -(B.card : ℤ) := by
      have h1 : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) =
          -∑ y : E, (if ¬ (tr y = 0) then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> ring
      rw [h1, Finset.sum_boole]
    rw [hsp, hA', hB'] at hsum0
    linarith
  have hAB : A.card = B.card := Int.ofNat.inj hsign
  omega

/-- **Additive Hilbert 90 (Artin–Schreier exactness) in characteristic 2.**
Every trace-zero element is of the form `γ² + γ`. -/
theorem artin_schreier_surj_ker_tr (tr : E →+ ZMod 2)
    (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0) (y : E) :
    tr y = 0 ↔ ∃ γ : E, γ ^ 2 + γ = y := by
  constructor
  · intro hy
    set K := Finset.univ.filter (fun z : E => tr z = 0)
    set Im := Finset.univ.image (fun γ : E => γ ^ 2 + γ)
    have hsub : Im ⊆ K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Part2.tr_artin_schreier_zero tr htr_sq γ⟩
    have hfib : ∀ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card = 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ₀, _, rfl⟩
      have hset : Finset.univ.filter (fun γ : E => γ ^ 2 + γ = γ₀ ^ 2 + γ₀) = {γ₀, γ₀ + 1} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact artin_schreier_eq_iff γ γ₀
      have hne : γ₀ ≠ γ₀ + 1 := by
        intro h
        have h1 : (1 : E) = 0 := Part18b1.add_eq_zero_of_eq h
        exact one_ne_zero h1
      rw [hset, Finset.card_pair hne]
    have hcard_im : 2 * Im.card = Fintype.card E := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun γ : E => γ ^ 2 + γ) (s := (Finset.univ : Finset E)) (t := Im)
        (fun γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ γ))
      rw [Finset.card_univ] at h
      have h2 : (∑ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card) =
          Im.card * 2 := by
        rw [Finset.sum_congr rfl (fun z hz => hfib z hz), Finset.sum_const, smul_eq_mul]
      omega
    have hcard_eq : Im.card = K.card := by
      have hK : 2 * K.card = Fintype.card E := two_mul_card_ker_tr tr htr_ne
      omega
    have hEq : Im = K := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hyK : y ∈ Im := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rcases Finset.mem_image.mp hyK with ⟨γ, _, hγ⟩
    exact ⟨γ, hγ⟩
  · rintro ⟨γ, rfl⟩
    exact Part2.tr_artin_schreier_zero tr htr_sq γ

end WalshToDefectBridge

section OddDegFourthMoment

/-- Whenever `tr (1) = 1` (e.g. `Odd P.natDegree`), `Y² + Y + 1 ≠ 0` for all `Y ∈ E`. -/
theorem no_quad_root_of_tr_one {E : Type*} [Field E] [CharP E 2]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr1 : tr 1 = 1) (Y : E) :
    Y ^ 2 + Y + 1 ≠ 0 := by
  intro h0
  have ht := congrArg tr h0
  rw [map_add, map_zero, Part2.tr_artin_schreier_zero tr htr_sq Y, zero_add, htr1] at ht
  exact absurd ht (by decide)

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

-- Under `∀ Y, Y² + Y + 1 ≠ 0`, cubing `x ↦ x³` is injective on `E`.
omit [Fintype E] in
theorem pow_three_injective_of_no_quad_root (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) :
    Function.Injective (fun x : E => x ^ 3) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by decide : 3 ≠ 0)] at hab
    exact hne (by rw [eq_zero_of_pow_eq_zero hab, hb])
  have hfac : (a + b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
    calc (a + b) * (a ^ 2 + a * b + b ^ 2)
        = a ^ 3 + b ^ 3 + 2 * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h2E, zero_mul, add_zero]
      _ = 0 := by rw [hab, CharTwo.add_self_eq_zero]
  have hab_ne : a + b ≠ 0 := fun h0 => hne ((Part17b.add_eq_zero_iff_eq a b).mp h0)
  have hq : a ^ 2 + a * b + b ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hab_ne
  apply hno (a / b)
  have hdiv : (a / b) ^ 2 + a / b + 1 = (a ^ 2 + a * b + b ^ 2) / b ^ 2 := by
    field_simp [hb0]
  rw [hdiv, hq, zero_div]

/-- The cube-root equivalence `x ↦ x³` on a finite char-2 field with `Y² + Y + 1 ≠ 0`. -/
noncomputable def cubeEquiv (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) : E ≃ E :=
  Equiv.ofBijective (fun x : E => x ^ 3)
    ((Finite.injective_iff_bijective).mp (pow_three_injective_of_no_quad_root hno))

lemma cubeEquiv_symm_cube (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (z : E) :
    ((cubeEquiv hno).symm z) ^ 3 = z :=
  (cubeEquiv hno).apply_symm_apply z

/-- Route B rational invariant `x_Y = 1 + Y + Y²` and `H(x) = (1 + x)² / x³`. -/
def xOf (Y : E) : E := 1 + Y + Y ^ 2

noncomputable def Hval (x : E) : E := (1 + x) ^ 2 / x ^ 3

omit [CharP E 2] [Fintype E] in
lemma xOf_ne_zero (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (Y : E) : xOf Y ≠ 0 := by
  unfold xOf
  intro h
  apply hno Y
  linear_combination h

-- The cubic value identity `F_b((b / x_Y) Y) = b³ H(x_Y)`.
omit [Fintype E] in
lemma cubic_val_eq_cube_mul_Hval {b Y : E} (hx : xOf Y ≠ 0) :
    (b / xOf Y * Y) ^ 3 + b * (b / xOf Y * Y) ^ 2 = b ^ 3 * Hval (xOf Y) := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have h1x : (1 + xOf Y) ^ 2 = Y ^ 2 + Y ^ 4 := by
    unfold xOf
    calc (1 + (1 + Y + Y ^ 2)) ^ 2
        = Y ^ 2 + Y ^ 4 + 2 * (2 + 2 * Y + 2 * Y ^ 2 + Y ^ 3) := by ring
      _ = Y ^ 2 + Y ^ 4 := by rw [h2E, zero_mul, add_zero]
  have hnum : Y ^ 3 + xOf Y * Y ^ 2 = Y ^ 2 + Y ^ 4 := by
    unfold xOf
    calc Y ^ 3 + (1 + Y + Y ^ 2) * Y ^ 2
        = Y ^ 2 + Y ^ 4 + 2 * Y ^ 3 := by ring
      _ = Y ^ 2 + Y ^ 4 := by rw [h2E, zero_mul, add_zero]
  unfold Hval
  rw [h1x]
  field_simp [hx]
  linear_combination b ^ 3 * hnum

/-- Each fibre `{Y : x_Y = x}` has cardinality at most `2`. -/
lemma card_xOf_fiber_le_two (x : E) :
    (Finset.univ.filter (fun Y : E => xOf Y = x)).card ≤ 2 := by
  set F := Finset.univ.filter (fun Y : E => xOf Y = x)
  by_cases hne : F.Nonempty
  · obtain ⟨Y₀, hY₀⟩ := hne
    have hx0 : 1 + Y₀ + Y₀ ^ 2 = x := (Finset.mem_filter.mp hY₀).2
    have hsub : F ⊆ {Y₀, Y₀ + 1} := by
      intro Y hY
      have hxY : 1 + Y + Y ^ 2 = x := (Finset.mem_filter.mp hY).2
      have heq : Y ^ 2 + Y = Y₀ ^ 2 + Y₀ := by
        have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
        have hsum : (Y ^ 2 + Y) + (Y₀ ^ 2 + Y₀) = 0 := by
          calc (Y ^ 2 + Y) + (Y₀ ^ 2 + Y₀)
              = (1 + Y + Y ^ 2) + (1 + Y₀ + Y₀ ^ 2) - 2 := by ring
            _ = (x + x) - 0 := by rw [hxY, hx0, h2E]
            _ = 0 := by rw [CharTwo.add_self_eq_zero, sub_self]
        exact (Part17b.add_eq_zero_iff_eq _ _).mp hsum
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (artin_schreier_eq_iff Y Y₀).mp heq
    calc F.card ≤ ({Y₀, Y₀ + 1} : Finset E).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- For each fixed `x' ≠ 0`, at most `3` elements `x ≠ 0` satisfy `H(x) = H(x')`. -/
lemma card_Hval_eq_le_three {x' : E} (hx' : x' ≠ 0) :
    (Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x')).card ≤ 3 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  let P : E[X] := C (1 + x' ^ 2) * X ^ 3 + C (x' ^ 3) * X ^ 2 + C (x' ^ 3)
  have hP0 : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hev
    exact pow_ne_zero 3 hx' hev
  have hPdeg : P.natDegree ≤ 3 := by
    calc P.natDegree
        ≤ max (C (1 + x' ^ 2) * X ^ 3 + C (x' ^ 3) * X ^ 2).natDegree (C (x' ^ 3)).natDegree :=
          natDegree_add_le _ _
      _ ≤ max (max (C (1 + x' ^ 2) * X ^ 3).natDegree (C (x' ^ 3) * X ^ 2).natDegree) 0 := by
          refine max_le_max (natDegree_add_le _ _) (by simp)
      _ ≤ max (max 3 2) 0 := by
          refine max_le_max (max_le_max ?_ ?_) le_rfl
          · exact (natDegree_C_mul_le _ _).trans (by simp)
          · exact (natDegree_C_mul_le _ _).trans (by simp)
      _ = 3 := by decide
  have hsub : Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x') ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨_, hx0, hH⟩ := Finset.mem_filter.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    unfold Hval at hH
    have hmul : (1 + x) ^ 2 * x' ^ 3 = (1 + x') ^ 2 * x ^ 3 :=
      (div_eq_div_iff (pow_ne_zero 3 hx0) (pow_ne_zero 3 hx')).mp hH
    have hsq1 : (1 + x) ^ 2 = 1 + x ^ 2 := by rw [CharTwo.add_sq, one_pow]
    have hsq2 : (1 + x') ^ 2 = 1 + x' ^ 2 := by rw [CharTwo.add_sq, one_pow]
    rw [hsq1, hsq2] at hmul
    have hsum : (1 + x ^ 2) * x' ^ 3 + (1 + x' ^ 2) * x ^ 3 = 0 := by
      rw [hmul, CharTwo.add_self_eq_zero]
    linear_combination hsum
  calc (Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x')).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 3 := hPdeg

/-- For each fixed `Y'`, at most `6` elements `Y` satisfy `H(x_Y) = H(x_{Y'})`. -/
lemma card_Hval_xOf_eq_le_six (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (Y' : E) :
    (Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))).card ≤ 6 := by
  set S := Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))
  set Xset := Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval (xOf Y'))
  have hmaps : ∀ Y ∈ S, xOf Y ∈ Xset := by
    intro Y hY
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, xOf_ne_zero hno Y, (Finset.mem_filter.mp hY).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hle : (∑ x ∈ Xset, (S.filter (fun Y : E => xOf Y = x)).card) ≤ ∑ _x ∈ Xset, 2 := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    calc (S.filter (fun Y : E => xOf Y = x)).card
        ≤ (Finset.univ.filter (fun Y : E => xOf Y = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ 2 := card_xOf_fiber_le_two x
  calc (∑ x ∈ Xset, (S.filter (fun Y : E => xOf Y = x)).card)
      ≤ ∑ _x ∈ Xset, 2 := hle
    _ = Xset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 (card_Hval_eq_le_three (xOf_ne_zero hno Y'))
    _ = 6 := rfl

/-- Total number of colliding pairs `(Y₁, Y₂)` with `H(x_{Y₁}) = H(x_{Y₂})` is at most `6 q`. -/
lemma card_bad_Hval_pairs_le (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) :
    (Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card ≤
      6 * Fintype.card E := by
  set Bad := Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (s := Bad) (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have hle : (∑ Y' : E, (Bad.filter (fun p : E × E => p.2 = Y')).card) ≤
      ∑ _Y' : E, 6 := by
    refine Finset.sum_le_sum (fun Y' _ => ?_)
    have hbij : (Bad.filter (fun p : E × E => p.2 = Y')).card =
        (Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))).card := by
      refine Finset.card_bij (fun (p : E × E) _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpB, hp2⟩ := Finset.mem_filter.mp hp
        have hH := (Finset.mem_filter.mp hpB).2
        rw [hp2] at hH
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
      · intro p1 hp1 p2 hp2 h1
        exact Prod.ext h1 ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
      · intro Y hY
        refine ⟨(Y, Y'), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2⟩, rfl⟩
    rw [hbij]
    exact card_Hval_xOf_eq_le_six hno Y'
  calc (∑ Y' : E, (Bad.filter (fun p : E × E => p.2 = Y')).card)
      ≤ ∑ _Y' : E, 6 := hle
    _ = Fintype.card E * 6 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 6 * Fintype.card E := by ring

/-- The quadruple set `QuadSet b ξ` counting `∑_c (N_b(c))₂ (N_b(c + ξ))₂`. -/
noncomputable def QuadSet (b ξ : E) : Finset ((E × E) × (E × E)) :=
  Finset.univ.filter (fun q : (E × E) × (E × E) =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      q.1.1 ^ 3 + b * q.1.1 ^ 2 = q.1.2 ^ 3 + b * q.1.2 ^ 2 ∧
      q.2.1 ^ 3 + b * q.2.1 ^ 2 = q.2.2 ^ 3 + b * q.2.2 ^ 2 ∧
      q.2.1 ^ 3 + b * q.2.1 ^ 2 = q.1.1 ^ 3 + b * q.1.1 ^ 2 + ξ)

omit [CharP E 2] in
lemma mem_QuadSet {b ξ t1 t2 t3 t4 : E} :
    ((t1, t2), (t3, t4)) ∈ QuadSet b ξ ↔
      t1 ≠ t2 ∧ t3 ≠ t4 ∧
        t1 ^ 3 + b * t1 ^ 2 = t2 ^ 3 + b * t2 ^ 2 ∧
        t3 ^ 3 + b * t3 ^ 2 = t4 ^ 3 + b * t4 ^ 2 ∧
        t3 ^ 3 + b * t3 ^ 2 = t1 ^ 3 + b * t1 ^ 2 + ξ := by
  simp [QuadSet]

omit [CharP E 2] in
lemma sum_fall2Z_mul_fall2Z_eq_card_QuadSet (b ξ : E) :
    (∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ((QuadSet b ξ).card : ℤ) := by
  have hsum : (∑ c : E,
      Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ((∑ c : E, ((Part18b1.Nset b c).offDiag).card *
        ((Part18b1.Nset b (c + ξ)).offDiag).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Part18b1.fall2Z_Nbc, Part18b1.fall2Z_Nbc, Nat.cast_mul]
  rw [hsum]
  congr 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun q : (E × E) × (E × E) => q.1.1 ^ 3 + b * q.1.1 ^ 2)
    (s := QuadSet b ξ) (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.card_product]
  refine Finset.card_bij (fun (q : (E × E) × (E × E)) _ => q) ?_ ?_ ?_
  · intro ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ hq
    rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hq
    obtain ⟨⟨hm1, hm2, hne1⟩, ⟨hm3, hm4, hne2⟩⟩ := hq
    rw [Part18b1.mem_Nset] at hm1 hm2 hm3 hm4
    refine Finset.mem_filter.mpr ⟨mem_QuadSet.mpr ⟨hne1, hne2, hm1.trans hm2.symm,
      hm3.trans hm4.symm, hm3.trans (by rw [hm1])⟩, hm1⟩
  · intro _ _ _ _ h; exact h
  · intro ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ hq
    obtain ⟨hqQ, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne1, hne2, h1, h2, h3⟩ := mem_QuadSet.mp hqQ
    refine ⟨((t1, t2), (t3, t4)), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag]
    simp only [Part18b1.mem_Nset]
    exact ⟨⟨hqc, h1.symm.trans hqc, hne1⟩, ⟨h3.trans (by rw [hqc]), h2.symm.trans (h3.trans (by rw [hqc])), hne2⟩⟩

/-- Route B exact bijection: `∑_b |QuadSet b ξ| = #{(Y₁, Y₂) : H(x_{Y₁}) ≠ H(x_{Y₂})}`. -/
lemma sum_card_QuadSet_eq_good_pairs (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    (Finset.univ.filter (fun p : E × E => Hval (xOf p.1) ≠ Hval (xOf p.2))).card =
      ∑ b : E, (QuadSet b ξ).card := by
  let : DecidableEq (E × E) := Classical.decEq (E × E)
  let : DecidableEq ((E × E) × (E × E)) := Classical.decEq ((E × E) × (E × E))
  rw [Part18b1.sum_card_fst (fun b : E => QuadSet b ξ)]
  let bOf : E × E → E := fun p =>
    (cubeEquiv hno).symm (ξ / (Hval (xOf p.1) + Hval (xOf p.2)))
  let s1Of : E × E → E := fun p => bOf p / xOf p.1
  let s2Of : E × E → E := fun p => bOf p / xOf p.2
  refine Finset.card_bij
    (fun (p : E × E) _ =>
      (bOf p, ((s1Of p * p.1, s1Of p * p.1 + s1Of p),
               (s2Of p * p.2, s2Of p * p.2 + s2Of p)))) ?_ ?_ ?_
  · intro p hp
    have hHne : Hval (xOf p.1) ≠ Hval (xOf p.2) := (Finset.mem_filter.mp hp).2
    have hΔ : Hval (xOf p.1) + Hval (xOf p.2) ≠ 0 :=
      fun h0 => hHne ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hb3 : (bOf p) ^ 3 = ξ / (Hval (xOf p.1) + Hval (xOf p.2)) :=
      cubeEquiv_symm_cube hno _
    have hb0 : bOf p ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hb3
      exact div_ne_zero hξ hΔ hb3.symm
    have hx1 : xOf p.1 ≠ 0 := xOf_ne_zero hno p.1
    have hx2 : xOf p.2 ≠ 0 := xOf_ne_zero hno p.2
    have hs1 : s1Of p ≠ 0 := div_ne_zero hb0 hx1
    have hs2 : s2Of p ≠ 0 := div_ne_zero hb0 hx2
    have hb1 : bOf p = s1Of p + s1Of p * p.1 + (s1Of p * p.1) ^ 2 / s1Of p := by
      dsimp only [s1Of]
      have hmul : bOf p / xOf p.1 * xOf p.1 = bOf p := div_mul_cancel₀ _ hx1
      calc bOf p = bOf p / xOf p.1 * (1 + p.1 + p.1 ^ 2) := hmul.symm
        _ = bOf p / xOf p.1 + bOf p / xOf p.1 * p.1 +
              (bOf p / xOf p.1 * p.1) ^ 2 / (bOf p / xOf p.1) := by
            field_simp [hs1, hx1]
    have hb2 : bOf p = s2Of p + s2Of p * p.2 + (s2Of p * p.2) ^ 2 / s2Of p := by
      dsimp only [s2Of]
      have hmul : bOf p / xOf p.2 * xOf p.2 = bOf p := div_mul_cancel₀ _ hx2
      calc bOf p = bOf p / xOf p.2 * (1 + p.2 + p.2 ^ 2) := hmul.symm
        _ = bOf p / xOf p.2 + bOf p / xOf p.2 * p.2 +
              (bOf p / xOf p.2 * p.2) ^ 2 / (bOf p / xOf p.2) := by
            field_simp [hs2, hx2]
    have hval1 : (s1Of p * p.1) ^ 3 + bOf p * (s1Of p * p.1) ^ 2 =
        (bOf p) ^ 3 * Hval (xOf p.1) := cubic_val_eq_cube_mul_Hval hx1
    have hval2 : (s2Of p * p.2) ^ 3 + bOf p * (s2Of p * p.2) ^ 2 =
        (bOf p) ^ 3 * Hval (xOf p.2) := cubic_val_eq_cube_mul_Hval hx2
    have hdiff : (bOf p) ^ 3 * Hval (xOf p.2) = (bOf p) ^ 3 * Hval (xOf p.1) + ξ := by
      have hsum : (bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2) = ξ := by
        calc (bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2)
            = (bOf p) ^ 3 * (Hval (xOf p.1) + Hval (xOf p.2)) := by ring
          _ = ξ / (Hval (xOf p.1) + Hval (xOf p.2)) * (Hval (xOf p.1) + Hval (xOf p.2)) := by
              rw [hb3]
          _ = ξ := div_mul_cancel₀ ξ hΔ
      calc (bOf p) ^ 3 * Hval (xOf p.2)
          = (bOf p) ^ 3 * Hval (xOf p.1) +
              ((bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2)) := by
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = (bOf p) ^ 3 * Hval (xOf p.1) + ξ := by rw [hsum]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_QuadSet.mpr ?_⟩
    exact ⟨fun h => hs1 (Part18b1.add_eq_zero_of_eq h),
      fun h => hs2 (Part18b1.add_eq_zero_of_eq h),
      (Part18b1.pair_root_eq hs1 hb1).symm,
      (Part18b1.pair_root_eq hs2 hb2).symm,
      by rw [hval1, hval2]; exact hdiff⟩
  · intro p1 hp1 p2 hp2 h
    have hH1 : Hval (xOf p1.1) ≠ Hval (xOf p1.2) := (Finset.mem_filter.mp hp1).2
    have hΔ1 : Hval (xOf p1.1) + Hval (xOf p1.2) ≠ 0 :=
      fun h0 => hH1 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hb10 : bOf p1 ≠ 0 := by
      intro h0
      have hb3 := cubeEquiv_symm_cube hno (ξ / (Hval (xOf p1.1) + Hval (xOf p1.2)))
      change (bOf p1) ^ 3 = _ at hb3
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hb3
      exact div_ne_zero hξ hΔ1 hb3.symm
    have hs1 : s1Of p1 ≠ 0 := div_ne_zero hb10 (xOf_ne_zero hno p1.1)
    have hs2 : s2Of p1 ≠ 0 := div_ne_zero hb10 (xOf_ne_zero hno p1.2)
    have hpair := Prod.mk.inj (Prod.mk.inj h).2
    have h1 := Prod.mk.inj hpair.1
    have h2 := Prod.mk.inj hpair.2
    have hs1eq : s1Of p1 = s1Of p2 := by
      have ha : s1Of p1 * p1.1 + (s1Of p1 * p1.1 + s1Of p1) =
          s1Of p2 * p2.1 + (s1Of p2 * p2.1 + s1Of p2) := congrArg₂ (· + ·) h1.1 h1.2
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using ha
    have hs2eq : s2Of p1 = s2Of p2 := by
      have ha : s2Of p1 * p1.2 + (s2Of p1 * p1.2 + s2Of p1) =
          s2Of p2 * p2.2 + (s2Of p2 * p2.2 + s2Of p2) := congrArg₂ (· + ·) h2.1 h2.2
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using ha
    have hY1 : p1.1 = p2.1 := mul_left_cancel₀ hs1 (h1.1.trans (by rw [hs1eq]))
    have hY2 : p1.2 = p2.2 := mul_left_cancel₀ hs2 (h2.1.trans (by rw [hs2eq]))
    exact Prod.ext hY1 hY2
  · intro ⟨b, ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩⟩ hq
    obtain ⟨hne1, hne2, h1, h2, h3⟩ := mem_QuadSet.mp (Finset.mem_filter.mp hq).2
    set s1 := t1 + t2
    set s2 := t3 + t4
    have hs1 : s1 ≠ 0 := fun h0 => hne1 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hs2 : s2 ≠ 0 := fun h0 => hne2 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    set Y1 := t1 / s1
    set Y2 := t3 / s2
    have hx1 : xOf Y1 ≠ 0 := xOf_ne_zero hno Y1
    have hx2 : xOf Y2 ≠ 0 := xOf_ne_zero hno Y2
    have hb1 : b = s1 * xOf Y1 := by
      have hp : b = s1 + t1 + t1 ^ 2 / s1 := Part18b1.pair_b_eq hne1 h1
      dsimp only [Y1, xOf]
      rw [hp]
      field_simp [hs1]
    have hb2 : b = s2 * xOf Y2 := by
      have hp : b = s2 + t3 + t3 ^ 2 / s2 := Part18b1.pair_b_eq hne2 h2
      dsimp only [Y2, xOf]
      rw [hp]
      field_simp [hs2]
    have hs1b : s1 = b / xOf Y1 := (eq_div_iff hx1).mpr hb1.symm
    have hs2b : s2 = b / xOf Y2 := (eq_div_iff hx2).mpr hb2.symm
    have ht1 : t1 = b / xOf Y1 * Y1 := by
      rw [← hs1b]; dsimp only [Y1]; exact (mul_div_cancel₀ t1 hs1).symm
    have ht3 : t3 = b / xOf Y2 * Y2 := by
      rw [← hs2b]; dsimp only [Y2]; exact (mul_div_cancel₀ t3 hs2).symm
    have hv1 : t1 ^ 3 + b * t1 ^ 2 = b ^ 3 * Hval (xOf Y1) := by
      rw [ht1]; exact cubic_val_eq_cube_mul_Hval hx1
    have hv2 : t3 ^ 3 + b * t3 ^ 2 = b ^ 3 * Hval (xOf Y2) := by
      rw [ht3]; exact cubic_val_eq_cube_mul_Hval hx2
    have hsum : b ^ 3 * (Hval (xOf Y1) + Hval (xOf Y2)) = ξ := by
      calc b ^ 3 * (Hval (xOf Y1) + Hval (xOf Y2))
          = (t1 ^ 3 + b * t1 ^ 2) + (t3 ^ 3 + b * t3 ^ 2) := by rw [hv1, hv2]; ring
        _ = (t1 ^ 3 + b * t1 ^ 2) + (t1 ^ 3 + b * t1 ^ 2 + ξ) := by rw [h3]
        _ = ξ := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hΔ : Hval (xOf Y1) + Hval (xOf Y2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsum; exact hξ hsum.symm
    have hHne : Hval (xOf Y1) ≠ Hval (xOf Y2) :=
      fun h => hΔ (by rw [h, CharTwo.add_self_eq_zero])
    refine ⟨(Y1, Y2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHne⟩, ?_⟩
    have hbeq : bOf (Y1, Y2) = b := by
      apply pow_three_injective_of_no_quad_root hno
      change (bOf (Y1, Y2)) ^ 3 = b ^ 3
      rw [cubeEquiv_symm_cube hno]
      dsimp only
      rw [div_eq_iff hΔ]
      exact hsum.symm
    have hs1eq : s1Of (Y1, Y2) = s1 := by dsimp only [s1Of]; rw [hbeq, hs1b]
    have hs2eq : s2Of (Y1, Y2) = s2 := by dsimp only [s2Of]; rw [hbeq, hs2b]
    refine Prod.ext hbeq (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · rw [hs1eq]; exact mul_div_cancel₀ t1 hs1
    · rw [hs1eq, mul_div_cancel₀ t1 hs1]; dsimp only [s1]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [hs2eq]; exact mul_div_cancel₀ t3 hs2
    · rw [hs2eq, mul_div_cancel₀ t3 hs2]; dsimp only [s2]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Obligation (O3) — Elementary odd-degree fourth-moment bound `S₂₂ ≥ q² − 6q`.** -/
theorem sum_fall2Z_mul_fall2Z_ge (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    (Fintype.card E : ℤ) ^ 2 - 6 * (Fintype.card E : ℤ) ≤
      ∑ b : E, ∑ c : E,
        Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ)) := by
  simp_rw [sum_fall2Z_mul_fall2Z_eq_card_QuadSet]
  rw [← Nat.cast_sum, ← sum_card_QuadSet_eq_good_pairs hno hξ]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (E × E)))
    (p := fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have hbad := card_bad_Hval_pairs_le hno
  have hsplitZ :
      ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) +
        ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) ≠ Hval (xOf p.2))).card : ℤ) =
        (Fintype.card E : ℤ) ^ 2 := by
    have h' : ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) +
        ((Finset.univ.filter (fun p : E × E => ¬ Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) =
        ((Fintype.card E * Fintype.card E : ℕ) : ℤ) := by exact_mod_cast hsplit
    push_cast at h'
    linarith
  have hbadZ :
      ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) ≤
        6 * (Fintype.card E : ℤ) := by exact_mod_cast hbad
  linarith

-- Trivial upper bound `lineDefect N ξ ≤ q − 1` (each nonzero `b` contributes at most `1`).
omit [CharP E 2] in
theorem lineDefect_le (N : E → E → ℤ) (ξ : E) :
    Part18b1.lineDefect N ξ ≤ (Fintype.card E : ℤ) - 1 := by
  unfold Part18b1.lineDefect
  have hle : (∑ b : E, (if b = 0 then (0 : ℤ)
      else (if N b ξ = 1 then 1 else 0) - (if N b ξ = 0 then 1 else 0))) ≤
      ∑ b : E, (if b = 0 then (0 : ℤ) else 1) := by
    refine Finset.sum_le_sum (fun b _ => ?_)
    split_ifs <;> omega
  have hrhs : (∑ b : E, (if b = 0 then (0 : ℤ) else 1)) = (Fintype.card E : ℤ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
    simp only [↓reduceIte, zero_add]
    have hcongr : (∑ b ∈ Finset.univ.erase (0 : E), (if b = 0 then (0 : ℤ) else 1)) =
        ∑ _b ∈ Finset.univ.erase (0 : E), (1 : ℤ) :=
      Finset.sum_congr rfl (fun b hb => by simp [(Finset.mem_erase.mp hb).1])
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card E), Nat.cast_one]
  linarith

/-- **Complete defect bound `9 ∑ φ ≤ 5 q²`** for any char-2 finite field with `Y² + Y + 1 ≠ 0`. -/
theorem sum_phi_le_five_ninths_of_no_quad_root
    (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    9 * (∑ b : E, ∑ c : E, Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ))) ≤
      5 * (Fintype.card E : ℤ) ^ 2 := by
  refine Part18b1.sum_phi_le_five_ninths_lines Part18b1.Nbc ξ hξ
    (fun _ _ hc => Part18b1.Nbc_values hc) Part18b1.Nbc_zero_zero
    (fun _ hb => Part18b1.Nbc_zero_of_ne_zero hb) Part18b1.sum_Nbc
    Part18b1.sum_fall2Z_Nbc (Part18b1.sum_fall2Z_mul_Nbc hξ) ?_
  have hS22 := sum_fall2Z_mul_fall2Z_ge hno hξ
  have hld := lineDefect_le Part18b1.Nbc ξ
  linarith

end OddDegFourthMoment

end Char2Chowla.Part18b2
