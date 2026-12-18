import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst.PieceMap

/-!
# Combinatorial Interval Lemma on Planar Dart Maps

Proves `exists_runPairing`: on a planar `DartMap` `M` with no isolated vertices, at least one
vertex, and a dart labeling with at most one break dart where adjacent darts along `σ` may carry
inverse letters, any cut set `P_cuts` meeting every vertex and containing the break dart refines
to a `φ`-invariant cut set `B` of size at most `9 * P_cuts.card` whose runs are paired in exact
reversed order by a fixed-point-free involution `τ` (giving at most `6 * P_cuts.card` interval
pairs, each contained inside a single piece of `P_cuts`).
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section FixedPointFreeInvolution

/-- Cardinality of a finite set with a fixed-point-free involution is even, and we can pick
    exactly one representative per 2-element orbit. -/
lemma fpf_invol_reps {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ S, τ x ∈ S) (hinvol : ∀ x ∈ S, τ (τ x) = x) (hne : ∀ x ∈ S, τ x ≠ x) :
    ∃ R : Finset α, R ⊆ S ∧ 2 * R.card = S.card ∧
      (∀ x ∈ S, (x ∈ R ∧ τ x ∉ R) ∨ (x ∉ R ∧ τ x ∈ R)) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let R : Finset α := S.filter (fun x => e x < e (τ x))
  have hsub : R ⊆ S := Finset.filter_subset _ _
  have hpart : ∀ x ∈ S, (x ∈ R ∧ τ x ∉ R) ∨ (x ∉ R ∧ τ x ∈ R) := by
    intro x hx
    have hτx : τ x ∈ S := hmem x hx
    have hne_e : e x ≠ e (τ x) := fun h => hne x hx (e.injective h).symm
    rcases lt_or_gt_of_ne hne_e with hlt | hgt
    · left
      refine ⟨Finset.mem_filter.mpr ⟨hx, hlt⟩, ?_⟩
      simp only [R, Finset.mem_filter, hinvol x hx, not_and, not_lt]
      intro _; exact le_of_lt hlt
    · right
      refine ⟨?_, ?_⟩
      · simp only [R, Finset.mem_filter, not_and, not_lt]
        intro _; exact le_of_lt hgt
      · refine Finset.mem_filter.mpr ⟨hτx, ?_⟩
        rw [hinvol x hx]
        exact hgt
  have himg_eq : R.image τ = S \ R := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, hyR, rfl⟩
      have hyS : y ∈ S := hsub hyR
      rcases hpart y hyS with ⟨_, hτnot⟩ | ⟨hynot, _⟩
      · exact ⟨hmem y hyS, hτnot⟩
      · exact absurd hyR hynot
    · rintro ⟨hxS, hxnot⟩
      rcases hpart x hxS with ⟨hxR, _⟩ | ⟨_, hτxR⟩
      · exact absurd hxR hxnot
      · exact ⟨τ x, hτxR, hinvol x hxS⟩
  have hinj : Set.InjOn τ (R : Set α) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := hsub hx
    have hyS : y ∈ S := hsub hy
    calc x = τ (τ x) := (hinvol x hxS).symm
      _ = τ (τ y) := congrArg τ hxy
      _ = y := hinvol y hyS
  have hcard_img : (S \ R).card = R.card := by
    rw [← himg_eq, Finset.card_image_of_injOn hinj]
  have hcard_sum : (S \ R).card + R.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨R, hsub, by omega, hpart⟩

lemma dartMap_two_mul_numEdges (M : DartMap) : 2 * M.numEdges = Fintype.card M.D := by
  rcases fpf_invol_reps (Finset.univ : Finset M.D) M.α
      (fun _ _ => Finset.mem_univ _) (fun d _ => M.α_invol d) (fun d _ => M.α_ne_self d) with
    ⟨R, _, hcard, _⟩
  rw [Finset.card_univ] at hcard
  simp only [DartMap.numEdges, ← hcard]
  omega

end FixedPointFreeInvolution

section GoodDartsAndEuler

/-- A dart `d` is good if its `φ`-orbit is a non-degenerate digon (`φ d ≠ d`, `φ (φ d) = d`,
    and `σ d ≠ d`). -/
abbrev IsGoodDart (M : DartMap) (d : M.D) : Prop :=
  M.φ d ≠ d ∧ M.φ (M.φ d) = d ∧ M.σ d ≠ d

lemma dartMap_φ_inv_apply (M : DartMap) (d : M.D) : M.φ⁻¹ d = M.σ (M.α d) := by
  have h : M.φ (M.σ (M.α d)) = d := by
    simp only [DartMap.φ, Equiv.Perm.mul_apply]
    have h1 : M.σ⁻¹ (M.σ (M.α d)) = M.α d := by simp
    rw [h1, M.α_invol]
  exact M.φ.injective (by rw [h]; simp)

lemma isGoodDart_φ {M : DartMap} {d : M.D} (hg : IsGoodDart M d) :
    IsGoodDart M (M.φ d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hg.2.1]; exact hg.1.symm
  · rw [hg.2.1]
  · intro hσ
    apply hg.2.2
    have hinv : M.σ⁻¹ (M.φ d) = M.φ d := by
      apply M.σ.injective
      simpa using hσ.symm
    have h1 : d = M.σ⁻¹ d := by
      calc d = M.φ (M.φ d) := hg.2.1.symm
        _ = M.α (M.σ⁻¹ (M.φ d)) := rfl
        _ = M.α (M.φ d) := by rw [hinv]
        _ = M.α (M.α (M.σ⁻¹ d)) := rfl
        _ = M.σ⁻¹ d := M.α_invol _
    apply M.σ.injective
    have := congrArg M.σ h1
    simpa using this

lemma isGoodDart_φ_iff (M : DartMap) (d : M.D) :
    IsGoodDart M (M.φ d) ↔ IsGoodDart M d := by
  constructor
  · intro h
    have h2 := isGoodDart_φ h
    have heq : M.φ (M.φ d) = d := by
      apply M.φ.injective
      exact h.2.1
    rwa [heq] at h2
  · exact isGoodDart_φ

lemma isGoodDart_φ_inv_iff (M : DartMap) (d : M.D) :
    IsGoodDart M (M.φ⁻¹ d) ↔ IsGoodDart M d := by
  have h := isGoodDart_φ_iff M (M.φ⁻¹ d)
  simpa using h.symm

lemma dartMap_φ_fixed_imp_break {S : Type} (M : DartMap)
    (lbl : M.D → SignedLetter S) (breakOpt : Option M.D)
    (hα_lbl : ∀ d : M.D, lbl (M.α d) = invLetter (lbl d))
    (hσ_lbl : ∀ d : M.D, (∀ b, breakOpt = some b → M.σ d ≠ b) → lbl (M.σ d) ≠ invLetter (lbl d))
    {d : M.D} (hfix : M.φ d = d) :
    breakOpt = some d := by
  have hσ_α : M.σ (M.α d) = d := by
    calc M.σ (M.α d) = M.φ⁻¹ d := (dartMap_φ_inv_apply M d).symm
      _ = M.φ⁻¹ (M.φ d) := by rw [hfix]
      _ = d := by simp
  have hbad : ¬ (∀ b, breakOpt = some b → M.σ (M.α d) ≠ b) := by
    intro hall
    have hne := hσ_lbl (M.α d) hall
    rw [hσ_α, hα_lbl d, invLetter_invLetter] at hne
    exact hne rfl
  push Not at hbad
  rcases hbad with ⟨b, hbo, hEq⟩
  rw [hσ_α] at hEq
  rw [hbo, hEq]

/-- Count of darts not satisfying `IsGoodDart M` is at most `7 * |V|`. -/
lemma card_badDarts_le {S : Type} (M : DartMap) (hP : M.IsPlanar)
    (hVne : Nonempty M.V) (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v)
    (lbl : M.D → SignedLetter S) (breakOpt : Option M.D)
    (hα_lbl : ∀ d : M.D, lbl (M.α d) = invLetter (lbl d))
    (hσ_lbl : ∀ d : M.D, (∀ b, breakOpt = some b → M.σ d ≠ b) → lbl (M.σ d) ≠ invLetter (lbl d)) :
    (Finset.univ.filter (fun d : M.D => ¬ IsGoodDart M d)).card ≤ 7 * Fintype.card M.V := by
  classical
  let _ : Fintype (Quot M.SameFace) := Fintype.ofFinite _
  let orbitSet : Quot M.SameFace → Finset M.D :=
    fun q => Finset.univ.filter (fun d => Quot.mk M.SameFace d = q)
  let l : Quot M.SameFace → ℕ := fun q => (orbitSet q).card
  have hsum_l : ∑ q : Quot M.SameFace, l q = Fintype.card M.D := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset M.D)
      (Finset.univ : Finset (Quot M.SameFace)) (Quot.mk M.SameFace)
    simpa [orbitSet, l, Finset.card_univ] using h
  have hl_pos : ∀ q : Quot M.SameFace, 1 ≤ l q := by
    intro q
    induction q using Quot.ind with
    | _ d =>
      exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_faces : Fintype.card (Quot M.SameFace) = M.numDartFaces := by
    rw [DartMap.numDartFaces, Nat.card_eq_fintype_card]
  have hiso0 : M.numIsolated = 0 := dartMap_numIsolated_zero M hnoIso
  have hC_ge1 : 1 ≤ M.numComponents := by
    let _ : Fintype (Quot M.SameComp) := Fintype.ofFinite _
    rw [DartMap.numComponents, Nat.card_eq_fintype_card]
    rcases hVne with ⟨v0⟩
    exact Fintype.card_pos_iff.mpr ⟨Quot.mk _ v0⟩
  have h2E : 2 * M.numEdges = Fintype.card M.D := dartMap_two_mul_numEdges M
  have heuler_sum : ∑ q : Quot M.SameFace, ((l q : ℤ) - 2) =
      2 * (Fintype.card M.V : ℤ) - 4 * (M.numComponents : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsumZ : (∑ q : Quot M.SameFace, (l q : ℤ)) = (Fintype.card M.D : ℤ) := by
      exact_mod_cast hsum_l
    rw [hsumZ, hcard_faces]
    simp only [DartMap.IsPlanar, DartMap.numFaces, hiso0, add_zero] at hP
    omega
  -- Classify orbits by size 1, 2, ≥ 3
  let Q1 : Finset (Quot M.SameFace) := Finset.univ.filter (fun q => l q = 1)
  let Q3 : Finset (Quot M.SameFace) := Finset.univ.filter (fun q => 3 ≤ l q)
  have hmem_φ_orbit : ∀ d : M.D, M.φ d ∈ orbitSet (Quot.mk M.SameFace d) := by
    intro d
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Quot.sound ⟨1, by simp⟩).symm
  have hl1_iff : ∀ d : M.D, l (Quot.mk M.SameFace d) = 1 ↔ M.φ d = d := by
    intro d
    constructor
    · intro h1
      have hmem1 : d ∈ orbitSet (Quot.mk M.SameFace d) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hmem2 : M.φ d ∈ orbitSet (Quot.mk M.SameFace d) := hmem_φ_orbit d
      exact Finset.card_le_one.mp (le_of_eq h1) (M.φ d) hmem2 d hmem1
    · intro hfix
      have hsub : orbitSet (Quot.mk M.SameFace d) ⊆ {d} := by
        intro x hx
        simp only [orbitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hsame : M.SameFace d x := (quot_permSameOrbit_eq_iff M.φ d x).mp hx.symm
        rcases hsame with ⟨k, rfl⟩
        clear hx
        have hpow : (M.φ ^ k) d = d := by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        simp [hpow]
      have hpos := hl_pos (Quot.mk M.SameFace d)
      have hle : l (Quot.mk M.SameFace d) ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega
  have hl2_prop : ∀ d : M.D, l (Quot.mk M.SameFace d) = 2 →
      M.φ d ≠ d ∧ M.φ (M.φ d) = d := by
    intro d h2
    have hne : M.φ d ≠ d := by
      intro hfix
      have h1 := (hl1_iff d).mpr hfix
      omega
    have hsub : ({d, M.φ d} : Finset M.D) ⊆ orbitSet (Quot.mk M.SameFace d) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact hmem_φ_orbit d
    have hcard_pair : ({d, M.φ d} : Finset M.D).card = 2 := Finset.card_pair hne.symm
    have heq : ({d, M.φ d} : Finset M.D) = orbitSet (Quot.mk M.SameFace d) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pair]; exact le_of_eq h2)
    have hmem2 : M.φ (M.φ d) ∈ ({d, M.φ d} : Finset M.D) := by
      rw [heq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (Quot.sound ⟨2, by simp [pow_two]⟩).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
    rcases hmem2 with h | h
    · exact ⟨hne, h⟩
    · exact absurd (M.φ.injective h) hne
  have hQ1_le1 : Q1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q1 hq1 q2 hq2
    induction q1 using Quot.ind with
    | _ d1 =>
      induction q2 using Quot.ind with
      | _ d2 =>
        simp only [Q1, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        have hb1 := dartMap_φ_fixed_imp_break M lbl breakOpt hα_lbl hσ_lbl ((hl1_iff d1).mp hq1)
        have hb2 := dartMap_φ_fixed_imp_break M lbl breakOpt hα_lbl hσ_lbl ((hl1_iff d2).mp hq2)
        have hd : d1 = d2 := Option.some.inj (hb1.symm.trans hb2)
        rw [hd]
  have hsum_Q3 : ∑ q ∈ Q3, ((l q : ℤ) - 2) =
      2 * (Fintype.card M.V : ℤ) - 4 * (M.numComponents : ℤ) + (Q1.card : ℤ) := by
    have hsplit : ∑ q : Quot M.SameFace, ((l q : ℤ) - 2) =
        (∑ q ∈ Q1, ((l q : ℤ) - 2)) + (∑ q ∈ Q3, ((l q : ℤ) - 2)) := by
      have hzero : ∀ q : Quot M.SameFace, q ∉ Q1 ∪ Q3 → ((l q : ℤ) - 2) = 0 := by
        intro q hq
        simp only [Q1, Q3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hq
        have hpos := hl_pos q
        have h2 : l q = 2 := by omega
        omega
      rw [← Finset.sum_subset (Finset.subset_univ (Q1 ∪ Q3)) (fun q _ hq => hzero q hq)]
      rw [Finset.sum_union]
      rw [Finset.disjoint_left]
      intro q h1 h3
      simp only [Q1, Q3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3
      omega
    have hQ1_sum : ∑ q ∈ Q1, ((l q : ℤ) - 2) = -(Q1.card : ℤ) := by
      have hterm : ∀ q ∈ Q1, ((l q : ℤ) - 2) = -1 := by
        intro q hq
        simp only [Q1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  -- Cover bad darts by bad1 ∪ badσ ∪ bad3
  let bad := Finset.univ.filter (fun d : M.D => ¬ IsGoodDart M d)
  let bad1 := Finset.univ.filter (fun d : M.D => l (Quot.mk M.SameFace d) = 1)
  let badσ := Finset.univ.filter (fun d : M.D => M.σ d = d)
  let bad3 := Finset.univ.filter (fun d : M.D => 3 ≤ l (Quot.mk M.SameFace d))
  have hbad_sub : bad ⊆ bad1 ∪ badσ ∪ bad3 := by
    intro d hd
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [bad1, badσ, bad3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos := hl_pos (Quot.mk M.SameFace d)
    by_cases h1 : l (Quot.mk M.SameFace d) = 1
    · exact Or.inl (Or.inl h1)
    · by_cases h3 : 3 ≤ l (Quot.mk M.SameFace d)
      · exact Or.inr h3
      · have h2 : l (Quot.mk M.SameFace d) = 2 := by omega
        have hdig := hl2_prop d h2
        by_contra hnot
        push Not at hnot
        exact hd ⟨hdig.1, hdig.2, hnot.1.2⟩
  have hbad1_card : bad1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d1 hd1 d2 hd2
    simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
    have hb1 := dartMap_φ_fixed_imp_break M lbl breakOpt hα_lbl hσ_lbl ((hl1_iff d1).mp hd1)
    have hb2 := dartMap_φ_fixed_imp_break M lbl breakOpt hα_lbl hσ_lbl ((hl1_iff d2).mp hd2)
    exact Option.some.inj (hb1.symm.trans hb2)
  have hbadσ_card : badσ.card ≤ Fintype.card M.V := by
    have hinj : Set.InjOn M.src (badσ : Set M.D) := by
      intro d1 hd1 d2 hd2 hsrc
      simp only [badσ, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
      rcases M.σ_trans d1 d2 hsrc with ⟨k, rfl⟩
      clear hd2 hsrc
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ← ih, hd1]
    calc badσ.card = (badσ.image M.src).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset M.V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card M.V := Finset.card_univ
  have hbad3_card : bad3.card = ∑ q ∈ Q3, l q := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter bad3 Q3 (Quot.mk M.SameFace)
    have hfilt : bad3.filter (fun d => Quot.mk M.SameFace d ∈ Q3) = bad3 := by
      ext d
      simp only [bad3, Q3, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hfilt] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    simp only [orbitSet, l]
    congr 1
    ext d
    simp only [bad3, Q3, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    constructor
    · rintro ⟨_, heq⟩; exact heq
    · intro heq; exact ⟨by rw [heq]; exact hq, heq⟩
  have hbad3_le : (bad3.card : ℤ) ≤ 3 * ∑ q ∈ Q3, ((l q : ℤ) - 2) := by
    rw [hbad3_card]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq => ?_)
    simp only [Q3, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    omega
  have hcard_union : bad.card ≤ bad1.card + badσ.card + bad3.card := by
    calc bad.card ≤ (bad1 ∪ badσ ∪ bad3).card := Finset.card_le_card hbad_sub
      _ ≤ (bad1 ∪ badσ).card + bad3.card := Finset.card_union_le _ _
      _ ≤ bad1.card + badσ.card + bad3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hineqZ : (bad.card : ℤ) ≤ 7 * (Fintype.card M.V : ℤ) := by
    have hQ1Z : (Q1.card : ℤ) ≤ 1 := by exact_mod_cast hQ1_le1
    have hbad1Z : (bad1.card : ℤ) ≤ 1 := by exact_mod_cast hbad1_card
    have hbadσZ : (badσ.card : ℤ) ≤ (Fintype.card M.V : ℤ) := by exact_mod_cast hbadσ_card
    have hCZ : (1 : ℤ) ≤ (M.numComponents : ℤ) := by exact_mod_cast hC_ge1
    have hcuZ : (bad.card : ℤ) ≤ (bad1.card : ℤ) + (badσ.card : ℤ) + (bad3.card : ℤ) := by
      exact_mod_cast hcard_union
    linarith
  exact_mod_cast hineqZ

end GoodDartsAndEuler

section RunPairingSection

/-- Combinatorial output of the Interval Lemma on a planar dart map cut at `P_cuts`. -/
structure RunPairing (M : DartMap) (P_cuts : Finset M.D)
    (hP_cuts : ∀ v : M.V, ∃ c ∈ P_cuts, M.src c = v) where
  B : Finset M.D
  hP_sub : P_cuts ⊆ B
  hB_meet : ∀ v : M.V, ∃ b ∈ B, M.src b = v
  hB_card : B.card ≤ 9 * P_cuts.card
  τ : M.D → M.D
  τ_mem : ∀ b ∈ B, τ b ∈ B
  τ_invol : ∀ b ∈ B, τ (τ b) = b
  τ_ne_self : ∀ b ∈ B, τ b ≠ b
  runLen_τ : ∀ b ∈ B, cutLen M B hB_meet (τ b) = cutLen M B hB_meet b
  α_rev : ∀ b ∈ B, ∀ t < cutLen M B hB_meet b,
    (M.σ ^ (cutLen M B hB_meet b - 1 - t)) (τ b) = M.α ((M.σ ^ t) b)
  piece_in_bounds : ∀ b ∈ B,
    cutOffset M P_cuts hP_cuts b + cutLen M B hB_meet b ≤
      cutLen M P_cuts hP_cuts (cutStart M P_cuts hP_cuts b).1
  piece_dart_eq : ∀ b ∈ B, ∀ t < cutLen M B hB_meet b,
    (M.σ ^ (cutOffset M P_cuts hP_cuts b + t)) (cutStart M P_cuts hP_cuts b).1 = (M.σ ^ t) b
  reps : Finset M.D
  reps_sub : reps ⊆ B
  reps_card_le : reps.card ≤ 6 * P_cuts.card
  reps_part : ∀ b ∈ B, (b ∈ reps ∧ τ b ∉ reps) ∨ (b ∉ reps ∧ τ b ∈ reps)

/-- Combinatorial Interval Lemma on a planar dart map with at most one break dart. -/
theorem exists_runPairing {S : Type} (M : DartMap) (hP : M.IsPlanar)
    (hVne : Nonempty M.V) (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v)
    (lbl : M.D → SignedLetter S) (breakOpt : Option M.D)
    (hα_lbl : ∀ d : M.D, lbl (M.α d) = invLetter (lbl d))
    (hσ_lbl : ∀ d : M.D, (∀ b, breakOpt = some b → M.σ d ≠ b) → lbl (M.σ d) ≠ invLetter (lbl d))
    (P_cuts : Finset M.D) (hP_cuts : ∀ v : M.V, ∃ c ∈ P_cuts, M.src c = v) :
    Nonempty (RunPairing M P_cuts hP_cuts) := by
  classical
  let bad : Finset M.D := Finset.univ.filter (fun d => ¬ IsGoodDart M d)
  let B : Finset M.D := bad ∪ P_cuts ∪ (P_cuts.filter (fun d => IsGoodDart M d)).image M.φ
  have hP_sub : P_cuts ⊆ B :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hbad_sub : bad ⊆ B :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hB_meet : ∀ v : M.V, ∃ b ∈ B, M.src b = v := fun v =>
    let ⟨c, hc, hs⟩ := hP_cuts v; ⟨c, hP_sub hc, hs⟩
  have hV_le_P : Fintype.card M.V ≤ P_cuts.card := by
    have hsurj : Finset.univ ⊆ P_cuts.image M.src := by
      intro v _
      rcases hP_cuts v with ⟨c, hc, hs⟩
      exact Finset.mem_image.mpr ⟨c, hc, hs⟩
    calc Fintype.card M.V = (Finset.univ : Finset M.V).card := Finset.card_univ.symm
      _ ≤ (P_cuts.image M.src).card := Finset.card_le_card hsurj
      _ ≤ P_cuts.card := Finset.card_image_le
  have hbad_le : bad.card ≤ 7 * Fintype.card M.V :=
    card_badDarts_le M hP hVne hnoIso lbl breakOpt hα_lbl hσ_lbl
  have hB_card : B.card ≤ 9 * P_cuts.card := by
    have h1 : B.card ≤ bad.card + P_cuts.card + ((P_cuts.filter (fun d => IsGoodDart M d)).image M.φ).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : ((P_cuts.filter (fun d => IsGoodDart M d)).image M.φ).card ≤ P_cuts.card :=
      le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    omega
  -- B is φ-invariant (and hence φ⁻¹-invariant)
  have hB_φ_mem : ∀ d : M.D, d ∈ B → M.φ d ∈ B := by
    intro d hd
    by_cases hg : IsGoodDart M d
    · simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, bad,
        Finset.mem_univ, true_and] at hd ⊢
      rcases hd with (hnb | hc) | ⟨c, ⟨hcP, hcg⟩, rfl⟩
      · exact absurd hg hnb
      · exact Or.inr ⟨d, ⟨hc, hg⟩, rfl⟩
      · rw [hcg.2.1]
        exact Or.inl (Or.inr hcP)
    · apply hbad_sub
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mt (isGoodDart_φ_iff M d).mp hg
  have hB_φ_iff : ∀ d : M.D, M.φ d ∈ B ↔ d ∈ B := by
    intro d
    constructor
    · intro hφd
      by_cases hg : IsGoodDart M d
      · have h := hB_φ_mem (M.φ d) hφd
        rwa [hg.2.1] at h
      · apply hbad_sub
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
    · exact hB_φ_mem d
  have hB_φ_inv_iff : ∀ d : M.D, M.φ⁻¹ d ∈ B ↔ d ∈ B := by
    intro d
    have h := hB_φ_iff (M.φ⁻¹ d)
    simpa using h.symm
  -- Partner map τ on B
  let τ : M.D → M.D := fun b => M.α ((M.σ ^ (cutLen M B hB_meet b - 1)) b)
  have hstep_rev : ∀ (b : M.D) (r : ℕ), r = cutLen M B hB_meet b →
      ∀ s < r, (M.σ ^ s) (τ b) = M.α ((M.σ ^ (r - 1 - s)) b) := by
    intro b r hr s hs
    induction s with
    | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero, τ, hr]
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      -- Let d_next = (M.σ ^ (r - 1 - s)) b. Note 0 < r - 1 - s < r, so d_next ∉ B, hence good!
      set j := r - 1 - s
      have hj0 : 0 < j := by omega
      have hjr : j < cutLen M B hB_meet b := by omega
      have hnotB : (M.σ ^ j) b ∉ B := cutLen_min M B hB_meet b hj0 hjr
      have hgood : IsGoodDart M ((M.σ ^ j) b) := by
        by_contra hng
        exact hnotB (hbad_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hng⟩))
      have hprev : M.σ⁻¹ ((M.σ ^ j) b) = (M.σ ^ (r - 1 - (s + 1))) b := by
        apply M.σ.injective
        symm
        have h1 : (r - 1 - (s + 1)) + 1 = j := by omega
        rw [← Equiv.Perm.mul_apply, ← pow_succ', h1]
        simp
      have hφ1 : M.φ ((M.σ ^ j) b) = M.α ((M.σ ^ (r - 1 - (s + 1))) b) := by
        change M.α (M.σ⁻¹ ((M.σ ^ j) b)) = _
        rw [hprev]
      calc M.σ (M.α ((M.σ ^ j) b))
          = M.φ⁻¹ ((M.σ ^ j) b) := (dartMap_φ_inv_apply M _).symm
        _ = M.φ⁻¹ (M.φ (M.φ ((M.σ ^ j) b))) := by rw [hgood.2.1]
        _ = M.φ ((M.σ ^ j) b) := by simp
        _ = M.α ((M.σ ^ (r - 1 - (s + 1))) b) := hφ1
  have hτ_mem : ∀ b ∈ B, τ b ∈ B := by
    intro b _
    set r := cutLen M B hB_meet b
    have hrpos : 0 < r := cutLen_pos M B hB_meet b
    have h1 : M.σ⁻¹ ((M.σ ^ r) b) = (M.σ ^ (r - 1)) b := by
      apply M.σ.injective
      symm
      have hr1 : (r - 1) + 1 = r := by omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hr1]
      simp
    have hτ_eq : τ b = M.φ ((M.σ ^ r) b) := by
      change M.α ((M.σ ^ (r - 1)) b) = M.α (M.σ⁻¹ ((M.σ ^ r) b))
      rw [h1]
    rw [hτ_eq, hB_φ_iff]
    exact cutLen_mem M B hB_meet b
  have hrunLen_τ : ∀ b ∈ B, cutLen M B hB_meet (τ b) = cutLen M B hB_meet b := by
    intro b hb
    set r := cutLen M B hB_meet b
    have hrpos : 0 < r := cutLen_pos M B hB_meet b
    apply le_antisymm
    · refine cutLen_le_of_pos_mem M B hB_meet (τ b) hrpos ?_
      have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, pow_succ', Equiv.Perm.mul_apply, hstep_rev b r rfl (r - 1) (by omega)]
      have hsub0 : r - 1 - (r - 1) = 0 := by omega
      rw [hsub0, pow_zero, Equiv.Perm.coe_one, id_eq, ← dartMap_φ_inv_apply, hB_φ_inv_iff]
      exact hb
    · by_contra hlt
      push Not at hlt
      set s := cutLen M B hB_meet (τ b)
      have hs0 : 0 < s := cutLen_pos M B hB_meet (τ b)
      have hsmem : (M.σ ^ s) (τ b) ∈ B := cutLen_mem M B hB_meet (τ b)
      rw [hstep_rev b r rfl s hlt] at hsmem
      -- M.α ((M.σ ^ (r - 1 - s)) b) = M.φ ((M.σ ^ (r - s)) b)
      have hprev : M.σ⁻¹ ((M.σ ^ (r - s)) b) = (M.σ ^ (r - 1 - s)) b := by
        apply M.σ.injective
        symm
        have h1 : (r - 1 - s) + 1 = r - s := by omega
        rw [← Equiv.Perm.mul_apply, ← pow_succ', h1]
        simp
      have hφeq : M.α ((M.σ ^ (r - 1 - s)) b) = M.φ ((M.σ ^ (r - s)) b) := by
        change _ = M.α (M.σ⁻¹ ((M.σ ^ (r - s)) b))
        rw [hprev]
      rw [hφeq, hB_φ_iff] at hsmem
      exact cutLen_min M B hB_meet b (by omega) (by omega) hsmem
  have hα_rev : ∀ b ∈ B, ∀ t < cutLen M B hB_meet b,
      (M.σ ^ (cutLen M B hB_meet b - 1 - t)) (τ b) = M.α ((M.σ ^ t) b) := by
    intro b _ t ht
    set r := cutLen M B hB_meet b
    have h := hstep_rev b r rfl (r - 1 - t) (by omega)
    have hsub : r - 1 - (r - 1 - t) = t := by omega
    rw [hsub] at h
    exact h
  have hτ_invol : ∀ b ∈ B, τ (τ b) = b := by
    intro b hb
    change M.α ((M.σ ^ (cutLen M B hB_meet (τ b) - 1)) (τ b)) = b
    rw [hrunLen_τ b hb]
    have h := hstep_rev b (cutLen M B hB_meet b) rfl (cutLen M B hB_meet b - 1)
      (Nat.sub_lt (cutLen_pos M B hB_meet b) Nat.zero_lt_one)
    rw [h]
    have h0 : cutLen M B hB_meet b - 1 - (cutLen M B hB_meet b - 1) = 0 := by omega
    rw [h0, pow_zero, Equiv.Perm.coe_one, id_eq, M.α_invol]
  have hτ_ne_self : ∀ b ∈ B, τ b ≠ b := by
    intro b hb heq
    set r := cutLen M B hB_meet b
    have hrpos : 0 < r := cutLen_pos M B hB_meet b
    by_cases hodd : r % 2 = 1
    · let m := r / 2
      have hm : m < r := by omega
      have hmid : r - 1 - m = m := by omega
      have h := hstep_rev b r rfl m hm
      rw [heq, hmid] at h
      exact M.α_ne_self ((M.σ ^ m) b) h.symm
    · let m := r / 2 - 1
      have hm1 : m + 1 < r := by omega
      have hmid : r - 1 - m = m + 1 := by omega
      have h := hstep_rev b r rfl m (by omega)
      rw [heq, hmid] at h
      -- (M.σ ^ m) b = M.α ((M.σ ^ (m + 1)) b), so M.φ ((M.σ ^ (m + 1)) b) = (M.σ ^ (m + 1)) b!
      have hfix : M.φ ((M.σ ^ (m + 1)) b) = (M.σ ^ (m + 1)) b := by
        change M.α (M.σ⁻¹ ((M.σ ^ (m + 1)) b)) = (M.σ ^ (m + 1)) b
        have hprev : M.σ⁻¹ ((M.σ ^ (m + 1)) b) = (M.σ ^ m) b := by
          apply M.σ.injective
          symm
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          simp
        rw [hprev, h, M.α_invol]
      have hmemB : (M.σ ^ (m + 1)) b ∈ B := by
        apply hbad_sub
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hg
        exact hg.1 hfix
      exact cutLen_min M B hB_meet b (Nat.succ_pos m) hm1 hmemB
  have hpiece_bounds : ∀ b ∈ B,
      cutOffset M P_cuts hP_cuts b + cutLen M B hB_meet b ≤
        cutLen M P_cuts hP_cuts (cutStart M P_cuts hP_cuts b).1 := by
    intro b _
    set c := (cutStart M P_cuts hP_cuts b).1
    set a := cutOffset M P_cuts hP_cuts b
    set Lc := cutLen M P_cuts hP_cuts c
    have ha_lt : a < Lc := cutOffset_lt_cutLen M P_cuts hP_cuts b
    have hpow : (M.σ ^ (Lc - a)) b ∈ B := by
      have hsub : Lc - a + a = Lc := by omega
      have h1 : (M.σ ^ (Lc - a)) b = (M.σ ^ Lc) c := by
        calc (M.σ ^ (Lc - a)) b
            = (M.σ ^ (Lc - a)) ((M.σ ^ a) c) := by rw [cutStart_pow_offset M P_cuts hP_cuts b]
          _ = (M.σ ^ (Lc - a + a)) c := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (M.σ ^ Lc) c := by rw [hsub]
      rw [h1]
      exact hP_sub (cutLen_mem M P_cuts hP_cuts c)
    have hle : cutLen M B hB_meet b ≤ Lc - a :=
      cutLen_le_of_pos_mem M B hB_meet b (by omega) hpow
    omega
  have hpiece_eq : ∀ b ∈ B, ∀ t < cutLen M B hB_meet b,
      (M.σ ^ (cutOffset M P_cuts hP_cuts b + t)) (cutStart M P_cuts hP_cuts b).1 = (M.σ ^ t) b := by
    intro b _ t _
    rw [add_comm, pow_add, Equiv.Perm.mul_apply, cutStart_pow_offset M P_cuts hP_cuts b]
  rcases fpf_invol_reps B τ hτ_mem hτ_invol hτ_ne_self with ⟨reps, hreps_sub, h2reps, hreps_part⟩
  have hreps_le : reps.card ≤ 6 * P_cuts.card := by omega
  exact ⟨{
    B := B
    hP_sub := hP_sub
    hB_meet := hB_meet
    hB_card := hB_card
    τ := τ
    τ_mem := hτ_mem
    τ_invol := hτ_invol
    τ_ne_self := hτ_ne_self
    runLen_τ := hrunLen_τ
    α_rev := hα_rev
    piece_in_bounds := hpiece_bounds
    piece_dart_eq := hpiece_eq
    reps := reps
    reps_sub := hreps_sub
    reps_card_le := hreps_le
    reps_part := hreps_part
  }⟩

end RunPairingSection

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
