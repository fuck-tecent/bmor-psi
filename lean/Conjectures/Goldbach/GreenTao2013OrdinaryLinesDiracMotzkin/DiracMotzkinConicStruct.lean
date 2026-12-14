import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.PropB2
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DiracMotzkinCubic
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicGroupLaw
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingular

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

/-- The standard `2m`-point Böröczky set `X_{2m}` on the unit circle and line at infinity. -/
noncomputable def boroczkySet (m : ℕ) : Finset RP2 :=
  (rootsSubgroup m).image unitCircleMap ∪ (rootsSubgroup m).image lineZ0CircleMap

/-- Projective transformations preserve the number of ordinary lines. -/
lemma ordinaryLines_actRP2 (g : GL3) (P : Finset RP2) :
    (ordinaryLines (P.image (actRP2 g))).card = (ordinaryLines P).card := by
  have hlp : ∀ l : RP2, linePoints (P.image (actRP2 g)) (actLine g l) =
      (linePoints P l).image (actRP2 g) := by
    intro l; ext q
    simp only [linePoints, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hinc⟩
      exact ⟨p, ⟨hp, (incident_actRP2 g p l).mp hinc⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hinc⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, (incident_actRP2 g p l).mpr hinc⟩
  have hlines : linesOf (P.image (actRP2 g)) = (linesOf P).image (actLine g) := by
    ext l
    simp only [linesOf, Finset.mem_image, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨q1, q2⟩, ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, rfl⟩, hne⟩, rfl⟩
      have hpne : p1 ≠ p2 := fun h => hne (by rw [h])
      exact ⟨join p1 p2, ⟨(p1, p2), ⟨hp1, hp2, hpne⟩, rfl⟩, actLine_join g hpne⟩
    · rintro ⟨l0, ⟨⟨p1, p2⟩, ⟨hp1, hp2, hpne⟩, rfl⟩, rfl⟩
      refine ⟨(actRP2 g p1, actRP2 g p2), ⟨⟨p1, hp1, rfl⟩, ⟨p2, hp2, rfl⟩, ?_⟩, (actLine_join g hpne).symm⟩
      exact fun h => hpne (actRP2_injective g h)
  have hord : ordinaryLines (P.image (actRP2 g)) = (ordinaryLines P).image (actLine g) := by
    ext l
    simp only [ordinaryLines, hlines, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨l0, hl0, rfl⟩, hcard⟩
      rw [hlp, Finset.card_image_of_injective _ (actRP2_injective g)] at hcard
      exact ⟨l0, ⟨hl0, hcard⟩, rfl⟩
    · rintro ⟨l0, ⟨hl0, hcard⟩, rfl⟩
      refine ⟨⟨l0, hl0, rfl⟩, ?_⟩
      rw [hlp, Finset.card_image_of_injective _ (actRP2_injective g)]
      exact hcard
  exact hord ▸ Finset.card_image_of_injective _ (actRP2_injective g.invTranspose)

/-- Planar rotation by angle `θ` around `(0, 0, 1)` as an element of `GL3`. -/
noncomputable def rotGL3 (θ : ℝ) : GL3 where
  mat := Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]]
  det_ne := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith only [hsc]

lemma actRP2_rotGL3_unitCircle (rx : ℝ) (t : AddCircle (1 : ℝ)) :
    actRP2 (rotGL3 (-2 * Real.pi * rx)) (unitCircleMap t) =
      unitCircleMap (t - (rx : AddCircle (1 : ℝ))) := by
  induction t using Quotient.ind with
  | _ rt =>
    change actRP2 (rotGL3 (-2 * Real.pi * rx))
      (mkRP2 (Real.cos (2 * Real.pi * rt), Real.sin (2 * Real.pi * rt), 1) _) =
      mkRP2 (Real.cos (2 * Real.pi * (rt - rx)), Real.sin (2 * Real.pi * (rt - rx)), 1) _
    rw [actRP2_mkRP2]
    have hc : Real.cos (2 * Real.pi * (rt - rx)) =
        Real.cos (-2 * Real.pi * rx) * Real.cos (2 * Real.pi * rt) +
        -Real.sin (-2 * Real.pi * rx) * Real.sin (2 * Real.pi * rt) := by
      rw [show 2 * Real.pi * (rt - rx) = 2 * Real.pi * rt - 2 * Real.pi * rx by ring,
        Real.cos_sub, show -2 * Real.pi * rx = -(2 * Real.pi * rx) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    have hs : Real.sin (2 * Real.pi * (rt - rx)) =
        Real.sin (-2 * Real.pi * rx) * Real.cos (2 * Real.pi * rt) +
        Real.cos (-2 * Real.pi * rx) * Real.sin (2 * Real.pi * rt) := by
      rw [show 2 * Real.pi * (rt - rx) = 2 * Real.pi * rt - 2 * Real.pi * rx by ring,
        Real.sin_sub, show -2 * Real.pi * rx = -(2 * Real.pi * rx) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    have hvec : actVec (rotGL3 (-2 * Real.pi * rx)).mat (Real.cos (2 * Real.pi * rt), Real.sin (2 * Real.pi * rt), 1) =
        (Real.cos (2 * Real.pi * (rt - rx)), Real.sin (2 * Real.pi * (rt - rx)), 1) := by
      simp only [rotGL3, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ext <;> simp [hc, hs]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    simp only [smul3, one_mul]; exact hvec.symm

lemma actRP2_rotGL3_lineZ0 (rx : ℝ) (s : AddCircle (1 : ℝ)) :
    actRP2 (rotGL3 (-2 * Real.pi * rx)) (lineZ0CircleMap s) =
      lineZ0CircleMap (s + ((rx : AddCircle (1 : ℝ)) + (rx : AddCircle (1 : ℝ)))) := by
  induction s using Quotient.ind with
  | _ rs =>
    have hcoe : ((rs : ℝ) : AddCircle (1 : ℝ)) + (((rx : ℝ) : AddCircle (1 : ℝ)) + ((rx : ℝ) : AddCircle (1 : ℝ))) =
        ((rs + 2 * rx : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      congr 1; ring
    rw [hcoe]
    change actRP2 (rotGL3 (-2 * Real.pi * rx))
      (mkRP2 (Real.sin (Real.pi * rs), Real.cos (Real.pi * rs), 0) _) =
      mkRP2 (Real.sin (Real.pi * (rs + 2 * rx)), Real.cos (Real.pi * (rs + 2 * rx)), 0) _
    rw [actRP2_mkRP2]
    have hs : Real.sin (Real.pi * (rs + 2 * rx)) =
        Real.cos (-2 * Real.pi * rx) * Real.sin (Real.pi * rs) +
        -Real.sin (-2 * Real.pi * rx) * Real.cos (Real.pi * rs) := by
      rw [show Real.pi * (rs + 2 * rx) = Real.pi * rs + 2 * Real.pi * rx by ring,
        Real.sin_add, show -2 * Real.pi * rx = -(2 * Real.pi * rx) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    have hc : Real.cos (Real.pi * (rs + 2 * rx)) =
        Real.sin (-2 * Real.pi * rx) * Real.sin (Real.pi * rs) +
        Real.cos (-2 * Real.pi * rx) * Real.cos (Real.pi * rs) := by
      rw [show Real.pi * (rs + 2 * rx) = Real.pi * rs + 2 * Real.pi * rx by ring,
        Real.cos_add, show -2 * Real.pi * rx = -(2 * Real.pi * rx) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    have hvec : actVec (rotGL3 (-2 * Real.pi * rx)).mat (Real.sin (Real.pi * rs), Real.cos (Real.pi * rs), 0) =
        (Real.sin (Real.pi * (rs + 2 * rx)), Real.cos (Real.pi * (rs + 2 * rx)), 0) := by
      simp only [rotGL3, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ext <;> simp [hs, hc]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    simp only [smul3, one_mul]; exact hvec.symm

/-- Generic additive-group extraction for a point set near an irreducible conic `Q` plus a line `l`. -/
lemma conic_pullback_almost_group {G : Type*} [AddCommGroup G]
    {Q : QuadForm} (hQ : IsIrredQuad Q) {l : RP2}
    {P : Finset RP2} {C : ℕ}
    (hcard : 400000 * (2 * C + 10) ≤ P.card)
    (hord : (ordinaryLines P).card ≤ P.card)
    (hoff : (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).card ≤ C)
    (hbal1 : (P.filter (fun p => vanishesQuad Q p)).card ≤
      (P.filter (fun p => ¬ vanishesQuad Q p)).card + C)
    (hbal2 : (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
      (P.filter (fun p => vanishesQuad Q p)).card + C)
    (Pσ Pl : Finset RP2)
    (hPσ_sub : Pσ ⊆ P.filter (fun p => vanishesQuad Q p))
    (hPσ_card : (P.filter (fun p => vanishesQuad Q p)).card ≤ Pσ.card + 2)
    (hPl_sub : Pl ⊆ P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p))
    (hPl_card : (P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p)).card ≤ Pl.card)
    (fσ : G → RP2) (fl : G → RP2)
    (hfσ_inj : Function.Injective fσ) (hfl_inj : Function.Injective fl)
    (hA_cov : ∀ p ∈ Pσ, ∃ a : G, fσ a = p)
    (hB_cov : ∀ p ∈ Pl, ∃ b : G, fl b = p)
    (hgrp : ∀ a b c : G, a ≠ b → (collinear3 (fσ a) (fσ b) (fl c) ↔ a + b + c = 0)) :
    ∃ (A B H : Finset G) (x : G),
      A.image fσ = Pσ ∧ B.image fl = Pl ∧
      (0 : G) ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) ∧
      (symmDiff A (H.image (x + ·))).card ≤ 4000 * (2 * C + 10) ∧
      (symmDiff B (H.image ((-(x + x)) + ·))).card ≤ 4000 * (2 * C + 10) ∧
      P.card / 2 ≤ H.card + 4001 * (2 * C + 10) := by
  let A : Finset G := Pσ.attach.image (fun p => (hA_cov p.1 p.2).choose)
  let B : Finset G := Pl.attach.image (fun p => (hB_cov p.1 p.2).choose)
  have hA_img : A.image fσ = Pσ := by
    ext p; simp only [A, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [(hA_cov q hq).choose_spec]
    · intro hp; exact ⟨(hA_cov p hp).choose, ⟨p, hp, rfl⟩, (hA_cov p hp).choose_spec⟩
  have hB_img : B.image fl = Pl := by
    ext p; simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [(hB_cov q hq).choose_spec]
    · intro hp; exact ⟨(hB_cov p hp).choose, ⟨p, hp, rfl⟩, (hB_cov p hp).choose_spec⟩
  have hA_card : A.card = Pσ.card := by rw [← hA_img, Finset.card_image_of_injective _ hfσ_inj]
  have hB_card : B.card = Pl.card := by rw [← hB_img, Finset.card_image_of_injective _ hfl_inj]
  have hsplitQ : (P.filter (fun p => vanishesQuad Q p)).card +
      (P.filter (fun p => ¬ vanishesQuad Q p)).card = P.card :=
    Finset.card_filter_add_card_filter_not _
  have hsplit_nQ : (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
      (P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p)).card + C := by
    have hsub : P.filter (fun p => ¬ vanishesQuad Q p) ⊆
        P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p) ∪
        P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l)) := by
      intro p hp
      obtain ⟨hpP, hnQ⟩ := Finset.mem_filter.mp hp
      by_cases hi : incident p l
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hi, hnQ⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, by tauto⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hoff _)
  have hPl_le_nQ : Pl.card ≤ (P.filter (fun p => ¬ vanishesQuad Q p)).card :=
    Finset.card_le_card (hPl_sub.trans fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩)
  have hPσ_le_Q : Pσ.card ≤ (P.filter (fun p => vanishesQuad Q p)).card := Finset.card_le_card hPσ_sub
  let Knat : ℕ := 2 * C + 10
  let n : ℝ := (P.card : ℝ) / 2
  let K : ℝ := (Knat : ℝ)
  have hK1 : 1 ≤ K := by dsimp only [K, Knat]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hKn : K ≤ (1 / 10000 : ℝ) * n := by
    have hR : (400000 * Knat : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
    dsimp only [K, n]; linarith only [hR]
  have hAlo : n - K ≤ (A.card : ℝ) := by
    have h1 : P.card ≤ 2 * A.card + C + 4 := by omega
    have h1R : (P.card : ℝ) ≤ 2 * (A.card : ℝ) + (C : ℝ) + 4 := by exact_mod_cast h1
    dsimp only [n, K, Knat]; push_cast; linarith only [h1R]
  have hAhi : (A.card : ℝ) ≤ n + K := by
    have h1 : 2 * A.card ≤ P.card + C := by omega
    have h1R : 2 * (A.card : ℝ) ≤ (P.card : ℝ) + (C : ℝ) := by exact_mod_cast h1
    dsimp only [n, K, Knat]; push_cast; linarith only [h1R]
  let Bneg : Finset G := B.image (-·)
  have hBneg_card : Bneg.card = B.card := Finset.card_image_of_injective _ neg_injective
  have hBlo : n - K ≤ (Bneg.card : ℝ) := by
    have h1 : P.card ≤ 2 * Bneg.card + 3 * C := by omega
    have h1R : (P.card : ℝ) ≤ 2 * (Bneg.card : ℝ) + 3 * (C : ℝ) := by exact_mod_cast h1
    dsimp only [n, K, Knat]; push_cast; linarith only [h1R]
  have hBhi : (Bneg.card : ℝ) ≤ n + K := by
    have h1 : 2 * Bneg.card ≤ P.card + C := by omega
    have h1R : 2 * (Bneg.card : ℝ) ≤ (P.card : ℝ) + (C : ℝ) := by exact_mod_cast h1
    dsimp only [n, K, Knat]; push_cast; linarith only [h1R]
  -- Bound bad pairs (a, b) ∈ A × A with a + b ∉ Bneg
  let Poff := P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))
  let Bad := (A ×ˢ A).filter (fun p => p.1 + p.2 ∉ Bneg)
  let BadDiag := Bad.filter (fun p => p.1 = p.2)
  let BadOrd := Bad.filter (fun p => p.1 ≠ p.2 ∧ join (fσ p.1) (fσ p.2) ∈ ordinaryLines P)
  let BadOff := Bad.filter (fun p => p.1 ≠ p.2 ∧ join (fσ p.1) (fσ p.2) ∉ ordinaryLines P)
  have hBad_cov : Bad ⊆ BadDiag ∪ BadOrd ∪ BadOff := by
    intro p hp
    by_cases heq : p.1 = p.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, heq⟩))
    · by_cases ho : join (fσ p.1) (fσ p.2) ∈ ordinaryLines P
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, heq, ho⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, heq, ho⟩)
  have hDiag_le : BadDiag.card ≤ A.card :=
    Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      (fun p1 hp1 p2 hp2 h => Prod.ext h (by rw [← (Finset.mem_filter.mp hp1).2, ← (Finset.mem_filter.mp hp2).2, h]))
  have hOrd_le : BadOrd.card ≤ 2 * (ordinaryLines P).card := by
    rw [← Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2.2 : ∀ p ∈ BadOrd, join (fσ p.1) (fσ p.2) ∈ ordinaryLines P),
      ← Finset.sum_card_fiberwise_eq_card_filter BadOrd (ordinaryLines P) (fun p => join (fσ p.1) (fσ p.2))]
    calc ∑ L ∈ ordinaryLines P, (BadOrd.filter (fun p => join (fσ p.1) (fσ p.2) = L)).card
      _ ≤ ∑ _L ∈ ordinaryLines P, 2 := by
          refine Finset.sum_le_sum fun L hL => ?_
          have hLcard : (linePoints P L).card = 2 := (Finset.mem_filter.mp hL).2
          have hsub : (BadOrd.filter (fun p => join (fσ p.1) (fσ p.2) = L)).card ≤ (linePoints P L).offDiag.card := by
            refine Finset.card_le_card_of_injOn (fun p => (fσ p.1, fσ p.2)) ?_ ?_
            · intro p hp
              obtain ⟨hpO, hJ⟩ := Finset.mem_filter.mp hp
              obtain ⟨hpB, hne, _⟩ := Finset.mem_filter.mp hpO
              obtain ⟨h1A, h2A⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpB).1
              have h1P : fσ p.1 ∈ P := (Finset.mem_filter.mp (hPσ_sub (hA_img ▸ Finset.mem_image_of_mem fσ h1A))).1
              have h2P : fσ p.2 ∈ P := (Finset.mem_filter.mp (hPσ_sub (hA_img ▸ Finset.mem_image_of_mem fσ h2A))).1
              have hfne : fσ p.1 ≠ fσ p.2 := fun h => hne (hfσ_inj h)
              exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨h1P, hJ ▸ incident_join_left hfne⟩,
                Finset.mem_filter.mpr ⟨h2P, hJ ▸ incident_join_right hfne⟩, hfne⟩
            · intro p1 _ p2 _ h
              exact Prod.ext (hfσ_inj (congrArg Prod.fst h)) (hfσ_inj (congrArg Prod.snd h))
          rw [Finset.offDiag_card, hLcard] at hsub; omega
      _ = 2 * (ordinaryLines P).card := by simp [mul_comm]
  have hOff_le : BadOff.card ≤ C * A.card := by
    -- Every (a, b) ∈ BadOff has some r ∈ Poff on join (fσ a) (fσ b)
    have hex_r : ∀ p ∈ BadOff, ∃ r ∈ Poff, incident r (join (fσ p.1) (fσ p.2)) := by
      intro p hp
      obtain ⟨hpB, hne, hno⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpAA, hnotB⟩ := Finset.mem_filter.mp hpB
      obtain ⟨h1A, h2A⟩ := Finset.mem_product.mp hpAA
      have h1Pσ : fσ p.1 ∈ Pσ := hA_img ▸ Finset.mem_image_of_mem fσ h1A
      have h2Pσ : fσ p.2 ∈ Pσ := hA_img ▸ Finset.mem_image_of_mem fσ h2A
      have h1P : fσ p.1 ∈ P := (Finset.mem_filter.mp (hPσ_sub h1Pσ)).1
      have h2P : fσ p.2 ∈ P := (Finset.mem_filter.mp (hPσ_sub h2Pσ)).1
      have hfne : fσ p.1 ≠ fσ p.2 := fun h => hne (hfσ_inj h)
      set L := join (fσ p.1) (fσ p.2)
      have hL_in : L ∈ linesOf P := Finset.mem_image.mpr ⟨(fσ p.1, fσ p.2), Finset.mem_offDiag.mpr ⟨h1P, h2P, hfne⟩, rfl⟩
      have hge2 : 2 ≤ (linePoints P L).card := by
        have hsub : ({fσ p.1, fσ p.2} : Finset RP2) ⊆ linePoints P L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨h1P, incident_join_left hfne⟩
          · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨h2P, incident_join_right hfne⟩
        calc 2 = ({fσ p.1, fσ p.2} : Finset RP2).card := (Finset.card_pair hfne).symm
          _ ≤ (linePoints P L).card := Finset.card_le_card hsub
      have hne2 : (linePoints P L).card ≠ 2 := fun h2 => hno (Finset.mem_filter.mpr ⟨hL_in, h2⟩)
      have hgt2 : 2 < (linePoints P L).card := lt_of_le_of_ne hge2 hne2.symm
      obtain ⟨r, hrL, hr1, hr2⟩ : ∃ r ∈ linePoints P L, r ≠ fσ p.1 ∧ r ≠ fσ p.2 := by
        have hss : (linePoints P L \ {fσ p.1, fσ p.2}).Nonempty := by
          apply Finset.card_pos.mp
          have h1 : (linePoints P L).card - ({fσ p.1, fσ p.2} : Finset RP2).card ≤ (linePoints P L \ {fσ p.1, fσ p.2}).card :=
            Finset.le_card_sdiff _ _
          rw [Finset.card_pair hfne] at h1; omega
        obtain ⟨r, hr⟩ := hss
        obtain ⟨hrL, hrn⟩ := Finset.mem_sdiff.mp hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrn
        exact ⟨r, hrL, hrn.1, hrn.2⟩
      obtain ⟨hrP, hr_inc⟩ := Finset.mem_filter.mp hrL
      have hr_notQ : ¬ vanishesQuad Q r := by
        intro hrQ
        have h3 := conic_line_inter_card_le_two Q hQ L {fσ p.1, fσ p.2, r}
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact incident_join_left hfne
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact incident_join_right hfne
              · rw [Finset.mem_singleton.mp hx2]; exact hr_inc)
          (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact (Finset.mem_filter.mp (hPσ_sub h1Pσ)).2
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (Finset.mem_filter.mp (hPσ_sub h2Pσ)).2
              · rw [Finset.mem_singleton.mp hx2]; exact hrQ)
        have hcard3 : ({fσ p.1, fσ p.2, r} : Finset RP2).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hr2.symm]
          simp [hfne, hr1.symm]
        omega
      by_cases hrl : incident r l
      · exfalso
        have hrPl : r ∈ Pl := by
          have h1 : Pl = P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p) :=
            Finset.eq_of_subset_of_card_le hPl_sub hPl_card
          rw [h1]; exact Finset.mem_filter.mpr ⟨hrP, hrl, hr_notQ⟩
        obtain ⟨c, hc⟩ := hB_cov r hrPl
        have hcB : c ∈ B := by
          have : fl c ∈ B.image fl := hB_img.symm ▸ hc.symm ▸ hrPl
          obtain ⟨c', hc'B, hceq⟩ := Finset.mem_image.mp this
          rwa [← hfl_inj hceq]
        have hcol : collinear3 (fσ p.1) (fσ p.2) (fl c) :=
          ⟨L, incident_join_left hfne, incident_join_right hfne, hc ▸ hr_inc⟩
        have hsum0 : p.1 + p.2 + c = 0 := (hgrp p.1 p.2 c hne).mp hcol
        have hmem : p.1 + p.2 ∈ Bneg := Finset.mem_image.mpr ⟨c, hcB, by
          calc -c = p.1 + p.2 + c - c := by rw [hsum0, zero_sub]
            _ = p.1 + p.2 := add_sub_cancel_right _ _⟩
        exact hnotB hmem
      · exact ⟨r, Finset.mem_filter.mpr ⟨hrP, by tauto⟩, hr_inc⟩
    -- Inject BadOff into Poff ×ˢ A via (a, b) ↦ (r, a)
    let toPair : (G × G) → RP2 × G := fun p =>
      if h : p ∈ BadOff then ((hex_r p h).choose, p.1) else (l, p.1)
    have hmaps : ∀ p ∈ BadOff, toPair p ∈ Poff ×ˢ A := by
      intro p hp
      simp only [toPair, hp, ↓reduceDIte]
      exact Finset.mem_product.mpr ⟨(hex_r p hp).choose_spec.1,
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1⟩
    have hinj : Set.InjOn toPair (BadOff : Set (G × G)) := by
      intro p1 hp1 p2 hp2 heq
      have hp1' : p1 ∈ BadOff := hp1
      have hp2' : p2 ∈ BadOff := hp2
      simp only [toPair, hp1', hp2', ↓reduceDIte] at heq
      have hr_eq : (hex_r p1 hp1').choose = (hex_r p2 hp2').choose := congrArg Prod.fst heq
      have ha_eq : p1.1 = p2.1 := congrArg Prod.snd heq
      refine Prod.ext ha_eq ?_
      by_contra hb_ne
      set r := (hex_r p1 hp1').choose
      have hr_off : r ∈ Poff := (hex_r p1 hp1').choose_spec.1
      have hr_notQ : ¬ vanishesQuad Q r := fun hQ' => (Finset.mem_filter.mp hr_off).2 (Or.inl hQ')
      have h1ne : fσ p1.1 ≠ fσ p1.2 := fun h => (Finset.mem_filter.mp hp1').2.1 (hfσ_inj h)
      have h2ne : fσ p2.1 ≠ fσ p2.2 := fun h => (Finset.mem_filter.mp hp2').2.1 (hfσ_inj h)
      have hr1 : incident r (join (fσ p1.1) (fσ p1.2)) := (hex_r p1 hp1').choose_spec.2
      have hr2 : incident r (join (fσ p2.1) (fσ p2.2)) := hr_eq ▸ (hex_r p2 hp2').choose_spec.2
      have h1A := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).1).1
      have h1B := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1').1).1).2
      have h2B := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2').1).1).2
      have hQ1 : vanishesQuad Q (fσ p1.1) := (Finset.mem_filter.mp (hPσ_sub (hA_img ▸ Finset.mem_image_of_mem fσ h1A))).2
      have hQ2 : vanishesQuad Q (fσ p1.2) := (Finset.mem_filter.mp (hPσ_sub (hA_img ▸ Finset.mem_image_of_mem fσ h1B))).2
      have hQ3 : vanishesQuad Q (fσ p2.2) := (Finset.mem_filter.mp (hPσ_sub (hA_img ▸ Finset.mem_image_of_mem fσ h2B))).2
      have hr_ne_a : r ≠ fσ p1.1 := fun h => hr_notQ (h ▸ hQ1)
      have hL1 : join (fσ p1.1) (fσ p1.2) = join r (fσ p1.1) :=
        join_unique hr_ne_a hr1 (incident_join_left h1ne)
      have hL2 : join (fσ p2.1) (fσ p2.2) = join r (fσ p1.1) :=
        join_unique hr_ne_a hr2 (by rw [ha_eq]; exact incident_join_left h2ne)
      have h3 := conic_line_inter_card_le_two Q hQ (join r (fσ p1.1)) {fσ p1.1, fσ p1.2, fσ p2.2}
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hL1 ▸ incident_join_left h1ne
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hL1 ▸ incident_join_right h1ne
            · rw [Finset.mem_singleton.mp hx2]; exact hL2 ▸ incident_join_right h2ne)
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hQ1
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact hQ2
            · rw [Finset.mem_singleton.mp hx2]; exact hQ3)
      have hb_ne' : fσ p1.2 ≠ fσ p2.2 := fun h => hb_ne (hfσ_inj h)
      have h13_ne : fσ p1.1 ≠ fσ p2.2 := ha_eq ▸ h2ne
      have hcard3 : ({fσ p1.1, fσ p1.2, fσ p2.2} : Finset RP2).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hb_ne']
        simp [h1ne, h13_ne]
      omega
    calc BadOff.card ≤ (Poff ×ˢ A).card := Finset.card_le_card_of_injOn toPair hmaps hinj
      _ = Poff.card * A.card := Finset.card_product _ _
      _ ≤ C * A.card := Nat.mul_le_mul_right _ hoff
  have hBad_le : (Bad.card : ℝ) ≤ K * n := by
    have hnat : Bad.card ≤ A.card + 2 * P.card + C * A.card := by
      have h1 := (Finset.card_le_card hBad_cov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le BadDiag BadOrd
      omega
    have hR : (Bad.card : ℝ) ≤ (A.card : ℝ) + 2 * (P.card : ℝ) + (C : ℝ) * (A.card : ℝ) := by exact_mod_cast hnat
    have hPeq : (P.card : ℝ) = 2 * n := by dsimp only [n]; ring
    have hA_le_2n : (A.card : ℝ) ≤ 2 * n := by linarith only [hAhi, hKn, hK1]
    have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    dsimp only [K, Knat] at hKn hAhi hA_le_2n ⊢
    push_cast at hKn hAhi hA_le_2n ⊢
    nlinarith only [hR, hPeq, hAhi, hKn, hK1, hC_nn, hA_nn]
  -- Apply Additive.almost_group_triples to (A, A, Bneg)!
  obtain ⟨H, x, y, h0H, hsubH, hsdA1, hsdA2, hsdBneg⟩ :=
    Additive.almost_group_triples hK1 hKn hAlo hAhi hAlo hAhi hBlo hBhi hBad_le
  have hsdA1_nat : (symmDiff A (H.image (x + ·))).card ≤ 4000 * Knat := by
    dsimp only [K] at hsdA1; exact_mod_cast hsdA1
  have hsdA2_nat : (symmDiff A (H.image (y + ·))).card ≤ 4000 * Knat := by
    dsimp only [K] at hsdA2; exact_mod_cast hsdA2
  have hsdBneg_nat : (symmDiff Bneg (H.image (x + y + ·))).card ≤ 4000 * Knat := by
    dsimp only [K] at hsdBneg; exact_mod_cast hsdBneg
  -- H + x and H + y intersect because |A| > 8000 * Knat, so H + y = H + x!
  have hcoset_eq : H.image (y + ·) = H.image (x + ·) := by
    have hne_inter : (H.image (x + ·) ∩ H.image (y + ·)).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : A.card ≤ (H.image (x + ·) ∩ H.image (y + ·)).card +
          (symmDiff A (H.image (x + ·))).card + (symmDiff A (H.image (y + ·))).card := by
        have hsub : A ⊆ (H.image (x + ·) ∩ H.image (y + ·)) ∪
            (symmDiff A (H.image (x + ·)) ∪ symmDiff A (H.image (y + ·))) := by
          intro a ha
          by_cases hx : a ∈ H.image (x + ·)
          · by_cases hy : a ∈ H.image (y + ·)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hy⟩)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hy⟩)))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hx⟩)))
        have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hc2 := Finset.card_union_le (symmDiff A (H.image (x + ·))) (symmDiff A (H.image (y + ·)))
        omega
      have hA_big : 8000 * Knat < A.card := by
        have h1' : P.card ≤ 2 * A.card + C + 4 := by omega
        dsimp only [Knat] at *; omega
      omega
    obtain ⟨z, hz⟩ := hne_inter
    exact (coset_eq_of_mem_inter h0H hsubH (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1).1
  have hyx_H : y - x ∈ H := by
    have hy_in : y ∈ H.image (x + ·) := by
      rw [← hcoset_eq]; exact Finset.mem_image.mpr ⟨0, h0H, add_zero y⟩
    obtain ⟨h, hhH, heq⟩ := Finset.mem_image.mp hy_in
    have : y - x = h := by rw [← heq]; abel
    rwa [this]
  have hcoset2 : H.image (x + y + ·) = H.image ((x + x) + ·) := by
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨h, hhH, rfl⟩
      refine ⟨h + (y - x), ?_, by abel⟩
      have hneg : -(y - x) ∈ H := by simpa using hsubH 0 h0H (y - x) hyx_H
      convert hsubH h hhH (-(y - x)) hneg using 1; abel
    · rintro ⟨h, hhH, rfl⟩
      exact ⟨h - (y - x), hsubH h hhH (y - x) hyx_H, by abel⟩
  have hB_sd : (symmDiff B (H.image ((-(x + x)) + ·))).card ≤ 4000 * Knat := by
    have hmem_neg : ∀ w : G, -w ∈ H.image ((x + x) + ·) ↔ w ∈ H.image ((-(x + x)) + ·) := by
      intro w; simp only [Finset.mem_image]
      constructor
      · rintro ⟨h, hhH, heq⟩
        refine ⟨-h, by simpa using hsubH 0 h0H h hhH, ?_⟩
        have := congrArg (-·) heq; simp only [neg_neg] at this; rw [← this]; abel
      · rintro ⟨h, hhH, rfl⟩
        exact ⟨-h, by simpa using hsubH 0 h0H h hhH, by abel⟩
    have hmap : (symmDiff B (H.image ((-(x + x)) + ·))).image (-·) = symmDiff Bneg (H.image ((x + x) + ·)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_symmDiff] at hw ⊢
        rcases hw with ⟨hwB, hwn⟩ | ⟨hwn, hwB⟩
        · exact Or.inl ⟨Finset.mem_image_of_mem _ hwB, fun h => hwn ((hmem_neg w).mp h)⟩
        · refine Or.inr ⟨(hmem_neg w).mpr hwn, fun h => hwB ?_⟩
          obtain ⟨w', hw'B, heq⟩ := Finset.mem_image.mp h
          rwa [neg_injective heq] at hw'B
      · intro hz
        rw [Finset.mem_symmDiff] at hz
        rcases hz with ⟨hzB, hzn⟩ | ⟨hzn, hzB⟩
        · obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hzB
          exact Finset.mem_image.mpr ⟨w, Finset.mem_symmDiff.mpr (Or.inl ⟨hwB, fun h => hzn ((hmem_neg w).mpr h)⟩), rfl⟩
        · refine Finset.mem_image.mpr ⟨-z, Finset.mem_symmDiff.mpr (Or.inr ⟨(hmem_neg (-z)).mp (by simpa using hzn), fun h => hzB ?_⟩), neg_neg z⟩
          exact Finset.mem_image.mpr ⟨-z, h, neg_neg z⟩
    rw [← Finset.card_image_of_injective _ neg_injective, hmap, ← hcoset2]
    exact hsdBneg_nat
  have hH_card : P.card / 2 ≤ H.card + 4001 * Knat := by
    have h1 : A.card ≤ (H.image (x + ·)).card + (symmDiff A (H.image (x + ·))).card := by
      have hsub : A ⊆ H.image (x + ·) ∪ symmDiff A (H.image (x + ·)) := fun a ha => by
        by_cases hx : a ∈ H.image (x + ·)
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hx⟩))
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hHimg : (H.image (x + ·)).card = H.card := Finset.card_image_of_injective _ (add_right_injective x)
    rw [hHimg] at h1
    have hA_lo : P.card ≤ 2 * A.card + C + 4 := by omega
    dsimp only [Knat] at *; omega
  exact ⟨A, B, H, x, hA_img, hB_img, h0H, hsubH, hsdA1_nat, hB_sd, hH_card⟩

/-- Case (ii) structural reduction: any large point set `P` with `≤ |P|` ordinary lines
    lying near an irreducible conic `Q` plus a line `l` (balanced) is projectively equivalent
    to a point set within `K1` points of the standard Böröczky set `boroczkySet m`. -/
theorem conic_line_near_X2m (C : ℕ) :
    ∃ K1 N1 : ℕ, ∀ (P : Finset RP2) (Q : QuadForm) (l : RP2),
      N1 ≤ P.card → IsIrredQuad Q →
      (ordinaryLines P).card ≤ P.card →
      (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).card ≤ C →
      (P.filter (fun p => vanishesQuad Q p)).card ≤
        (P.filter (fun p => ¬ vanishesQuad Q p)).card + C →
      (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
        (P.filter (fun p => vanishesQuad Q p)).card + C →
      ∃ (g : GL3) (m : ℕ), 2 ^ 56 ≤ m ∧ 100 * K1 + 1000 ≤ m ∧
        (symmDiff (P.image (actRP2 g)) (boroczkySet m)).card ≤ K1 := by
  let Knat : ℕ := 2 * C + 10
  let K1 : ℕ := C + 8000 * Knat
  let N1 : ℕ := max (400000 * Knat) (2 * (max (2 ^ 56) (100 * K1 + 1000) + 4001 * Knat + 10))
  refine ⟨K1, N1, fun P Q l hcard hQ hord hoff hbal1 hbal2 => ?_⟩
  have hcard1 : 400000 * Knat ≤ P.card := le_trans (le_max_left _ _) hcard
  have hcard2 : 2 * (max (2 ^ 56) (100 * K1 + 1000) + 4001 * Knat + 10) ≤ P.card :=
    le_trans (le_max_right _ _) hcard
  -- Helper: Q has at least 3 points in P
  have hQ_ge3 : 3 ≤ (P.filter (fun p => vanishesQuad Q p)).card := by
    have hsplitQ : (P.filter (fun p => vanishesQuad Q p)).card +
        (P.filter (fun p => ¬ vanishesQuad Q p)).card = P.card :=
      Finset.card_filter_add_card_filter_not _
    dsimp only [Knat] at hcard1; omega
  -- Case split on |Q ∩ l| ∈ {2, 1, 0}
  by_cases h2 : ∃ p0 p1 : RP2, p0 ≠ p1 ∧ vanishesQuad Q p0 ∧ incident p0 l ∧
      vanishesQuad Q p1 ∧ incident p1 l
  · exfalso
    obtain ⟨p0, p1, hne, h0v, h0i, h1v, h1i⟩ := h2
    obtain ⟨ψ_σ, ψ_l, hgrp⟩ := conic_group_law_case2 Q hQ l p0 p1 hne h0v h0i h1v h1i
    let Pσ := (P.filter (fun p => vanishesQuad Q p)) \ {p0, p1}
    let Pl := P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p)
    obtain ⟨_, _, H, _, _, _, h0H, hsubH, _, _, hH_card⟩ :=
      conic_pullback_almost_group (G := Additive ℝˣ) hQ hcard1 hord hoff hbal1 hbal2 Pσ Pl
        Finset.sdiff_subset
        (by have := Finset.le_card_sdiff ({p0, p1} : Finset RP2) (P.filter (fun p => vanishesQuad Q p))
            rw [Finset.card_pair hne] at this; dsimp only [Pσ]; omega)
        (Finset.Subset.refl _) le_rfl
        (fun a => (ψ_σ (Additive.toMul a)).1) (fun b => (ψ_l (Additive.toMul b)).1)
        (fun _ _ h => Additive.toMul.injective (ψ_σ.injective (Subtype.ext h)))
        (fun _ _ h => Additive.toMul.injective (ψ_l.injective (Subtype.ext h)))
        (fun p hp => by
          obtain ⟨hpf, hpn⟩ := Finset.mem_sdiff.mp hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpn
          exact ⟨Additive.ofMul (ψ_σ.symm ⟨p, (Finset.mem_filter.mp hpf).2, hpn.1, hpn.2⟩),
            congrArg Subtype.val (ψ_σ.apply_symm_apply _)⟩)
        (fun p hp => by
          obtain ⟨_, hpi, hpnQ⟩ := Finset.mem_filter.mp hp
          have hp0 : p ≠ p0 := fun h => hpnQ (h ▸ h0v)
          have hp1 : p ≠ p1 := fun h => hpnQ (h ▸ h1v)
          exact ⟨Additive.ofMul (ψ_l.symm ⟨p, hpi, hp0, hp1⟩), congrArg Subtype.val (ψ_l.apply_symm_apply _)⟩)
        (fun a b c hab => by
          have hab' : Additive.toMul a ≠ Additive.toMul b := fun h => hab (Additive.toMul.injective h)
          exact (hgrp _ _ _ hab').trans (by constructor <;> intro h <;> exact h))
    let Hgrp := finsetAddSubgroup H h0H hsubH
    let : Fintype Hgrp := Finset.fintypeCoeSort H
    have hle2 : H.card ≤ 2 := by
      have := finite_addSubgroup_additive_units_card_le_two Hgrp
      change Fintype.card H ≤ 2 at this; rwa [Fintype.card_coe] at this
    omega
  · by_cases h1 : ∃ p0 : RP2, vanishesQuad Q p0 ∧ incident p0 l
    · exfalso
      obtain ⟨p0, h0v, h0i⟩ := h1
      have hpts : ∃ p1 : RP2, p1 ≠ p0 ∧ vanishesQuad Q p1 := by
        have hss : (P.filter (fun p => vanishesQuad Q p) \ {p0}).Nonempty := by
          apply Finset.card_pos.mp
          have := Finset.le_card_sdiff ({p0} : Finset RP2) (P.filter (fun p => vanishesQuad Q p))
          rw [Finset.card_singleton] at this; omega
        obtain ⟨p1, hp1⟩ := hss
        obtain ⟨h1f, h1n⟩ := Finset.mem_sdiff.mp hp1
        exact ⟨p1, Finset.notMem_singleton.mp h1n, (Finset.mem_filter.mp h1f).2⟩
      have huniq : ∀ p : RP2, vanishesQuad Q p → incident p l → p = p0 := by
        intro p hpv hpi
        by_contra hne
        exact h2 ⟨p0, p, Ne.symm hne, h0v, h0i, hpv, hpi⟩
      obtain ⟨ψ_σ, ψ_l, hgrp⟩ := conic_group_law_case1 Q hQ l p0 h0v h0i hpts huniq
      let Pσ := (P.filter (fun p => vanishesQuad Q p)) \ {p0}
      let Pl := P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p)
      obtain ⟨_, _, H, _, _, _, h0H, hsubH, _, _, hH_card⟩ :=
        conic_pullback_almost_group hQ hcard1 hord hoff hbal1 hbal2 Pσ Pl
          Finset.sdiff_subset
          (by have := Finset.le_card_sdiff ({p0} : Finset RP2) (P.filter (fun p => vanishesQuad Q p))
              rw [Finset.card_singleton] at this; dsimp only [Pσ]; omega)
          (Finset.Subset.refl _) le_rfl
          (fun a => (ψ_σ a).1) (fun b => (ψ_l b).1)
          (fun _ _ h => ψ_σ.injective (Subtype.ext h))
          (fun _ _ h => ψ_l.injective (Subtype.ext h))
          (fun p hp => by
            obtain ⟨hpf, hpn⟩ := Finset.mem_sdiff.mp hp
            exact ⟨ψ_σ.symm ⟨p, (Finset.mem_filter.mp hpf).2, Finset.notMem_singleton.mp hpn⟩,
              congrArg Subtype.val (ψ_σ.apply_symm_apply _)⟩)
          (fun p hp => by
            obtain ⟨_, hpi, hpnQ⟩ := Finset.mem_filter.mp hp
            have hp0 : p ≠ p0 := fun h => hpnQ (h ▸ h0v)
            exact ⟨ψ_l.symm ⟨p, hpi, hp0⟩, congrArg Subtype.val (ψ_l.apply_symm_apply _)⟩)
          hgrp
      let Hgrp := finsetAddSubgroup H h0H hsubH
      let : Fintype Hgrp := Finset.fintypeCoeSort H
      have hle2 : H.card ≤ 2 := by
        have := finite_addSubgroup_real_card_le_two Hgrp
        change Fintype.card H ≤ 2 at this; rwa [Fintype.card_coe] at this
      omega
    · -- Case 0: Q and l are disjoint!
      have hdisj : ∀ p : RP2, vanishesQuad Q p → ¬ incident p l := fun p hpv hpi => h1 ⟨p, hpv, hpi⟩
      have hpts : ∃ p1 p2 : RP2, p1 ≠ p2 ∧ vanishesQuad Q p1 ∧ vanishesQuad Q p2 := by
        obtain ⟨p1, hp1, p2, hp2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun p => vanishesQuad Q p)).card)
        exact ⟨p1, p2, hne, (Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
      obtain ⟨g0, hg0_l, hg0_Q⟩ := conic_case0_normal_form Q hQ l hpts hdisj
      let e1 := Equiv.ofBijective _ unitCircleMap_bijective
      let e2 := Equiv.ofBijective _ lineZ0CircleMap_bijective
      let fσ : AddCircle (1 : ℝ) → RP2 := fun t => actRP2 g0.inv (unitCircleMap t)
      let fl : AddCircle (1 : ℝ) → RP2 := fun s => actRP2 g0.inv (lineZ0CircleMap s)
      have hfσ_inj : Function.Injective fσ := fun _ _ h =>
        e1.injective (Subtype.ext (actRP2_injective g0.inv h))
      have hfl_inj : Function.Injective fl := fun _ _ h =>
        e2.injective (Subtype.ext (actRP2_injective g0.inv h))
      have hgrp0 : ∀ a b c : AddCircle (1 : ℝ), a ≠ b → (collinear3 (fσ a) (fσ b) (fl c) ↔ a + b + c = 0) := by
        intro a b c hab
        rw [← collinear3_actRP2 g0]
        change collinear3 (actRP2 g0 (actRP2 g0.inv (unitCircleMap a)))
          (actRP2 g0 (actRP2 g0.inv (unitCircleMap b)))
          (actRP2 g0 (actRP2 g0.inv (lineZ0CircleMap c))) ↔ a + b + c = 0
        rw [actRP2_inv_right, actRP2_inv_right, actRP2_inv_right]
        have hne_pt : unitCircleMap a ≠ unitCircleMap b := fun h => hab (e1.injective (Subtype.ext h))
        induction a using Quotient.ind with
        | _ ra =>
          induction b using Quotient.ind with
          | _ rb =>
            induction c using Quotient.ind with
            | _ rc =>
              change mkRP2 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1) _ ≠
                mkRP2 (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1) _ at hne_pt
              change collinear3 (mkRP2 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1) _)
                (mkRP2 (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1) _)
                (mkRP2 (Real.sin (Real.pi * rc), Real.cos (Real.pi * rc), 0) _) ↔ _
              rw [collinear3_mkRP2_iff _ _ _ hne_pt]
              have hdet : det3 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1)
                  (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1)
                  (Real.sin (Real.pi * rc), Real.cos (Real.pi * rc), 0) =
                  -2 * Real.sin (Real.pi * (rb - ra)) * Real.sin (Real.pi * (ra + rb + rc)) := by
                simp only [det3, dot3, cross3]
                have hcs := Real.cos_sub_cos (2 * Real.pi * rb) (2 * Real.pi * ra)
                have hsn := Real.sin_sub_sin (2 * Real.pi * ra) (2 * Real.pi * rb)
                have hadd := Real.sin_add (Real.pi * (ra + rb)) (Real.pi * rc)
                have h1 : (2 * Real.pi * rb + 2 * Real.pi * ra) / 2 = Real.pi * (ra + rb) := by ring
                have h2 : (2 * Real.pi * rb - 2 * Real.pi * ra) / 2 = Real.pi * (rb - ra) := by ring
                have h3 : (2 * Real.pi * ra - 2 * Real.pi * rb) / 2 = -(Real.pi * (rb - ra)) := by ring
                have h4 : (2 * Real.pi * ra + 2 * Real.pi * rb) / 2 = Real.pi * (ra + rb) := by ring
                have h5 : Real.pi * (ra + rb) + Real.pi * rc = Real.pi * (ra + rb + rc) := by ring
                rw [h1, h2] at hcs; rw [h3, h4, Real.sin_neg] at hsn; rw [h5] at hadd
                linear_combination Real.sin (Real.pi * rc) * hsn + Real.cos (Real.pi * rc) * hcs +
                  2 * Real.sin (Real.pi * (rb - ra)) * hadd
              rw [hdet]
              have hsin_ne : Real.sin (Real.pi * (rb - ra)) ≠ 0 := by
                intro h0
                obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
                exact hab ((addCircle_coe_eq_iff ra rb).mpr ⟨k, by nlinarith [Real.pi_pos]⟩)
              rw [mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hsin_ne), Real.sin_eq_zero_iff]
              change (∃ k : ℤ, k * Real.pi = Real.pi * (ra + rb + rc)) ↔
                ((ra + rb + rc : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
              rw [addCircle_coe_eq_iff]
              constructor
              · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩
              · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩
      let Pσ := P.filter (fun p => vanishesQuad Q p)
      let Pl := P.filter (fun p => incident p l ∧ ¬ vanishesQuad Q p)
      obtain ⟨A, B, H, x, hA_img, hB_img, h0H, hsubH, hsdA, hsdB, hH_card⟩ :=
        conic_pullback_almost_group hQ hcard1 hord hoff hbal1 hbal2 Pσ Pl
          (Finset.Subset.refl _) (by dsimp only [Pσ]; omega) (Finset.Subset.refl _) le_rfl
          fσ fl hfσ_inj hfl_inj
          (fun p hp => by
            have hQ' := (hg0_Q p).mp (Finset.mem_filter.mp hp).2
            refine ⟨e1.symm ⟨actRP2 g0 p, hQ'⟩, ?_⟩
            dsimp only [fσ]
            have := congrArg Subtype.val (e1.apply_symm_apply ⟨actRP2 g0 p, hQ'⟩)
            dsimp only [e1] at this
            change unitCircleMap (e1.symm ⟨actRP2 g0 p, hQ'⟩) = actRP2 g0 p at this
            rw [this, actRP2_inv_left])
          (fun p hp => by
            have hl' : incident (actRP2 g0 p) lineZ0 := by
              rw [← hg0_l, incident_actRP2]; exact (Finset.mem_filter.mp hp).2.1
            refine ⟨e2.symm ⟨actRP2 g0 p, hl'⟩, ?_⟩
            dsimp only [fl]
            have := congrArg Subtype.val (e2.apply_symm_apply ⟨actRP2 g0 p, hl'⟩)
            dsimp only [e2] at this
            change lineZ0CircleMap (e2.symm ⟨actRP2 g0 p, hl'⟩) = actRP2 g0 p at this
            rw [this, actRP2_inv_left])
          hgrp0
      -- H = rootsSubgroup m!
      set m := H.card
      have hm_ge : max (2 ^ 56) (100 * K1 + 1000) ≤ m := by omega
      have hH_eq : H = rootsSubgroup m := finite_addSubgroup_addCircle_eq_rootsSubgroup H h0H hsubH
      -- Lift x to rx : ℝ and rotate by -2π rx!
      obtain ⟨rx, hrx⟩ := QuotientAddGroup.mk_surjective x
      let g := (rotGL3 (-2 * Real.pi * rx)).mul g0
      refine ⟨g, m, le_trans (le_max_left _ _) hm_ge, le_trans (le_max_right _ _) hm_ge, ?_⟩
      -- Compute symmDiff (P.image (actRP2 g)) (boroczkySet m)
      have hact_fσ : ∀ t : AddCircle (1 : ℝ), actRP2 g (fσ t) = unitCircleMap (t - x) := by
        intro t
        dsimp only [g, fσ]
        rw [actRP2_mul, actRP2_inv_right, actRP2_rotGL3_unitCircle, hrx]
      have hact_fl : ∀ s : AddCircle (1 : ℝ), actRP2 g (fl s) = lineZ0CircleMap (s + (x + x)) := by
        intro s
        dsimp only [g, fl]
        rw [actRP2_mul, actRP2_inv_right, actRP2_rotGL3_lineZ0, hrx]
      have hX_eq : boroczkySet m =
          (H.image (x + ·)).image (fun t => actRP2 g (fσ t)) ∪
          (H.image ((-(x + x)) + ·)).image (fun s => actRP2 g (fl s)) := by
        dsimp only [boroczkySet]; rw [← hH_eq]; congr 1
        · ext q; simp only [Finset.mem_image, hact_fσ]
          constructor
          · rintro ⟨h, hhH, rfl⟩; exact ⟨x + h, ⟨h, hhH, rfl⟩, by rw [add_sub_cancel_left]⟩
          · rintro ⟨_, ⟨h, hhH, rfl⟩, rfl⟩; exact ⟨h, hhH, by rw [add_sub_cancel_left]⟩
        · ext q; simp only [Finset.mem_image, hact_fl]
          constructor
          · rintro ⟨h, hhH, rfl⟩; exact ⟨-(x + x) + h, ⟨h, hhH, rfl⟩, by rw [add_comm (-(x + x)) h, add_assoc, neg_add_cancel, add_zero]⟩
          · rintro ⟨_, ⟨h, hhH, rfl⟩, rfl⟩; exact ⟨h, hhH, by rw [add_comm (-(x + x)) h, add_assoc, neg_add_cancel, add_zero]⟩
      have hP_cov : P ⊆ Pσ ∪ Pl ∪ P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l)) := by
        intro p hp
        by_cases hQp : vanishesQuad Q p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hQp⟩))
        · by_cases hlp : incident p l
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hlp, hQp⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, fun h => h.elim hQp hlp⟩)
      have hsd_sub : symmDiff (P.image (actRP2 g)) (boroczkySet m) ⊆
          (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).image (actRP2 g) ∪
          (symmDiff A (H.image (x + ·))).image (fun t => actRP2 g (fσ t)) ∪
          (symmDiff B (H.image ((-(x + x)) + ·))).image (fun s => actRP2 g (fl s)) := by
        intro q hq
        rw [hX_eq] at hq
        rcases Finset.mem_symmDiff.mp hq with ⟨hqP, hqnX⟩ | ⟨hqX, hqnP⟩
        · obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hqP
          rcases Finset.mem_union.mp (hP_cov hpP) with hp1 | hp_off
          · rcases Finset.mem_union.mp hp1 with hpσ | hpl
            · rw [← hA_img] at hpσ
              obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hpσ
              refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ?_, rfl⟩))
              exact Finset.mem_symmDiff.mpr (Or.inl ⟨haA, fun haH =>
                hqnX (Finset.mem_union_left _ (Finset.mem_image_of_mem _ haH))⟩)
            · rw [← hB_img] at hpl
              obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hpl
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, ?_, rfl⟩)
              exact Finset.mem_symmDiff.mpr (Or.inl ⟨hbB, fun hbH =>
                hqnX (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hbH))⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp_off))
        · rcases Finset.mem_union.mp hqX with hq1 | hq2
          · obtain ⟨a, haH, rfl⟩ := Finset.mem_image.mp hq1
            refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ?_, rfl⟩))
            refine Finset.mem_symmDiff.mpr (Or.inr ⟨haH, fun haA => hqnP ?_⟩)
            have : fσ a ∈ P := (Finset.mem_filter.mp (hA_img ▸ Finset.mem_image_of_mem fσ haA)).1
            exact Finset.mem_image_of_mem _ this
          · obtain ⟨b, hbH, rfl⟩ := Finset.mem_image.mp hq2
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, ?_, rfl⟩)
            refine Finset.mem_symmDiff.mpr (Or.inr ⟨hbH, fun hbB => hqnP ?_⟩)
            have : fl b ∈ P := (Finset.mem_filter.mp (hB_img ▸ Finset.mem_image_of_mem fl hbB)).1
            exact Finset.mem_image_of_mem _ this
      calc (symmDiff (P.image (actRP2 g)) (boroczkySet m)).card
        _ ≤ ((P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).image (actRP2 g) ∪
            (symmDiff A (H.image (x + ·))).image (fun t => actRP2 g (fσ t))).card +
            ((symmDiff B (H.image ((-(x + x)) + ·))).image (fun s => actRP2 g (fl s))).card :=
            (Finset.card_le_card hsd_sub).trans (Finset.card_union_le _ _)
        _ ≤ ((P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).image (actRP2 g)).card +
            ((symmDiff A (H.image (x + ·))).image (fun t => actRP2 g (fσ t))).card +
            ((symmDiff B (H.image ((-(x + x)) + ·))).image (fun s => actRP2 g (fl s))).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).card +
            (symmDiff A (H.image (x + ·))).card + (symmDiff B (H.image ((-(x + x)) + ·))).card :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) Finset.card_image_le
        _ ≤ C + 4000 * (2 * C + 10) + 4000 * (2 * C + 10) :=
            Nat.add_le_add (Nat.add_le_add hoff (by convert hsdA)) (by convert hsdB)
        _ = K1 := by dsimp only [K1, Knat]; ring

end Conjectures.Goldbach.GreenTao2013
