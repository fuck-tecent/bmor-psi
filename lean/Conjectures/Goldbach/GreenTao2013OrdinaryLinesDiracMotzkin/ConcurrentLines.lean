import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ProjTrans
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Arrangements

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-- Green-Tao Lemma 6.2: If at least 2/3 of P lies on a single line l and P spans <= K * |P|
    ordinary lines, then at most 3 * K points of P lie off l. -/
theorem lemma_6_2_single_line (P : Finset RP2) (l : RP2) (K : ℕ)
    (hord : (ordinaryLines P).card ≤ K * P.card)
    (hmaj : 2 * P.card ≤ 3 * (linePoints P l).card) :
    (P.filter (fun p => ¬ incident p l)).card ≤ 3 * K := by
  by_cases hP0 : P.card = 0
  · have hle : (P.filter (fun p => ¬ incident p l)).card ≤ P.card := Finset.card_filter_le _ _
    omega
  let Pon := linePoints P l
  let Poff := P.filter (fun p => ¬ incident p l)
  have hsplit : Pon.card + Poff.card = P.card := Finset.card_filter_add_card_filter_not _
  -- For each p ∈ Poff, define the set of ordinary lines of P passing through p and a point of Pon.
  let ordThru (p : RP2) : Finset RP2 :=
    (ordinaryLines P).filter (fun l' => incident p l' ∧ ∃ q ∈ Pon, incident q l')
  -- For distinct p1, p2 ∈ Poff, ordThru p1 and ordThru p2 are disjoint!
  have hdisj : Set.PairwiseDisjoint (Poff : Set RP2) ordThru := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l' hl1 hl2
    have hcard2 : (linePoints P l').card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl1).1).2
    have hp1P : p1 ∈ P := (Finset.mem_filter.mp hp1).1
    have hp2P : p2 ∈ P := (Finset.mem_filter.mp hp2).1
    have hp1l' : incident p1 l' := (Finset.mem_filter.mp hl1).2.1
    have hp2l' : incident p2 l' := (Finset.mem_filter.mp hl2).2.1
    obtain ⟨q, hqPon, hql'⟩ := (Finset.mem_filter.mp hl1).2.2
    have hqP : q ∈ P := (Finset.mem_filter.mp hqPon).1
    have hql : incident q l := (Finset.mem_filter.mp hqPon).2
    have hp1q : p1 ≠ q := fun h => (Finset.mem_filter.mp hp1).2 (h ▸ hql)
    have hp2q : p2 ≠ q := fun h => (Finset.mem_filter.mp hp2).2 (h ▸ hql)
    have hsub3 : ({p1, p2, q} : Finset RP2) ⊆ linePoints P l' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_filter.mpr ⟨hp1P, hp1l'⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨hp2P, hp2l'⟩
        · rw [Finset.mem_singleton] at hx2; subst hx2
          exact Finset.mem_filter.mpr ⟨hqP, hql'⟩
    have h3 : ({p1, p2, q} : Finset RP2).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hp1q]),
          Finset.card_insert_of_notMem (by simp [hp2q]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub3
    omega
  -- Lower bound |(ordThru p)| >= Pon.card - Poff.card for every p ∈ Poff
  have hthru_ge : ∀ p ∈ Poff, Pon.card ≤ (ordThru p).card + Poff.card := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpl : ¬ incident p l := (Finset.mem_filter.mp hp).2
    -- Every q ∈ Pon gives a distinct line join p q
    let J := Pon.image (fun q => join p q)
    have hJ_card : J.card = Pon.card := by
      rw [Finset.card_image_of_injOn]
      intro q1 hq1 q2 hq2 heq
      have hq1l : incident q1 l := (Finset.mem_filter.mp hq1).2
      have hq2l : incident q2 l := (Finset.mem_filter.mp hq2).2
      have hpq1 : p ≠ q1 := fun h => hpl (h ▸ hq1l)
      have hpq2 : p ≠ q2 := fun h => hpl (h ▸ hq2l)
      by_contra h12
      dsimp only at heq
      have hq2_j : incident q2 (join p q1) := by rw [heq]; exact incident_join_right hpq2
      have hl_eq : join p q1 = l :=
        (join_unique h12 (incident_join_right hpq1) hq2_j).trans (join_unique h12 hq1l hq2l).symm
      exact hpl (hl_eq ▸ incident_join_left hpq1)
    -- Split J into J ∩ ordThru p and J \ ordThru p
    have hnonord_le : (J.filter (fun l' => l' ∉ ordThru p)).card ≤ Poff.card := by
      -- Each l' ∈ J \ ordThru p contains some r ∈ Poff with r ≠ p, and different l' give different r
      have hex : ∀ l' ∈ J.filter (fun l' => l' ∉ ordThru p), ∃ r ∈ Poff, r ≠ p ∧ incident r l' := by
        intro l' hl'
        have hl'J : l' ∈ J := (Finset.mem_filter.mp hl').1
        have hl'no : l' ∉ ordThru p := (Finset.mem_filter.mp hl').2
        obtain ⟨q, hqPon, rfl⟩ := Finset.mem_image.mp hl'J
        have hqP : q ∈ P := (Finset.mem_filter.mp hqPon).1
        have hql : incident q l := (Finset.mem_filter.mp hqPon).2
        have hpq : p ≠ q := fun h => hpl (h ▸ hql)
        have hsub2 : ({p, q} : Finset RP2) ⊆ linePoints P (join p q) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨hpP, incident_join_left hpq⟩
          · rw [Finset.mem_singleton] at hx2; subst hx2
            exact Finset.mem_filter.mpr ⟨hqP, incident_join_right hpq⟩
        have hge2 : 2 ≤ (linePoints P (join p q)).card := by
          have := Finset.card_le_card hsub2
          rwa [Finset.card_pair hpq] at this
        have hne2 : (linePoints P (join p q)).card ≠ 2 := by
          intro h2
          apply hl'no
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, h2⟩, incident_join_left hpq, q, hqPon, incident_join_right hpq⟩
          rw [linesOf, Finset.mem_image]
          exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hpP, hqP, hpq⟩, rfl⟩
        have hgt2 : 2 < (linePoints P (join p q)).card := by omega
        have hrem_pos : 0 < ((linePoints P (join p q)) \ {p, q}).card := by
          rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hpq]; omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hrem_pos
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hrP : r ∈ P := (Finset.mem_filter.mp hr.1).1
        have hrl' : incident r (join p q) := (Finset.mem_filter.mp hr.1).2
        have hrnl : ¬ incident r l := by
          intro hrl
          have hl_eq : join p q = l :=
            (join_unique hr.2.2 hrl' (incident_join_right hpq)).trans (join_unique hr.2.2 hrl hql).symm
          exact hpl (hl_eq ▸ incident_join_left hpq)
        exact ⟨r, Finset.mem_filter.mpr ⟨hrP, hrnl⟩, hr.2.1, hrl'⟩
      let pick : RP2 → RP2 := fun l' =>
        if h : l' ∈ J.filter (fun l' => l' ∉ ordThru p) then (hex l' h).choose else p
      have hinj : Set.InjOn pick (J.filter (fun l' => l' ∉ ordThru p)) := by
        intro l1 hl1 l2 hl2 heq
        have hl1' : l1 ∈ J.filter (fun l' => l' ∉ ordThru p) := Finset.mem_coe.mp hl1
        have hl2' : l2 ∈ J.filter (fun l' => l' ∉ ordThru p) := Finset.mem_coe.mp hl2
        simp only [pick, dif_pos hl1', dif_pos hl2'] at heq
        have h1 := (hex l1 hl1').choose_spec
        have h2 := (hex l2 hl2').choose_spec
        rw [← heq] at h2
        have hp1 : incident p l1 := by
          obtain ⟨q, hqPon, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl1).1
          exact incident_join_left (fun h => hpl (h ▸ (Finset.mem_filter.mp hqPon).2))
        have hp2 : incident p l2 := by
          obtain ⟨q, hqPon, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl2).1
          exact incident_join_left (fun h => hpl (h ▸ (Finset.mem_filter.mp hqPon).2))
        exact (join_unique h1.2.1 h1.2.2 hp1).trans (join_unique h1.2.1 h2.2.2 hp2).symm
      have hmaps : Set.MapsTo pick (J.filter (fun l' => l' ∉ ordThru p)) Poff := by
        intro l' hl'
        have hl'' : l' ∈ J.filter (fun l' => l' ∉ ordThru p) := Finset.mem_coe.mp hl'
        simp only [pick, dif_pos hl'']
        exact (hex l' hl'').choose_spec.1
      exact Finset.card_le_card_of_injOn pick hmaps hinj
    have hJ_split : (J.filter (fun l' => l' ∈ ordThru p)).card + (J.filter (fun l' => l' ∉ ordThru p)).card = J.card :=
      Finset.card_filter_add_card_filter_not _
    have hin_le : (J.filter (fun l' => l' ∈ ordThru p)).card ≤ (ordThru p).card :=
      Finset.card_le_card (fun l' hl' => (Finset.mem_filter.mp hl').2)
    omega
  -- Sum over Poff: Poff.card * (Pon.card - Poff.card) <= (ordinaryLines P).card <= K * P.card
  have hbi_sub : Poff.biUnion ordThru ⊆ ordinaryLines P := by
    intro l' hl'
    rw [Finset.mem_biUnion] at hl'
    obtain ⟨p, _, hl'p⟩ := hl'
    exact (Finset.mem_filter.mp hl'p).1
  have hsum_le : ∑ p ∈ Poff, (ordThru p).card ≤ K * P.card := by
    calc ∑ p ∈ Poff, (ordThru p).card
        = (Poff.biUnion ordThru).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (ordinaryLines P).card := Finset.card_le_card hbi_sub
      _ ≤ K * P.card := hord
  -- 3 * (ordThru p).card >= P.card for every p ∈ Poff!
  have h3ge : ∀ p ∈ Poff, P.card ≤ 3 * (ordThru p).card := by
    intro p hp
    have h1 := hthru_ge p hp
    have hPon : Pon.card = (linePoints P l).card := rfl
    omega
  have hmul : Poff.card * P.card ≤ 3 * K * P.card := by
    calc Poff.card * P.card
        = ∑ _p ∈ Poff, P.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Poff, 3 * (ordThru p).card := Finset.sum_le_sum h3ge
      _ = 3 * ∑ p ∈ Poff, (ordThru p).card := by rw [Finset.mul_sum]
      _ ≤ 3 * (K * P.card) := Nat.mul_le_mul_left 3 hsum_le
      _ = 3 * K * P.card := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-! ### Betts's Proof of Proposition 6.4 (Concurrent Lines via Dual Parallel Affine Lines) -/

/-- An affine line in ℝ² represented by a projective point l ∈ RP2 distinct from [0,0,1].
    A point (x, y) ∈ ℝ² lies on l iff incident (mkRP2 (x, y, 1) _) l. -/
private def affPt (x y : ℝ) : RP2 :=
  mkRP2 (x, y, 1) (by intro h; have := congrArg Prod.snd (congrArg Prod.snd h); norm_num at this)

private lemma affPt_inj {x1 y1 x2 y2 : ℝ} (h : affPt x1 y1 = affPt x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  rw [affPt, affPt, mkRP2_eq_iff] at h
  obtain ⟨c, _, hc⟩ := h
  have h3 : 1 = c * 1 := congrArg Prod.snd (congrArg Prod.snd hc)
  have hc1 : c = 1 := by linarith only [h3]
  subst hc1
  simp only [smul3, one_mul, Prod.mk.injEq] at hc
  exact ⟨hc.1.symm, hc.2.1.symm⟩

/-- Extract a canonical representative (a, b, c) for an affine line l ≠ lineZ0
    normalized so its direction vector (-b, a) lies in the right/upward half-plane:
    -b > 0 ∨ (-b = 0 ∧ a > 0), i.e., b < 0 ∨ (b = 0 ∧ a > 0). -/
private noncomputable def affLineRep (l : RP2) : ℝ × ℝ × ℝ :=
  let v := Quotient.out l
  let a := v.1.1; let b := v.1.2.1; let c := v.1.2.2
  if b < 0 ∨ (b = 0 ∧ 0 < a) then (a, b, c) else (-a, -b, -c)

private lemma affLineRep_spec {l : RP2} (hl : l ≠ lineZ0) :
    let r := affLineRep l
    (r.2.1 < 0 ∨ (r.2.1 = 0 ∧ 0 < r.1)) ∧
    (∀ x y : ℝ, incident (affPt x y) l ↔ r.1 * x + r.2.1 * y + r.2.2 = 0) := by
  have hrep : mkRP2 (Quotient.out l).1 (Quotient.out l).2 = l := Quotient.out_eq l
  let v := (Quotient.out l).1
  have hv_ne : v ≠ (0, 0, 0) := (Quotient.out l).2
  have hab_ne : v.1 ≠ 0 ∨ v.2.1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hl
    have hv3 : v.2.2 ≠ 0 := by intro hz; apply hv_ne; ext <;> simp [h.1, h.2, hz]
    rw [← hrep, lineZ0, mkRP2_eq_iff]
    refine ⟨v.2.2⁻¹, inv_ne_zero hv3, ?_⟩
    simp only [smul3, Prod.mk.injEq]
    exact ⟨by rw [show (Quotient.out l).1.1 = 0 from h.1]; ring, by rw [show (Quotient.out l).1.2.1 = 0 from h.2]; ring, (inv_mul_cancel₀ hv3).symm⟩
  have hcond : (v.2.1 < 0 ∨ (v.2.1 = 0 ∧ 0 < v.1)) ∨ ((-v.2.1) < 0 ∨ ((-v.2.1) = 0 ∧ 0 < -v.1)) := by
    rcases lt_trichotomy v.2.1 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases hab_ne with ha | hb
      · rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨heq, ha_gt⟩)
      · exact absurd heq hb
    · exact Or.inr (Or.inl (by linarith))
  have hinc_v : ∀ x y : ℝ, incident (affPt x y) l ↔ v.1 * x + v.2.1 * y + v.2.2 = 0 := by
    intro x y
    conv_lhs => rw [← hrep, affPt]
    rw [incident_mkRP2]
    change x * v.1 + y * v.2.1 + 1 * v.2.2 = 0 ↔ v.1 * x + v.2.1 * y + v.2.2 = 0
    constructor <;> intro h <;> linarith only [h]
  dsimp only [affLineRep]
  split_ifs with hc
  · exact ⟨hc, fun x y => hinc_v x y⟩
  · refine ⟨hcond.resolve_left hc, fun x y => ?_⟩
    rw [hinc_v x y]
    constructor <;> intro h <;> linarith only [h]

/-- Two affine lines are parallel iff their normal vectors are proportional. -/
private def affParallel (l1 l2 : RP2) : Prop :=
  let r1 := affLineRep l1
  let r2 := affLineRep l2
  r1.1 * r2.2.1 - r1.2.1 * r2.1 = 0

/-- Direction vector d(l) = (-b, a) of an affine line l, always in the right/upward half-plane. -/
private noncomputable def affDir (l : RP2) : ℝ × ℝ :=
  let r := affLineRep l
  (-r.2.1, r.1)

private lemma affDir_halfplane {l : RP2} (hl : l ≠ lineZ0) :
    0 < (affDir l).1 ∨ ((affDir l).1 = 0 ∧ 0 < (affDir l).2) := by
  have h := (affLineRep_spec hl).1
  dsimp only [affDir]
  rcases h with hb | ⟨hb, ha⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, ha⟩

private lemma affParallel_iff_det_dir {l1 l2 : RP2} :
    affParallel l1 l2 ↔ (affDir l1).1 * (affDir l2).2 - (affDir l1).2 * (affDir l2).1 = 0 := by
  dsimp only [affParallel, affDir]
  constructor <;> intro h <;> linarith only [h]

private lemma affParallel_iff_meet_z0 {l1 l2 : RP2} (hl1 : l1 ≠ lineZ0) (hl2 : l2 ≠ lineZ0) (hne : l1 ≠ l2) :
    affParallel l1 l2 ↔ incident (meet l1 l2) lineZ0 := by
  -- Both ways: l1, l2 have no affine intersection iff they are parallel!
  have h1 := (affLineRep_spec hl1).2
  have h2 := (affLineRep_spec hl2).2
  let r1 := affLineRep l1
  let r2 := affLineRep l2
  let det := r1.1 * r2.2.1 - r1.2.1 * r2.1
  constructor
  · intro hpar
    -- Suppose meet l1 l2 is not on lineZ0; then it is affPt x y for some x, y, contradicting hne + hpar
    by_contra hnot
    have hrep : mkRP2 (Quotient.out (meet l1 l2)).1 (Quotient.out (meet l1 l2)).2 = meet l1 l2 :=
      Quotient.out_eq (meet l1 l2)
    let w := (Quotient.out (meet l1 l2)).1
    have hw3 : w.2.2 ≠ 0 := by
      intro hz; apply hnot
      rw [← hrep, lineZ0, incident_mkRP2]
      change w.1 * 0 + w.2.1 * 0 + w.2.2 * 1 = 0; linarith only [hz]
    have hpt : meet l1 l2 = affPt (w.1 / w.2.2) (w.2.1 / w.2.2) := by
      rw [← hrep, affPt, mkRP2_eq_iff]
      refine ⟨w.2.2⁻¹, inv_ne_zero hw3, ?_⟩
      simp only [smul3, Prod.mk.injEq]
      exact ⟨by change w.1 / w.2.2 = w.2.2⁻¹ * w.1; rw [div_eq_inv_mul],
             by change w.2.1 / w.2.2 = w.2.2⁻¹ * w.2.1; rw [div_eq_inv_mul],
             (inv_mul_cancel₀ hw3).symm⟩
    have hinc1 : r1.1 * (w.1 / w.2.2) + r1.2.1 * (w.2.1 / w.2.2) + r1.2.2 = 0 :=
      (h1 _ _).mp (hpt ▸ incident_meet_left hne)
    have hinc2 : r2.1 * (w.1 / w.2.2) + r2.2.1 * (w.2.1 / w.2.2) + r2.2.2 = 0 :=
      (h2 _ _).mp (hpt ▸ incident_meet_right hne)
    -- Then r1 and r2 are proportional (including c!), so l1 = l2!
    have hpar' : r1.1 * r2.2.1 - r1.2.1 * r2.1 = 0 := hpar
    -- Both l1 and l2 pass through affPt (x, y) AND through affPt (x + d1.1, y + d1.2)
    let x := w.1 / w.2.2; let y := w.2.1 / w.2.2
    let x' := x - r1.2.1; let y' := y + r1.1
    have hp_ne : affPt x y ≠ affPt x' y' := by
      intro heq
      have ⟨hx, hy⟩ := affPt_inj heq
      have hhp := (affLineRep_spec hl1).1
      rcases hhp with hb | ⟨hb, ha⟩
      · linarith only [hx, hb]
      · linarith only [hy, ha]
    have hx'1 : incident (affPt x' y') l1 := (h1 x' y').mpr (by dsimp only [x', y']; linarith only [hinc1])
    have hx'2 : incident (affPt x' y') l2 := (h2 x' y').mpr (by dsimp only [x', y']; linear_combination hinc2 + hpar')
    have hEq := (join_unique hp_ne (hpt ▸ incident_meet_left hne) hx'1).trans
      (join_unique hp_ne (hpt ▸ incident_meet_right hne) hx'2).symm
    exact hne hEq
  · intro hinc
    by_contra hnotpar
    have hdet : r1.1 * r2.2.1 - r1.2.1 * r2.1 ≠ 0 := hnotpar
    let x := (r1.2.1 * r2.2.2 - r2.2.1 * r1.2.2) / (r1.1 * r2.2.1 - r1.2.1 * r2.1)
    let y := (r2.1 * r1.2.2 - r1.1 * r2.2.2) / (r1.1 * r2.2.1 - r1.2.1 * r2.1)
    have h1xy : incident (affPt x y) l1 := (h1 x y).mpr (by
      dsimp only [x, y, r1, r2] at hdet ⊢
      apply (mul_left_inj' hdet).mp
      simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdet, zero_mul]; ring)
    have h2xy : incident (affPt x y) l2 := (h2 x y).mpr (by
      dsimp only [x, y, r1, r2] at hdet ⊢
      apply (mul_left_inj' hdet).mp
      simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdet, zero_mul]; ring)
    have hmeq : affPt x y = meet l1 l2 := meet_unique hne h1xy h2xy
    rw [← hmeq, affPt, lineZ0, incident_mkRP2] at hinc
    change x * 0 + y * 0 + 1 * 1 = 0 at hinc
    linarith only [hinc]

/-- Non-parallel affine lines intersect at a unique affine point. -/
private noncomputable def affInter (l1 l2 : RP2) : ℝ × ℝ :=
  let r1 := affLineRep l1
  let r2 := affLineRep l2
  let d := r1.1 * r2.2.1 - r1.2.1 * r2.1
  ((r1.2.1 * r2.2.2 - r2.2.1 * r1.2.2) / d, (r2.1 * r1.2.2 - r1.1 * r2.2.2) / d)

private lemma affInter_spec {l1 l2 : RP2} (hl1 : l1 ≠ lineZ0) (hl2 : l2 ≠ lineZ0)
    (hnp : ¬ affParallel l1 l2) :
    incident (affPt (affInter l1 l2).1 (affInter l1 l2).2) l1 ∧
    incident (affPt (affInter l1 l2).1 (affInter l1 l2).2) l2 := by
  have hdet : (affLineRep l1).1 * (affLineRep l2).2.1 - (affLineRep l1).2.1 * (affLineRep l2).1 ≠ 0 := hnp
  constructor
  · exact (affLineRep_spec hl1).2 _ _ |>.mpr (by
      dsimp only [affInter]; apply (mul_left_inj' hdet).mp
      simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdet, zero_mul]; ring)
  · exact (affLineRep_spec hl2).2 _ _ |>.mpr (by
      dsimp only [affInter]; apply (mul_left_inj' hdet).mp
      simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hdet, zero_mul]; ring)

/-- For an arrangement ℒ of affine lines (all ≠ lineZ0), an affine point p is ordinary if
    precisely 2 lines of ℒ pass through affPt p.1 p.2, and triple if >= 3 lines pass through it. -/
private noncomputable def affOrdPts (L : Finset RP2) : Finset (ℝ × ℝ) :=
  ((L.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2)).filter
    (fun pt => (L.filter (fun l => incident (affPt pt.1 pt.2) l)).card = 2)

private noncomputable def affTriplePts (L : Finset RP2) : Finset (ℝ × ℝ) :=
  ((L.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2)).filter
    (fun pt => 3 ≤ (L.filter (fun l => incident (affPt pt.1 pt.2) l)).card)

/-- Ordering 3 distinct non-parallel half-plane direction vectors so the middle one has
    positive determinant with the outer two. -/
private lemma three_halfplane_dirs_middle {d1 d2 d3 : ℝ × ℝ}
    (h1 : 0 < d1.1 ∨ (d1.1 = 0 ∧ 0 < d1.2))
    (h2 : 0 < d2.1 ∨ (d2.1 = 0 ∧ 0 < d2.2))
    (h3 : 0 < d3.1 ∨ (d3.1 = 0 ∧ 0 < d3.2))
    (h12 : d1.1 * d2.2 - d1.2 * d2.1 ≠ 0)
    (h13 : d1.1 * d3.2 - d1.2 * d3.1 ≠ 0)
    (h23 : d2.1 * d3.2 - d2.2 * d3.1 ≠ 0) :
    (0 < d1.1 * d2.2 - d1.2 * d2.1 ∧ 0 < d2.1 * d3.2 - d2.2 * d3.1) ∨
    (0 < d1.1 * d3.2 - d1.2 * d3.1 ∧ 0 < d3.1 * d2.2 - d3.2 * d2.1) ∨
    (0 < d2.1 * d1.2 - d2.2 * d1.1 ∧ 0 < d1.1 * d3.2 - d1.2 * d3.1) ∨
    (0 < d2.1 * d3.2 - d2.2 * d3.1 ∧ 0 < d3.1 * d1.2 - d3.2 * d1.1) ∨
    (0 < d3.1 * d1.2 - d3.2 * d1.1 ∧ 0 < d1.1 * d2.2 - d1.2 * d2.1) ∨
    (0 < d3.1 * d2.2 - d3.2 * d2.1 ∧ 0 < d2.1 * d1.2 - d2.2 * d1.1) := by
  -- Notice: for half-plane vectors, det(u, v) > 0 is a strict total order (slope order)!
  -- Just case split on signs of the 3 determinants; the only impossible combinations are the 2 cyclic ones!
  have hcyc : ∀ (u v w : ℝ × ℝ),
      (0 < u.1 ∨ (u.1 = 0 ∧ 0 < u.2)) →
      (0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)) →
      (0 < w.1 ∨ (w.1 = 0 ∧ 0 < w.2)) →
      0 < u.1 * v.2 - u.2 * v.1 →
      0 < v.1 * w.2 - v.2 * w.1 →
      0 < w.1 * u.2 - w.2 * u.1 → False := by
    intro u v w hu hv hw huv hvw hwu
    -- Identity: v.1*(u.1*w.2 - u.2*w.1) = w.1*(u.1*v.2 - u.2*v.1) + u.1*(v.1*w.2 - v.2*w.1)
    have hid : v.1 * (w.1 * u.2 - w.2 * u.1) + w.1 * (u.1 * v.2 - u.2 * v.1) + u.1 * (v.1 * w.2 - v.2 * w.1) = 0 := by ring
    rcases hu with hu1 | ⟨hu1, hu2⟩ <;> rcases hv with hv1 | ⟨hv1, hv2⟩ <;> rcases hw with hw1 | ⟨hw1, hw2⟩
    · nlinarith only [hid, hu1, hv1, hw1, huv, hvw, hwu]
    · rw [hw1] at hvw hwu; nlinarith only [hu1, hv1, hw2, hvw, hwu]
    · rw [hv1] at huv hvw; nlinarith only [hu1, hv2, hw1, huv, hvw]
    · rw [hv1, hw1] at hvw; linarith only [hvw]
    · rw [hu1] at huv hwu; nlinarith only [hu2, hv1, hw1, huv, hwu]
    · rw [hu1, hw1] at hwu; linarith only [hwu]
    · rw [hu1, hv1] at huv; linarith only [huv]
    · rw [hu1, hv1] at huv; linarith only [huv]
  rcases lt_or_gt_of_ne h12 with s12 | s12 <;>
  rcases lt_or_gt_of_ne h23 with s23 | s23 <;>
  rcases lt_or_gt_of_ne h13 with s13 | s13
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))))
  · exact absurd (hcyc d2 d1 d3 h2 h1 h3 (by linarith) s13 (by linarith)) id
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s23, by linarith⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, s13⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, s12⟩))))
  · exact Or.inr (Or.inl ⟨s13, by linarith⟩)
  · exact absurd (hcyc d1 d2 d3 h1 h2 h3 s12 s23 (by linarith)) id
  · exact Or.inl ⟨s12, s23⟩

/-- Green-Tao Lemma 6.5 (Betts): If L is a t-parallel set of affine lines (not all parallel),
    then some line l ∈ L contains at least t / 2 ordinary points of L (i.e., t <= 2 * card). -/
private lemma betts_lemma_6_5 (L : Finset RP2) (hL_aff : ∀ l ∈ L, l ≠ lineZ0) (t : ℕ)
    (ht_par : ∀ l ∈ L, t ≤ (L.filter (fun l' => l' ≠ l ∧ affParallel l l')).card)
    (hnot_all_par : ∃ l1 ∈ L, ∃ l2 ∈ L, ¬ affParallel l1 l2) :
    ∃ l ∈ L, t ≤ 2 * ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card := by
  by_cases hT : (affTriplePts L).Nonempty
  · -- Pick lexicographically maximal triple point v ∈ affTriplePts L
    let lexLT (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
    have hex_max : ∃ v ∈ affTriplePts L, ∀ w ∈ affTriplePts L, w.1 < v.1 ∨ (w.1 = v.1 ∧ w.2 ≤ v.2) := by
      obtain ⟨v1, hv1, hv1_max⟩ := Finset.exists_max_image (affTriplePts L) Prod.fst hT
      let Sx := (affTriplePts L).filter (fun w => w.1 = v1.1)
      have hSx_ne : Sx.Nonempty := ⟨v1, Finset.mem_filter.mpr ⟨hv1, rfl⟩⟩
      obtain ⟨v, hv, hv_max⟩ := Finset.exists_max_image Sx Prod.snd hSx_ne
      refine ⟨v, (Finset.mem_filter.mp hv).1, fun w hw => ?_⟩
      have hwx : w.1 ≤ v1.1 := hv1_max w hw
      have hvx : v.1 = v1.1 := (Finset.mem_filter.mp hv).2
      rcases lt_or_eq_of_le hwx with hlt | heq
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, hv_max w (Finset.mem_filter.mpr ⟨hw, heq⟩)⟩
    obtain ⟨v, hv_T, hv_max⟩ := hex_max
    -- Pick 3 distinct lines l1, l2, l3 ∈ L through v
    have hv_card3 : 3 ≤ (L.filter (fun l => incident (affPt v.1 v.2) l)).card :=
      (Finset.mem_filter.mp hv_T).2
    obtain ⟨la, hla, S1, hS1_eq, hcard2⟩ : ∃ la ∈ L.filter (fun l => incident (affPt v.1 v.2) l),
        ∃ S1, S1 = (L.filter (fun l => incident (affPt v.1 v.2) l)).erase la ∧ 2 ≤ S1.card := by
      obtain ⟨la, hla⟩ := Finset.card_pos.mp (by omega : 0 < (L.filter (fun l => incident (affPt v.1 v.2) l)).card)
      exact ⟨la, hla, _, rfl, by rw [Finset.card_erase_of_mem hla]; omega⟩
    obtain ⟨lb, hlb, lc, hlc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < S1.card)
    rw [hS1_eq, Finset.mem_erase] at hlb hlc
    have hlaL : la ∈ L := (Finset.mem_filter.mp hla).1
    have hlbL : lb ∈ L := (Finset.mem_filter.mp hlb.2).1
    have hlcL : lc ∈ L := (Finset.mem_filter.mp hlc.2).1
    have hv_a : incident (affPt v.1 v.2) la := (Finset.mem_filter.mp hla).2
    have hv_b : incident (affPt v.1 v.2) lb := (Finset.mem_filter.mp hlb.2).2
    have hv_c : incident (affPt v.1 v.2) lc := (Finset.mem_filter.mp hlc.2).2
    -- Any two distinct lines through v are non-parallel!
    have hnp_thru : ∀ l1 l2 : RP2, l1 ∈ L → l2 ∈ L → l1 ≠ l2 →
        incident (affPt v.1 v.2) l1 → incident (affPt v.1 v.2) l2 → ¬ affParallel l1 l2 := by
      intro l1 l2 h1L h2L hne h1v h2v hpar
      have hmz := (affParallel_iff_meet_z0 (hL_aff l1 h1L) (hL_aff l2 h2L) hne).mp hpar
      have hmeq : affPt v.1 v.2 = meet l1 l2 := meet_unique hne h1v h2v
      rw [← hmeq, affPt, lineZ0, incident_mkRP2] at hmz
      change v.1 * 0 + v.2 * 0 + 1 * 1 = 0 at hmz; linarith only [hmz]
    have hnp_ab := hnp_thru la lb hlaL hlbL hlb.1.symm hv_a hv_b
    have hnp_ac := hnp_thru la lc hlaL hlcL hlc.1.symm hv_a hv_c
    have hnp_bc := hnp_thru lb lc hlbL hlcL hbc hv_b hv_c
    -- Key helper: given l_low, l_mid, l_high ∈ L through v with det(d_low, d_mid) > 0 and det(d_mid, d_high) > 0,
    -- every l' ∈ L parallel to l_mid (l' ≠ l_mid) hits either l_low^+ or l_high^+ in an ordinary point!
    have hmain_triple : ∀ l1 l2 l3 : RP2,
        l1 ∈ L → l2 ∈ L → l3 ∈ L →
        incident (affPt v.1 v.2) l1 → incident (affPt v.1 v.2) l2 → incident (affPt v.1 v.2) l3 →
        0 < (affDir l1).1 * (affDir l2).2 - (affDir l1).2 * (affDir l2).1 →
        0 < (affDir l2).1 * (affDir l3).2 - (affDir l2).2 * (affDir l3).1 →
        ∃ l ∈ L, t ≤ 2 * ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card := by
      intro l1 l2 l3 hl1L hl2L hl3L hv1 hv2 hv3 hdet12 hdet23
      let P2 := L.filter (fun l' => l' ≠ l2 ∧ affParallel l2 l')
      have hP2_card : t ≤ P2.card := ht_par l2 hl2L
      -- For any l' ∈ P2, l' is non-parallel to l1 and l3, and one of affInter l1 l' or affInter l3 l' is lex > v!
      have hray : ∀ l' ∈ P2,
          (¬ affParallel l1 l' ∧ (v.1 < (affInter l1 l').1 ∨ (v.1 = (affInter l1 l').1 ∧ v.2 < (affInter l1 l').2))) ∨
          (¬ affParallel l3 l' ∧ (v.1 < (affInter l3 l').1 ∨ (v.1 = (affInter l3 l').1 ∧ v.2 < (affInter l3 l').2))) := by
        intro l' hl'
        have hl'L : l' ∈ L := (Finset.mem_filter.mp hl').1
        have hl'ne : l' ≠ l2 := (Finset.mem_filter.mp hl').2.1
        have hpar2 : affParallel l2 l' := (Finset.mem_filter.mp hl').2.2
        have h1_aff := hL_aff l1 hl1L
        have h2_aff := hL_aff l2 hl2L
        have h3_aff := hL_aff l3 hl3L
        have hl'_aff := hL_aff l' hl'L
        -- r2 and r' have proportional normals (a2, b2) and (a', b') with same half-plane orientation, so ratio λ > 0!
        let r1 := affLineRep l1; let r2 := affLineRep l2; let r3 := affLineRep l3; let r' := affLineRep l'
        have hpar_eq : r2.1 * r'.2.1 - r2.2.1 * r'.1 = 0 := hpar2
        -- There exists lam > 0 such that r'.1 = lam * r2.1 and r'.2.1 = lam * r2.2.1
        have hlam : ∃ lam : ℝ, 0 < lam ∧ r'.1 = lam * r2.1 ∧ r'.2.1 = lam * r2.2.1 := by
          have h2o := (affLineRep_spec h2_aff).1
          have h'o := (affLineRep_spec hl'_aff).1
          rcases h2o with hb2 | ⟨hb2, ha2⟩
          · rcases h'o with hb' | ⟨hb', ha'⟩
            · have hb2_ne : r2.2.1 ≠ 0 := by linarith only [hb2]
              refine ⟨r'.2.1 / r2.2.1, div_pos_of_neg_of_neg hb' hb2, ?_, ?_⟩
              · field_simp [hb2_ne]; linarith only [hpar_eq]
              · field_simp [hb2_ne]
            · rw [hb'] at hpar_eq; nlinarith only [hb2, ha', hpar_eq]
          · rcases h'o with hb' | ⟨hb', ha'⟩
            · rw [hb2] at hpar_eq; nlinarith only [ha2, hb', hpar_eq]
            · have ha2_ne : r2.1 ≠ 0 := by linarith only [ha2]
              refine ⟨r'.1 / r2.1, div_pos ha' ha2, ?_, ?_⟩
              · field_simp [ha2_ne]
              · rw [hb2, hb']; ring
        obtain ⟨lam, hlam_pos, hra, hrb⟩ := hlam
        have hv1_eq : r1.1 * v.1 + r1.2.1 * v.2 + r1.2.2 = 0 := (affLineRep_spec h1_aff).2 v.1 v.2 |>.mp hv1
        have hv2_eq : r2.1 * v.1 + r2.2.1 * v.2 + r2.2.2 = 0 := (affLineRep_spec h2_aff).2 v.1 v.2 |>.mp hv2
        have hv3_eq : r3.1 * v.1 + r3.2.1 * v.2 + r3.2.2 = 0 := (affLineRep_spec h3_aff).2 v.1 v.2 |>.mp hv3
        -- Evaluate r' at v: val := r'.1 * v.1 + r'.2.1 * v.2 + r'.2.2 ≠ 0 (since l' ≠ l2 and parallel!)
        let val := r'.1 * v.1 + r'.2.1 * v.2 + r'.2.2
        have hval_ne : val ≠ 0 := by
          intro hval0
          have hv' : incident (affPt v.1 v.2) l' := (affLineRep_spec hl'_aff).2 v.1 v.2 |>.mpr hval0
          exact hnp_thru l2 l' hl2L hl'L hl'ne.symm hv2 hv' hpar2
        -- Determinants: det(r1, r') = lam * det(r1, r2) = lam * det(d1, d2) > 0
        have hdet1' : 0 < r1.1 * r'.2.1 - r1.2.1 * r'.1 := by
          have h12 : 0 < r1.1 * r2.2.1 - r1.2.1 * r2.1 := by
            dsimp only [affDir] at hdet12; linarith only [hdet12]
          have : r1.1 * r'.2.1 - r1.2.1 * r'.1 = lam * (r1.1 * r2.2.1 - r1.2.1 * r2.1) := by
            rw [hra, hrb]; ring
          rw [this]; exact mul_pos hlam_pos h12
        have hdet3' : r3.1 * r'.2.1 - r3.2.1 * r'.1 < 0 := by
          have h23 : 0 < r2.1 * r3.2.1 - r2.2.1 * r3.1 := by
            dsimp only [affDir] at hdet23; linarith only [hdet23]
          have : r3.1 * r'.2.1 - r3.2.1 * r'.1 = -lam * (r2.1 * r3.2.1 - r2.2.1 * r3.1) := by
            rw [hra, hrb]; ring
          rw [this]; nlinarith only [hlam_pos, h23]
        -- Note: affInter l1 l' = v + s1 * affDir l1 where s1 = val / (r1.1 * r'.2.1 - r1.2.1 * r'.1)!
        -- And affInter l3 l' = v + s3 * affDir l3 where s3 = val / (r3.1 * r'.2.1 - r3.2.1 * r'.1)!
        rcases lt_or_gt_of_ne hval_ne with hval_lt | hval_gt
        · -- val < 0 => s1 = -val / det1' > 0!
          left
          have hnp1 : ¬ affParallel l1 l' := by change r1.1 * r'.2.1 - r1.2.1 * r'.1 ≠ 0; linarith only [hdet1']
          refine ⟨hnp1, ?_⟩
          let s1 := (-val) / (r1.1 * r'.2.1 - r1.2.1 * r'.1)
          have hs1_pos : 0 < s1 := div_pos (by linarith only [hval_lt]) hdet1'
          have hd1 : r1.1 * r'.2.1 - r1.2.1 * r'.1 ≠ 0 := by linarith only [hdet1']
          have hx_eq : (affInter l1 l').1 = v.1 + s1 * (-r1.2.1) := by
            dsimp only [affInter, s1, val, r1, r'] at hd1 hv1_eq ⊢
            apply (mul_left_inj' hd1).mp
            rw [div_mul_cancel₀ _ hd1, add_mul, mul_right_comm, div_mul_cancel₀ _ hd1]
            linear_combination -(affLineRep l').2.1 * hv1_eq
          have hy_eq : (affInter l1 l').2 = v.2 + s1 * r1.1 := by
            dsimp only [affInter, s1, val, r1, r'] at hd1 hv1_eq ⊢
            apply (mul_left_inj' hd1).mp
            rw [div_mul_cancel₀ _ hd1, add_mul, mul_right_comm, div_mul_cancel₀ _ hd1]
            linear_combination (affLineRep l').1 * hv1_eq
          rcases (affLineRep_spec h1_aff).1 with hb1 | ⟨hb1, ha1⟩
          · left; rw [hx_eq]; nlinarith only [hs1_pos, hb1]
          · right; rw [hx_eq, hy_eq, hb1]; exact ⟨by ring, by nlinarith only [hs1_pos, ha1]⟩
        · -- val > 0 => s3 = -val / det3' > 0!
          right
          have hnp3 : ¬ affParallel l3 l' := by change r3.1 * r'.2.1 - r3.2.1 * r'.1 ≠ 0; linarith only [hdet3']
          refine ⟨hnp3, ?_⟩
          let s3 := (-val) / (r3.1 * r'.2.1 - r3.2.1 * r'.1)
          have hs3_pos : 0 < s3 := div_pos_of_neg_of_neg (by linarith only [hval_gt]) hdet3'
          have hd3 : r3.1 * r'.2.1 - r3.2.1 * r'.1 ≠ 0 := by linarith only [hdet3']
          have hx_eq : (affInter l3 l').1 = v.1 + s3 * (-r3.2.1) := by
            dsimp only [affInter, s3, val, r3, r'] at hd3 hv3_eq ⊢
            apply (mul_left_inj' hd3).mp
            rw [div_mul_cancel₀ _ hd3, add_mul, mul_right_comm, div_mul_cancel₀ _ hd3]
            linear_combination -(affLineRep l').2.1 * hv3_eq
          have hy_eq : (affInter l3 l').2 = v.2 + s3 * r3.1 := by
            dsimp only [affInter, s3, val, r3, r'] at hd3 hv3_eq ⊢
            apply (mul_left_inj' hd3).mp
            rw [div_mul_cancel₀ _ hd3, add_mul, mul_right_comm, div_mul_cancel₀ _ hd3]
            linear_combination (affLineRep l').1 * hv3_eq
          rcases (affLineRep_spec h3_aff).1 with hb3 | ⟨hb3, ha3⟩
          · left; rw [hx_eq]; nlinarith only [hs3_pos, hb3]
          · right; rw [hx_eq, hy_eq, hb3]; exact ⟨by ring, by nlinarith only [hs3_pos, ha3]⟩
      -- Any intersection point of l_i (i=1 or 3) with l' ∈ P2 that is lex > v is an ORDINARY point of L!
      have hord_of_lex : ∀ (li l' : RP2), li ∈ L → l' ∈ P2 → ¬ affParallel li l' →
          (v.1 < (affInter li l').1 ∨ (v.1 = (affInter li l').1 ∧ v.2 < (affInter li l').2)) →
          affInter li l' ∈ (affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) li) := by
        intro li l' hliL hl' hnp hlex
        have hl'L : l' ∈ L := (Finset.mem_filter.mp hl').1
        have hint := affInter_spec (hL_aff li hliL) (hL_aff l' hl'L) hnp
        have hne : li ≠ l' := fun h => hnp (by subst h; dsimp only [affParallel]; ring)
        have hmem_img : affInter li l' ∈ (L.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2) := by
          rw [Finset.mem_image]
          exact ⟨(li, l'), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hliL, hl'L, hne⟩, hnp⟩, rfl⟩
        have hge2 : 2 ≤ (L.filter (fun l => incident (affPt (affInter li l').1 (affInter li l').2) l)).card := by
          have hsub : ({li, l'} : Finset RP2) ⊆ L.filter (fun l => incident (affPt (affInter li l').1 (affInter li l').2) l) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_filter.mpr ⟨hliL, hint.1⟩
            · rw [Finset.mem_singleton] at hx2; subst hx2
              exact Finset.mem_filter.mpr ⟨hl'L, hint.2⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at this
        have hlt3 : (L.filter (fun l => incident (affPt (affInter li l').1 (affInter li l').2) l)).card < 3 := by
          by_contra hge3; push Not at hge3
          have hmemT : affInter li l' ∈ affTriplePts L := Finset.mem_filter.mpr ⟨hmem_img, hge3⟩
          rcases hv_max _ hmemT with h1 | ⟨h1, h2⟩ <;> rcases hlex with g1 | ⟨g1, g2⟩ <;> linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_img, by omega⟩, hint.1⟩
      -- Map P2 into (ordPts on l1) and (ordPts on l3); injective on each side since l' ∈ P2 are parallel!
      let P2_1 := P2.filter (fun l' => ¬ affParallel l1 l' ∧ (v.1 < (affInter l1 l').1 ∨ (v.1 = (affInter l1 l').1 ∧ v.2 < (affInter l1 l').2)))
      let P2_3 := P2.filter (fun l' => ¬ affParallel l3 l' ∧ (v.1 < (affInter l3 l').1 ∨ (v.1 = (affInter l3 l').1 ∧ v.2 < (affInter l3 l').2)))
      have hcovP2 : P2 ⊆ P2_1 ∪ P2_3 := by
        intro l' hl'
        rcases hray l' hl' with h1 | h3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl', h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl', h3⟩)
      have hinj_side : ∀ (li : RP2) (S : Finset RP2), li ∈ L →
          (∀ l' ∈ S, l' ∈ P2 ∧ ¬ affParallel li l' ∧ (v.1 < (affInter li l').1 ∨ (v.1 = (affInter li l').1 ∧ v.2 < (affInter li l').2))) →
          S.card ≤ ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) li)).card := by
        intro li S hliL hS
        refine Finset.card_le_card_of_injOn (fun l' => affInter li l')
          (fun l' hl' => hord_of_lex li l' hliL (hS l' hl').1 (hS l' hl').2.1 (hS l' hl').2.2) ?_
        intro l'1 h1 l'2 h2 heq
        by_contra hne
        -- l'1 and l'2 are both parallel to l2, hence parallel to each other!
        have hl'1L : l'1 ∈ L := (Finset.mem_filter.mp (hS l'1 h1).1).1
        have hl'2L : l'2 ∈ L := (Finset.mem_filter.mp (hS l'2 h2).1).1
        have hpar12 : affParallel l'1 l'2 := by
          have hp1 : affParallel l2 l'1 := (Finset.mem_filter.mp (hS l'1 h1).1).2.2
          have hp2 : affParallel l2 l'2 := (Finset.mem_filter.mp (hS l'2 h2).1).2.2
          dsimp only [affParallel] at hp1 hp2 ⊢
          rcases (affLineRep_spec (hL_aff l2 hl2L)).1 with hb2 | ⟨hb2, ha2⟩
          · have : (affLineRep l2).2.1 * ((affLineRep l'1).1 * (affLineRep l'2).2.1 - (affLineRep l'1).2.1 * (affLineRep l'2).1) = 0 := by
              linear_combination (affLineRep l'1).2.1 * hp2 - (affLineRep l'2).2.1 * hp1
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith only [hb2, h0]
            · exact h0
          · rw [hb2] at hp1 hp2
            have h10 : (affLineRep l'1).2.1 = 0 := by nlinarith only [ha2, hp1]
            have h20 : (affLineRep l'2).2.1 = 0 := by nlinarith only [ha2, hp2]
            rw [h10, h20]; ring
        have hint1 := affInter_spec (hL_aff li hliL) (hL_aff l'1 hl'1L) (hS l'1 h1).2.1
        have hint2 := affInter_spec (hL_aff li hliL) (hL_aff l'2 hl'2L) (hS l'2 h2).2.1
        dsimp only at heq; rw [← heq] at hint2
        have hmz := (affParallel_iff_meet_z0 (hL_aff l'1 hl'1L) (hL_aff l'2 hl'2L) hne).mp hpar12
        have hmeq : affPt (affInter li l'1).1 (affInter li l'1).2 = meet l'1 l'2 := meet_unique hne hint1.2 hint2.2
        rw [← hmeq, affPt, lineZ0, incident_mkRP2] at hmz
        change _ * 0 + _ * 0 + 1 * 1 = 0 at hmz; linarith only [hmz]
      have hc1 := hinj_side l1 P2_1 hl1L (fun l' hl' => ⟨(Finset.mem_filter.mp hl').1, (Finset.mem_filter.mp hl').2⟩)
      have hc3 := hinj_side l3 P2_3 hl3L (fun l' hl' => ⟨(Finset.mem_filter.mp hl').1, (Finset.mem_filter.mp hl').2⟩)
      have htot : t ≤ P2_1.card + P2_3.card :=
        le_trans hP2_card ((Finset.card_le_card hcovP2).trans (Finset.card_union_le _ _))
      by_cases hle : P2_1.card ≤ P2_3.card
      · exact ⟨l3, hl3L, by omega⟩
      · exact ⟨l1, hl1L, by omega⟩
    -- Apply three_halfplane_dirs_middle to affDir la, lb, lc
    have hmid := three_halfplane_dirs_middle
      (affDir_halfplane (hL_aff la hlaL)) (affDir_halfplane (hL_aff lb hlbL)) (affDir_halfplane (hL_aff lc hlcL))
      (fun h => hnp_ab (affParallel_iff_det_dir.mpr h))
      (fun h => hnp_ac (affParallel_iff_det_dir.mpr h))
      (fun h => hnp_bc (affParallel_iff_det_dir.mpr h))
    rcases hmid with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmain_triple la lb lc hlaL hlbL hlcL hv_a hv_b hv_c h1 h2
    · exact hmain_triple la lc lb hlaL hlcL hlbL hv_a hv_c hv_b h1 h2
    · exact hmain_triple lb la lc hlbL hlaL hlcL hv_b hv_a hv_c h1 h2
    · exact hmain_triple lb lc la hlbL hlcL hlaL hv_b hv_c hv_a h1 h2
    · exact hmain_triple lc la lb hlcL hlaL hlbL hv_c hv_a hv_b h1 h2
    · exact hmain_triple lc lb la hlcL hlbL hlaL hv_c hv_b hv_a h1 h2
  · -- No triple points: pick l1, l2 ∈ L non-parallel; all t+1 lines parallel to l2 meet l1 in distinct ordinary points!
    obtain ⟨l1, hl1L, l2, hl2L, hnp12⟩ := hnot_all_par
    refine ⟨l1, hl1L, ?_⟩
    let P2 := L.filter (fun l' => l' ≠ l2 ∧ affParallel l2 l')
    have hP2_card : t ≤ P2.card := ht_par l2 hl2L
    have hle : P2.card ≤ ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l1)).card := by
      have hnp_all : ∀ l' ∈ P2, ¬ affParallel l1 l' := by
        intro l' hl' hpar1'
        have hpar2' : affParallel l2 l' := (Finset.mem_filter.mp hl').2.2
        have hl'L : l' ∈ L := (Finset.mem_filter.mp hl').1
        apply hnp12
        dsimp only [affParallel] at hpar1' hpar2' ⊢
        rcases (affLineRep_spec (hL_aff l' hl'L)).1 with hb' | ⟨hb', ha'⟩
        · have : (affLineRep l').2.1 * ((affLineRep l1).1 * (affLineRep l2).2.1 - (affLineRep l1).2.1 * (affLineRep l2).1) = 0 := by
            linear_combination (affLineRep l2).2.1 * hpar1' - (affLineRep l1).2.1 * hpar2'
          rcases mul_eq_zero.mp this with h0 | h0
          · linarith only [hb', h0]
          · exact h0
        · rw [hb'] at hpar1' hpar2'
          have h10 : (affLineRep l1).2.1 = 0 := by nlinarith only [ha', hpar1']
          have h20 : (affLineRep l2).2.1 = 0 := by nlinarith only [ha', hpar2']
          rw [h10, h20]; ring
      refine Finset.card_le_card_of_injOn (fun l' => affInter l1 l') ?_ ?_
      · intro l' hl'
        have hl'L : l' ∈ L := (Finset.mem_filter.mp hl').1
        have hnp := hnp_all l' hl'
        have hint := affInter_spec (hL_aff l1 hl1L) (hL_aff l' hl'L) hnp
        have hne : l1 ≠ l' := fun h => hnp (by subst h; dsimp only [affParallel]; ring)
        have hmem_img : affInter l1 l' ∈ (L.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2) := by
          rw [Finset.mem_image]
          exact ⟨(l1, l'), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hl1L, hl'L, hne⟩, hnp⟩, rfl⟩
        have hge2 : 2 ≤ (L.filter (fun l => incident (affPt (affInter l1 l').1 (affInter l1 l').2) l)).card := by
          have hsub : ({l1, l'} : Finset RP2) ⊆ L.filter (fun l => incident (affPt (affInter l1 l').1 (affInter l1 l').2) l) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact Finset.mem_filter.mpr ⟨hl1L, hint.1⟩
            · rw [Finset.mem_singleton] at hx2; subst hx2
              exact Finset.mem_filter.mpr ⟨hl'L, hint.2⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hne] at this
        have hlt3 : (L.filter (fun l => incident (affPt (affInter l1 l').1 (affInter l1 l').2) l)).card < 3 := by
          by_contra hge3; push Not at hge3
          exact hT ⟨affInter l1 l', Finset.mem_filter.mpr ⟨hmem_img, hge3⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_img, by dsimp only; omega⟩, hint.1⟩
      · intro l'1 h1 l'2 h2 heq
        by_contra hne
        have hl'1L : l'1 ∈ L := (Finset.mem_filter.mp h1).1
        have hl'2L : l'2 ∈ L := (Finset.mem_filter.mp h2).1
        have hpar12 : affParallel l'1 l'2 := by
          have hp1 : affParallel l2 l'1 := (Finset.mem_filter.mp h1).2.2
          have hp2 : affParallel l2 l'2 := (Finset.mem_filter.mp h2).2.2
          dsimp only [affParallel] at hp1 hp2 ⊢
          rcases (affLineRep_spec (hL_aff l2 hl2L)).1 with hb2 | ⟨hb2, ha2⟩
          · have : (affLineRep l2).2.1 * ((affLineRep l'1).1 * (affLineRep l'2).2.1 - (affLineRep l'1).2.1 * (affLineRep l'2).1) = 0 := by
              linear_combination (affLineRep l'1).2.1 * hp2 - (affLineRep l'2).2.1 * hp1
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith only [hb2, h0]
            · exact h0
          · rw [hb2] at hp1 hp2
            have h10 : (affLineRep l'1).2.1 = 0 := by nlinarith only [ha2, hp1]
            have h20 : (affLineRep l'2).2.1 = 0 := by nlinarith only [ha2, hp2]
            rw [h10, h20]; ring
        have hint1 := affInter_spec (hL_aff l1 hl1L) (hL_aff l'1 hl'1L) (hnp_all l'1 h1)
        have hint2 := affInter_spec (hL_aff l1 hl1L) (hL_aff l'2 hl'2L) (hnp_all l'2 h2)
        dsimp only at heq; rw [← heq] at hint2
        have hmz := (affParallel_iff_meet_z0 (hL_aff l'1 hl'1L) (hL_aff l'2 hl'2L) hne).mp hpar12
        have hmeq : affPt (affInter l1 l'1).1 (affInter l1 l'1).2 = meet l'1 l'2 := meet_unique hne hint1.2 hint2.2
        rw [← hmeq, affPt, lineZ0, incident_mkRP2] at hmz
        change _ * 0 + _ * 0 + 1 * 1 = 0 at hmz; linarith only [hmz]
    omega

/-- Dual form of Proposition 6.4: a t-parallel arrangement of affine lines (not all parallel, t >= 10)
    has at least t^2 / 50 ordinary points (i.e., t^2 <= 100 * (affOrdPts L).card). -/
private lemma betts_prop_6_4_dual (L : Finset RP2) (hL_aff : ∀ l ∈ L, l ≠ lineZ0) (t : ℕ)
    (ht10 : 10 ≤ t)
    (ht_par : ∀ l ∈ L, t ≤ (L.filter (fun l' => l' ≠ l ∧ affParallel l l')).card)
    (hnot_all_par : ∃ l1 ∈ L, ∃ l2 ∈ L, ¬ affParallel l1 l2) :
    t ^ 2 ≤ 100 * (affOrdPts L).card := by
  -- Inductively extract k <= t / 5 distinct lines l_1, ..., l_k each with >= t / 5 ordinary points of L
  let k := t / 5
  have hex_seq : ∀ r : ℕ, r ≤ k →
      ∃ S : Finset RP2, S ⊆ L ∧ S.card = r ∧
        ∀ l ∈ S, t / 5 ≤ ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card := by
    intro r hr
    induction r with
    | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
    | succ r ih =>
      obtain ⟨S, hSL, hScard, hSord⟩ := ih (by omega)
      let L' := L \ S
      have hL'_aff : ∀ l ∈ L', l ≠ lineZ0 := fun l hl => hL_aff l (Finset.mem_sdiff.mp hl).1
      -- L' is (t - r)-parallel
      have hL'_par : ∀ l ∈ L', t - r ≤ (L'.filter (fun l' => l' ≠ l ∧ affParallel l l')).card := by
        intro l hl
        have hlL := (Finset.mem_sdiff.mp hl).1
        have hsub : L.filter (fun l' => l' ≠ l ∧ affParallel l l') ⊆
            L'.filter (fun l' => l' ≠ l ∧ affParallel l l') ∪ S := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_right _ hxS
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, hxS⟩, (Finset.mem_filter.mp hx).2⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have ht0 := ht_par l hlL
        omega
      -- L' is still not all parallel: each of the two parallel classes of l1, l2 had >= t + 1 lines, and r < t/5 <= t
      have hL'_np : ∃ a ∈ L', ∃ b ∈ L', ¬ affParallel a b := by
        obtain ⟨l1, hl1L, l2, hl2L, hnp12⟩ := hnot_all_par
        have hcl1 : t + 1 ≤ (L.filter (fun l' => affParallel l1 l')).card := by
          have hsub : insert l1 (L.filter (fun l' => l' ≠ l1 ∧ affParallel l1 l')) ⊆ L.filter (fun l' => affParallel l1 l') := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨hl1L, by dsimp only [affParallel]; ring⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hx').2.2⟩
          have hnot : l1 ∉ L.filter (fun l' => l' ≠ l1 ∧ affParallel l1 l') := by simp
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hle
          have := ht_par l1 hl1L; omega
        have hcl2 : t + 1 ≤ (L.filter (fun l' => affParallel l2 l')).card := by
          have hsub : insert l2 (L.filter (fun l' => l' ≠ l2 ∧ affParallel l2 l')) ⊆ L.filter (fun l' => affParallel l2 l') := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨hl2L, by dsimp only [affParallel]; ring⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, (Finset.mem_filter.mp hx').2.2⟩
          have hnot : l2 ∉ L.filter (fun l' => l' ≠ l2 ∧ affParallel l2 l') := by simp
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at hle
          have := ht_par l2 hl2L; omega
        have h1ne : ((L.filter (fun l' => affParallel l1 l')) \ S).Nonempty := by
          rw [← Finset.card_pos]
          have h1 : (L.filter (fun l' => affParallel l1 l')).card ≤ ((L.filter (fun l' => affParallel l1 l')) \ S).card + S.card :=
            Finset.card_le_card_sdiff_add_card
          omega
        have h2ne : ((L.filter (fun l' => affParallel l2 l')) \ S).Nonempty := by
          rw [← Finset.card_pos]
          have h2 : (L.filter (fun l' => affParallel l2 l')).card ≤ ((L.filter (fun l' => affParallel l2 l')) \ S).card + S.card :=
            Finset.card_le_card_sdiff_add_card
          omega
        obtain ⟨a, ha⟩ := h1ne; obtain ⟨b, hb⟩ := h2ne
        rw [Finset.mem_sdiff, Finset.mem_filter] at ha hb
        refine ⟨a, Finset.mem_sdiff.mpr ⟨ha.1.1, ha.2⟩, b, Finset.mem_sdiff.mpr ⟨hb.1.1, hb.2⟩, ?_⟩
        intro hab
        apply hnp12
        -- affParallel is transitive on affine lines: l1 || a || b || l2 => l1 || l2
        have htrans : ∀ x y z : RP2, x ≠ lineZ0 → y ≠ lineZ0 → z ≠ lineZ0 →
            affParallel x y → affParallel y z → affParallel x z := by
          intro x y z _ hy _ hxy hyz
          dsimp only [affParallel] at hxy hyz ⊢
          rcases (affLineRep_spec hy).1 with hby | ⟨hby, hay⟩
          · have : (affLineRep y).2.1 * ((affLineRep x).1 * (affLineRep z).2.1 - (affLineRep x).2.1 * (affLineRep z).1) = 0 := by
              linear_combination (affLineRep z).2.1 * hxy + (affLineRep x).2.1 * hyz
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith only [hby, h0]
            · exact h0
          · rw [hby] at hxy hyz
            have hx0 : (affLineRep x).2.1 = 0 := by nlinarith only [hay, hxy]
            have hz0 : (affLineRep z).2.1 = 0 := by nlinarith only [hay, hyz]
            rw [hx0, hz0]; ring
        have hsymm : ∀ x y : RP2, affParallel x y → affParallel y x := by
          intro x y h; dsimp only [affParallel] at h ⊢; linarith only [h]
        exact htrans l1 b l2 (hL_aff l1 hl1L) (hL_aff b hb.1.1) (hL_aff l2 hl2L)
          (htrans l1 a b (hL_aff l1 hl1L) (hL_aff a ha.1.1) (hL_aff b hb.1.1) ha.1.2 hab)
          (hsymm l2 b hb.1.2)
      -- Apply Lemma 6.5 to L'
      obtain ⟨l0, hl0L', hl0_ord⟩ := betts_lemma_6_5 L' hL'_aff (t - r) hL'_par hL'_np
      have hl0L : l0 ∈ L := (Finset.mem_sdiff.mp hl0L').1
      have hl0_notS : l0 ∉ S := (Finset.mem_sdiff.mp hl0L').2
      -- Every ordinary point of L' on l0 that fails to be ordinary in L lies on some s ∈ S (at most r such points!)
      let ordL' := (affOrdPts L').filter (fun pt => incident (affPt pt.1 pt.2) l0)
      let badPts := ordL'.filter (fun pt => pt ∉ affOrdPts L)
      have hbad_le : badPts.card ≤ S.card := by
        -- Each pt ∈ badPts lies on some s ∈ S, and s ≠ l0 so pt is the unique intersection of s and l0!
        have hex_s : ∀ pt ∈ badPts, ∃ s ∈ S, incident (affPt pt.1 pt.2) s := by
          intro pt hpt
          have hpt_ord' : pt ∈ affOrdPts L' := (Finset.mem_filter.mp (Finset.mem_filter.mp hpt).1).1
          have hpt_notL : pt ∉ affOrdPts L := (Finset.mem_filter.mp hpt).2
          have hcard2' : (L'.filter (fun l => incident (affPt pt.1 pt.2) l)).card = 2 := (Finset.mem_filter.mp hpt_ord').2
          have hsub_img : (L'.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2) ⊆
              (L.offDiag.filter (fun p => ¬ affParallel p.1 p.2)).image (fun p => affInter p.1 p.2) := by
            intro x hx
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_filter, Finset.mem_offDiag] at hab
            rw [Finset.mem_image]
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_sdiff.mp hab.1.1).1, (Finset.mem_sdiff.mp hab.1.2.1).1, hab.1.2.2⟩, hab.2⟩, rfl⟩
          have hmem_imgL := hsub_img (Finset.mem_filter.mp hpt_ord').1
          have hne2 : (L.filter (fun l => incident (affPt pt.1 pt.2) l)).card ≠ 2 :=
            fun h2 => hpt_notL (Finset.mem_filter.mpr ⟨hmem_imgL, h2⟩)
          have hsubL : L'.filter (fun l => incident (affPt pt.1 pt.2) l) ⊆ L.filter (fun l => incident (affPt pt.1 pt.2) l) :=
            fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩
          have hlt : (L'.filter (fun l => incident (affPt pt.1 pt.2) l)).card < (L.filter (fun l => incident (affPt pt.1 pt.2) l)).card := by
            have := Finset.card_le_card hsubL; omega
          have hdiff_ne : ((L.filter (fun l => incident (affPt pt.1 pt.2) l)) \ (L'.filter (fun l => incident (affPt pt.1 pt.2) l))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsubL]; omega
          obtain ⟨s, hs⟩ := hdiff_ne
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hs
          refine ⟨s, ?_, hs.1.2⟩
          by_contra hsS
          exact hs.2 ⟨Finset.mem_sdiff.mpr ⟨hs.1.1, hsS⟩, hs.1.2⟩
        let pickS : ℝ × ℝ → RP2 := fun pt => if h : pt ∈ badPts then (hex_s pt h).choose else l0
        refine Finset.card_le_card_of_injOn pickS ?_ ?_
        · intro pt hpt
          have hpt' : pt ∈ badPts := Finset.mem_coe.mp hpt
          simp only [pickS, dif_pos hpt']; exact (hex_s pt hpt').choose_spec.1
        · intro p1 h1 p2 h2 heq
          have h1' : p1 ∈ badPts := Finset.mem_coe.mp h1
          have h2' : p2 ∈ badPts := Finset.mem_coe.mp h2
          simp only [pickS, dif_pos h1', dif_pos h2'] at heq
          let s := (hex_s p1 h1').choose
          have hsS : s ∈ S := (hex_s p1 h1').choose_spec.1
          have hne_sl0 : s ≠ l0 := fun h => hl0_notS (h ▸ hsS)
          have hp1_s : incident (affPt p1.1 p1.2) s := (hex_s p1 h1').choose_spec.2
          have hp2_s : incident (affPt p2.1 p2.2) s := by rw [show s = (hex_s p2 h2').choose from heq]; exact (hex_s p2 h2').choose_spec.2
          have hp1_l0 : incident (affPt p1.1 p1.2) l0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hp2_l0 : incident (affPt p2.1 p2.2) l0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hpt_eq : affPt p1.1 p1.2 = affPt p2.1 p2.2 :=
            (meet_unique hne_sl0 hp1_s hp1_l0).trans (meet_unique hne_sl0 hp2_s hp2_l0).symm
          exact Prod.ext (affPt_inj hpt_eq).1 (affPt_inj hpt_eq).2
      have hl0_inL : t / 5 ≤ ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l0)).card := by
        have hsub : ordL'.filter (fun pt => pt ∈ affOrdPts L) ⊆ (affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l0) :=
          fun pt hpt => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpt).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hpt).1).2⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := ordL') (p := fun pt => pt ∈ affOrdPts L)
        have hle1 := Finset.card_le_card hsub
        have hbad_eq : badPts.card = (ordL'.filter (fun pt => pt ∉ affOrdPts L)).card := rfl
        have hord'_eq : ordL'.card = ((affOrdPts L').filter (fun pt => incident (affPt pt.1 pt.2) l0)).card := rfl
        omega
      refine ⟨insert l0 S, Finset.insert_subset hl0L hSL, by rw [Finset.card_insert_of_notMem hl0_notS, hScard], ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hlS
      · exact hl0_inL
      · exact hSord l hlS
  obtain ⟨S, hSL, hScard, hSord⟩ := hex_seq k le_rfl
  -- Double count pairs (l, pt) with l ∈ S, pt ∈ affOrdPts L, incident (affPt pt) l:
  -- Each pt ∈ affOrdPts L lies on at most 2 lines of L (hence <= 2 lines of S)!
  have hsum_le : ∑ l ∈ S, ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card ≤
      2 * (affOrdPts L).card := by
    have hswap : ∑ l ∈ S, ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card =
        ∑ pt ∈ affOrdPts L, (S.filter (fun l => incident (affPt pt.1 pt.2) l)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ pt ∈ affOrdPts L, (S.filter (fun l => incident (affPt pt.1 pt.2) l)).card
        ≤ ∑ _pt ∈ affOrdPts L, 2 := by
          refine Finset.sum_le_sum fun pt hpt => ?_
          have hsub : S.filter (fun l => incident (affPt pt.1 pt.2) l) ⊆ L.filter (fun l => incident (affPt pt.1 pt.2) l) :=
            fun l hl => Finset.mem_filter.mpr ⟨hSL (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
          have h2 : (L.filter (fun l => incident (affPt pt.1 pt.2) l)).card = 2 := (Finset.mem_filter.mp hpt).2
          exact (Finset.card_le_card hsub).trans (le_of_eq h2)
      _ = (affOrdPts L).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (affOrdPts L).card := Nat.mul_comm _ _
  have hsum_ge : k * (t / 5) ≤ ∑ l ∈ S, ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card := by
    calc k * (t / 5) = ∑ _l ∈ S, (t / 5) := by rw [Finset.sum_const, hScard, smul_eq_mul]
      _ ≤ ∑ l ∈ S, ((affOrdPts L).filter (fun pt => incident (affPt pt.1 pt.2) l)).card :=
        Finset.sum_le_sum hSord
  -- Since t >= 10, t <= 6 * (t / 5), so t^2 <= 36 * (t/5)^2 <= 72 * (affOrdPts L).card <= 100 * (affOrdPts L).card
  have ht_le : t ≤ 7 * (t / 5) := by omega
  have hsq : t ^ 2 ≤ 49 * (k * (t / 5)) := by
    have hk_eq : k = t / 5 := rfl
    nlinarith only [ht_le, hk_eq]
  nlinarith only [hsq, hsum_ge, hsum_le]

/-- Green-Tao Proposition 6.4 (Concurrent lines):
    If P lies on a union of >= 2 lines through a common point O, each containing >= t + 2 points of P
    (with t >= 10), then P spans at least t^2 / 100 ordinary lines (t^2 <= 100 * (ordinaryLines P).card). -/
theorem concurrent_lines_prop_6_4 (P : Finset RP2) (O : RP2) (ls : Finset RP2)
    (hls_card : 2 ≤ ls.card) (hls_O : ∀ l ∈ ls, incident O l)
    (t : ℕ) (ht10 : 10 ≤ t)
    (hlt : ∀ l ∈ ls, t + 2 ≤ (linePoints P l).card)
    (hcov : ∀ p ∈ P, ∃ l ∈ ls, incident p l) :
    t ^ 2 ≤ 100 * (ordinaryLines P).card := by
  obtain ⟨g, hgO⟩ := exists_gl3_line_to_z0 O
  have hactL_inj : Function.Injective (actLine g) := actRP2_injective g.invTranspose
  let L : Finset RP2 := (P.erase O).image (actLine g)
  have hL_aff : ∀ p' ∈ L, p' ≠ lineZ0 := by
    intro p' hp' heq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    exact (Finset.mem_erase.mp hp).1 (hactL_inj (heq.trans hgO.symm))
  -- L is t-parallel
  have hL_par : ∀ p' ∈ L, t ≤ (L.filter (fun q' => q' ≠ p' ∧ affParallel p' q')).card := by
    intro p' hp'
    obtain ⟨p, hp_er, rfl⟩ := Finset.mem_image.mp hp'
    have hpP : p ∈ P := (Finset.mem_erase.mp hp_er).2
    have hpO : p ≠ O := (Finset.mem_erase.mp hp_er).1
    obtain ⟨l, hl_ls, hpl⟩ := hcov p hpP
    let Q := ((linePoints P l).erase O).erase p
    have hQ_card : t ≤ Q.card := by
      have h1 : t + 2 ≤ (linePoints P l).card := hlt l hl_ls
      have h2 : (linePoints P l).card - 1 ≤ ((linePoints P l).erase O).card := Finset.pred_card_le_card_erase
      have h3 : ((linePoints P l).erase O).card - 1 ≤ Q.card := Finset.pred_card_le_card_erase
      omega
    refine le_trans hQ_card (Finset.card_le_card_of_injOn (actLine g) ?_ (fun a _ b _ h => hactL_inj h))
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqO : q ≠ O := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqlp := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    have hqP : q ∈ P := (Finset.mem_filter.mp hqlp).1
    have hql : incident q l := (Finset.mem_filter.mp hqlp).2
    have hq'_L : actLine g q ∈ L := Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqO, hqP⟩, rfl⟩
    have hne' : actLine g q ≠ actLine g p := fun h => hqp (hactL_inj h)
    have hpar : affParallel (actLine g p) (actLine g q) := by
      rw [affParallel_iff_meet_z0 (hL_aff _ hp') (hL_aff _ hq'_L) hne'.symm]
      have hm_eq : actRP2 g l = meet (actLine g p) (actLine g q) := by
        refine meet_unique hne'.symm ?_ ?_
        · rw [incident_actRP2, incident_comm]; exact hpl
        · rw [incident_actRP2, incident_comm]; exact hql
      rw [← hm_eq, ← hgO, incident_actRP2, incident_comm]
      exact hls_O l hl_ls
    exact Finset.mem_filter.mpr ⟨hq'_L, hne', hpar⟩
  -- L is not all parallel
  have hL_np : ∃ a ∈ L, ∃ b ∈ L, ¬ affParallel a b := by
    obtain ⟨l1, hl1, l2, hl2, hl12⟩ := Finset.one_lt_card.mp (by omega : 1 < ls.card)
    have h1ne : ((linePoints P l1).erase O).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hlt l1 hl1
      have h2 : (linePoints P l1).card - 1 ≤ ((linePoints P l1).erase O).card := Finset.pred_card_le_card_erase
      omega
    have h2ne : ((linePoints P l2).erase O).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hlt l2 hl2
      have h2 : (linePoints P l2).card - 1 ≤ ((linePoints P l2).erase O).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨p1, hp1⟩ := h1ne; obtain ⟨p2, hp2⟩ := h2ne
    have hp1O : p1 ≠ O := (Finset.mem_erase.mp hp1).1
    have hp2O : p2 ≠ O := (Finset.mem_erase.mp hp2).1
    have hp1P : p1 ∈ P := (Finset.mem_filter.mp (Finset.mem_erase.mp hp1).2).1
    have hp2P : p2 ∈ P := (Finset.mem_filter.mp (Finset.mem_erase.mp hp2).2).1
    have hp1l1 : incident p1 l1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp1).2).2
    have hp2l2 : incident p2 l2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp2).2).2
    have hp12 : p1 ≠ p2 := by
      intro heq; subst heq
      have := (join_unique hp1O hp1l1 (hls_O l1 hl1)).trans (join_unique hp1O hp2l2 (hls_O l2 hl2)).symm
      exact hl12 this
    have haL : actLine g p1 ∈ L := Finset.mem_image.mpr ⟨p1, Finset.mem_erase.mpr ⟨hp1O, hp1P⟩, rfl⟩
    have hbL : actLine g p2 ∈ L := Finset.mem_image.mpr ⟨p2, Finset.mem_erase.mpr ⟨hp2O, hp2P⟩, rfl⟩
    refine ⟨actLine g p1, haL, actLine g p2, hbL, ?_⟩
    have hne' : actLine g p1 ≠ actLine g p2 := fun h => hp12 (hactL_inj h)
    rw [affParallel_iff_meet_z0 (hL_aff _ haL) (hL_aff _ hbL) hne']
    have hm_eq : actRP2 g (join p1 p2) = meet (actLine g p1) (actLine g p2) := by
      refine meet_unique hne' ?_ ?_
      · rw [incident_actRP2, incident_comm]; exact incident_join_left hp12
      · rw [incident_actRP2, incident_comm]; exact incident_join_right hp12
    rw [← hm_eq, ← hgO, incident_actRP2, incident_comm]
    intro hO_inc
    have hl1_eq : join p1 p2 = l1 :=
      (join_unique hp1O (incident_join_left hp12) hO_inc).trans (join_unique hp1O hp1l1 (hls_O l1 hl1)).symm
    have hp2l1 : incident p2 l1 := hl1_eq ▸ incident_join_right hp12
    have hl12_eq := (join_unique hp2O hp2l1 (hls_O l1 hl1)).trans (join_unique hp2O hp2l2 (hls_O l2 hl2)).symm
    exact hl12 hl12_eq
  -- Apply dual Betts Prop 6.4
  have hdual := betts_prop_6_4_dual L hL_aff t ht10 hL_par hL_np
  -- Inject affOrdPts L into ordinaryLines P via pt ↦ actRP2 g.inv (affPt pt.1 pt.2)
  have hinj_ord : (affOrdPts L).card ≤ (ordinaryLines P).card := by
    refine Finset.card_le_card_of_injOn (fun pt => actRP2 g.inv (affPt pt.1 pt.2)) ?_ ?_
    · intro pt hpt
      let l0 := actRP2 g.inv (affPt pt.1 pt.2)
      have hl0_notO : ¬ incident O l0 := by
        intro hinc
        have : incident (affPt pt.1 pt.2) lineZ0 := by
          rw [← hgO, ← actRP2_inv_right g (affPt pt.1 pt.2), incident_actRP2, incident_comm]
          exact hinc
        rw [affPt, lineZ0, incident_mkRP2] at this
        change pt.1 * 0 + pt.2 * 0 + 1 * 1 = 0 at this; linarith only [this]
      -- Bijection between linePoints P l0 and L.filter (fun p' => incident (affPt pt.1 pt.2) p')
      have hcard_eq : (linePoints P l0).card = (L.filter (fun p' => incident (affPt pt.1 pt.2) p')).card := by
        refine Finset.card_bij (fun p _ => actLine g p) ?_ (fun a _ b _ h => hactL_inj h) ?_
        · intro p hp
          have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
          have hpl0 : incident p l0 := (Finset.mem_filter.mp hp).2
          have hpO : p ≠ O := fun h => hl0_notO (h ▸ hpl0)
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpO, hpP⟩, rfl⟩, ?_⟩
          rw [← actRP2_inv_right g (affPt pt.1 pt.2), incident_actRP2, incident_comm]
          exact hpl0
        · intro p' hp'
          have hp'L : p' ∈ L := (Finset.mem_filter.mp hp').1
          have hinc' : incident (affPt pt.1 pt.2) p' := (Finset.mem_filter.mp hp').2
          obtain ⟨p, hp_er, rfl⟩ := Finset.mem_image.mp hp'L
          refine ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hp_er).2, ?_⟩, rfl⟩
          rw [← actRP2_inv_right g (affPt pt.1 pt.2), incident_actRP2, incident_comm] at hinc'
          exact hinc'
      have hcard2 : (linePoints P l0).card = 2 := by
        rw [hcard_eq]; exact (Finset.mem_filter.mp hpt).2
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (linePoints P l0).card)
      have hl0_in : l0 ∈ linesOf P := by
        rw [linesOf, Finset.mem_image]
        refine ⟨(q1, q2), Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hq1).1, (Finset.mem_filter.mp hq2).1, hq12⟩, ?_⟩
        exact (join_unique hq12 (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hq2).2).symm
      exact Finset.mem_filter.mpr ⟨hl0_in, hcard2⟩
    · intro p1 _ p2 _ heq
      have h1 := actRP2_injective g.inv heq
      exact Prod.ext (affPt_inj h1).1 (affPt_inj h1).2
  omega

end Conjectures.Goldbach.GreenTao2013
