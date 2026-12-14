import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Bezout
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.GridComponents

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

inductive IrredComp where
  | line (l : RP2)
  | conic (Q : QuadForm) (hQ : IsIrredQuad Q)
  | cubic (F : CubicForm) (hF : IsIrredCubic F)

def IrredComp.mem (C : IrredComp) (p : RP2) : Prop :=
  match C with
  | .line l => incident p l
  | .conic Q _ => vanishesQuad Q p
  | .cubic F _ => vanishesCubic F p

def IrredComp.deg (C : IrredComp) : ℕ :=
  match C with
  | .line _ => 1
  | .conic _ _ => 2
  | .cubic _ _ => 3

def IrredComp.SameSet (C1 C2 : IrredComp) : Prop :=
  ∀ p : RP2, C1.mem p ↔ C2.mem p

lemma IrredComp.sameSet_refl (C : IrredComp) : C.SameSet C := fun _ => Iff.rfl

lemma IrredComp.sameSet_symm {C1 C2 : IrredComp} (h : C1.SameSet C2) : C2.SameSet C1 :=
  fun p => (h p).symm

lemma IrredComp.sameSet_trans {C1 C2 C3 : IrredComp} (h12 : C1.SameSet C2) (h23 : C2.SameSet C3) :
    C1.SameSet C3 := fun p => (h12 p).trans (h23 p)

private lemma two_lines_inter_le_one {l1 l2 : RP2} (hne : l1 ≠ l2) (S : Finset RP2)
    (h1 : ∀ p ∈ S, incident p l1) (h2 : ∀ p ∈ S, incident p l2) : S.card ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
  exact hne ((join_unique hpq (h1 p hp) (h1 q hq)).trans (join_unique hpq (h2 p hp) (h2 q hq)).symm)

private lemma vanishesQuad_smul {Q : QuadForm} {c : ℝ} (hc : c ≠ 0) (p : RP2) :
    vanishesQuad (c • Q) p ↔ vanishesQuad Q p := by
  rw [vanishesQuad_iff, vanishesQuad_iff]
  have hev : evalQuad (c • Q) (repVec p) = c * evalQuad Q (repVec p) := by
    simp only [evalQuad, Pi.smul_apply, smul_eq_mul]; ring
  rw [hev, mul_eq_zero, or_iff_right hc]

private lemma vanishesCubic_smul {F : CubicForm} {c : ℝ} (hc : c ≠ 0) (p : RP2) :
    vanishesCubic (c • F) p ↔ vanishesCubic F p := by
  rw [vanishesCubic_iff, vanishesCubic_iff]
  have hev : evalCubic (c • F) (repVec p) = c * evalCubic F (repVec p) := by
    simp only [evalCubic, Pi.smul_apply, smul_eq_mul]; ring
  rw [hev, mul_eq_zero, or_iff_right hc]

-- Unified Bezout intersection bound for any two distinct irreducible components of degree <= 3.
theorem irredComp_bezout {C1 C2 : IrredComp} (hne : ¬ C1.SameSet C2) (S : Finset RP2)
    (h1 : ∀ p ∈ S, C1.mem p) (h2 : ∀ p ∈ S, C2.mem p) :
    S.card ≤ C1.deg * C2.deg := by
  cases C1 with
  | line l1 =>
    cases C2 with
    | line l2 =>
      have hl : l1 ≠ l2 := fun heq => hne (by subst heq; exact IrredComp.sameSet_refl _)
      exact two_lines_inter_le_one hl S h1 h2
    | conic Q2 hQ2 =>
      exact irredQuad_line_le_two hQ2 l1 S h1 h2
    | cubic F2 hF2 =>
      exact irredCubic_line_le_three hF2 l1 S h1 h2
  | conic Q1 hQ1 =>
    cases C2 with
    | line l2 =>
      exact irredQuad_line_le_two hQ1 l2 S h2 h1
    | conic Q2 hQ2 =>
      have hnp : ∀ c : ℝ, Q1 ≠ c • Q2 := by
        intro c heq
        have hc : c ≠ 0 := fun h0 => hQ1.1 (by rw [heq, h0, zero_smul])
        apply hne; intro p; change vanishesQuad Q1 p ↔ vanishesQuad Q2 p
        rw [heq]; exact vanishesQuad_smul hc p
      exact quad_quad_bezout hQ1 hQ2 hnp S h1 h2
    | cubic F2 hF2 =>
      exact quad_cubic_bezout hQ1 hF2 S h1 h2
  | cubic F1 hF1 =>
    cases C2 with
    | line l2 =>
      exact irredCubic_line_le_three hF1 l2 S h2 h1
    | conic Q2 hQ2 =>
      exact quad_cubic_bezout hQ2 hF1 S h2 h1
    | cubic F2 hF2 =>
      have hnp : ∀ c : ℝ, F1 ≠ c • F2 := by
        intro c heq
        have hc : c ≠ 0 := fun h0 => hF1.1 (by rw [heq, h0, zero_smul])
        apply hne; intro p; change vanishesCubic F1 p ↔ vanishesCubic F2 p
        rw [heq]; exact vanishesCubic_smul hc p
      exact cubic_cubic_bezout hF1 hF2 hnp S h1 h2

lemma irredComp_bezout_le_nine {C1 C2 : IrredComp} (hne : ¬ C1.SameSet C2) (S : Finset RP2)
    (h1 : ∀ p ∈ S, C1.mem p) (h2 : ∀ p ∈ S, C2.mem p) : S.card ≤ 9 := by
  have h := irredComp_bezout hne S h1 h2
  have hd1 : C1.deg ≤ 3 := by cases C1 <;> simp [IrredComp.deg]
  have hd2 : C2.deg ≤ 3 := by cases C2 <;> simp [IrredComp.deg]
  exact h.trans (Nat.mul_le_mul hd1 hd2)

lemma irredComp_line_bezout_le_three (l : RP2) {C : IrredComp} (hne : ¬ (IrredComp.line l).SameSet C)
    (S : Finset RP2) (h1 : ∀ p ∈ S, incident p l) (h2 : ∀ p ∈ S, C.mem p) : S.card ≤ 3 := by
  have h := irredComp_bezout hne S h1 h2
  have hd : C.deg ≤ 3 := by cases C <;> simp [IrredComp.deg]
  simpa [IrredComp.deg] using h.trans (Nat.mul_le_mul_left 1 hd)

-- Convert any nonzero CubicForm to <= 3 irreducible components covering its exact zero set.
theorem cubicForm_to_comps (F : CubicForm) (hF : F ≠ 0) :
    ∃ cs : List IrredComp, cs.length ≤ 3 ∧
      (∀ p : RP2, vanishesCubic F p ↔ ∃ C ∈ cs, C.mem p) := by
  rcases cubic_factor_cases F hF with hirr | ⟨l, Q, hQ, hFQ⟩ | ⟨l1, l2, l3, h3⟩
  · refine ⟨[IrredComp.cubic F hirr], by simp, fun p => by simp [IrredComp.mem]⟩
  · refine ⟨[IrredComp.line l, IrredComp.conic Q hQ], by simp, fun p => ?_⟩
    rw [vanishesCubic_iff, hFQ, evalCubic_mulLinQuad, mul_eq_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      IrredComp.mem, vanishesQuad_iff]
    rw [← vanishesLin_iff, vanishesLin_linOfLine]
  · refine ⟨[IrredComp.line l1, IrredComp.line l2, IrredComp.line l3], by simp, fun p => ?_⟩
    rw [h3 p]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      IrredComp.mem]

-- Convert triangularGrid_cubic_components into a list of <= 3 irreducible components,
-- each containing at least L points of gridPointSet G.
theorem triangularGrid_to_comps {L m : ℤ} (hL : 10 ≤ L) (hm : 10 * L ≤ m)
    (G : TriangularGrid (-2 * L) (2 * L) (-m) (-1) 1 m)
    (hD : DistinctGridPoints G) :
    ∃ cs : List IrredComp, cs.length ≤ 3 ∧ (cs.map IrredComp.deg).sum ≤ 3 ∧
      (∀ x ∈ gridPointSet G, ∃ C ∈ cs, C.mem x) ∧
      (∀ C ∈ cs, L.toNat ≤ ((gridPointSet G).filter (fun x => C.mem x)).card) := by
  obtain ⟨F, _, hFgrid, hcases⟩ := triangularGrid_cubic_components hL hm G hD
  rcases hcases with hirr | ⟨l, Q, hQ, hFQ, hQcard, hlcard⟩ | ⟨l1, l2, l3, h3, hc1, hc2, hc3⟩
  · refine ⟨[IrredComp.cubic F hirr], by simp, by simp [IrredComp.deg], fun x hx => ⟨IrredComp.cubic F hirr, by simp, hFgrid x hx⟩, ?_⟩
    intro C hC; simp only [List.mem_singleton] at hC; subst hC
    have hfilt : (gridPointSet G).filter (fun x => vanishesCubic F x) = gridPointSet G :=
      Finset.filter_true_of_mem hFgrid
    change L.toNat ≤ ((gridPointSet G).filter (fun x => vanishesCubic F x)).card
    rw [hfilt]
    have hsub : (Finset.Icc (1 : ℤ) m).image G.r ⊆ gridPointSet G := by
      intro x hx; simp only [gridPointSet, Finset.mem_union]; exact Or.inr hx
    have hcard : ((Finset.Icc (1 : ℤ) m).image G.r).card = m.toNat := by
      rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        exact hD.r_inj a b ha.1 ha.2 hb.1 hb.2 hab)]
      rw [Int.card_Icc]; omega
    have hle : L.toNat ≤ m.toNat := by omega
    exact hle.trans (hcard ▸ Finset.card_le_card hsub)
  · refine ⟨[IrredComp.line l, IrredComp.conic Q hQ], by simp, by simp [IrredComp.deg], fun x hx => ?_, fun C hC => ?_⟩
    · have hv := hFgrid x hx
      rw [vanishesCubic_iff, hFQ, evalCubic_mulLinQuad, mul_eq_zero] at hv
      rcases hv with hv | hv
      · exact ⟨IrredComp.line l, by simp, (vanishesLin_linOfLine l x).mp ((vanishesLin_iff _ _).mpr hv)⟩
      · exact ⟨IrredComp.conic Q hQ, by simp, (vanishesQuad_iff Q x).mpr hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact hlcard
      · exact hQcard
  · refine ⟨[IrredComp.line l1, IrredComp.line l2, IrredComp.line l3], by simp, by simp [IrredComp.deg], fun x hx => ?_, fun C hC => ?_⟩
    · rcases (h3 x).mp (hFgrid x hx) with h | h | h
      · exact ⟨IrredComp.line l1, by simp, h⟩
      · exact ⟨IrredComp.line l2, by simp, h⟩
      · exact ⟨IrredComp.line l3, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact hc1
      · exact hc2
      · exact hc3

-- Pigeonhole: if a set S of >= 10 * cs.length points is covered by cs, one component of cs
-- matches any irreducible component C0 containing S!
lemma irredComp_mem_of_cover {C0 : IrredComp} {cs : List IrredComp} {S : Finset RP2}
    (hS0 : ∀ x ∈ S, C0.mem x) (hScov : ∀ x ∈ S, ∃ C ∈ cs, C.mem x)
    (hcard : 9 * cs.length < S.card) :
    ∃ C ∈ cs, C0.SameSet C := by
  by_contra hnot; push Not at hnot
  have hbound : S.card ≤ (cs.map (fun C => (S.filter (fun x => C.mem x)).card)).sum := by
    have hsub : S ⊆ cs.foldr (fun C acc => S.filter (fun x => C.mem x) ∪ acc) ∅ := by
      intro x hx
      have hmem : ∀ l : List IrredComp, (∃ C ∈ l, C.mem x) →
          x ∈ l.foldr (fun C acc => S.filter (fun x => C.mem x) ∪ acc) ∅ := by
        intro l; induction l with
        | nil => rintro ⟨_, h, _⟩; cases h
        | cons hd tl ih =>
          rintro ⟨C, hC, hCx⟩
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hC with rfl | htl
          · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hCx⟩)
          · exact Or.inr (ih ⟨C, htl, hCx⟩)
      exact hmem cs (hScov x hx)
    have hfold : ∀ l : List IrredComp,
        (l.foldr (fun C acc => S.filter (fun x => C.mem x) ∪ acc) ∅).card ≤
          (l.map (fun C => (S.filter (fun x => C.mem x)).card)).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    exact (Finset.card_le_card hsub).trans (hfold cs)
  have hsum : (cs.map (fun C => (S.filter (fun x => C.mem x)).card)).sum ≤ 9 * cs.length := by
    have hle : ∀ l : List IrredComp, (∀ C ∈ l, ¬ C0.SameSet C) →
        (l.map (fun C => (S.filter (fun x => C.mem x)).card)).sum ≤ 9 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhd : (S.filter (fun x => hd.mem x)).card ≤ 9 :=
          irredComp_bezout_le_nine (hl hd (by simp)) _
            (fun x hx => hS0 x (Finset.mem_filter.mp hx).1)
            (fun x hx => (Finset.mem_filter.mp hx).2)
        have htl := ih (fun C hC => hl C (by simp [hC]))
        omega
    exact hle cs hnot
  omega

-- Overlap uniqueness: two covers of length <= 3 on a common set S where every component
-- has >= 28 points in S have the EXACT SAME union of zero sets!
theorem comps_same_union_of_overlap {cs1 cs2 : List IrredComp} {S : Finset RP2}
    (hlen1 : cs1.length ≤ 3) (hlen2 : cs2.length ≤ 3)
    (hcov1 : ∀ x ∈ S, ∃ C ∈ cs1, C.mem x) (hcov2 : ∀ x ∈ S, ∃ C ∈ cs2, C.mem x)
    (hsize1 : ∀ C ∈ cs1, 28 ≤ (S.filter (fun x => C.mem x)).card)
    (hsize2 : ∀ C ∈ cs2, 28 ≤ (S.filter (fun x => C.mem x)).card) :
    ∀ p : RP2, (∃ C ∈ cs1, C.mem p) ↔ (∃ C ∈ cs2, C.mem p) := by
  intro p; constructor
  · rintro ⟨C1, hC1, hC1p⟩
    have hcard : 9 * cs2.length < (S.filter (fun x => C1.mem x)).card := by
      have := hsize1 C1 hC1; omega
    obtain ⟨C2, hC2, hsame⟩ := irredComp_mem_of_cover
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hcov2 x (Finset.mem_filter.mp hx).1) hcard
    exact ⟨C2, hC2, (hsame p).mp hC1p⟩
  · rintro ⟨C2, hC2, hC2p⟩
    have hcard : 9 * cs1.length < (S.filter (fun x => C2.mem x)).card := by
      have := hsize2 C2 hC2; omega
    obtain ⟨C1, hC1, hsame⟩ := irredComp_mem_of_cover
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hcov1 x (Finset.mem_filter.mp hx).1) hcard
    exact ⟨C1, hC1, (hsame p).mp hC2p⟩

end Conjectures.Goldbach.GreenTao2013
