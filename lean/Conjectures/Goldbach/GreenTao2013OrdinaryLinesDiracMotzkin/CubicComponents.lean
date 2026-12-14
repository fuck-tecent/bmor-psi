import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.TriangularGrid

namespace Conjectures.Goldbach.GreenTao2013

def IsIrredQuad (Q : QuadForm) : Prop :=
  Q ≠ 0 ∧ ∀ l : RP2, ∀ L' : LinForm, Q ≠ mulLinLin (linOfLine l) L'

def IsIrredCubic (F : CubicForm) : Prop :=
  F ≠ 0 ∧ ∀ l : RP2, ∀ Q : QuadForm, F ≠ mulLinQuad (linOfLine l) Q

lemma irredQuad_line_le_two {Q : QuadForm} (hQ : IsIrredQuad Q) (l : RP2) (S : Finset RP2)
    (hL : ∀ p ∈ S, incident p l) (hV : ∀ p ∈ S, vanishesQuad Q p) : S.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨L', hQL'⟩ := line_quad_bezout Q l S (by omega) hL hV
  exact hQ.2 l L' hQL'

lemma irredCubic_line_le_three {F : CubicForm} (hF : IsIrredCubic F) (l : RP2) (S : Finset RP2)
    (hL : ∀ p ∈ S, incident p l) (hV : ∀ p ∈ S, vanishesCubic F p) : S.card ≤ 3 := by
  by_contra h
  push Not at h
  obtain ⟨Q, hFQ⟩ := line_cubic_bezout F l S (by omega) hL hV
  exact hF.2 l Q hFQ

lemma exists_line_of_linForm_ne_zero {L : LinForm} (hL : L ≠ 0) :
    ∃ l : RP2, ∀ p : RP2, vanishesLin L p ↔ incident p l := by
  have hv : (L 0, L 1, L 2) ≠ (0, 0, 0) := by
    intro h
    apply hL; funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun v => v.2.1) h
    · exact congrArg (fun v => v.2.2) h
  refine ⟨mkRP2 (L 0, L 1, L 2) hv, fun p => ?_⟩
  rw [vanishesLin_iff]
  conv_rhs => rw [← mkRP2_repVec p]
  rw [incident_mkRP2]
  simp only [evalLin, dot3]
  constructor <;> intro h <;> linarith

lemma mulLinLin_eq_zero_right {l : RP2} {L' : LinForm}
    (h : mulLinLin (linOfLine l) L' = 0) : L' = 0 := by
  by_contra hne
  obtain ⟨l', hl'⟩ := exists_line_of_linForm_ne_zero hne
  -- Pick a point not on l and not on l'
  obtain ⟨p1, hp1⟩ : ∃ p : RP2, ¬ incident p l ∧ ¬ incident p l' := by
    obtain ⟨g, hg⟩ := exists_gl3_line_to_z0 l
    -- On affine plane z = 1, l is z = 0, so every [x, y, 1] is not on l
    let l'' := actLine g l'
    -- Pick (x, y, 1) not on l''
    have hne'' := repVec_ne_zero l''
    let a := (repVec l'').1; let b := (repVec l'').2.1; let c := (repVec l'').2.2
    have hEx : ∃ x y : ℝ, a * x + b * y + c ≠ 0 := by
      by_cases hc : c ≠ 0
      · exact ⟨0, 0, by simpa using hc⟩
      · push Not at hc
        by_cases ha : a ≠ 0
        · exact ⟨1, 0, by simp [hc, ha]⟩
        · push Not at ha
          have hb : b ≠ 0 := fun hb => hne'' (Prod.ext ha (Prod.ext hb hc))
          exact ⟨0, 1, by simp [ha, hc, hb]⟩
    obtain ⟨x, y, hxy⟩ := hEx
    have hvne : (x, y, (1 : ℝ)) ≠ (0, 0, 0) := fun h0 => one_ne_zero (congrArg (fun v => v.2.2) h0)
    let q := mkRP2 (x, y, 1) hvne
    refine ⟨actRP2 g.inv q, ?_, ?_⟩
    · intro hinc
      rw [← incident_actRP2 g, actRP2_inv_right, hg, lineZ0, incident_mkRP2] at hinc
      simp [dot3] at hinc
    · intro hinc
      rw [← incident_actRP2 g, actRP2_inv_right] at hinc
      change incident q l'' at hinc
      rw [← mkRP2_repVec l'', incident_mkRP2] at hinc
      simp only [dot3] at hinc
      apply hxy; linarith
  have h0 : evalQuad (mulLinLin (linOfLine l) L') (repVec p1) = 0 := by
    rw [h]; simp [evalQuad]
  rw [evalQuad_mulLinLin] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact hp1.1 ((vanishesLin_linOfLine l p1).mp ((vanishesLin_iff _ _).mpr h1))
  · exact hp1.2 ((hl' p1).mp ((vanishesLin_iff _ _).mpr h2))

lemma mulLinQuad_eq_zero_right {l : RP2} {Q : QuadForm}
    (h : mulLinQuad (linOfLine l) Q = 0) : Q = 0 := by
  by_contra hne
  -- There exists some point v where evalQuad Q v ≠ 0 (by quadForm_ext_eval)
  have hex : ∃ v : Vec3, evalQuad Q v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; apply quadForm_ext_eval; intro v; rw [hall v]; simp [evalQuad]
  obtain ⟨v, hv⟩ := hex
  have hvne : v ≠ (0, 0, 0) := by
    intro h0; subst h0; apply hv; simp [evalQuad]
  -- If evalLin (linOfLine l) v ≠ 0, immediate contradiction; else perturb v along a vector w with evalLin (linOfLine l) w ≠ 0
  by_cases hlv : evalLin (linOfLine l) v ≠ 0
  · have h0 : evalCubic (mulLinQuad (linOfLine l) Q) v = 0 := by rw [h]; simp [evalCubic]
    rw [evalCubic_mulLinQuad] at h0
    exact (mul_eq_zero.mp h0).elim hlv hv
  · push Not at hlv
    have hw : ∃ w : Vec3, evalLin (linOfLine l) w ≠ 0 := by
      refine ⟨repVec l, ?_⟩
      simp only [evalLin, linOfLine, toFin3]
      have hne' := repVec_ne_zero l
      intro h0
      apply hne'
      have hx : (repVec l).1 = 0 := by nlinarith
      have hy : (repVec l).2.1 = 0 := by nlinarith
      have hz : (repVec l).2.2 = 0 := by nlinarith
      exact Prod.ext hx (Prod.ext hy hz)
    obtain ⟨w, hw⟩ := hw
    -- Consider t ↦ evalQuad Q (v + t w), a quadratic in t with constant term evalQuad Q v ≠ 0
    -- For small t ≠ 0, evalLin (linOfLine l) (v + t w) = t * evalLin (linOfLine l) w ≠ 0,
    -- so evalQuad Q (v + t w) = 0 for all t ≠ 0, hence by continuity evalQuad Q v = 0!
    have hzero : ∀ t : ℝ, t ≠ 0 →
        evalQuad Q (v.1 + t * w.1, v.2.1 + t * w.2.1, v.2.2 + t * w.2.2) = 0 := by
      intro t ht
      let u : Vec3 := (v.1 + t * w.1, v.2.1 + t * w.2.1, v.2.2 + t * w.2.2)
      have h0 : evalCubic (mulLinQuad (linOfLine l) Q) u = 0 := by rw [h]; simp [evalCubic]
      rw [evalCubic_mulLinQuad] at h0
      have hlu : evalLin (linOfLine l) u ≠ 0 := by
        have : evalLin (linOfLine l) u = evalLin (linOfLine l) v + t * evalLin (linOfLine l) w := by
          simp only [evalLin, u]; ring
        rw [this, hlv, zero_add]
        exact mul_ne_zero ht hw
      exact (mul_eq_zero.mp h0).resolve_left hlu
    have h1 := hzero 1 (by norm_num)
    have h2 := hzero 2 (by norm_num)
    have h3 := hzero 3 (by norm_num)
    have hcomb : evalQuad Q v =
        3 * evalQuad Q (v.1 + 1 * w.1, v.2.1 + 1 * w.2.1, v.2.2 + 1 * w.2.2) -
        3 * evalQuad Q (v.1 + 2 * w.1, v.2.1 + 2 * w.2.1, v.2.2 + 2 * w.2.2) +
        evalQuad Q (v.1 + 3 * w.1, v.2.1 + 3 * w.2.1, v.2.2 + 3 * w.2.2) := by
      simp only [evalQuad]; ring
    rw [h1, h2, h3] at hcomb
    apply hv; linarith

theorem cubic_factor_cases (F : CubicForm) (hF : F ≠ 0) :
    IsIrredCubic F ∨
    (∃ l : RP2, ∃ Q : QuadForm, IsIrredQuad Q ∧ F = mulLinQuad (linOfLine l) Q) ∨
    (∃ l1 l2 l3 : RP2, ∀ p : RP2,
      vanishesCubic F p ↔ incident p l1 ∨ incident p l2 ∨ incident p l3) := by
  by_cases h1 : ∀ l : RP2, ∀ Q : QuadForm, F ≠ mulLinQuad (linOfLine l) Q
  · exact Or.inl ⟨hF, h1⟩
  · push Not at h1
    obtain ⟨l1, Q, hFQ⟩ := h1
    have hQne : Q ≠ 0 := fun h0 => hF (by rw [hFQ, h0]; funext i; fin_cases i <;> simp [mulLinQuad])
    by_cases h2 : ∀ l : RP2, ∀ L' : LinForm, Q ≠ mulLinLin (linOfLine l) L'
    · exact Or.inr (Or.inl ⟨l1, Q, ⟨hQne, h2⟩, hFQ⟩)
    · push Not at h2
      obtain ⟨l2, L', hQL'⟩ := h2
      have hL'ne : L' ≠ 0 := fun h0 => hQne (by rw [hQL', h0]; funext i; fin_cases i <;> simp [mulLinLin])
      obtain ⟨l3, hl3⟩ := exists_line_of_linForm_ne_zero hL'ne
      refine Or.inr (Or.inr ⟨l1, l2, l3, fun p => ?_⟩)
      rw [vanishesCubic_iff, hFQ, hQL', evalCubic_mulLinQuad, evalQuad_mulLinLin,
        mul_eq_zero, mul_eq_zero]
      constructor
      · intro h
        rcases h with h | h | h
        · exact Or.inl ((vanishesLin_linOfLine l1 p).mp ((vanishesLin_iff _ _).mpr h))
        · exact Or.inr (Or.inl ((vanishesLin_linOfLine l2 p).mp ((vanishesLin_iff _ _).mpr h)))
        · exact Or.inr (Or.inr ((hl3 p).mp ((vanishesLin_iff _ _).mpr h)))
      · intro h
        rcases h with h | h | h
        · exact Or.inl ((vanishesLin_iff _ _).mp ((vanishesLin_linOfLine l1 p).mpr h))
        · exact Or.inr (Or.inl ((vanishesLin_iff _ _).mp ((vanishesLin_linOfLine l2 p).mpr h)))
        · exact Or.inr (Or.inr ((vanishesLin_iff _ _).mp ((hl3 p).mpr h)))

end Conjectures.Goldbach.GreenTao2013
