import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.BezoutCore

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

private lemma linForm_proportional_to_line {L : LinForm} (hL : L ≠ 0) :
    ∃ (l : RP2) (c : ℝ), L = c • linOfLine l := by
  obtain ⟨l, hl⟩ := exists_line_of_linForm_ne_zero hL
  obtain ⟨p1, hp1, _⟩ := exists_point_on_line_not_pred l (fun _ => False) 0
    (fun T hT => by simp [Finset.eq_empty_of_forall_notMem (fun x hx => (hT x hx).2)])
  obtain ⟨p2, hp2, hp12⟩ := exists_point_on_line_not_pred l (fun p => p = p1) 1
    (fun T hT => (Finset.card_le_card (fun x hx => Finset.mem_singleton.mpr (hT x hx).2)).trans (by simp))
  obtain ⟨c, hc⟩ := lin_proportional_of_two L l p1 p2 (Ne.symm hp12) hp1 hp2
    ((hl p1).mpr hp1) ((hl p2).mpr hp2)
  refine ⟨l, c, ?_⟩
  funext i; fin_cases i
  · simpa [evalLin] using hc (1, 0, 0)
  · simpa [evalLin] using hc (0, 1, 0)
  · simpa [evalLin] using hc (0, 0, 1)

lemma pullbackQuad_irred (g : GL3) {Q : QuadForm} (hQ : IsIrredQuad Q) :
    IsIrredQuad (pullbackQuad g.mat Q) := by
  refine ⟨?_, fun l L' heq => ?_⟩
  · intro h0
    apply hQ.1; apply quadForm_ext_eval; intro v
    have h1 : evalQuad (pullbackQuad g.mat Q) (actVec g.mat⁻¹ v) = 0 := by rw [h0]; simp [evalQuad]
    rw [evalQuad_pullback, ← actVec_mul, g.mul_inv, actVec_one] at h1
    simpa [evalQuad] using h1
  · have hL_ne : pullbackLin g.mat⁻¹ (linOfLine l) ≠ 0 := by
      intro h0
      have h1 : evalLin (pullbackLin g.mat⁻¹ (linOfLine l)) (actVec g.mat (repVec l)) = 0 := by
        rw [h0]; simp [evalLin]
      rw [evalLin_pullback, ← actVec_mul, g.inv_mul, actVec_one, evalLin_linOfLine] at h1
      simp only [dot3] at h1
      exact repVec_ne_zero l (Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith)))
    obtain ⟨l', c, hc⟩ := linForm_proportional_to_line hL_ne
    apply hQ.2 l' (c • pullbackLin g.mat⁻¹ L')
    apply quadForm_ext_eval; intro v
    have h1 := congrArg (fun Q' => evalQuad Q' (actVec g.mat⁻¹ v)) heq
    rw [evalQuad_pullback, ← actVec_mul, g.mul_inv, actVec_one, evalQuad_mulLinLin] at h1
    rw [h1, evalQuad_mulLinLin]
    have he1 : evalLin (linOfLine l) (actVec g.mat⁻¹ v) = evalLin (c • linOfLine l') v := by
      rw [← hc, evalLin_pullback]
    have he2 : evalLin L' (actVec g.mat⁻¹ v) = evalLin (pullbackLin g.mat⁻¹ L') v :=
      (evalLin_pullback g.mat⁻¹ L' v).symm
    rw [he1, he2]; simp only [evalLin, Pi.smul_apply, smul_eq_mul]; ring

lemma pullbackCubic_irred (g : GL3) {F : CubicForm} (hF : IsIrredCubic F) :
    IsIrredCubic (pullbackCubic g.mat F) := by
  refine ⟨?_, fun l Q heq => ?_⟩
  · intro h0
    apply hF.1; apply cubicForm_ext_eval; intro v
    have h1 : evalCubic (pullbackCubic g.mat F) (actVec g.mat⁻¹ v) = 0 := by rw [h0]; simp [evalCubic]
    rw [evalCubic_pullback, ← actVec_mul, g.mul_inv, actVec_one] at h1
    simpa [evalCubic] using h1
  · have hL_ne : pullbackLin g.mat⁻¹ (linOfLine l) ≠ 0 := by
      intro h0
      have h1 : evalLin (pullbackLin g.mat⁻¹ (linOfLine l)) (actVec g.mat (repVec l)) = 0 := by
        rw [h0]; simp [evalLin]
      rw [evalLin_pullback, ← actVec_mul, g.inv_mul, actVec_one, evalLin_linOfLine] at h1
      simp only [dot3] at h1
      exact repVec_ne_zero l (Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith)))
    obtain ⟨l', c, hc⟩ := linForm_proportional_to_line hL_ne
    apply hF.2 l' (c • pullbackQuad g.mat⁻¹ Q)
    apply cubicForm_ext_eval; intro v
    have h1 := congrArg (fun F' => evalCubic F' (actVec g.mat⁻¹ v)) heq
    rw [evalCubic_pullback, ← actVec_mul, g.mul_inv, actVec_one, evalCubic_mulLinQuad] at h1
    rw [h1, evalCubic_mulLinQuad]
    have he1 : evalLin (linOfLine l) (actVec g.mat⁻¹ v) = evalLin (c • linOfLine l') v := by
      rw [← hc, evalLin_pullback]
    have he2 : evalQuad Q (actVec g.mat⁻¹ v) = evalQuad (pullbackQuad g.mat⁻¹ Q) v :=
      (evalQuad_pullback g.mat⁻¹ Q v).symm
    rw [he1, he2]; simp only [evalLin, evalQuad, Pi.smul_apply, smul_eq_mul]; ring

private lemma irredQuad_no_deg1_factor {Q' : QuadForm} (hQ' : IsIrredQuad Q') (h5 : Q' 5 ≠ 0)
    {h q : Polynomial (Polynomial ℝ)} (heq : dehomogQuad Q' = h * q) (hdeg : h.natDegree = 1) : False := by
  obtain ⟨hd, hl, ht⟩ := dehomogQuad_props Q' h5
  obtain ⟨hsum, hhtot, hqtot⟩ :=
    bivariate_factor_deg_bound h q 2 (Q' 5) h5 (heq ▸ hd) (heq ▸ hl) (heq ▸ ht)
  obtain ⟨L1, hL1_ne, hL1⟩ := linForm_of_deg1_biv h hdeg (hdeg ▸ hhtot)
  obtain ⟨L2, _, hL2⟩ := linForm_of_deg1_biv q (by omega)
    (by rw [show q.natDegree = 1 by omega] at hqtot; exact hqtot)
  obtain ⟨l1, c, hc⟩ := linForm_proportional_to_line hL1_ne
  apply hQ'.2 l1 (c • L2)
  apply quadForm_eq_of_eval_one; intro t z
  rw [← eval_dehomogQuad, heq, Polynomial.map_mul, Polynomial.eval_mul, hL1, hL2, evalQuad_mulLinLin, hc]
  simp only [evalLin, Pi.smul_apply, smul_eq_mul]; ring

private lemma irredCubic_no_deg12_factor {F' : CubicForm} (hF' : IsIrredCubic F') (h9 : F' 9 ≠ 0)
    {h q : Polynomial (Polynomial ℝ)} (heq : dehomogCubic F' = h * q)
    (hdeg : h.natDegree = 1 ∨ h.natDegree = 2) : False := by
  obtain ⟨hd, hl, ht⟩ := dehomogCubic_props F' h9
  obtain ⟨hsum, hhtot, hqtot⟩ :=
    bivariate_factor_deg_bound h q 3 (F' 9) h9 (heq ▸ hd) (heq ▸ hl) (heq ▸ ht)
  rcases hdeg with hh1 | hh2
  · obtain ⟨L1, hL1_ne, hL1⟩ := linForm_of_deg1_biv h hh1 (hh1 ▸ hhtot)
    obtain ⟨Q2, hQ2⟩ := quadForm_of_deg2_biv q (by omega)
      (by rw [show q.natDegree = 2 by omega] at hqtot; exact hqtot)
    obtain ⟨l1, c, hc⟩ := linForm_proportional_to_line hL1_ne
    apply hF'.2 l1 (c • Q2)
    apply cubicForm_eq_of_eval_one; intro t z
    rw [← eval_dehomogCubic, heq, Polynomial.map_mul, Polynomial.eval_mul, hL1, hQ2, evalCubic_mulLinQuad, hc]
    simp only [evalLin, evalQuad, Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨Q1, hQ1⟩ := quadForm_of_deg2_biv h hh2 (hh2 ▸ hhtot)
    obtain ⟨L2, hL2_ne, hL2⟩ := linForm_of_deg1_biv q (by omega)
      (by rw [show q.natDegree = 1 by omega] at hqtot; exact hqtot)
    obtain ⟨l2, c, hc⟩ := linForm_proportional_to_line hL2_ne
    apply hF'.2 l2 (c • Q1)
    apply cubicForm_eq_of_eval_one; intro t z
    rw [← eval_dehomogCubic, heq, Polynomial.map_mul, Polynomial.eval_mul, hQ1, hL2, evalCubic_mulLinQuad, hc]
    simp only [evalLin, evalQuad, Pi.smul_apply, smul_eq_mul]; ring

private lemma pullbackQuad_coeff5_ne (g : GL3) {Q : QuadForm} {O : RP2}
    (hge3 : actRP2 g (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))) = O)
    (hO : ¬ vanishesQuad Q O) : (pullbackQuad g.mat Q) 5 ≠ 0 := by
  have hev : evalQuad (pullbackQuad g.mat Q) (0, 0, 1) = (pullbackQuad g.mat Q) 5 := by simp [evalQuad]
  rw [← hev, evalQuad_pullback]
  intro h0; apply hO
  rw [← hge3, actRP2_mkRP2]
  exact (vanishesQuad_iff Q _).mpr (by
    have hmk := mkRP2_repVec (mkRP2 (actVec g.mat (0, 0, 1))
      (actVec_ne_zero g (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))))
    rcases (mkRP2_eq_iff _ _).mp hmk.symm with ⟨c, _, hv⟩
    rw [hv, evalQuad_smul, h0, mul_zero])

private lemma pullbackCubic_coeff9_ne (g : GL3) {F : CubicForm} {O : RP2}
    (hge3 : actRP2 g (mkRP2 (0, 0, 1) (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))) = O)
    (hO : ¬ vanishesCubic F O) : (pullbackCubic g.mat F) 9 ≠ 0 := by
  have hev : evalCubic (pullbackCubic g.mat F) (0, 0, 1) = (pullbackCubic g.mat F) 9 := by simp [evalCubic]
  rw [← hev, evalCubic_pullback]
  intro h0; apply hO
  rw [← hge3, actRP2_mkRP2]
  exact (vanishesCubic_iff F _).mpr (by
    have hmk := mkRP2_repVec (mkRP2 (actVec g.mat (0, 0, 1))
      (actVec_ne_zero g (fun h => one_ne_zero (congrArg (fun v => v.2.2) h))))
    rcases (mkRP2_eq_iff _ _).mp hmk.symm with ⟨c, _, hv⟩
    rw [hv, evalCubic_smul, h0, mul_zero])

private lemma eval_dehomogQuad_of_vanishes (g : GL3) {Q : QuadForm} {p : RP2}
    (hv1 : (repVec (actRP2 g.inv p)).1 ≠ 0) (hQp : vanishesQuad Q p) :
    ((dehomogQuad (pullbackQuad g.mat Q)).map
      (Polynomial.evalRingHom ((repVec (actRP2 g.inv p)).2.1 / (repVec (actRP2 g.inv p)).1))).eval
      ((repVec (actRP2 g.inv p)).2.2 / (repVec (actRP2 g.inv p)).1) = 0 := by
  rw [eval_dehomogQuad]
  let v := repVec (actRP2 g.inv p)
  change v.1 ≠ 0 at hv1
  have hv_eq : (1, v.2.1 / v.1, v.2.2 / v.1) = smul3 v.1⁻¹ v := by
    simp only [smul3]; exact Prod.ext (by field_simp [hv1]) (Prod.ext (by field_simp [hv1]) (by field_simp [hv1]))
  rw [hv_eq, evalQuad_smul, evalQuad_pullback]
  have hrep : actRP2 g (mkRP2 v (repVec_ne_zero _)) = p := by rw [mkRP2_repVec, actRP2_inv_right]
  rw [actRP2_mkRP2] at hrep
  have h := (vanishesQuad_iff Q p).mp hQp
  rw [← hrep] at h
  have hmk := mkRP2_repVec (mkRP2 (actVec g.mat v) (actVec_ne_zero g (repVec_ne_zero _)))
  rcases (mkRP2_eq_iff _ _).mp hmk.symm with ⟨c, hc, hvc⟩
  rw [hvc, evalQuad_smul] at h
  rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hc), mul_zero]

private lemma eval_dehomogCubic_of_vanishes (g : GL3) {F : CubicForm} {p : RP2}
    (hv1 : (repVec (actRP2 g.inv p)).1 ≠ 0) (hFp : vanishesCubic F p) :
    ((dehomogCubic (pullbackCubic g.mat F)).map
      (Polynomial.evalRingHom ((repVec (actRP2 g.inv p)).2.1 / (repVec (actRP2 g.inv p)).1))).eval
      ((repVec (actRP2 g.inv p)).2.2 / (repVec (actRP2 g.inv p)).1) = 0 := by
  rw [eval_dehomogCubic]
  let v := repVec (actRP2 g.inv p)
  change v.1 ≠ 0 at hv1
  have hv_eq : (1, v.2.1 / v.1, v.2.2 / v.1) = smul3 v.1⁻¹ v := by
    simp only [smul3]; exact Prod.ext (by field_simp [hv1]) (Prod.ext (by field_simp [hv1]) (by field_simp [hv1]))
  rw [hv_eq, evalCubic_smul, evalCubic_pullback]
  have hrep : actRP2 g (mkRP2 v (repVec_ne_zero _)) = p := by rw [mkRP2_repVec, actRP2_inv_right]
  rw [actRP2_mkRP2] at hrep
  have h := (vanishesCubic_iff F p).mp hFp
  rw [← hrep] at h
  have hmk := mkRP2_repVec (mkRP2 (actVec g.mat v) (actVec_ne_zero g (repVec_ne_zero _)))
  rcases (mkRP2_eq_iff _ _).mp hmk.symm with ⟨c, hc, hvc⟩
  rw [hvc, evalCubic_smul] at h
  rw [(mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hc), mul_zero]

-- Bezout Theorem (2, 2): two non-proportional irreducible conics share at most 4 points
theorem quad_quad_bezout {Q1 Q2 : QuadForm} (hQ1 : IsIrredQuad Q1) (hQ2 : IsIrredQuad Q2)
    (hnp : ∀ c : ℝ, Q1 ≠ c • Q2) (S : Finset RP2)
    (h1 : ∀ p ∈ S, vanishesQuad Q1 p) (h2 : ∀ p ∈ S, vanishesQuad Q2 p) :
    S.card ≤ 4 := by
  classical
  let L : Finset RP2 := S.offDiag.image (fun pq => join pq.1 pq.2)
  have hbad : ∀ l : RP2, ∀ T : Finset RP2,
      (∀ p ∈ T, incident p l ∧ (vanishesQuad Q1 p ∨ vanishesQuad Q2 p)) → T.card ≤ 4 := by
    intro l T hT
    have hsub : T ⊆ T.filter (vanishesQuad Q1) ∪ T.filter (vanishesQuad Q2) := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases (hT p hp).2 with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    have hc1 := irredQuad_line_le_two hQ1 l (T.filter (vanishesQuad Q1))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    have hc2 := irredQuad_line_le_two hQ2 l (T.filter (vanishesQuad Q2))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  obtain ⟨O, hO_lines, hO_not⟩ :=
    exists_point_avoiding_lines_and_pred L (fun p => vanishesQuad Q1 p ∨ vanishesQuad Q2 p) 4 hbad
  push Not at hO_not
  obtain ⟨g, hge3, hfst_ne, hratio_ne⟩ := exists_gl3_good_frame O S
    (fun hmem => hO_not.1 (h1 O hmem)) (fun p hp q hq hpq =>
      hO_lines (join p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩))
  let Q1' := pullbackQuad g.mat Q1
  let Q2' := pullbackQuad g.mat Q2
  have h5_1 : Q1' 5 ≠ 0 := pullbackQuad_coeff5_ne g hge3 hO_not.1
  have h5_2 : Q2' 5 ≠ 0 := pullbackQuad_coeff5_ne g hge3 hO_not.2
  let toAff : RP2 → ℝ × ℝ := fun p =>
    let v := repVec (actRP2 g.inv p); (v.2.1 / v.1, v.2.2 / v.1)
  let pts := S.image toAff
  have hcard_pts : pts.card = S.card :=
    Finset.card_image_iff.mpr (fun p hp q hq heq => by
      by_contra hpq; exact hratio_ne p hp q hq hpq (congrArg Prod.fst heq))
  have hinj : ∀ a ∈ pts, ∀ b ∈ pts, a.1 = b.1 → a = b := by
    intro a ha b hb h1eq
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p = q := by by_contra hne; exact hratio_ne p hp q hq hne h1eq
    rw [hpq]
  obtain ⟨hd1, hl1, ht1⟩ := dehomogQuad_props Q1' h5_1
  obtain ⟨hd2, hl2, ht2⟩ := dehomogQuad_props Q2' h5_2
  rcases bezout_bivariate_bound (by norm_num : 0 < 2) (by norm_num : 0 < 2)
      (dehomogQuad Q1') (dehomogQuad Q2') hd1 hd2 ht1 ht2 pts hinj
      (fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact ⟨eval_dehomogQuad_of_vanishes g (hfst_ne p hp) (h1 p hp),
               eval_dehomogQuad_of_vanishes g (hfst_ne p hp) (h2 p hp)⟩) with hle | ⟨h, q1, q2, hh_deg, hfq1, hfq2⟩
  · omega
  · exfalso
    obtain ⟨hsum1, _, hq1tot⟩ :=
      bivariate_factor_deg_bound h q1 2 (Q1' 5) h5_1 (hfq1 ▸ hd1) (hfq1 ▸ hl1) (hfq1 ▸ ht1)
    obtain ⟨hsum2, _, hq2tot⟩ :=
      bivariate_factor_deg_bound h q2 2 (Q2' 5) h5_2 (hfq2 ▸ hd2) (hfq2 ▸ hl2) (hfq2 ▸ ht2)
    have hh_cases : h.natDegree = 1 ∨ h.natDegree = 2 := by omega
    rcases hh_cases with hh1 | hh2
    · exact irredQuad_no_deg1_factor (pullbackQuad_irred g hQ1) h5_1 hfq1 hh1
    · have hq1_0 : q1.natDegree = 0 := by omega
      have hq2_0 : q2.natDegree = 0 := by omega
      have hq1_c : (q1.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hq1_0] using hq1tot 0 (by omega))
      have hq2_c : (q2.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hq2_0] using hq2tot 0 (by omega))
      let r1 := (q1.coeff 0).coeff 0; let r2 := (q2.coeff 0).coeff 0
      have hq1_eq : q1 = Polynomial.C (Polynomial.C r1) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq1_0, Polynomial.eq_C_of_natDegree_eq_zero hq1_c]
      have hq2_eq : q2 = Polynomial.C (Polynomial.C r2) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq2_0, Polynomial.eq_C_of_natDegree_eq_zero hq2_c]
      have hr2_ne : r2 ≠ 0 := by
        intro h0; rw [hq2_eq, h0, map_zero, map_zero, mul_zero] at hfq2
        have := congrArg (fun p => (p.coeff 2).coeff 0) hfq2
        rw [hl2] at this; exact h5_2 (by simpa using this)
      apply hnp (r1 / r2); apply quadForm_ext_eval; intro v
      have hagree : Q1' = (r1 / r2) • Q2' := by
        apply quadForm_eq_of_eval_one; intro t z
        have he1 : evalQuad Q1' (1, t, z) = (h.map (Polynomial.evalRingHom t)).eval z * r1 := by
          rw [← eval_dehomogQuad, hfq1, hq1_eq, Polynomial.map_mul, Polynomial.eval_mul,
            Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have he2 : evalQuad Q2' (1, t, z) = (h.map (Polynomial.evalRingHom t)).eval z * r2 := by
          rw [← eval_dehomogQuad, hfq2, hq2_eq, Polynomial.map_mul, Polynomial.eval_mul,
            Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have hsmul : evalQuad ((r1 / r2) • Q2') (1, t, z) = (r1 / r2) * evalQuad Q2' (1, t, z) := by
          simp only [evalQuad, Pi.smul_apply, smul_eq_mul]; ring
        rw [he1, hsmul, he2]; field_simp [hr2_ne]
      have h1' := congrArg (fun Q => evalQuad Q (actVec g.mat⁻¹ v)) hagree
      rw [evalQuad_pullback, ← actVec_mul, g.mul_inv, actVec_one] at h1'
      have h2' : evalQuad ((r1 / r2) • Q2') (actVec g.mat⁻¹ v) = (r1 / r2) * evalQuad Q2 v := by
        have : evalQuad ((r1 / r2) • Q2') (actVec g.mat⁻¹ v) = (r1 / r2) * evalQuad Q2' (actVec g.mat⁻¹ v) := by
          simp only [evalQuad, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, evalQuad_pullback, ← actVec_mul, g.mul_inv, actVec_one]
      rw [h1', h2']; simp only [evalQuad, Pi.smul_apply, smul_eq_mul]; ring

-- Bezout Theorem (2, 3): an irreducible conic and an irreducible cubic share at most 6 points
theorem quad_cubic_bezout {Q : QuadForm} {F : CubicForm} (hQ : IsIrredQuad Q) (hF : IsIrredCubic F)
    (S : Finset RP2) (h1 : ∀ p ∈ S, vanishesQuad Q p) (h2 : ∀ p ∈ S, vanishesCubic F p) :
    S.card ≤ 6 := by
  classical
  let L : Finset RP2 := S.offDiag.image (fun pq => join pq.1 pq.2)
  have hbad : ∀ l : RP2, ∀ T : Finset RP2,
      (∀ p ∈ T, incident p l ∧ (vanishesQuad Q p ∨ vanishesCubic F p)) → T.card ≤ 5 := by
    intro l T hT
    have hsub : T ⊆ T.filter (vanishesQuad Q) ∪ T.filter (vanishesCubic F) := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases (hT p hp).2 with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    have hc1 := irredQuad_line_le_two hQ l (T.filter (vanishesQuad Q))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    have hc2 := irredCubic_line_le_three hF l (T.filter (vanishesCubic F))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  obtain ⟨O, hO_lines, hO_not⟩ :=
    exists_point_avoiding_lines_and_pred L (fun p => vanishesQuad Q p ∨ vanishesCubic F p) 5 hbad
  push Not at hO_not
  obtain ⟨g, hge3, hfst_ne, hratio_ne⟩ := exists_gl3_good_frame O S
    (fun hmem => hO_not.1 (h1 O hmem)) (fun p hp q hq hpq =>
      hO_lines (join p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩))
  let Q' := pullbackQuad g.mat Q
  let F' := pullbackCubic g.mat F
  have h5 : Q' 5 ≠ 0 := pullbackQuad_coeff5_ne g hge3 hO_not.1
  have h9 : F' 9 ≠ 0 := pullbackCubic_coeff9_ne g hge3 hO_not.2
  let toAff : RP2 → ℝ × ℝ := fun p =>
    let v := repVec (actRP2 g.inv p); (v.2.1 / v.1, v.2.2 / v.1)
  let pts := S.image toAff
  have hcard_pts : pts.card = S.card :=
    Finset.card_image_iff.mpr (fun p hp q hq heq => by
      by_contra hpq; exact hratio_ne p hp q hq hpq (congrArg Prod.fst heq))
  have hinj : ∀ a ∈ pts, ∀ b ∈ pts, a.1 = b.1 → a = b := by
    intro a ha b hb h1eq
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p = q := by by_contra hne; exact hratio_ne p hp q hq hne h1eq
    rw [hpq]
  obtain ⟨hd1, hl1, ht1⟩ := dehomogQuad_props Q' h5
  obtain ⟨hd2, hl2, ht2⟩ := dehomogCubic_props F' h9
  rcases bezout_bivariate_bound (by norm_num : 0 < 2) (by norm_num : 0 < 3)
      (dehomogQuad Q') (dehomogCubic F') hd1 hd2 ht1 ht2 pts hinj
      (fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact ⟨eval_dehomogQuad_of_vanishes g (hfst_ne p hp) (h1 p hp),
               eval_dehomogCubic_of_vanishes g (hfst_ne p hp) (h2 p hp)⟩) with hle | ⟨h, q1, q2, hh_deg, hfq1, hfq2⟩
  · omega
  · exfalso
    obtain ⟨hsum1, _, _⟩ :=
      bivariate_factor_deg_bound h q1 2 (Q' 5) h5 (hfq1 ▸ hd1) (hfq1 ▸ hl1) (hfq1 ▸ ht1)
    exact irredCubic_no_deg12_factor (pullbackCubic_irred g hF) h9 hfq2 (by omega)

-- Bezout Theorem (3, 3): two non-proportional irreducible cubics share at most 9 points
theorem cubic_cubic_bezout {F1 F2 : CubicForm} (hF1 : IsIrredCubic F1) (hF2 : IsIrredCubic F2)
    (hnp : ∀ c : ℝ, F1 ≠ c • F2) (S : Finset RP2)
    (h1 : ∀ p ∈ S, vanishesCubic F1 p) (h2 : ∀ p ∈ S, vanishesCubic F2 p) :
    S.card ≤ 9 := by
  classical
  let L : Finset RP2 := S.offDiag.image (fun pq => join pq.1 pq.2)
  have hbad : ∀ l : RP2, ∀ T : Finset RP2,
      (∀ p ∈ T, incident p l ∧ (vanishesCubic F1 p ∨ vanishesCubic F2 p)) → T.card ≤ 6 := by
    intro l T hT
    have hsub : T ⊆ T.filter (vanishesCubic F1) ∪ T.filter (vanishesCubic F2) := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases (hT p hp).2 with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    have hc1 := irredCubic_line_le_three hF1 l (T.filter (vanishesCubic F1))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    have hc2 := irredCubic_line_le_three hF2 l (T.filter (vanishesCubic F2))
      (fun p hp => (hT p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
  obtain ⟨O, hO_lines, hO_not⟩ :=
    exists_point_avoiding_lines_and_pred L (fun p => vanishesCubic F1 p ∨ vanishesCubic F2 p) 6 hbad
  push Not at hO_not
  obtain ⟨g, hge3, hfst_ne, hratio_ne⟩ := exists_gl3_good_frame O S
    (fun hmem => hO_not.1 (h1 O hmem)) (fun p hp q hq hpq =>
      hO_lines (join p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩))
  let F1' := pullbackCubic g.mat F1
  let F2' := pullbackCubic g.mat F2
  have h9_1 : F1' 9 ≠ 0 := pullbackCubic_coeff9_ne g hge3 hO_not.1
  have h9_2 : F2' 9 ≠ 0 := pullbackCubic_coeff9_ne g hge3 hO_not.2
  let toAff : RP2 → ℝ × ℝ := fun p =>
    let v := repVec (actRP2 g.inv p); (v.2.1 / v.1, v.2.2 / v.1)
  let pts := S.image toAff
  have hcard_pts : pts.card = S.card :=
    Finset.card_image_iff.mpr (fun p hp q hq heq => by
      by_contra hpq; exact hratio_ne p hp q hq hpq (congrArg Prod.fst heq))
  have hinj : ∀ a ∈ pts, ∀ b ∈ pts, a.1 = b.1 → a = b := by
    intro a ha b hb h1eq
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    have hpq : p = q := by by_contra hne; exact hratio_ne p hp q hq hne h1eq
    rw [hpq]
  obtain ⟨hd1, hl1, ht1⟩ := dehomogCubic_props F1' h9_1
  obtain ⟨hd2, hl2, ht2⟩ := dehomogCubic_props F2' h9_2
  rcases bezout_bivariate_bound (by norm_num : 0 < 3) (by norm_num : 0 < 3)
      (dehomogCubic F1') (dehomogCubic F2') hd1 hd2 ht1 ht2 pts hinj
      (fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact ⟨eval_dehomogCubic_of_vanishes g (hfst_ne p hp) (h1 p hp),
               eval_dehomogCubic_of_vanishes g (hfst_ne p hp) (h2 p hp)⟩) with hle | ⟨h, q1, q2, hh_deg, hfq1, hfq2⟩
  · omega
  · exfalso
    obtain ⟨hsum1, _, hq1tot⟩ :=
      bivariate_factor_deg_bound h q1 3 (F1' 9) h9_1 (hfq1 ▸ hd1) (hfq1 ▸ hl1) (hfq1 ▸ ht1)
    obtain ⟨hsum2, _, hq2tot⟩ :=
      bivariate_factor_deg_bound h q2 3 (F2' 9) h9_2 (hfq2 ▸ hd2) (hfq2 ▸ hl2) (hfq2 ▸ ht2)
    by_cases hh3 : h.natDegree = 3
    · have hq1_0 : q1.natDegree = 0 := by omega
      have hq2_0 : q2.natDegree = 0 := by omega
      have hq1_c : (q1.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hq1_0] using hq1tot 0 (by omega))
      have hq2_c : (q2.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hq2_0] using hq2tot 0 (by omega))
      let r1 := (q1.coeff 0).coeff 0; let r2 := (q2.coeff 0).coeff 0
      have hq1_eq : q1 = Polynomial.C (Polynomial.C r1) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq1_0, Polynomial.eq_C_of_natDegree_eq_zero hq1_c]
      have hq2_eq : q2 = Polynomial.C (Polynomial.C r2) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq2_0, Polynomial.eq_C_of_natDegree_eq_zero hq2_c]
      have hr2_ne : r2 ≠ 0 := by
        intro h0; rw [hq2_eq, h0, map_zero, map_zero, mul_zero] at hfq2
        have := congrArg (fun p => (p.coeff 3).coeff 0) hfq2
        rw [hl2] at this; exact h9_2 (by simpa using this)
      apply hnp (r1 / r2); apply cubicForm_ext_eval; intro v
      have hagree : F1' = (r1 / r2) • F2' := by
        apply cubicForm_eq_of_eval_one; intro t z
        have he1 : evalCubic F1' (1, t, z) = (h.map (Polynomial.evalRingHom t)).eval z * r1 := by
          rw [← eval_dehomogCubic, hfq1, hq1_eq, Polynomial.map_mul, Polynomial.eval_mul,
            Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have he2 : evalCubic F2' (1, t, z) = (h.map (Polynomial.evalRingHom t)).eval z * r2 := by
          rw [← eval_dehomogCubic, hfq2, hq2_eq, Polynomial.map_mul, Polynomial.eval_mul,
            Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        have hsmul : evalCubic ((r1 / r2) • F2') (1, t, z) = (r1 / r2) * evalCubic F2' (1, t, z) := by
          simp only [evalCubic, Pi.smul_apply, smul_eq_mul]; ring
        rw [he1, hsmul, he2]; field_simp [hr2_ne]
      have h1' := congrArg (fun F => evalCubic F (actVec g.mat⁻¹ v)) hagree
      rw [evalCubic_pullback, ← actVec_mul, g.mul_inv, actVec_one] at h1'
      have h2' : evalCubic ((r1 / r2) • F2') (actVec g.mat⁻¹ v) = (r1 / r2) * evalCubic F2 v := by
        have : evalCubic ((r1 / r2) • F2') (actVec g.mat⁻¹ v) = (r1 / r2) * evalCubic F2' (actVec g.mat⁻¹ v) := by
          simp only [evalCubic, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, evalCubic_pullback, ← actVec_mul, g.mul_inv, actVec_one]
      rw [h1', h2']; simp only [evalCubic, Pi.smul_apply, smul_eq_mul]; ring
    · exact irredCubic_no_deg12_factor (pullbackCubic_irred g hF1) h9_1 hfq1 (by omega)

end Conjectures.Goldbach.GreenTao2013
