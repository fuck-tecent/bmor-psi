import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicAlgebra

namespace Conjectures.Goldbach.GreenTao2013

lemma hom3_vanish_of_four {a b c d : ℝ} {S : Finset RP2} (hcard : 4 ≤ S.card)
    (hZ : ∀ p ∈ S, incident p lineZ0)
    (hV : ∀ p ∈ S, a * (repVec p).1 ^ 3 + b * (repVec p).1 ^ 2 * (repVec p).2.1 +
      c * (repVec p).1 * (repVec p).2.1 ^ 2 + d * (repVec p).2.1 ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  classical
  let p0 : RP2 := mkRP2 (1, 0, 0) unit_x_ne_zero
  have hz_zero : ∀ p ∈ S, (repVec p).2.2 = 0 := by
    intro p hp
    have hinc := hZ p hp
    rw [← mkRP2_repVec p, lineZ0, incident_mkRP2] at hinc
    simpa [dot3] using hinc
  have hy_ne : ∀ p ∈ S, p ≠ p0 → (repVec p).2.1 ≠ 0 := by
    intro p hp hne hy0
    have hz0 := hz_zero p hp
    have hx0 : (repVec p).1 ≠ 0 := fun hx => repVec_ne_zero p (Prod.ext hx (Prod.ext hy0 hz0))
    apply hne
    rw [← mkRP2_repVec p]
    refine (mkRP2_eq_iff (repVec_ne_zero p) unit_x_ne_zero).mpr ⟨(repVec p).1⁻¹, inv_ne_zero hx0, ?_⟩
    simp only [smul3, hy0, hz0, mul_zero, inv_mul_cancel₀ hx0]
  have hratio_inj : ∀ p ∈ S, ∀ q ∈ S, p ≠ p0 → q ≠ p0 →
      (repVec p).1 / (repVec p).2.1 = (repVec q).1 / (repVec q).2.1 → p = q := by
    intro p hp q hq hp0 hq0 hrat
    have hyp := hy_ne p hp hp0
    have hyq := hy_ne q hq hq0
    have hzp := hz_zero p hp
    have hzq := hz_zero q hq
    rw [← mkRP2_repVec p, ← mkRP2_repVec q, mkRP2_eq_iff]
    refine ⟨(repVec q).2.1 / (repVec p).2.1, div_ne_zero hyq hyp, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [smul3]
      have : (repVec p).1 * (repVec q).2.1 = (repVec q).1 * (repVec p).2.1 := by
        field_simp at hrat; linarith
      field_simp; linarith
    · simp only [smul3]; field_simp
    · simp only [smul3, hzp, hzq, mul_zero]
  by_cases hp0_mem : p0 ∈ S
  · have ha0 : a = 0 := by
      have hv := hV p0 hp0_mem
      have hmk : mkRP2 (repVec p0) (repVec_ne_zero p0) = mkRP2 (1, 0, 0) unit_x_ne_zero := mkRP2_repVec p0
      obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_x_ne_zero (repVec_ne_zero p0)).mp hmk.symm
      rw [hkv] at hv
      simp only [smul3, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero 3 hk)
    have hcard3 : 3 ≤ (S.erase p0).card := by rw [Finset.card_erase_of_mem hp0_mem]; omega
    have hZ' : ∀ p ∈ S.erase p0, incident p lineZ0 := fun p hp => hZ p (Finset.mem_of_mem_erase hp)
    have hV' : ∀ p ∈ S.erase p0,
        b * (repVec p).1 ^ 2 + c * (repVec p).1 * (repVec p).2.1 + d * (repVec p).2.1 ^ 2 = 0 := by
      intro p hp
      have hv := hV p (Finset.mem_of_mem_erase hp)
      have hy := hy_ne p (Finset.mem_of_mem_erase hp) (Finset.mem_erase.mp hp).1
      rw [ha0, zero_mul, zero_add] at hv
      have hfac : (repVec p).2.1 *
          (b * (repVec p).1 ^ 2 + c * (repVec p).1 * (repVec p).2.1 + d * (repVec p).2.1 ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hfac).resolve_left hy
    obtain ⟨hb0, hc0, hd0⟩ := hom2_vanish_of_three hcard3 hZ' hV'
    exact ⟨ha0, hb0, hc0, hd0⟩
  · let Ppoly : Polynomial ℝ :=
      Polynomial.C d + Polynomial.C c * Polynomial.X +
      Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X ^ 3
    have hroot : ∀ p ∈ S, Ppoly.eval ((repVec p).1 / (repVec p).2.1) = 0 := by
      intro p hp
      have hy := hy_ne p hp (fun h => hp0_mem (h ▸ hp))
      have hv := hV p hp
      simp only [Ppoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      field_simp; linarith
    have hroots : (S.image (fun p => (repVec p).1 / (repVec p).2.1)).card = S.card := by
      rw [Finset.card_image_of_injOn]
      intro p hp q hq heq
      exact hratio_inj p hp q hq (fun h => hp0_mem (h ▸ hp)) (fun h => hp0_mem (h ▸ hq)) heq
    have hP0 : Ppoly = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Ppoly
        (S.image (fun p => (repVec p).1 / (repVec p).2.1)) ?_ ?_
      · intro r hr; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr; exact hroot p hp
      · rw [hroots]
        have hdeg : Ppoly.natDegree ≤ 3 := by dsimp only [Ppoly]; compute_degree!
        omega
    have hd0 : d = 0 := by have := congrArg (fun p => p.coeff 0) hP0; simpa [Ppoly] using this
    have hc0 : c = 0 := by have := congrArg (fun p => p.coeff 1) hP0; simpa [Ppoly] using this
    have hb0 : b = 0 := by have := congrArg (fun p => p.coeff 2) hP0; simpa [Ppoly] using this
    have ha0 : a = 0 := by have := congrArg (fun p => p.coeff 3) hP0; simpa [Ppoly] using this
    exact ⟨ha0, hb0, hc0, hd0⟩

theorem line_cubic_bezout (F : CubicForm) (l : RP2) (S : Finset RP2) (hcard : 4 ≤ S.card)
    (hL : ∀ p ∈ S, incident p l) (hF : ∀ p ∈ S, vanishesCubic F p) :
    ∃ Q : QuadForm, F = mulLinQuad (linOfLine l) Q := by
  obtain ⟨g, hg⟩ := exists_gl3_line_to_z0 l
  let F' := pullbackCubic g.inv.mat F
  let S' := S.image (actRP2 g)
  have hS'_card : 4 ≤ S'.card := by
    rw [Finset.card_image_of_injective _ (actRP2_injective g)]; exact hcard
  have hS'_Z : ∀ p ∈ S', incident p lineZ0 := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [← hg, incident_actRP2]; exact hL q hq
  have hS'_V : ∀ p ∈ S',
      F' 0 * (repVec p).1 ^ 3 + F' 1 * (repVec p).1 ^ 2 * (repVec p).2.1 +
      F' 3 * (repVec p).1 * (repVec p).2.1 ^ 2 + F' 6 * (repVec p).2.1 ^ 3 = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hzp : (repVec (actRP2 g q)).2.2 = 0 := by
      have hinc := hS'_Z (actRP2 g q) (Finset.mem_image_of_mem _ hq)
      rw [← mkRP2_repVec (actRP2 g q), lineZ0, incident_mkRP2] at hinc; simpa [dot3] using hinc
    have hvan : evalCubic F' (repVec (actRP2 g q)) = 0 := by
      rw [evalCubic_pullback]
      have hact : mkRP2 (actVec g.inv.mat (repVec (actRP2 g q)))
          (actVec_ne_zero g.inv (repVec_ne_zero _)) = q := by
        rw [← actRP2_mkRP2 g.inv (repVec (actRP2 g q)) (repVec_ne_zero _), mkRP2_repVec,
          actRP2_inv_left]
      have hqvan := hF q hq
      rw [← hact] at hqvan
      exact hqvan
    simp only [evalCubic, hzp, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), add_zero] at hvan
    exact hvan
  obtain ⟨h0, h1, h3, h6⟩ := hom3_vanish_of_four hS'_card hS'_Z hS'_V
  have hF'_fac : F' = mulLinQuad ![0, 0, 1] ![F' 2, F' 4, F' 5, F' 7, F' 8, F' 9] := by
    refine cubicForm_ext_eval fun v => ?_
    rw [evalCubic_mulLinQuad]
    simp only [evalCubic, evalLin, evalQuad, h0, h1, h3, h6, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hl_eq : mkRP2 (actVec g.mat.transpose (0, 0, 1))
      (actVec_ne_zero ⟨g.mat.transpose, by rw [Matrix.det_transpose]; exact g.det_ne⟩ unit_z_ne_zero) = l := by
    have h2 : actRP2 g.invTranspose l = mkRP2 (0, 0, 1) unit_z_ne_zero := hg
    have h3 := congrArg (actRP2 g.invTranspose.inv) h2
    rw [actRP2_inv_left, actRP2_mkRP2] at h3
    rw [h3]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [smul3_one]
    have hmat : g.invTranspose.inv.mat = g.mat.transpose := by
      dsimp only [GL3.inv, GL3.invTranspose]
      rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv g.mat (isUnit_iff_ne_zero.mpr g.det_ne)]
    rw [hmat]
  obtain ⟨c, hc, hlin⟩ := (mkRP2_eq_iff _ (repVec_ne_zero l)).mp (hl_eq.trans (mkRP2_repVec l).symm)
  let Q : QuadForm := fun i => c⁻¹ * pullbackQuad g.mat ![F' 2, F' 4, F' 5, F' 7, F' 8, F' 9] i
  refine ⟨Q, cubicForm_ext_eval fun v => ?_⟩
  rw [evalCubic_mulLinQuad]
  have hev : evalCubic F v = evalCubic F' (actVec g.mat v) := by
    dsimp only [F', GL3.inv]; rw [evalCubic_pullback, ← actVec_mul, g.inv_mul, actVec_one]
  rw [hev, hF'_fac, evalCubic_mulLinQuad]
  have hlin1 : evalLin (linOfLine l) v = c * evalLin ![0, 0, 1] (actVec g.mat v) := by
    rw [evalLin_linOfLine, hlin, dot3_smul_left, dot3_comm, ← dot3_actVec]
    simp only [evalLin, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hquad2 : evalQuad Q v = c⁻¹ * evalQuad ![F' 2, F' 4, F' 5, F' 7, F' 8, F' 9] (actVec g.mat v) := by
    rw [← evalQuad_pullback]; simp only [evalQuad, Q]; ring
  rw [hlin1, hquad2]
  have hcancel : c * evalLin ![0, 0, 1] (actVec g.mat v) *
      (c⁻¹ * evalQuad ![F' 2, F' 4, F' 5, F' 7, F' 8, F' 9] (actVec g.mat v)) =
      (c * c⁻¹) * (evalLin ![0, 0, 1] (actVec g.mat v) *
        evalQuad ![F' 2, F' 4, F' 5, F' 7, F' 8, F' 9] (actVec g.mat v)) := by ring
  rw [hcancel, mul_inv_cancel₀ hc, one_mul]

lemma lin_proportional_of_two (L : LinForm) (l p q : RP2) (hpq : p ≠ q)
    (hp : incident p l) (hq : incident q l)
    (hLp : vanishesLin L p) (hLq : vanishesLin L q) :
    ∃ c : ℝ, ∀ v : Vec3, evalLin L v = c * evalLin (linOfLine l) v := by
  by_cases hL0 : ofFin3 L = (0, 0, 0)
  · refine ⟨0, fun v => ?_⟩
    have h0 : L 0 = 0 := congrArg Prod.fst hL0
    have h1 : L 1 = 0 := congrArg (fun x => x.2.1) hL0
    have h2 : L 2 = 0 := congrArg (fun x => x.2.2) hL0
    simp [evalLin, h0, h1, h2]
  · let l' := mkRP2 (ofFin3 L) hL0
    have hinc_p : incident p l' := by
      rw [← mkRP2_repVec p, incident_mkRP2, dot3_comm]
      exact (vanishesLin_iff L p).mp hLp
    have hinc_q : incident q l' := by
      rw [← mkRP2_repVec q, incident_mkRP2, dot3_comm]
      exact (vanishesLin_iff L q).mp hLq
    have hl_eq : l' = l := by
      rw [join_unique hpq hinc_p hinc_q, join_unique hpq hp hq]
    obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff (repVec_ne_zero l) hL0).mp ((mkRP2_repVec l).trans hl_eq.symm)
    refine ⟨c, fun v => ?_⟩
    have h1 : evalLin L v = dot3 (ofFin3 L) v := by simp [evalLin, ofFin3, dot3]
    rw [h1, hc, dot3_smul_left, evalLin_linOfLine]

lemma exists_point_on_line_avoiding (l : RP2) (B : Finset RP2) :
    ∃ q : RP2, incident q l ∧ q ∉ B := by
  obtain ⟨g, hg⟩ := exists_gl3_line_to_z0 l
  let f : ℝ → RP2 := fun t =>
    actRP2 g.inv (mkRP2 (t, 1, 0) (fun h => one_ne_zero (congrArg (fun v => v.2.1) h)))
  have hf_inj : Function.Injective f := by
    intro t1 t2 heq
    have h1 := actRP2_injective g.inv heq
    obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h1
    have hc1 : c = 1 := by have : (1 : ℝ) = c * 1 := congrArg (fun v => v.2.1) hc; linarith
    have ht : t2 = c * t1 := congrArg Prod.fst hc
    rw [hc1, one_mul] at ht; exact ht.symm
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  obtain ⟨q, ⟨t, rfl⟩, hq_not⟩ := hinf.exists_notMem_finset B
  refine ⟨f t, ?_, hq_not⟩
  rw [← incident_actRP2 g, hg]
  dsimp only [f]
  rw [actRP2_inv_right, lineZ0, incident_mkRP2]
  simp [dot3]

theorem chasles_theorem (L M : Fin 3 → RP2)
    (hLM : ∀ i j : Fin 3, L i ≠ M j)
    (hdist : Function.Injective (fun ij : Fin 3 × Fin 3 => meet (L ij.1) (M ij.2)))
    (F : CubicForm)
    (hvan : ∀ i j : Fin 3, (i, j) ≠ (2, 2) → vanishesCubic F (meet (L i) (M j))) :
    vanishesCubic F (meet (L 2) (M 2)) := by
  classical
  let p : Fin 3 → Fin 3 → RP2 := fun i j => meet (L i) (M j)
  have hdist' : ∀ i1 j1 i2 j2, p i1 j1 = p i2 j2 → i1 = i2 ∧ j1 = j2 :=
    fun i1 j1 i2 j2 h => Prod.mk.inj (@hdist (i1, j1) (i2, j2) h)
  have hp_L : ∀ i j, incident (p i j) (L i) := fun i j => incident_meet_left (hLM i j)
  have hp_M : ∀ i j, incident (p i j) (M j) := fun i j => incident_meet_right (hLM i j)
  have hp_not_L : ∀ i1 i2 j, i1 ≠ i2 → ¬ incident (p i1 j) (L i2) := by
    intro i1 i2 j hne hinc
    have heq : p i1 j = p i2 j := by
      rw [meet_unique (hLM i2 j) hinc (hp_M i1 j)]
    exact hne (hdist' _ _ _ _ heq).1
  have hp_not_M : ∀ i j1 j2, j1 ≠ j2 → ¬ incident (p i j1) (M j2) := by
    intro i j1 j2 hne hinc
    have heq : p i j1 = p i j2 := by
      rw [meet_unique (hLM i j2) (hp_L i j1) hinc]
    exact hne (hdist' _ _ _ _ heq).2
  let B : Finset RP2 := {p 0 0, p 0 1, p 0 2}
  obtain ⟨q, hqL0, hq_not⟩ := exists_point_on_line_avoiding (L 0) B
  have hq_not_M : ∀ j : Fin 3, ¬ incident q (M j) := by
    intro j hinc
    have hqe : q = p 0 j := meet_unique (hLM 0 j) hqL0 hinc
    apply hq_not
    rw [hqe]; fin_cases j <;> simp [B]
  let C2 : CubicForm := mulLinQuad (linOfLine (M 0)) (mulLinLin (linOfLine (M 1)) (linOfLine (M 2)))
  have hC2_eval : ∀ v, evalCubic C2 v =
      evalLin (linOfLine (M 0)) v * (evalLin (linOfLine (M 1)) v * evalLin (linOfLine (M 2)) v) := by
    intro v; dsimp only [C2]; rw [evalCubic_mulLinQuad, evalQuad_mulLinLin]
  have hC2_q : evalCubic C2 (repVec q) ≠ 0 := by
    rw [hC2_eval]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · intro h; exact hq_not_M 0 ((vanishesLin_linOfLine (M 0) q).mp ((vanishesLin_iff _ _).mpr h))
    · intro h; exact hq_not_M 1 ((vanishesLin_linOfLine (M 1) q).mp ((vanishesLin_iff _ _).mpr h))
    · intro h; exact hq_not_M 2 ((vanishesLin_linOfLine (M 2) q).mp ((vanishesLin_iff _ _).mpr h))
  let lam : ℝ := evalCubic F (repVec q) / evalCubic C2 (repVec q)
  let G : CubicForm := fun k => F k - lam * C2 k
  have hG_eval : ∀ v, evalCubic G v = evalCubic F v - lam * evalCubic C2 v := by
    intro v; simp only [evalCubic, G]; ring
  have hG_van : ∀ i j : Fin 3, (i, j) ≠ (2, 2) → vanishesCubic G (p i j) := by
    intro i j hij
    rw [vanishesCubic_iff, hG_eval, (vanishesCubic_iff F _).mp (hvan i j hij), hC2_eval]
    have hM0 : evalLin (linOfLine (M 0)) (repVec (p i j)) *
        (evalLin (linOfLine (M 1)) (repVec (p i j)) * evalLin (linOfLine (M 2)) (repVec (p i j))) = 0 := by
      fin_cases j <;> dsimp
      · have : evalLin (linOfLine (M 0)) (repVec (p i 0)) = 0 :=
          (vanishesLin_iff _ _).mp ((vanishesLin_linOfLine _ _).mpr (hp_M i 0))
        rw [this, zero_mul]
      · have : evalLin (linOfLine (M 1)) (repVec (p i 1)) = 0 :=
          (vanishesLin_iff _ _).mp ((vanishesLin_linOfLine _ _).mpr (hp_M i 1))
        rw [this, zero_mul, mul_zero]
      · have : evalLin (linOfLine (M 2)) (repVec (p i 2)) = 0 :=
          (vanishesLin_iff _ _).mp ((vanishesLin_linOfLine _ _).mpr (hp_M i 2))
        rw [this, mul_zero, mul_zero]
    rw [hM0, mul_zero, sub_zero]
  have hG_q : vanishesCubic G q := by
    rw [vanishesCubic_iff, hG_eval]
    dsimp only [lam]; field_simp; ring
  let S0 : Finset RP2 := {q, p 0 0, p 0 1, p 0 2}
  have hS0_card : 4 ≤ S0.card := by
    have hB_card : B.card = 3 := by
      have h01 : p 0 0 ≠ p 0 1 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
      have h02 : p 0 0 ≠ p 0 2 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
      have h12 : p 0 1 ≠ p 0 2 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
      dsimp only [B]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hEq : S0 = insert q B := rfl
    rw [hEq, Finset.card_insert_of_notMem hq_not, hB_card]
  obtain ⟨Q, hGQ⟩ := line_cubic_bezout G (L 0) S0 hS0_card
    (fun x hx => by
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hqL0
      · exact hp_L 0 0
      · exact hp_L 0 1
      · exact hp_L 0 2)
    (fun x hx => by
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hG_q
      · exact hG_van 0 0 (by decide)
      · exact hG_van 0 1 (by decide)
      · exact hG_van 0 2 (by decide))
  have hQ_van : ∀ i j : Fin 3, i ≠ 0 → (i, j) ≠ (2, 2) → vanishesQuad Q (p i j) := by
    intro i j hi hij
    have hgv := (vanishesCubic_iff G (p i j)).mp (hG_van i j hij)
    rw [hGQ, evalCubic_mulLinQuad] at hgv
    have hL0_ne : evalLin (linOfLine (L 0)) (repVec (p i j)) ≠ 0 :=
      fun h => hp_not_L i 0 j hi ((vanishesLin_linOfLine (L 0) (p i j)).mp ((vanishesLin_iff _ _).mpr h))
    rw [vanishesQuad_iff]
    exact (mul_eq_zero.mp hgv).resolve_left hL0_ne
  let S1 : Finset RP2 := {p 1 0, p 1 1, p 1 2}
  have hS1_card : 3 ≤ S1.card := by
    have h01 : p 1 0 ≠ p 1 1 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
    have h02 : p 1 0 ≠ p 1 2 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
    have h12 : p 1 1 ≠ p 1 2 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
    dsimp only [S1]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  obtain ⟨L', hQL'⟩ := line_quad_bezout Q (L 1) S1 hS1_card
    (fun x hx => by
      simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp_L 1 0
      · exact hp_L 1 1
      · exact hp_L 1 2)
    (fun x hx => by
      simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hQ_van 1 0 (by decide) (by decide)
      · exact hQ_van 1 1 (by decide) (by decide)
      · exact hQ_van 1 2 (by decide) (by decide))
  have hL'_van : ∀ j : Fin 3, j ≠ 2 → vanishesLin L' (p 2 j) := by
    intro j hj
    have hqv := (vanishesQuad_iff Q (p 2 j)).mp (hQ_van 2 j (by decide) (fun h => hj (congrArg Prod.snd h)))
    rw [hQL', evalQuad_mulLinLin] at hqv
    have hL1_ne : evalLin (linOfLine (L 1)) (repVec (p 2 j)) ≠ 0 :=
      fun h => hp_not_L 2 1 j (by decide) ((vanishesLin_linOfLine (L 1) (p 2 j)).mp ((vanishesLin_iff _ _).mpr h))
    rw [vanishesLin_iff]
    exact (mul_eq_zero.mp hqv).resolve_left hL1_ne
  have hp20_ne : p 2 0 ≠ p 2 1 := fun h => by have := (hdist' _ _ _ _ h).2; simp at this
  obtain ⟨c, hcL'⟩ := lin_proportional_of_two L' (L 2) (p 2 0) (p 2 1) hp20_ne
    (hp_L 2 0) (hp_L 2 1) (hL'_van 0 (by decide)) (hL'_van 1 (by decide))
  rw [vanishesCubic_iff]
  have hG22 : evalCubic G (repVec (p 2 2)) = 0 := by
    rw [hGQ, hQL', evalCubic_mulLinQuad, evalQuad_mulLinLin, hcL']
    have hL2 : evalLin (linOfLine (L 2)) (repVec (p 2 2)) = 0 :=
      (vanishesLin_iff _ _).mp ((vanishesLin_linOfLine _ _).mpr (hp_L 2 2))
    rw [hL2, mul_zero, mul_zero, mul_zero]
  have hC2_22 : evalCubic C2 (repVec (p 2 2)) = 0 := by
    rw [hC2_eval]
    have hM2 : evalLin (linOfLine (M 2)) (repVec (p 2 2)) = 0 :=
      (vanishesLin_iff _ _).mp ((vanishesLin_linOfLine _ _).mpr (hp_M 2 2))
    rw [hM2, mul_zero, mul_zero]
  rw [hG_eval, hC2_22, mul_zero, sub_zero] at hG22
  exact hG22

end Conjectures.Goldbach.GreenTao2013
