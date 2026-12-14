import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.ProjTrans

namespace Conjectures.Goldbach.GreenTao2013

abbrev LinForm := Fin 3 → ℝ
abbrev QuadForm := Fin 6 → ℝ
abbrev CubicForm := Fin 10 → ℝ

def evalLin (L : LinForm) (v : Vec3) : ℝ :=
  L 0 * v.1 + L 1 * v.2.1 + L 2 * v.2.2

def evalQuad (Q : QuadForm) (v : Vec3) : ℝ :=
  Q 0 * v.1 ^ 2 + Q 1 * v.1 * v.2.1 + Q 2 * v.1 * v.2.2 +
  Q 3 * v.2.1 ^ 2 + Q 4 * v.2.1 * v.2.2 + Q 5 * v.2.2 ^ 2

def evalCubic (F : CubicForm) (v : Vec3) : ℝ :=
  F 0 * v.1 ^ 3 + F 1 * v.1 ^ 2 * v.2.1 + F 2 * v.1 ^ 2 * v.2.2 +
  F 3 * v.1 * v.2.1 ^ 2 + F 4 * v.1 * v.2.1 * v.2.2 + F 5 * v.1 * v.2.2 ^ 2 +
  F 6 * v.2.1 ^ 3 + F 7 * v.2.1 ^ 2 * v.2.2 + F 8 * v.2.1 * v.2.2 ^ 2 + F 9 * v.2.2 ^ 3

lemma evalLin_smul (L : LinForm) (c : ℝ) (v : Vec3) :
    evalLin L (smul3 c v) = c * evalLin L v := by
  simp only [evalLin, smul3]; ring

lemma evalQuad_smul (Q : QuadForm) (c : ℝ) (v : Vec3) :
    evalQuad Q (smul3 c v) = c ^ 2 * evalQuad Q v := by
  simp only [evalQuad, smul3]; ring

lemma evalCubic_smul (F : CubicForm) (c : ℝ) (v : Vec3) :
    evalCubic F (smul3 c v) = c ^ 3 * evalCubic F v := by
  simp only [evalCubic, smul3]; ring

def vanishesLin (L : LinForm) (p : RP2) : Prop :=
  Quotient.liftOn p (fun u => evalLin L u.1 = 0)
    (by
      rintro u v ⟨c, hc, huv⟩
      apply propext
      rw [huv, evalLin_smul]
      simp [hc])

def vanishesQuad (Q : QuadForm) (p : RP2) : Prop :=
  Quotient.liftOn p (fun u => evalQuad Q u.1 = 0)
    (by
      rintro u v ⟨c, hc, huv⟩
      apply propext
      rw [huv, evalQuad_smul]
      simp [hc])

def vanishesCubic (F : CubicForm) (p : RP2) : Prop :=
  Quotient.liftOn p (fun u => evalCubic F u.1 = 0)
    (by
      rintro u v ⟨c, hc, huv⟩
      apply propext
      rw [huv, evalCubic_smul]
      simp [hc])

lemma vanishesLin_iff (L : LinForm) (p : RP2) :
    vanishesLin L p ↔ evalLin L (repVec p) = 0 := by
  conv_lhs => rw [← mkRP2_repVec p]
  rfl

lemma vanishesQuad_iff (Q : QuadForm) (p : RP2) :
    vanishesQuad Q p ↔ evalQuad Q (repVec p) = 0 := by
  conv_lhs => rw [← mkRP2_repVec p]
  rfl

lemma vanishesCubic_iff (F : CubicForm) (p : RP2) :
    vanishesCubic F p ↔ evalCubic F (repVec p) = 0 := by
  conv_lhs => rw [← mkRP2_repVec p]
  rfl

noncomputable def linOfLine (l : RP2) : LinForm :=
  toFin3 (repVec l)

lemma evalLin_linOfLine (l : RP2) (v : Vec3) :
    evalLin (linOfLine l) v = dot3 (repVec l) v := by
  simp only [evalLin, linOfLine, toFin3, dot3]

lemma vanishesLin_linOfLine (l p : RP2) :
    vanishesLin (linOfLine l) p ↔ incident p l := by
  rw [vanishesLin_iff, evalLin_linOfLine, dot3_comm, ← incident_iff_dot3_repVec]

def mulLinLin (L1 L2 : LinForm) : QuadForm
  | 0 => L1 0 * L2 0
  | 1 => L1 0 * L2 1 + L1 1 * L2 0
  | 2 => L1 0 * L2 2 + L1 2 * L2 0
  | 3 => L1 1 * L2 1
  | 4 => L1 1 * L2 2 + L1 2 * L2 1
  | 5 => L1 2 * L2 2

lemma evalQuad_mulLinLin (L1 L2 : LinForm) (v : Vec3) :
    evalQuad (mulLinLin L1 L2) v = evalLin L1 v * evalLin L2 v := by
  simp only [evalQuad, mulLinLin, evalLin]; ring

def mulLinQuad (L : LinForm) (Q : QuadForm) : CubicForm
  | 0 => L 0 * Q 0
  | 1 => L 0 * Q 1 + L 1 * Q 0
  | 2 => L 0 * Q 2 + L 2 * Q 0
  | 3 => L 0 * Q 3 + L 1 * Q 1
  | 4 => L 0 * Q 4 + L 1 * Q 2 + L 2 * Q 1
  | 5 => L 0 * Q 5 + L 2 * Q 2
  | 6 => L 1 * Q 3
  | 7 => L 1 * Q 4 + L 2 * Q 3
  | 8 => L 1 * Q 5 + L 2 * Q 4
  | 9 => L 2 * Q 5

lemma evalCubic_mulLinQuad (L : LinForm) (Q : QuadForm) (v : Vec3) :
    evalCubic (mulLinQuad L Q) v = evalLin L v * evalQuad Q v := by
  simp only [evalCubic, mulLinQuad, evalLin, evalQuad]; ring

def pullbackLin (M : Mat3) (L : LinForm) : LinForm :=
  toFin3 (actVec M.transpose (ofFin3 L))

lemma evalLin_pullback (M : Mat3) (L : LinForm) (v : Vec3) :
    evalLin (pullbackLin M L) v = evalLin L (actVec M v) := by
  have h1 : evalLin (pullbackLin M L) v = dot3 (actVec M.transpose (ofFin3 L)) v := by
    simp only [evalLin, pullbackLin, toFin3, dot3]
  have h2 : evalLin L (actVec M v) = dot3 (ofFin3 L) (actVec M v) := by
    simp only [evalLin, ofFin3, dot3]
  rw [h1, h2, dot3_comm, ← dot3_actVec, dot3_comm]

def pullbackQuad (M : Mat3) (Q : QuadForm) : QuadForm :=
  let f := fun v => evalQuad Q (actVec M v)
  let c0 := f (1, 0, 0)
  let c3 := f (0, 1, 0)
  let c5 := f (0, 0, 1)
  ![c0, f (1, 1, 0) - c0 - c3, f (1, 0, 1) - c0 - c5, c3, f (0, 1, 1) - c3 - c5, c5]

lemma evalQuad_pullback (M : Mat3) (Q : QuadForm) (v : Vec3) :
    evalQuad (pullbackQuad M Q) v = evalQuad Q (actVec M v) := by
  simp only [evalQuad, pullbackQuad, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

noncomputable def pullbackCubic (M : Mat3) (F : CubicForm) : CubicForm :=
  let f := fun v => evalCubic F (actVec M v)
  let c0 := f (1, 0, 0)
  let c6 := f (0, 1, 0)
  let c9 := f (0, 0, 1)
  let c1 := (f (1, 1, 0) - f (1, -1, 0)) / 2 - c6
  let c3 := (f (1, 1, 0) + f (1, -1, 0)) / 2 - c0
  let c2 := (f (1, 0, 1) - f (1, 0, -1)) / 2 - c9
  let c5 := (f (1, 0, 1) + f (1, 0, -1)) / 2 - c0
  let c7 := (f (0, 1, 1) - f (0, 1, -1)) / 2 - c9
  let c8 := (f (0, 1, 1) + f (0, 1, -1)) / 2 - c6
  let c4 := f (1, 1, 1) - (c0 + c1 + c2 + c3 + c5 + c6 + c7 + c8 + c9)
  ![c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]

lemma evalCubic_pullback (M : Mat3) (F : CubicForm) (v : Vec3) :
    evalCubic (pullbackCubic M F) v = evalCubic F (actVec M v) := by
  simp only [evalCubic, pullbackCubic, actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma quadForm_ext_eval {Q1 Q2 : QuadForm} (h : ∀ v : Vec3, evalQuad Q1 v = evalQuad Q2 v) :
    Q1 = Q2 := by
  have h100 := h (1, 0, 0)
  have h010 := h (0, 1, 0)
  have h001 := h (0, 0, 1)
  have h110 := h (1, 1, 0)
  have h101 := h (1, 0, 1)
  have h011 := h (0, 1, 1)
  simp only [evalQuad] at h100 h010 h001 h110 h101 h011
  funext i; fin_cases i <;> dsimp <;> linarith

lemma cubicForm_ext_eval {F1 F2 : CubicForm} (h : ∀ v : Vec3, evalCubic F1 v = evalCubic F2 v) :
    F1 = F2 := by
  have h100 := h (1, 0, 0)
  have h010 := h (0, 1, 0)
  have h001 := h (0, 0, 1)
  have h110 := h (1, 1, 0)
  have h1m0 := h (1, -1, 0)
  have h101 := h (1, 0, 1)
  have h10m := h (1, 0, -1)
  have h011 := h (0, 1, 1)
  have h01m := h (0, 1, -1)
  have h111 := h (1, 1, 1)
  simp only [evalCubic] at h100 h010 h001 h110 h1m0 h101 h10m h011 h01m h111
  funext i; fin_cases i <;> dsimp <;> linarith

lemma exists_quad_through_five (S : Finset RP2) (hS : S.card ≤ 5) :
    ∃ Q : QuadForm, Q ≠ 0 ∧ ∀ p ∈ S, vanishesQuad Q p := by
  let ev : QuadForm →ₗ[ℝ] (↥S → ℝ) := {
    toFun := fun Q p => evalQuad Q (repVec p.1)
    map_add' := fun Q1 Q2 => by funext p; simp [evalQuad]; ring
    map_smul' := fun c Q => by funext p; simp [evalQuad]; ring
  }
  have hlt : Module.finrank ℝ (↥S → ℝ) < Module.finrank ℝ QuadForm := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero] at h1
    have h2 : Module.finrank ℝ (LinearMap.range ev) ≤ Module.finrank ℝ (↥S → ℝ) := Submodule.finrank_le _
    omega
  obtain ⟨Q, hQ_ker, hQ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨Q, hQ_ne, fun p hp => ?_⟩
  rw [vanishesQuad_iff]
  exact congrFun hQ_ker ⟨p, hp⟩

lemma exists_cubic_through_nine (S : Finset RP2) (hS : S.card ≤ 9) :
    ∃ F : CubicForm, F ≠ 0 ∧ ∀ p ∈ S, vanishesCubic F p := by
  let ev : CubicForm →ₗ[ℝ] (↥S → ℝ) := {
    toFun := fun F p => evalCubic F (repVec p.1)
    map_add' := fun F1 F2 => by funext p; simp [evalCubic]; ring
    map_smul' := fun c F => by funext p; simp [evalCubic]; ring
  }
  have hlt : Module.finrank ℝ (↥S → ℝ) < Module.finrank ℝ CubicForm := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero] at h1
    have h2 : Module.finrank ℝ (LinearMap.range ev) ≤ Module.finrank ℝ (↥S → ℝ) := Submodule.finrank_le _
    omega
  obtain ⟨F, hF_ker, hF_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨F, hF_ne, fun p hp => ?_⟩
  rw [vanishesCubic_iff]
  exact congrFun hF_ker ⟨p, hp⟩

lemma hom2_vanish_of_three {a b c : ℝ} {S : Finset RP2} (hcard : 3 ≤ S.card)
    (hZ : ∀ p ∈ S, incident p lineZ0)
    (hV : ∀ p ∈ S, a * (repVec p).1 ^ 2 + b * (repVec p).1 * (repVec p).2.1 + c * (repVec p).2.1 ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  let p0 : RP2 := mkRP2 (1, 0, 0) unit_x_ne_zero
  have hy_ne : ∀ p ∈ S, p ≠ p0 → (repVec p).2.1 ≠ 0 := by
    intro p hp hne hy0
    have hz0 : (repVec p).2.2 = 0 := by
      have := (incident_iff_dot3_repVec p lineZ0).mp (hZ p hp)
      have hlz : mkRP2 (repVec lineZ0) (repVec_ne_zero lineZ0) = mkRP2 (0, 0, 1) unit_z_ne_zero :=
        mkRP2_repVec lineZ0
      obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff (repVec_ne_zero lineZ0) unit_z_ne_zero).mp hlz
      have hdot : dot3 (repVec p) (0, 0, 1) = 0 := by
        rw [hkv, dot3_smul_right, this, mul_zero]
      simpa [dot3] using hdot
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
    have hzp : (repVec p).2.2 = 0 := by
      have hinc := hZ p hp
      rw [← mkRP2_repVec p, lineZ0, incident_mkRP2] at hinc
      simpa [dot3] using hinc
    have hzq : (repVec q).2.2 = 0 := by
      have hinc := hZ q hq
      rw [← mkRP2_repVec q, lineZ0, incident_mkRP2] at hinc
      simpa [dot3] using hinc
    rw [← mkRP2_repVec p, ← mkRP2_repVec q, mkRP2_eq_iff]
    refine ⟨(repVec q).2.1 / (repVec p).2.1, div_ne_zero hyq hyp, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [smul3]; have : (repVec p).1 * (repVec q).2.1 = (repVec q).1 * (repVec p).2.1 := by
        field_simp at hrat; linarith
      field_simp; linarith
    · simp only [smul3]; field_simp
    · simp only [smul3, hzp, hzq, mul_zero]
  let Ppoly : Polynomial ℝ := Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2
  have hroot : ∀ p ∈ S.erase p0, Ppoly.eval ((repVec p).1 / (repVec p).2.1) = 0 := by
    intro p hp
    have hpS := Finset.mem_of_mem_erase hp
    have hp0 := (Finset.mem_erase.mp hp).1
    have hy := hy_ne p hpS hp0
    have hv := hV p hpS
    simp only [Ppoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    field_simp; linarith
  by_cases hp0_mem : p0 ∈ S
  · have ha0 : a = 0 := by
      have hv := hV p0 hp0_mem
      have hmk : mkRP2 (repVec p0) (repVec_ne_zero p0) = mkRP2 (1, 0, 0) unit_x_ne_zero := mkRP2_repVec p0
      obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_x_ne_zero (repVec_ne_zero p0)).mp hmk.symm
      rw [hkv] at hv; simp only [smul3, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_right (pow_ne_zero 2 hk)
    have hcard2 : 2 ≤ (S.erase p0).card := by rw [Finset.card_erase_of_mem hp0_mem]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase p0).card)
    have hr1 := hroot p hp; have hr2 := hroot q hq
    simp only [Ppoly, ha0, map_zero, zero_mul, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hr1 hr2
    have hrat_ne : (repVec p).1 / (repVec p).2.1 ≠ (repVec q).1 / (repVec q).2.1 :=
      fun heq => hpq (hratio_inj p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq)
        (Finset.mem_erase.mp hp).1 (Finset.mem_erase.mp hq).1 heq)
    have hb0 : b = 0 := by
      have hdiff : b * ((repVec p).1 / (repVec p).2.1 - (repVec q).1 / (repVec q).2.1) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hrat_ne)
    exact ⟨ha0, hb0, by rw [hb0, zero_mul, add_zero] at hr1; exact hr1⟩
  · have hroots : ((S.erase p0).image (fun p => (repVec p).1 / (repVec p).2.1)).card = S.card := by
      rw [Finset.erase_eq_of_notMem hp0_mem, Finset.card_image_of_injOn]
      intro p hp q hq heq
      exact hratio_inj p hp q hq (fun h => hp0_mem (h ▸ hp)) (fun h => hp0_mem (h ▸ hq)) heq
    have hP0 : Ppoly = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Ppoly
        ((S.erase p0).image (fun p => (repVec p).1 / (repVec p).2.1)) ?_ ?_
      · intro r hr; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr; exact hroot p hp
      · rw [hroots]
        have hdeg : Ppoly.natDegree ≤ 2 := by
          dsimp only [Ppoly]; compute_degree!
        omega
    have hc0 : c = 0 := by
      have := congrArg (fun p => p.coeff 0) hP0; simpa [Ppoly] using this
    have hb0 : b = 0 := by
      have := congrArg (fun p => p.coeff 1) hP0; simpa [Ppoly] using this
    have ha0 : a = 0 := by
      have := congrArg (fun p => p.coeff 2) hP0; simpa [Ppoly] using this
    exact ⟨ha0, hb0, hc0⟩

lemma line_quad_bezout (Q : QuadForm) (l : RP2) (S : Finset RP2) (hcard : 3 ≤ S.card)
    (hL : ∀ p ∈ S, incident p l) (hQ : ∀ p ∈ S, vanishesQuad Q p) :
    ∃ L' : LinForm, Q = mulLinLin (linOfLine l) L' := by
  obtain ⟨g, hg⟩ := exists_gl3_line_to_z0 l
  let Q' := pullbackQuad g.inv.mat Q
  let S' := S.image (actRP2 g)
  have hS'_card : 3 ≤ S'.card := by
    rw [Finset.card_image_of_injective _ (actRP2_injective g)]; exact hcard
  have hS'_Z : ∀ p ∈ S', incident p lineZ0 := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [← hg, incident_actRP2]; exact hL q hq
  have hS'_V : ∀ p ∈ S',
      Q' 0 * (repVec p).1 ^ 2 + Q' 1 * (repVec p).1 * (repVec p).2.1 + Q' 3 * (repVec p).2.1 ^ 2 = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hzp : (repVec (actRP2 g q)).2.2 = 0 := by
      have hinc := hS'_Z (actRP2 g q) (Finset.mem_image_of_mem _ hq)
      rw [← mkRP2_repVec (actRP2 g q), lineZ0, incident_mkRP2] at hinc; simpa [dot3] using hinc
    have hvan : evalQuad Q' (repVec (actRP2 g q)) = 0 := by
      rw [evalQuad_pullback]
      have hact : mkRP2 (actVec g.inv.mat (repVec (actRP2 g q)))
          (actVec_ne_zero g.inv (repVec_ne_zero _)) = q := by
        rw [← actRP2_mkRP2 g.inv (repVec (actRP2 g q)) (repVec_ne_zero _), mkRP2_repVec, actRP2_inv_left]
      have hqvan := hQ q hq
      rw [← hact] at hqvan
      exact hqvan
    simp only [evalQuad, hzp, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hvan
    exact hvan
  obtain ⟨h0, h1, h3⟩ := hom2_vanish_of_three hS'_card hS'_Z hS'_V
  have hQ'_fac : Q' = mulLinLin ![0, 0, 1] ![Q' 2, Q' 4, Q' 5] := by
    refine quadForm_ext_eval fun v => ?_
    rw [evalQuad_mulLinLin]
    simp only [evalQuad, evalLin, h0, h1, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hl_eq : mkRP2 (actVec g.mat.transpose (0, 0, 1))
      (actVec_ne_zero ⟨g.mat.transpose, by rw [Matrix.det_transpose]; exact g.det_ne⟩ unit_z_ne_zero) = l := by
    have h1 : actLine g l = lineZ0 := hg
    have h2 : actRP2 g.invTranspose l = mkRP2 (0, 0, 1) unit_z_ne_zero := h1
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
  let L' : LinForm := fun i => c⁻¹ * pullbackLin g.mat ![Q' 2, Q' 4, Q' 5] i
  refine ⟨L', quadForm_ext_eval fun v => ?_⟩
  rw [evalQuad_mulLinLin]
  have hev : evalQuad Q v = evalQuad Q' (actVec g.mat v) := by
    dsimp only [Q', GL3.inv]; rw [evalQuad_pullback, ← actVec_mul, g.inv_mul, actVec_one]
  rw [hev, hQ'_fac, evalQuad_mulLinLin]
  have hlin1 : evalLin (linOfLine l) v = c * evalLin ![0, 0, 1] (actVec g.mat v) := by
    rw [evalLin_linOfLine, hlin, dot3_smul_left, dot3_comm, ← dot3_actVec]
    simp only [evalLin, dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hlin2 : evalLin L' v = c⁻¹ * evalLin ![Q' 2, Q' 4, Q' 5] (actVec g.mat v) := by
    rw [← evalLin_pullback]; simp only [evalLin, L']; ring
  rw [hlin1, hlin2]
  have hcancel : c * evalLin ![0, 0, 1] (actVec g.mat v) *
      (c⁻¹ * evalLin ![Q' 2, Q' 4, Q' 5] (actVec g.mat v)) =
      (c * c⁻¹) * (evalLin ![0, 0, 1] (actVec g.mat v) * evalLin ![Q' 2, Q' 4, Q' 5] (actVec g.mat v)) := by ring
  rw [hcancel, mul_inv_cancel₀ hc, one_mul]

end Conjectures.Goldbach.GreenTao2013
