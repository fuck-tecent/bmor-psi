import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermMainA1

/-!
`main_integral`: continuity of the kernel and of the main term on the product of the two lines,
the majorant, the shear `(x, y) ↦ (x, x + y)` with `barnes_special` for the `φ*` part, and the
bound of the two terms proportional to `Δ(q)`.
-/

namespace GouB2

open MeasureTheory

/-! ### The two parts of the main term -/

/-- The diagonal kernel as a function of the torus variables. -/
noncomputable def etmF (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ → ℂ → ℂ :=
  fun u v => Zq q (sg η p.1 + u) (sg η p.2 + v) (sg η p.1) (sg η p.2)

/-- The `φ*` part of `Mmain` (without the factor `φ*`). -/
noncomputable def etmB (η : ℝ) (q : ℕ) (p : ℝ × ℝ) : ℂ :=
  1 / 2 * (Xqe q 0 (sg η p.1) * Xqe q 0 (sg η p.2) - Xqe q 1 (sg η p.1) * Xqe q 1 (sg η p.2)) *
    Cq q (sg η p.1 + sg η p.2 - 1)

/-- The part of `Mmain` proportional to `Δ(q)`. -/
noncomputable def etmA (η : ℝ) (q : ℕ) [NeZero q] (p : ℝ × ℝ) : ℂ :=
  Delta q * Zmix η q (sg η p.1) (sg η p.2) +
    Delta q / 2 * (Xqe q 0 (sg η p.1) * Xqe q 0 (sg η p.2) +
      Xqe q 1 (sg η p.1) * Xqe q 1 (sg η p.2)) * Cq q (sg η p.1 + sg η p.2 - 1)

lemma etm_Mmain_split (η : ℝ) (q : ℕ) [NeZero q] (p : ℝ × ℝ) :
    Mmain η q (sg η p.1) (sg η p.2) = etmA η q p + ((prim q).card : ℂ) * etmB η q p := by
  have hΔ : Delta q = (Me q 0 : ℂ) - (Me q 1 : ℂ) := rfl
  unfold Mmain Xdiff etmA etmB
  rw [et_card_prim, hΔ]
  ring

lemma etm_phiStar (q : ℕ) [NeZero q] (hq : 1 < q) : phiStar q = (prim q).card := by
  have h1 : q ≠ 1 := by omega
  unfold phiStar
  rw [dite_eq_right (NeZero.ne q), ite_eq_right h1]

/-! ### Continuity on the lines -/

lemma etm_gamma_sg_continuous (η : ℝ) (hη : 0 < η) :
    Continuous (fun x : ℝ => Complex.Gamma (sg η x)) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  exact (mel_gamma_continuousAt (by rw [sg_re]; linarith)).comp_of_eq
    (etm_sg_continuous η).continuousAt rfl

lemma etm_kerN_continuous (η : ℝ) (hη : 0 < η) (N : ℕ) (hN : 1 ≤ N) :
    Continuous (fun p : ℝ × ℝ => kerN η N p) := by
  have hsg := etm_sg_continuous η
  have hG := etm_gamma_sg_continuous η hη
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : Continuous (fun p : ℝ × ℝ => sg η p.1) := hsg.comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => sg η p.2) := hsg.comp continuous_snd
  have g1 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (sg η p.1)) := hG.comp continuous_fst
  have g2 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (sg η p.2)) := hG.comp continuous_snd
  have hE : Continuous (fun p : ℝ × ℝ => Efun (sg η p.1 + sg η p.2)) :=
    et_Efun_continuous.comp (h1.add h2)
  unfold kerN Wker
  exact ((g1.mul g2).mul hE).mul ((h1.add h2).const_cpow (Or.inl hN0))

lemma etm_Xqe_sg_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q e : ℕ) (hq : 0 < q) :
    Continuous (fun x : ℝ => Xqe q e (sg η x)) := by
  refine continuous_iff_continuousAt.mpr (fun x => ?_)
  exact (differentiableAt_Xqe q e hq (sg η x) (by rw [sg_re]; linarith)).continuousAt.comp_of_eq
    (etm_sg_continuous η).continuousAt rfl

lemma etm_Cq_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] (η : ℝ)
    (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) (Z : X → ℂ) (hZ : Continuous Z)
    (hre : ∀ x, (Z x).re = 2 * η) : Continuous (fun x => Cq q (Z x)) := by
  have h1 : Continuous (fun x => riemannZeta (1 - Z x)) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    have hne : 1 - Z x ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, Complex.one_re, hre x] at h'
      linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp_of_eq
      (continuous_const.sub hZ).continuousAt rfl
  have h2 := et_Gq_continuous q Z hZ (2 * η) (by linarith) (by linarith) hre
  have h3 : Continuous (fun x => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (Z x - 1))) :=
    continuous_finsetProd _ (fun p hp => continuous_const.sub
      ((hZ.sub continuous_const).const_cpow
        (Or.inl (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'))))
  unfold Cq
  exact ((continuous_const.mul h1).mul h2).mul h3

lemma etm_Zmix_continuous (η : ℝ) (hη : 0 < η) (q : ℕ) :
    Continuous (fun p : ℝ × ℝ => Zmix η q (sg η p.1) (sg η p.2)) := by
  have hr : 0 < η / 8 := by positivity
  have hsg := etm_sg_continuous η
  have hcm : Continuous (circleMap (0 : ℂ) (η / 8)) := continuous_circleMap 0 _
  have hd := et_deriv_circleMap_continuous (η / 8)
  have hne : ∀ θ : ℝ, circleMap (0 : ℂ) (η / 8) θ ≠ 0 := fun θ => circleMap_ne_center hr.ne'
  have hZ : Continuous (fun a : ((ℝ × ℝ) × ℝ) × ℝ =>
      etmF η q a.1.1 (circleMap 0 (η / 8) a.1.2) (circleMap 0 (η / 8) a.2)) :=
    et_Zq_diag_continuous η hη q (fun a : ((ℝ × ℝ) × ℝ) × ℝ => sg η a.1.1.1)
      (fun a => sg η a.1.1.2) (fun a => circleMap 0 (η / 8) a.1.2)
      (fun a => circleMap 0 (η / 8) a.2)
      (hsg.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
      (hsg.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
      (hcm.comp (continuous_snd.comp continuous_fst)) (hcm.comp continuous_snd)
      (fun a => sg_re η _) (fun a => sg_re η _)
      (fun a => (et_cm_norm _ hr _).le) (fun a => (et_cm_norm _ hr _).le)
  have hG : Continuous (fun a : ((ℝ × ℝ) × ℝ) × ℝ =>
      etG (η / 8) (etmF η q a.1.1) a.1.2 a.2) := by
    unfold etG
    exact (hd.comp continuous_snd).smul (hZ.div₀
      (((hcm.comp (continuous_snd.comp continuous_fst)).pow 2).mul
        ((hcm.comp continuous_snd).pow 2))
      (fun a => mul_ne_zero (pow_ne_zero 2 (hne _)) (pow_ne_zero 2 (hne _))))
  have h1 : Continuous (fun a : (ℝ × ℝ) × ℝ => ∫ θ2 in (0 : ℝ)..2 * Real.pi,
      etG (η / 8) (etmF η q a.1) a.2 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (a : (ℝ × ℝ) × ℝ) (θ2 : ℝ) => etG (η / 8) (etmF η q a.1) a.2 θ2) hG 0
      (2 * Real.pi)
  have h2 : Continuous (fun a : (ℝ × ℝ) × ℝ => deriv (circleMap (0 : ℂ) (η / 8)) a.2 •
      ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG (η / 8) (etmF η q a.1) a.2 θ2) :=
    (hd.comp continuous_snd).smul h1
  have h3 : Continuous (fun p : ℝ × ℝ => ∫ θ1 in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap (0 : ℂ) (η / 8)) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG (η / 8) (etmF η q p) θ1 θ2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (θ1 : ℝ) => deriv (circleMap (0 : ℂ) (η / 8)) θ1 •
        ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG (η / 8) (etmF η q p) θ1 θ2) h2 0 (2 * Real.pi)
  have e : (fun p : ℝ × ℝ => Zmix η q (sg η p.1) (sg η p.2)) =
      fun p => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 *
        ∫ θ1 in (0 : ℝ)..2 * Real.pi, deriv (circleMap (0 : ℂ) (η / 8)) θ1 •
          ∫ θ2 in (0 : ℝ)..2 * Real.pi, etG (η / 8) (etmF η q p) θ1 θ2 := by
    funext p
    exact et_mix_param (η / 8) (etmF η q p)
  rw [e]
  exact continuous_const.mul h3

lemma etm_B_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) (hq : 0 < q) :
    Continuous (fun p : ℝ × ℝ => etmB η q p) := by
  have hX := fun e => etm_Xqe_sg_continuous η hη hη' q e hq
  have hsg := etm_sg_continuous η
  have hC : Continuous (fun p : ℝ × ℝ => Cq q (sg η p.1 + sg η p.2 - 1)) :=
    etm_Cq_continuous η hη hη' q (fun p : ℝ × ℝ => sg η p.1 + sg η p.2 - 1)
      (((hsg.comp continuous_fst).add (hsg.comp continuous_snd)).sub continuous_const)
      (fun p => by rw [etm_sg_add, etm_zl_re])
  have a0 : Continuous (fun p : ℝ × ℝ => Xqe q 0 (sg η p.1) * Xqe q 0 (sg η p.2)) :=
    ((hX 0).comp continuous_fst).mul ((hX 0).comp continuous_snd)
  have a1 : Continuous (fun p : ℝ × ℝ => Xqe q 1 (sg η p.1) * Xqe q 1 (sg η p.2)) :=
    ((hX 1).comp continuous_fst).mul ((hX 1).comp continuous_snd)
  unfold etmB
  exact (continuous_const.mul (a0.sub a1)).mul hC

lemma etm_A_continuous (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) [NeZero q] (hq : 0 < q) :
    Continuous (fun p : ℝ × ℝ => etmA η q p) := by
  have hX := fun e => etm_Xqe_sg_continuous η hη hη' q e hq
  have hsg := etm_sg_continuous η
  have hC : Continuous (fun p : ℝ × ℝ => Cq q (sg η p.1 + sg η p.2 - 1)) :=
    etm_Cq_continuous η hη hη' q (fun p : ℝ × ℝ => sg η p.1 + sg η p.2 - 1)
      (((hsg.comp continuous_fst).add (hsg.comp continuous_snd)).sub continuous_const)
      (fun p => by rw [etm_sg_add, etm_zl_re])
  have a0 : Continuous (fun p : ℝ × ℝ => Xqe q 0 (sg η p.1) * Xqe q 0 (sg η p.2)) :=
    ((hX 0).comp continuous_fst).mul ((hX 0).comp continuous_snd)
  have a1 : Continuous (fun p : ℝ × ℝ => Xqe q 1 (sg η p.1) * Xqe q 1 (sg η p.2)) :=
    ((hX 1).comp continuous_fst).mul ((hX 1).comp continuous_snd)
  have hZ := etm_Zmix_continuous η hη q
  unfold etmA
  exact (continuous_const.mul hZ).add ((continuous_const.mul (a0.add a1)).mul hC)

/-! ### Bounds -/

lemma etm_kerN_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ p : ℝ × ℝ,
      ‖kerN η N p‖ * ((1 + |p.1|) * (1 + |p.2|)) ≤ C * ((N : ℝ) ^ (2 * η) * (N : ℝ)) *
        (((1 + |p.1|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |p.1|))) *
          ((1 + |p.2|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |p.2|)))) := by
  obtain ⟨C, hC, hW⟩ := Wker_bound η hη (by linarith)
  refine ⟨C, hC, ?_⟩
  intro N hN p
  obtain ⟨x, y⟩ := p
  have hx : (0 : ℝ) ≤ |x| := abs_nonneg x
  have hy : (0 : ℝ) ≤ |y| := abs_nonneg y
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : ‖(N : ℂ) ^ (sg η x + sg η y)‖ = (N : ℝ) ^ (2 * η) * (N : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.add_re, sg_re, sg_re,
      show (1 / 2 + η + (1 / 2 + η) : ℝ) = 2 * η + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
  have h1 : (1 + |x|) ^ η ≤ 1 + |x| := by
    calc (1 + |x|) ^ η ≤ (1 + |x|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + |x| := Real.rpow_one _
  have h2 : (1 + |y|) ^ η ≤ 1 + |y| := by
    calc (1 + |y|) ^ η ≤ (1 + |y|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + |y| := Real.rpow_one _
  have h3 : Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) ≤
      Real.exp (-((Real.pi / 2 - 1 / 3) * |x|)) * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hxy := abs_add_le x y
    nlinarith
  have hWb : ‖Wker (sg η x) (sg η y)‖ ≤ C * (1 + |x|) * (1 + |y|) *
      (Real.exp (-((Real.pi / 2 - 1 / 3) * |x|)) * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|))) := by
    refine (hW x y).trans ?_
    have hCx : C * (1 + |x|) ^ η ≤ C * (1 + |x|) := mul_le_mul_of_nonneg_left h1 hC.le
    have hCxy : C * (1 + |x|) ^ η * (1 + |y|) ^ η ≤ C * (1 + |x|) * (1 + |y|) :=
      mul_le_mul hCx h2 (by positivity) (by positivity)
    exact mul_le_mul hCxy h3 (Real.exp_pos _).le (by positivity)
  show ‖Wker (sg η x) (sg η y) * (N : ℂ) ^ (sg η x + sg η y)‖ * ((1 + |x|) * (1 + |y|)) ≤
    C * ((N : ℝ) ^ (2 * η) * (N : ℝ)) *
      (((1 + |x|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |x|))) *
        ((1 + |y|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|))))
  rw [norm_mul, hpow]
  have hnn : 0 ≤ (N : ℝ) ^ (2 * η) * (N : ℝ) * ((1 + |x|) * (1 + |y|)) := by positivity
  calc ‖Wker (sg η x) (sg η y)‖ * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * ((1 + |x|) * (1 + |y|))
      = ‖Wker (sg η x) (sg η y)‖ * ((N : ℝ) ^ (2 * η) * (N : ℝ) * ((1 + |x|) * (1 + |y|))) := by
        ring
    _ ≤ (C * (1 + |x|) * (1 + |y|) * (Real.exp (-((Real.pi / 2 - 1 / 3) * |x|)) *
          Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)))) *
          ((N : ℝ) ^ (2 * η) * (N : ℝ) * ((1 + |x|) * (1 + |y|))) :=
        mul_le_mul_of_nonneg_right hWb hnn
    _ = _ := by ring

/-- Integrals against the kernel of continuous functions of size `M (1+|x|)(1+|y|)`. -/
lemma etm_ker_integral (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ (F : ℝ × ℝ → ℂ) (M : ℝ), 0 ≤ M → Continuous F →
      (∀ p : ℝ × ℝ, ‖F p‖ ≤ M * ((1 + |p.1|) * (1 + |p.2|))) →
      Integrable (fun p : ℝ × ℝ => kerN η N p * F p) ∧
        ‖∫ p : ℝ × ℝ, kerN η N p * F p‖ ≤ C * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * M := by
  obtain ⟨CK, hCK, hK⟩ := etm_kerN_bound η hη hη'
  have ha : 0 < Real.pi / 2 - 1 / 3 := by linarith [Real.pi_gt_three]
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ,
      g = fun y => (1 + |y|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := ⟨_, rfl⟩
  have hga : ∀ y, g y = (1 + |y|) ^ 2 * Real.exp (-((Real.pi / 2 - 1 / 3) * |y|)) := by
    intro y
    rw [hgdef]
  have hg : Integrable g := by
    rw [hgdef]
    exact mel_g_integrable 2 _ ha
  have hg2 : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) := hg.mul_prod hg
  have hI0 : 0 ≤ ∫ y, g y := integral_nonneg (fun y => by rw [hga]; positivity)
  refine ⟨CK * ((∫ y, g y) * (∫ y, g y)) + 1, by positivity, ?_⟩
  intro N hN F M hM hF hFb
  have hNn : 0 ≤ (N : ℝ) ^ (2 * η) * (N : ℝ) := by positivity
  have hpt : ∀ p : ℝ × ℝ, ‖kerN η N p * F p‖ ≤
      CK * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * M * (g p.1 * g p.2) := by
    intro p
    rw [norm_mul]
    calc ‖kerN η N p‖ * ‖F p‖ ≤ ‖kerN η N p‖ * (M * ((1 + |p.1|) * (1 + |p.2|))) :=
          mul_le_mul_of_nonneg_left (hFb p) (norm_nonneg _)
      _ = M * (‖kerN η N p‖ * ((1 + |p.1|) * (1 + |p.2|))) := by ring
      _ ≤ M * (CK * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * (g p.1 * g p.2)) := by
          rw [hga, hga]
          exact mul_le_mul_of_nonneg_left (hK N hN p) hM
      _ = _ := by ring
  have hmaj : Integrable (fun p : ℝ × ℝ =>
      CK * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * M * (g p.1 * g p.2)) := hg2.const_mul _
  have hint : Integrable (fun p : ℝ × ℝ => kerN η N p * F p) :=
    hmaj.mono' ((etm_kerN_continuous η hη N hN).mul hF).aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have h1 := norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall hpt)
  have h2 : ∫ p : ℝ × ℝ, CK * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * M * (g p.1 * g p.2) =
      CK * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * M * ((∫ y, g y) * (∫ y, g y)) := by
    rw [integral_const_mul]
    congr 1
    exact integral_prod_mul g g
  rw [h2] at h1
  refine h1.trans ?_
  nlinarith [mul_nonneg hNn hM]

lemma etm_AB_bound (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 < ε)
    (CZ CX Cc : ℝ) (hCZ : 0 < CZ) (hCX : 0 < CX) (hCc : 0 < Cc)
    (hZ : ∀ q : ℕ, 0 < q → ∀ x y : ℝ, ‖Zmix η q (sg η x) (sg η y)‖ ≤ CZ)
    (hX : ∀ q e : ℕ, 0 < q → (e = 0 ∨ e = 1) → ∀ x : ℝ,
      ‖Xqe q e (sg η x)‖ ≤ CX * (q : ℝ) ^ (-η))
    (hc : ∀ q : ℕ, 0 < q → ∀ w : ℝ, ‖Cq q (zl η w)‖ ≤ Cc * (q : ℝ) ^ ε * (1 + |w|))
    (q : ℕ) [NeZero q] (hq : 0 < q) (p : ℝ × ℝ) :
    ‖etmA η q p‖ ≤ (2 * CZ + 2 * CX ^ 2 * Cc) * (q : ℝ) ^ ε * ((1 + |p.1|) * (1 + |p.2|)) ∧
      ‖etmB η q p‖ ≤ (CX ^ 2 * Cc) * (q : ℝ) ^ ε * ((1 + |p.1|) * (1 + |p.2|)) := by
  obtain ⟨x, y⟩ := p
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
  have hqη : (q : ℝ) ^ (-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hXb : ∀ e : ℕ, (e = 0 ∨ e = 1) → ∀ u : ℝ, ‖Xqe q e (sg η u)‖ ≤ CX := by
    intro e he u
    calc ‖Xqe q e (sg η u)‖ ≤ CX * (q : ℝ) ^ (-η) := hX q e hq he u
      _ ≤ CX * 1 := mul_le_mul_of_nonneg_left hqη hCX.le
      _ = CX := mul_one _
  have hprod : ∀ e : ℕ, (e = 0 ∨ e = 1) →
      ‖Xqe q e (sg η x) * Xqe q e (sg η y)‖ ≤ CX ^ 2 := by
    intro e he
    rw [norm_mul, pow_two]
    exact mul_le_mul (hXb e he x) (hXb e he y) (norm_nonneg _) hCX.le
  have hL : (1 : ℝ) ≤ (1 + |x|) * (1 + |y|) := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hxy : 1 + |x + y| ≤ (1 + |x|) * (1 + |y|) := by
    nlinarith [abs_add_le x y, abs_nonneg x, abs_nonneg y]
  have hCq : ‖Cq q (sg η x + sg η y - 1)‖ ≤ Cc * (q : ℝ) ^ ε * ((1 + |x|) * (1 + |y|)) := by
    rw [etm_sg_add]
    exact (hc q hq (x + y)).trans (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hD := etm_Delta_bound q
  have h0 := hprod 0 (Or.inl rfl)
  have h1 := hprod 1 (Or.inr rfl)
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 + |x|) * (1 + |y|) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ ε := ⟨_, rfl⟩
  rw [← hLdef] at hL hCq
  rw [← hQdef] at hQ hCq
  have hQL : 1 ≤ Q * L := by nlinarith
  have hCX2 : 0 ≤ CX ^ 2 := by positivity
  have hCqn : 0 ≤ Cc * Q * L := by nlinarith [mul_pos hCc (lt_of_lt_of_le zero_lt_one hQL)]
  constructor
  · show ‖Delta q * Zmix η q (sg η x) (sg η y) +
        Delta q / 2 * (Xqe q 0 (sg η x) * Xqe q 0 (sg η y) +
          Xqe q 1 (sg η x) * Xqe q 1 (sg η y)) * Cq q (sg η x + sg η y - 1)‖ ≤
      (2 * CZ + 2 * CX ^ 2 * Cc) * (q : ℝ) ^ ε * ((1 + |x|) * (1 + |y|))
    rw [← hLdef, ← hQdef]
    have t1 : ‖Delta q * Zmix η q (sg η x) (sg η y)‖ ≤ 2 * CZ := by
      rw [norm_mul]
      exact mul_le_mul hD (hZ q hq x y) (norm_nonneg _) (by norm_num)
    have d2 : ‖Delta q / 2‖ ≤ 1 := by
      rw [norm_div, h2n]
      linarith
    have s2 : ‖Xqe q 0 (sg η x) * Xqe q 0 (sg η y) +
        Xqe q 1 (sg η x) * Xqe q 1 (sg η y)‖ ≤ CX ^ 2 + CX ^ 2 :=
      (norm_add_le _ _).trans (add_le_add h0 h1)
    have t2 : ‖Delta q / 2 * (Xqe q 0 (sg η x) * Xqe q 0 (sg η y) +
        Xqe q 1 (sg η x) * Xqe q 1 (sg η y)) * Cq q (sg η x + sg η y - 1)‖ ≤
        1 * (CX ^ 2 + CX ^ 2) * (Cc * Q * L) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul d2 s2 (norm_nonneg _) zero_le_one) hCq (norm_nonneg _)
        (by positivity)
    refine ((norm_add_le _ _).trans (add_le_add t1 t2)).trans ?_
    nlinarith [mul_nonneg hCZ.le (sub_nonneg.mpr hQL)]
  · show ‖1 / 2 * (Xqe q 0 (sg η x) * Xqe q 0 (sg η y) -
        Xqe q 1 (sg η x) * Xqe q 1 (sg η y)) * Cq q (sg η x + sg η y - 1)‖ ≤
      (CX ^ 2 * Cc) * (q : ℝ) ^ ε * ((1 + |x|) * (1 + |y|))
    rw [← hLdef, ← hQdef]
    have d2 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, h2n, norm_one]
    have s2 : ‖Xqe q 0 (sg η x) * Xqe q 0 (sg η y) -
        Xqe q 1 (sg η x) * Xqe q 1 (sg η y)‖ ≤ CX ^ 2 + CX ^ 2 :=
      (norm_sub_le _ _).trans (add_le_add h0 h1)
    have t2 : ‖1 / 2 * (Xqe q 0 (sg η x) * Xqe q 0 (sg η y) -
        Xqe q 1 (sg η x) * Xqe q 1 (sg η y)) * Cq q (sg η x + sg η y - 1)‖ ≤
        1 / 2 * (CX ^ 2 + CX ^ 2) * (Cc * Q * L) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul d2 s2 (norm_nonneg _) (by norm_num)) hCq (norm_nonneg _)
        (by positivity)
    refine t2.trans (le_of_eq ?_)
    ring

/-! ### The `φ*` part: shear and Barnes -/

private lemma etm_alg2 {Nn Nz B D E G1 Gz pi2 : ℂ} (h : G1 ≠ 0) :
    (Nn * Nz) * B * D * E / G1 * (pi2 * (Gz * G1)) = pi2 * (Nn * (Nz * B * D * (Gz * E))) := by
  rw [div_mul_eq_mul_div ((Nn * Nz) * B * D * E) G1 (pi2 * (Gz * G1)), div_eq_iff h]
  ring

lemma etm_Iq_eq (η : ℝ) (q N : ℕ) :
    2 * (Real.pi : ℂ) * Iq η q N =
      ∫ w : ℝ, (N : ℂ) ^ (zl η w) * (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) *
        (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w)) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  unfold Iq
  rw [← mul_assoc, mul_one_div_cancel h2pi, one_mul]

/-- The inner integral after the shear: `barnes_special`. -/
lemma etm_inner (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) (hq : 0 < q) (N : ℕ)
    (hN : 1 ≤ N) (w : ℝ) :
    ∫ x : ℝ, kerN η N (x, w - x) * etmB η q (x, w - x) =
      2 * (Real.pi : ℂ) * ((N : ℂ) * ((N : ℂ) ^ (zl η w) * (q : ℂ) ^ (-(zl η w)) *
        Dq q (zl η w) * (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w)))) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hzre := etm_zl_re η w
  have hΓ : Complex.Gamma (1 - zl η w) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re, hzre]; linarith)
  have hpt : ∀ x : ℝ, kerN η N (x, w - x) * etmB η q (x, w - x) =
      ((N : ℂ) ^ (1 + zl η w) * (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) * Efun (1 + zl η w) /
          Complex.Gamma (1 - zl η w)) *
        (Complex.Gamma (sg η x) * Complex.Gamma (1 - sg η x) *
          (Complex.Gamma (sg η x - zl η w) * Complex.Gamma (1 + zl η w - sg η x))) := by
    intro x
    have hr : (1 + zl η w - sg η x).re = 1 / 2 + η := by
      rw [Complex.sub_re, Complex.add_re, Complex.one_re, hzre, sg_re]
      ring
    show Wker (sg η x) (sg η (w - x)) * (N : ℂ) ^ (sg η x + sg η (w - x)) *
        (1 / 2 * (Xqe q 0 (sg η x) * Xqe q 0 (sg η (w - x)) -
          Xqe q 1 (sg η x) * Xqe q 1 (sg η (w - x))) * Cq q (sg η x + sg η (w - x) - 1)) = _
    rw [etm_sg_sub]
    exact etm_B_pointwise q hq N (sg η x) (zl η w) (by rw [sg_re]; linarith)
      (by rw [sg_re]; linarith) (by rw [hr]; linarith) (by rw [hr]; linarith)
      (by rw [hzre]; linarith) (by rw [hzre]; linarith)
  calc ∫ x : ℝ, kerN η N (x, w - x) * etmB η q (x, w - x)
      = ∫ x : ℝ, ((N : ℂ) ^ (1 + zl η w) * (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) *
            Efun (1 + zl η w) / Complex.Gamma (1 - zl η w)) *
          (Complex.Gamma (sg η x) * Complex.Gamma (1 - sg η x) *
            (Complex.Gamma (sg η x - zl η w) * Complex.Gamma (1 + zl η w - sg η x))) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ((N : ℂ) ^ (1 + zl η w) * (q : ℂ) ^ (-(zl η w)) * Dq q (zl η w) * Efun (1 + zl η w) /
          Complex.Gamma (1 - zl η w)) *
        (2 * (Real.pi : ℂ) * (Complex.Gamma (1 + zl η w) * Complex.Gamma (1 - zl η w))) := by
        rw [integral_const_mul, barnes_special η hη (by linarith) w]
    _ = _ := by
        rw [Complex.cpow_add _ _ hN0, Complex.cpow_one]
        exact etm_alg2 hΓ

/-- The `φ*` part integrates to `(2π)^2 N Iq` exactly. -/
lemma etm_B_integral (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q : ℕ) (hq : 0 < q) (N : ℕ)
    (hN : 1 ≤ N) (hint : Integrable (fun p : ℝ × ℝ => kerN η N p * etmB η q p)) :
    ∫ p : ℝ × ℝ, kerN η N p * etmB η q p =
      2 * (Real.pi : ℂ) * ((N : ℂ) * (2 * (Real.pi : ℂ) * Iq η q N)) := by
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ × ℝ → ℂ, Bf = fun p => kerN η N p * etmB η q p := ⟨_, rfl⟩
  have hBfa : ∀ p, Bf p = kerN η N p * etmB η q p := by
    intro p
    rw [hBf]
  have hintB : Integrable Bf := by
    rw [hBf]
    exact hint
  have hsh : MeasurePreserving (fun z : ℝ × ℝ => (z.1, z.1 + z.2))
      (volume : Measure (ℝ × ℝ)) volume := measurePreserving_prod_add volume volume
  have hemb : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) :=
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  have hcomp : (fun p : ℝ × ℝ => Bf (p.1, p.2 - p.1)) ∘ (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) =
      Bf := by
    funext p
    show Bf (p.1, p.1 + p.2 - p.1) = Bf p
    rw [add_sub_cancel_left]
  have hH : Integrable (fun p : ℝ × ℝ => Bf (p.1, p.2 - p.1)) := by
    rw [← hsh.integrable_comp_emb hemb, hcomp]
    exact hintB
  have e1 : ∫ p : ℝ × ℝ, Bf p = ∫ p : ℝ × ℝ, Bf (p.1, p.2 - p.1) := by
    rw [← hsh.integral_comp hemb (fun p : ℝ × ℝ => Bf (p.1, p.2 - p.1))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show Bf p = Bf (p.1, p.1 + p.2 - p.1)
    rw [add_sub_cancel_left]
  have e2 : ∫ p : ℝ × ℝ, Bf (p.1, p.2 - p.1) = ∫ w : ℝ, ∫ x : ℝ, Bf (x, w - x) :=
    integral_prod_symm _ hH
  have e3 : ∀ w : ℝ, ∫ x : ℝ, Bf (x, w - x) =
      2 * (Real.pi : ℂ) * ((N : ℂ) * ((N : ℂ) ^ (zl η w) * (q : ℂ) ^ (-(zl η w)) *
        Dq q (zl η w) * (Complex.Gamma (1 + zl η w) * Efun (1 + zl η w)))) := by
    intro w
    rw [← etm_inner η hη hη' q hq N hN w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact hBfa _
  have e4 : ∫ p : ℝ × ℝ, kerN η N p * etmB η q p = ∫ p : ℝ × ℝ, Bf p := by
    rw [hBf]
  rw [e4, e1, e2, integral_congr_ae (Filter.Eventually.of_forall e3), integral_const_mul,
    integral_const_mul, etm_Iq_eq]

/-! ### The main-term integral -/

theorem etm_main_integral (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.Integrable
          (fun p : ℝ × ℝ => kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) ∧
        ‖(1 / (2 * (Real.pi : ℂ))) ^ 2 *
              (∫ p : ℝ × ℝ, kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) -
            (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)‖ ≤
          C * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ ε := by
  intro ε hε
  obtain ⟨CI, hCI, hI⟩ := etm_ker_integral η hη hη'
  obtain ⟨CZ, hCZ, hZ⟩ := Zmix_bound η hη hη'
  obtain ⟨CX, hCX, hX⟩ := Xqe_line_bound η hη hη'
  obtain ⟨Cc, hCc, hc⟩ := Cq_line_bound η hη hη' ε hε
  refine ⟨CI * (2 * CZ + 2 * CX ^ 2 * Cc), by positivity, ?_⟩
  intro q _ hq N hN
  have hq0 : 0 < q := by omega
  have hbd := etm_AB_bound η hη ε hε CZ CX Cc hCZ hCX hCc hZ hX hc q hq0
  obtain ⟨hAint, hAbd⟩ := hI N hN (fun p => etmA η q p)
    ((2 * CZ + 2 * CX ^ 2 * Cc) * (q : ℝ) ^ ε) (by positivity)
    (etm_A_continuous η hη hη' q hq0) (fun p => (hbd p).1)
  obtain ⟨hBint, -⟩ := hI N hN (fun p => etmB η q p)
    ((CX ^ 2 * Cc) * (q : ℝ) ^ ε) (by positivity)
    (etm_B_continuous η hη hη' q hq0) (fun p => (hbd p).2)
  have hsplit : (fun p : ℝ × ℝ => kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) =
      fun p => kerN η N p * etmA η q p + ((prim q).card : ℂ) * (kerN η N p * etmB η q p) := by
    funext p
    rw [etm_Mmain_split]
    ring
  have hphi : ((phiStar q : ℕ) : ℂ) = ((prim q).card : ℂ) := by
    rw [etm_phiStar q hq]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have ha2 : (1 / (2 * (Real.pi : ℂ))) ^ 2 * (2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))) = 1 := by
    field_simp
  have hcn : ‖(1 / (2 * (Real.pi : ℂ))) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : 1 / (2 * Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    exact pow_le_one₀ (by positivity) h1
  rw [hsplit]
  refine ⟨hAint.add (hBint.const_mul _), ?_⟩
  rw [integral_add hAint (hBint.const_mul _), integral_const_mul,
    etm_B_integral η hη hη' q hq0 N hN hBint, hphi]
  have hrw : (1 / (2 * (Real.pi : ℂ))) ^ 2 * ((∫ p : ℝ × ℝ, kerN η N p * etmA η q p) +
        ((prim q).card : ℂ) * (2 * (Real.pi : ℂ) * ((N : ℂ) * (2 * (Real.pi : ℂ) * Iq η q N)))) -
        (N : ℂ) * (((prim q).card : ℂ) * Iq η q N) =
      (1 / (2 * (Real.pi : ℂ))) ^ 2 * ∫ p : ℝ × ℝ, kerN η N p * etmA η q p := by
    linear_combination (((prim q).card : ℂ) * (N : ℂ) * Iq η q N) * ha2
  rw [hrw, norm_mul]
  calc ‖(1 / (2 * (Real.pi : ℂ))) ^ 2‖ * ‖∫ p : ℝ × ℝ, kerN η N p * etmA η q p‖
      ≤ 1 * (CI * ((N : ℝ) ^ (2 * η) * (N : ℝ)) * ((2 * CZ + 2 * CX ^ 2 * Cc) * (q : ℝ) ^ ε)) :=
        mul_le_mul hcn hAbd (norm_nonneg _) zero_le_one
    _ = CI * (2 * CZ + 2 * CX ^ 2 * Cc) * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ ε := by ring

end GouB2
