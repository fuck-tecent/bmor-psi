import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart029
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart043

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticTatuzawaMultiplicativeValueTransfer

open Complex Finset

open ArithmeticFunction hiding log

open scoped BigOperators ComplexOrder Real

namespace AnalyticNumberTheory.LargeSieve

noncomputable section

namespace TatuzawaMultiplicativeTransfer

noncomputable def pairCharacter {q₁ q₂ : ℕ}
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂

theorem datum_eq_of_pairCharacter_eq_one
    (x y : PrimitiveQuadraticDatum)
    (hpair : pairCharacter x.character y.character = 1) : x = y := by
  let χx := DirichletCharacter.changeLevel
    (dvd_mul_right x.modulus y.modulus) x.character
  let χy := DirichletCharacter.changeLevel
    (dvd_mul_left y.modulus x.modulus) y.character
  have hχy_sq : χy ^ 2 = 1 := by
    dsimp [χy]
    rw [← map_pow, y.square_eq_one, map_one]
  have hlift : χx = χy := by
    calc
      χx = χx * 1 := by simp
      _ = χx * (χy ^ 2) := by rw [hχy_sq]
      _ = (χx * χy) * χy := by simp [pow_two, mul_assoc]
      _ = 1 * χy := by simpa [χx, χy, pairCharacter] using congrArg (fun χ => χ * χy) hpair
      _ = χy := by simp
  have : NeZero x.modulus := ⟨x.modulus_ne⟩
  have : NeZero y.modulus := ⟨y.modulus_ne⟩
  have hxFactors : x.character.FactorsThrough (Nat.gcd x.modulus y.modulus) :=
    DirichletCharacter.factorsThrough_gcd x.character y.character hlift
  have hyFactors : y.character.FactorsThrough (Nat.gcd x.modulus y.modulus) := by
    rcases hxFactors with ⟨hxgcd, χgcd, hxeq⟩
    let hygcd := Nat.gcd_dvd_right x.modulus y.modulus
    refine ⟨hygcd, χgcd, ?_⟩
    apply DirichletCharacter.changeLevel_injective (dvd_mul_left y.modulus x.modulus)

    change χy = _
    rw [← hlift]
    dsimp only [χx]
    rw [hxeq]
    simp only [← DirichletCharacter.changeLevel_trans]

  have hxy : x.modulus ∣ y.modulus := by
    have hxgcd : x.modulus ∣ Nat.gcd x.modulus y.modulus := by
      have hcdiv :=
        DirichletCharacter.conductor_dvd_of_mem_conductorSet x.character hxFactors
      rw [x.isPrimitive] at hcdiv
      exact hcdiv
    exact hxgcd.trans (Nat.gcd_dvd_right x.modulus y.modulus)
  have hyx : y.modulus ∣ x.modulus := by
    have hygcd : y.modulus ∣ Nat.gcd x.modulus y.modulus := by
      have hcdiv :=
        DirichletCharacter.conductor_dvd_of_mem_conductorSet y.character hyFactors
      rw [y.isPrimitive] at hcdiv
      exact hcdiv
    exact hygcd.trans (Nat.gcd_dvd_left x.modulus y.modulus)
  have hmod : x.modulus = y.modulus := Nat.dvd_antisymm hxy hyx
  cases x with
  | mk q hq χ hprimitive hsquare hne =>
      cases y with
      | mk r hr ψ jprimitive jsquare jne =>
          dsimp at hmod
          subst r
          have hχψ : χ = ψ := by
            apply DirichletCharacter.changeLevel_injective (dvd_mul_right q q)
            simpa [χx, χy] using hlift
          subst ψ
          rfl

theorem pairCharacter_ne_one_of_datum_ne
    (x y : PrimitiveQuadraticDatum) (hxy : x ≠ y) :
    pairCharacter x.character y.character ≠ 1 := by
  intro hprincipal
  exact hxy (datum_eq_of_pairCharacter_eq_one x y hprincipal)

end TatuzawaMultiplicativeTransfer

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLActualCompletedArchimedeanBridge

open Complex

namespace AnalyticNumberTheory.LargeSieve

namespace TatuzawaZeroContribution

noncomputable section

def symmetricCompletedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q : ℂ) ^ (s / 2) * χ.completedLFunction s

lemma differentiable_symmetricCompletedLFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (symmetricCompletedLFunction χ) := by
  apply Differentiable.mul
  · fun_prop (disch := exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · exact DirichletCharacter.differentiable_completedLFunction hχ

lemma gammaFactor_ne_zero_of_pos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 0 < σ) : χ.gammaFactor σ ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [hχ.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simpa using hσ)
  · rw [hχ.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos_of_pos_of_nonneg hσ zero_le_one)

end

end TatuzawaZeroContribution

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4LogInduction

open Complex Finset

open scoped ComplexOrder

namespace DirichletCharacter

theorem FourFactorLogInduction_euler_one_le {q Q : ℕ}
    (χ : DirichletCharacter ℂ q) (hQ : 0 < Q) :
    ‖inductionEulerProduct χ Q 1‖ ≤ 1 + Real.log Q := by
  have h := norm_inductionEulerProduct_le χ Q (1 : ℝ)
  simp only [Complex.ofReal_one, Real.rpow_neg_one] at h
  exact h.trans (prod_one_add_inv_primeFactors_le_one_add_log Q hQ)

theorem FourFactorLogInduction_LFunction_one_le {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ 32 * (1 + Real.log Q) := by
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by
    exact_mod_cast (NeZero.pos Q))
  have h := DirichletLGlobalConductorLogValueBound.norm_LFunction_le_thirtytwo_mul_one_add_log_conductorHeightCutoff
    χ hχ (σ := 1) (t := 0) (by norm_num) (by norm_num) (by
      simp only [DirichletLGlobalConductorLogValueBound.dirichletLConductorHeightCutoff,
        DirichletLGlobalConductorLogValueBound.dirichletLHeightBlock, abs_zero,
        Nat.floor_zero, zero_add, mul_one]
      linarith [one_div_nonneg.mpr hlog])
  simpa [DirichletLGlobalConductorLogValueBound.dirichletLConductorHeightCutoff,
    DirichletLGlobalConductorLogValueBound.dirichletLHeightBlock] using h

theorem FourFactorLogInduction_norm_LFunction_one_eq_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1‖ = (χ.LFunction 1).re := by
  have him := LFunction_apply_one_im_eq_zero_of_sq_eq_one hquad hχ
  have hpos := LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ
  rw [← Complex.re_add_im (χ.LFunction 1), him]
  simp [abs_of_pos hpos]

theorem FourFactorLogInduction_changeLevel_one_le {q Q : ℕ}
    [NeZero q] [NeZero Q] (hq : q ∣ Q)
    (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    ‖(changeLevel hq χ).LFunction 1‖ ≤
      (χ.LFunction 1).re * (1 + Real.log Q) := by
  rw [LFunction_changeLevel hq χ (Or.inl hχ), norm_mul]
  change ‖χ.LFunction 1‖ * ‖inductionEulerProduct χ Q 1‖ ≤ _
  rw [FourFactorLogInduction_norm_LFunction_one_eq_re χ hquad hχ]
  exact mul_le_mul_of_nonneg_left (FourFactorLogInduction_euler_one_le χ (NeZero.pos Q))
    (LFunction_apply_one_re_pos_of_sq_eq_one hquad hχ).le

theorem FourFactorLogInduction_residue_norm_le {q r Q : ℕ}
    [NeZero q] [NeZero r] [NeZero Q] (hq : q ∣ Q) (hr : r ∣ Q)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχquad : χ ^ 2 = 1) (hψquad : ψ ^ 2 = 1)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (hprod : changeLevel hq χ * changeLevel hr ψ ≠ 1) :
    ‖twoCharacterResidue (changeLevel hq χ) (changeLevel hr ψ)‖ ≤
      32 * (1 + Real.log Q)^3 * (χ.LFunction 1).re * (ψ.LFunction 1).re := by
  have hlog : 0 ≤ 1 + Real.log (Q : ℝ) := by
    exact add_nonneg zero_le_one
      (Real.log_nonneg (by exact_mod_cast (NeZero.pos Q)))
  have hχpos := (LFunction_apply_one_re_pos_of_sq_eq_one hχquad hχ).le
  have hψpos := (LFunction_apply_one_re_pos_of_sq_eq_one hψquad hψ).le

  have hlifts := mul_le_mul
    (FourFactorLogInduction_changeLevel_one_le hq χ hχquad hχ)
    (FourFactorLogInduction_changeLevel_one_le hr ψ hψquad hψ)
    (norm_nonneg _) (mul_nonneg hχpos hlog)
  have hlifts_nonneg :=
    mul_nonneg (mul_nonneg hχpos hlog) (mul_nonneg hψpos hlog)
  rw [twoCharacterResidue, norm_mul, norm_mul]
  calc
    _ ≤ ((χ.LFunction 1).re * (1 + Real.log Q)) *
        ((ψ.LFunction 1).re * (1 + Real.log Q)) * (32 * (1 + Real.log Q)) := by
      exact mul_le_mul hlifts (FourFactorLogInduction_LFunction_one_le _ hprod)
        (norm_nonneg _) hlifts_nonneg
    _ = _ := by ring

end DirichletCharacter

namespace AnalyticNumberTheory.LargeSieve

open DirichletCharacter TatuzawaMultiplicativeTransfer

noncomputable def FourFactorLogInduction_residue (x y : PrimitiveQuadraticDatum) : ℂ :=
  letI : NeZero (x.modulus * y.modulus) :=
    ⟨Nat.mul_ne_zero x.modulus_ne y.modulus_ne⟩
  twoCharacterResidue
    (changeLevel (dvd_mul_right x.modulus y.modulus) x.character)
    (changeLevel (dvd_mul_left y.modulus x.modulus) y.character)

theorem FourFactorLogInduction_residue_pos_and_le
    (x y : PrimitiveQuadraticDatum) (hxy : x ≠ y) :
    0 < FourFactorLogInduction_residue x y ∧
    (FourFactorLogInduction_residue x y).re ≤
      32 * (1 + Real.log (x.modulus * y.modulus : ℕ))^3 * x.value * y.value := by
  let : NeZero x.modulus := ⟨x.modulus_ne⟩
  let : NeZero y.modulus := ⟨y.modulus_ne⟩
  let : NeZero (x.modulus * y.modulus) :=
    ⟨Nat.mul_ne_zero x.modulus_ne y.modulus_ne⟩
  let a := changeLevel (dvd_mul_right x.modulus y.modulus) x.character
  let b := changeLevel (dvd_mul_left y.modulus x.modulus) y.character
  have haquad : a ^ 2 = 1 := sq_changeLevel_eq_one _ x.square_eq_one
  have hbquad : b ^ 2 = 1 := sq_changeLevel_eq_one _ y.square_eq_one
  have ha : a ≠ 1 := by
    intro h
    apply x.ne_one
    exact changeLevel_injective (dvd_mul_right x.modulus y.modulus) (by simpa [a] using h)
  have hb : b ≠ 1 := by
    intro h
    apply y.ne_one
    exact changeLevel_injective (dvd_mul_left y.modulus x.modulus) (by simpa [b] using h)
  have hp : a * b ≠ 1 := pairCharacter_ne_one_of_datum_ne x y hxy
  have hab : a ≠ b := by
    intro heq
    apply hp
    rw [heq, ← pow_two, hbquad]
  constructor
  · exact twoCharacterResidue_pos haquad hbquad ha hb hab
  · exact (Complex.re_le_norm _).trans (FourFactorLogInduction_residue_norm_le
      (dvd_mul_right x.modulus y.modulus) (dvd_mul_left y.modulus x.modulus)
      x.character y.character x.square_eq_one y.square_eq_one x.ne_one y.ne_one hp)

theorem FourFactorLogInduction_residue_re_pos_and_le
    (x y : PrimitiveQuadraticDatum) (hxy : x ≠ y) :
    0 < (FourFactorLogInduction_residue x y).re ∧
    (FourFactorLogInduction_residue x y).im = 0 ∧
    (FourFactorLogInduction_residue x y).re ≤
      32 * (1 + Real.log (x.modulus * y.modulus : ℕ))^3 * x.value * y.value := by
  obtain ⟨hp, hu⟩ := FourFactorLogInduction_residue_pos_and_le x y hxy
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hp
  exact ⟨hre, him.symm, hu⟩

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLLocalFiniteDiskExplicitFormula

open Complex Filter Function Metric Set

open scoped Classical Topology

namespace AnalyticNumberTheory.LargeSieve

namespace TatuzawaZeroContribution

noncomputable section

private lemma wu741_logDeriv_sub_pow (ρ s : ℂ) (n : ℕ) (hs : s ≠ ρ) :
    logDeriv ((fun z : ℂ ↦ z - ρ) ^ n) s = (n : ℂ) / (s - ρ) := by
  rw [logDeriv_apply]
  change deriv ((fun z : ℂ ↦ id z - ρ) ^ n) s /
      ((fun z : ℂ ↦ id z - ρ) ^ n) s = _
  rw [(((hasDerivAt_id s).sub_const ρ).pow n).deriv]
  simp only [Pi.pow_apply, id_eq, mul_one]
  by_cases hn : n = 0
  · simp [hn]
  have hsub : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp

private lemma wu741_logDeriv_finite_zeroProduct
    (S : Finset ℂ) (m : ℂ → ℕ) (s : ℂ) (hs : ∀ ρ ∈ S, s ≠ ρ) :
    logDeriv (fun z : ℂ ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ) s =
      ∑ ρ ∈ S, (m ρ : ℂ) / (s - ρ) := by
  have hprod : (fun z : ℂ ↦ ∏ ρ ∈ S, (z - ρ) ^ m ρ) =
      ∏ ρ ∈ S, ((fun z : ℂ ↦ z - ρ) ^ m ρ) := by
    funext z
    simp only [Finset.prod_apply, Pi.pow_apply]
  rw [hprod, logDeriv_prod]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    exact wu741_logDeriv_sub_pow ρ s (m ρ) (hs ρ hρ)
  · intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))
  · intro ρ hρ
    fun_prop

theorem localFiniteDisk_zeroFactorization
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (D : ℂ → ℤ) (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, 0 ≤ D z) ∧
      (S : Set ℂ) = D.support ∧
      (∀ z, z ∈ S ↔ z ∈ ball c R ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (ball c R) ∧
      (∀ z ∈ ball c R, g z ≠ 0) ∧
      (∀ z ∈ ball c R,
        f z = (∏ ρ ∈ S, (z - ρ) ^ (D ρ).toNat) * g z) := by
  let U : Set ℂ := ball c R
  have hfa : AnalyticOnNhd ℂ f U := fun z _ ↦ hf.analyticAt z
  let D₀ := MeromorphicOn.divisor f U
  have hfaClosed : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ ↦ hf.analyticAt z
  have hDfin : D₀.support.Finite :=
    hfaClosed.meromorphicOn.divisor_support_finite_of_subset
      (V := U) (isCompact_closedBall c R) ball_subset_closedBall
  have hDnonneg : ∀ z, 0 ≤ D₀ z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa
  have hfne : f ≠ 0 := by
    intro hzero
    apply hz₀
    rw [hzero]
    rfl

  have hfiniteOrder : ∀ z, analyticOrderAt f z ≠ ⊤ := fun z ↦
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (𝕜 := ℂ) (f := f)
      z (fun w ↦ hf.analyticAt w)).not.mpr hfne
  have horder : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hf.analyticAt u).meromorphicOrderAt_eq, ne_eq, ENat.map_eq_top_iff]
    exact hfiniteOrder u
  obtain ⟨g, hg, hg0, hfg⟩ :=
    hfa.meromorphicOn.extract_zeros_poles horder hDfin
  let P : ℂ → ℂ := ∏ᶠ ρ, (· - ρ) ^ D₀ ρ
  have hPa : AnalyticOnNhd ℂ P U := fun z _ ↦
    Function.FactorizedRational.analyticAt (hDnonneg z)
  have hprodA : AnalyticOnNhd ℂ (P * g) U := hPa.mul hg
  have hcU : c ∈ U := mem_ball_self hR
  have hacc : AccPt c (𝓟 U) := accPt_iff_frequently_nhdsNE.mpr
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds c hR)).frequently
  have hnear : f =ᶠ[𝓝[≠] c] (P * g) :=
    (hfa.meromorphicOn c hcU).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      (hprodA.meromorphicOn c hcU) hcU hacc
        (by simpa only [Pi.smul_apply', smul_eq_mul, P, D₀] using hfg)
  have hpoint : Set.EqOn f (P * g) U :=
    hfa.eqOn_of_preconnected_of_frequently_eq hprodA isPreconnected_ball hcU hnear.frequently
  let S : Finset ℂ := hDfin.toFinset
  have hPprod : P = fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ (D₀ ρ).toNat := by
    dsimp only [P]
    rw [Function.FactorizedRational.finprod_eq_fun hDfin]
    funext z
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · apply Finset.prod_congr rfl
      intro ρ hρ
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnonneg ρ)]
    · intro ρ hρ
      change ρ ∈ hDfin.toFinset
      rw [hDfin.mem_toFinset, Function.mem_support]
      intro hzero
      apply hρ
      simp [hzero]
  refine ⟨D₀, S, g, hDnonneg, ?_, ?_, hg, ?_, ?_⟩
  · simp [S]
  · intro z
    rw [show z ∈ S ↔ D₀ z ≠ 0 by simp [S, Function.mem_support]]
    constructor
    · intro hz
      have hzU := D₀.supportWithinDomain hz
      refine ⟨hzU, ?_⟩
      by_contra hfz
      apply hz
      dsimp only [D₀]
      rw [hfa.meromorphicOn.divisor_apply hzU,
        (hf.analyticAt z).meromorphicOrderAt_eq,
        (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hfz]
      simp
    · rintro ⟨hzU, hfz⟩
      dsimp only [D₀]
      rw [hfa.meromorphicOn.divisor_apply hzU,
        (hf.analyticAt z).meromorphicOrderAt_eq]
      have hne0 := (hf.analyticAt z).analyticOrderAt_ne_zero.mpr hfz
      simp [WithTop.untop₀_eq_zero, ENat.map_eq_top_iff, hne0, hfiniteOrder z]
  · intro z hz
    exact hg0 ⟨z, hz⟩
  · intro z hz
    simpa only [Pi.mul_apply, hPprod] using hpoint hz

theorem localFiniteDisk_explicitFormula
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (D : ℂ → ℤ) (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, 0 ≤ D z) ∧
      (∀ z, z ∈ S ↔ z ∈ ball c R ∧ f z = 0) ∧
      AnalyticOnNhd ℂ g (ball c R) ∧
      (∀ z ∈ ball c R, g z ≠ 0) ∧
      ∀ s ∈ ball c R, f s ≠ 0 →
        logDeriv f s =
          ∑ ρ ∈ S, ((D ρ).toNat : ℂ) / (s - ρ) + logDeriv g s := by
  obtain ⟨D, S, g, hD, hS, hzeros, hg, hg0, hfactor⟩ :=
    localFiniteDisk_zeroFactorization f hf hz₀ c hR
  refine ⟨D, S, g, hD, hzeros, hg, hg0, ?_⟩
  intro s hs hfs
  have hgs := hg0 s hs
  have hPs : (∏ ρ ∈ S, (s - ρ) ^ (D ρ).toNat) ≠ 0 := by
    intro hP
    apply hfs
    rw [hfactor s hs, hP, zero_mul]
  have hsρ : ∀ ρ ∈ S, s ≠ ρ := by
    intro ρ hρ hsr
    apply hfs
    rw [hsr]
    exact (hzeros ρ).mp hρ |>.2
  let Pfun : ℂ → ℂ := fun z ↦ ∏ ρ ∈ S, (z - ρ) ^ (D ρ).toNat
  have hev : f =ᶠ[𝓝 s] (fun z ↦ Pfun z * g z) := by
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz
    exact hfactor z hz

  calc
    logDeriv f s = logDeriv (fun z ↦ Pfun z * g z) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
    _ = logDeriv Pfun s + logDeriv g s :=
      logDeriv_mul (f := Pfun) (g := g) s hPs hgs
        (by dsimp [Pfun]; fun_prop) (hg s hs).differentiableAt
    _ = ∑ ρ ∈ S, ((D ρ).toNat : ℂ) / (s - ρ) + logDeriv g s :=
      congrArg (· + logDeriv g s)
        (wu741_logDeriv_finite_zeroProduct S (fun ρ ↦ (D ρ).toNat) s hsρ)

theorem symmetricCompletedLFunction_localFiniteDisk_explicitFormula
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (D : ℂ → ℤ) (S : Finset ℂ) (g : ℂ → ℂ),
      (∀ z, 0 ≤ D z) ∧
      (∀ z, z ∈ S ↔ z ∈ ball c R ∧ symmetricCompletedLFunction χ z = 0) ∧
      AnalyticOnNhd ℂ g (ball c R) ∧
      (∀ z ∈ ball c R, g z ≠ 0) ∧
      ∀ s ∈ ball c R, symmetricCompletedLFunction χ s ≠ 0 →
        logDeriv (symmetricCompletedLFunction χ) s =
          ∑ ρ ∈ S, ((D ρ).toNat : ℂ) / (s - ρ) + logDeriv g s := by
  have hL : χ.LFunction (2 : ℂ) ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hγ : χ.gammaFactor (2 : ℂ) ≠ 0 := gammaFactor_ne_zero_of_pos χ (by norm_num)
  have hcompleted : χ.completedLFunction (2 : ℂ) ≠ 0 := by
    intro hzero
    apply hL
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 2 (Or.inl (by norm_num))]
    simp [hzero]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow : (q : ℂ) ^ ((2 : ℂ) / 2) ≠ 0 := by
    simp [hq]
  exact localFiniteDisk_explicitFormula (symmetricCompletedLFunction χ)
    (differentiable_symmetricCompletedLFunction hχ) (mul_ne_zero hpow hcompleted) c hR

end

end TatuzawaZeroContribution

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLActualFourFactorLocalZeroRepulsion

open Complex Metric Finset

open ArithmeticFunction hiding log

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve

namespace TatuzawaZeroContribution

noncomputable section

open TatuzawaMultiplicativeTransfer

structure CharacterLocalDiskData {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : ℂ) (R : ℝ) where
  D : ℂ → ℤ
  S : Finset ℂ
  g : ℂ → ℂ
  D_nonneg : ∀ z, 0 ≤ D z
  mem_iff : ∀ z, z ∈ S ↔ z ∈ ball c R ∧ symmetricCompletedLFunction χ z = 0
  g_analytic : AnalyticOnNhd ℂ g (ball c R)
  g_ne_zero : ∀ z ∈ ball c R, g z ≠ 0
  formula : ∀ s ∈ ball c R, symmetricCompletedLFunction χ s ≠ 0 →
    logDeriv (symmetricCompletedLFunction χ) s =
      ∑ ρ ∈ S, ((D ρ).toNat : ℂ) / (s - ρ) + logDeriv g s

theorem CharacterLocalDiskData.exists {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    Nonempty (CharacterLocalDiskData χ c R) := by
  obtain ⟨D, S, g, hD, hS, hg, hg0, hformula⟩ :=
    symmetricCompletedLFunction_localFiniteDisk_explicitFormula χ hχ c hR
  exact ⟨⟨D, S, g, hD, hS, hg, hg0, hformula⟩⟩

end

end TatuzawaZeroContribution

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4SiegelDichotomy

noncomputable section

open Set Complex

namespace AnalyticNumberTheory.LargeSieve

theorem fourFactor_siegel_noZero_or_witness (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ 48*δ ≤ η ∧
      ((∃ ξ : PrimitiveQuadraticDatum, ∃ β : ℝ,
          β ∈ Ioo (1-δ) 1 ∧
          (let : NeZero ξ.modulus := ⟨ξ.modulus_ne⟩
           ξ.character.LFunction (β : ℂ) = 0)) ∨
       (∃ c : ℝ, 0 < c ∧
         ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
           χ.IsPrimitive → χ^2 = 1 → χ ≠ 1 →
           c*(q:ℝ)^(-η) ≤ (χ.LFunction 1).re)) := by
  classical
  obtain ⟨ε₀, hε₀, _hε₀4, hsmall⟩ :=
    Bombieri1965Theorem4.exists_uniform_small_value_real_zero_neighborhood

  let δ := min ε₀ (min (1/8) (η/48))
  have hδ : 0 < δ := lt_min hε₀ (lt_min (by norm_num) (by positivity))
  have hδε : δ ≤ ε₀ := min_le_left _ _
  have hδ8 : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : 48*δ ≤ η := by
    have hδ48 : δ ≤ η/48 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hδ48]
  refine ⟨δ, hδ, hδ8, hδη, ?_⟩
  by_cases hwitness : ∃ ξ : PrimitiveQuadraticDatum, ∃ β : ℝ,
      β ∈ Ioo (1-δ) 1 ∧
      (let : NeZero ξ.modulus := ⟨ξ.modulus_ne⟩
       ξ.character.LFunction (β : ℂ) = 0)
  · exact Or.inl hwitness
  · apply Or.inr

    let c := δ / (4*(648:ℝ)^(4*δ))
    have hc : 0 < c := by dsimp [c]; positivity
    refine ⟨c, hc, ?_⟩
    intro q _ χ hprim hquad hχ
    have hq0 : (0:ℝ) < q := by exact_mod_cast (NeZero.pos q)
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have hthreshold : δ/(4*(648*(q:ℝ))^(4*δ)) < (χ.LFunction 1).re := by
      by_contra hn
      obtain ⟨β, hβ, hz⟩ := hsmall δ hδ hδε q χ hprim hχ hquad (le_of_not_gt hn)
      exact hwitness ⟨⟨q, NeZero.ne q, χ, hprim, hquad, hχ⟩, β, hβ, hz⟩
    calc
      c*(q:ℝ)^(-η) ≤ c*(q:ℝ)^(-(4*δ)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hδ, hδη])
      _ = δ/(4*(648*(q:ℝ))^(4*δ)) := by
        dsimp [c]
        rw [Real.rpow_neg hq0.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 648) hq0.le]
        ring
      _ ≤ (χ.LFunction 1).re := hthreshold.le

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Siegel.Bombieri1965Theorem4RawSiegel

noncomputable section

open Set Complex DirichletCharacter

namespace AnalyticNumberTheory.LargeSieve

open TatuzawaMultiplicativeTransfer

theorem fourFactor_fixed_zero_residue_lower
    (x y : PrimitiveQuadraticDatum) (hxy : x ≠ y)
    {β : ℝ} (hβ : 7/8 ≤ β) (hβ1 : β < 1)
    (hz : let : NeZero x.modulus := ⟨x.modulus_ne⟩
      x.character.LFunction (β : ℂ) = 0) :
    (1-β) / (2 * ((5000 * ((x.modulus*y.modulus : ℕ) : ℝ)^3)^8)^(1-β)) ≤
      (FourFactorLogInduction_residue x y).re := by
  let : NeZero x.modulus := ⟨x.modulus_ne⟩
  let : NeZero y.modulus := ⟨y.modulus_ne⟩
  let : NeZero (x.modulus*y.modulus) := ⟨Nat.mul_ne_zero x.modulus_ne y.modulus_ne⟩
  let a := changeLevel (dvd_mul_right x.modulus y.modulus) x.character
  let b := changeLevel (dvd_mul_left y.modulus x.modulus) y.character
  have haquad : a^2 = 1 := sq_changeLevel_eq_one _ x.square_eq_one
  have hbquad : b^2 = 1 := sq_changeLevel_eq_one _ y.square_eq_one
  have ha : a ≠ 1 := by
    intro h
    apply x.ne_one
    exact changeLevel_injective (dvd_mul_right x.modulus y.modulus) (by simpa [a] using h)
  have hb : b ≠ 1 := by
    intro h
    apply y.ne_one
    exact changeLevel_injective (dvd_mul_left y.modulus x.modulus) (by simpa [b] using h)
  have hp : a*b ≠ 1 := pairCharacter_ne_one_of_datum_ne x y hxy
  have hab : a ≠ b := by
    intro heq
    apply hp
    rw [heq, ← pow_two, hbquad]
  have hza : a.LFunction (β : ℂ) = 0 :=
    (LFunction_changeLevel_real_eq_zero_iff _ _ (by linarith) (Or.inl x.ne_one)).mpr hz
  exact Bombieri1965Theorem4.twoCharacterResidue_re_lower_bound_of_real_zero
    a b ha hb haquad hbquad hab hβ hβ1 (Or.inl hza)

theorem fourFactor_log_cube_absorption {Q η : ℝ} (hQ : 1 ≤ Q) (hη : 0 < η) :
    (1 + Real.log Q)^3 ≤ (1 + 6/η)^3 * Q^(η/2) := by
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have he : 0 < η/6 := by positivity
  have hpow : 1 ≤ Q^(η/6) := Real.one_le_rpow hQ he.le
  have hl := Real.log_le_rpow_div hQ0.le he
  have hlin : 1 + Real.log Q ≤ (1+6/η)*Q^(η/6) := calc
    _ ≤ Q^(η/6) + Q^(η/6)/(η/6) := add_le_add hpow hl
    _ = _ := by ring
  have hlog : 0 ≤ 1+Real.log Q := by linarith [Real.log_nonneg hQ]
  calc
    _ ≤ ((1+6/η)*Q^(η/6))^3 := pow_le_pow_left₀ hlog hlin _
    _ = (1+6/η)^3 * Q^(η/2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hQ0.le]
      congr 1
      congr 1
      ring

theorem fourFactor_denominator_bound {Q η d : ℝ}
    (hQ : 1 ≤ Q) (hη : 0 < η) (hdη : 24*d ≤ η/2) :
    ((5000*Q^3)^8)^d * (1+Real.log Q)^3 ≤
      (5000:ℝ)^(8*d) * (1+6/η)^3 * Q^η := by
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hid : ((5000*Q^3)^8)^d = (5000:ℝ)^(8*d)*Q^(24*d) := by
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 5000*Q^3),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5000) (by positivity),
      ← Real.rpow_natCast_mul hQ0.le]
    congr 1
    congr 1
    ring
  rw [hid]
  calc
    _ ≤ ((5000:ℝ)^(8*d)*Q^(24*d)) * ((1+6/η)^3 * Q^(η/2)) :=
      mul_le_mul_of_nonneg_left (fourFactor_log_cube_absorption hQ hη) (by positivity)
    _ = ((5000:ℝ)^(8*d)*(1+6/η)^3) * Q^(24*d+η/2) := by
      rw [Real.rpow_add hQ0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) (by positivity)

theorem fourFactor_fixed_zero_value_lower
    (x y : PrimitiveQuadraticDatum) (hxy : x ≠ y)
    {β η : ℝ} (hβ : 7/8 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hdη : 24*(1-β) ≤ η/2)
    (hz : let : NeZero x.modulus := ⟨x.modulus_ne⟩
      x.character.LFunction (β : ℂ) = 0) :
    ((1-β) / (64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value)) *
      ((x.modulus*y.modulus : ℕ) : ℝ)^(-η) ≤ y.value := by
  let Q : ℝ := (x.modulus*y.modulus : ℕ)
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    exact_mod_cast Nat.mul_pos x.modulus_pos y.modulus_pos
  have hQ0 : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hd : 0 < 1-β := sub_pos.mpr hβ1
  have hx := x.value_pos
  have hy := y.value_pos
  have hl := fourFactor_fixed_zero_residue_lower x y hxy hβ hβ1 hz
  have hu := (FourFactorLogInduction_residue_re_pos_and_le x y hxy).2.2
  have hlog : 0 < 1+Real.log Q := by linarith [Real.log_nonneg hQ]
  have hp : 0 < ((5000*Q^3)^8)^(1-β) := by positivity
  have hraw : 1-β ≤ 64 * (((5000*Q^3)^8)^(1-β) * (1+Real.log Q)^3) * x.value*y.value := by
    have hh := (div_le_iff₀ (show 0 < 2*((5000*Q^3)^8)^(1-β) by positivity)).mp (hl.trans hu)
    dsimp [Q] at hh ⊢
    nlinarith only [hh]
  have hden := fourFactor_denominator_bound hQ hη hdη
  have hraw' : 1-β ≤ (64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value) * Q^η * y.value := by
    calc
      _ ≤ _ := hraw
      _ ≤ 64 * ((5000:ℝ)^(8*(1-β))*(1+6/η)^3*Q^η)*x.value*y.value := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden (by norm_num)) hx.le) hy.le
      _ = _ := by ring
  have hK : 0 < 64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value := by positivity
  have hout : (1-β) / ((64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value) * Q^η) ≤ y.value :=
    (div_le_iff₀ (mul_pos hK (Real.rpow_pos_of_pos hQ0 η))).mpr (by simpa only [mul_comm] using hraw')
  change (1-β)/(64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value) * Q^(-η) ≤ y.value
  rw [Real.rpow_neg hQ0.le]
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hout

theorem fourFactor_raw_lower_of_fixed_zero
    (x : PrimitiveQuadraticDatum) {β η : ℝ}
    (hβ : 7/8 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hdη : 24*(1-β) ≤ η/2)
    (hz : let : NeZero x.modulus := ⟨x.modulus_ne⟩
      x.character.LFunction (β : ℂ) = 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ^2 = 1 → χ ≠ 1 →
        c*(q:ℝ)^(-η) ≤ (χ.LFunction 1).re := by
  apply exists_quadratic_LFunction_one_lower_of_eventual η hη
  let c := ((1-β)/(64*(5000:ℝ)^(8*(1-β))*(1+6/η)^3*x.value)) *
    (x.modulus:ℝ)^(-η)
  have hx := x.value_pos
  have hxm : (0:ℝ) < x.modulus := by exact_mod_cast x.modulus_pos
  have hd : 0 < 1-β := sub_pos.mpr hβ1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨x.modulus+1, c, hc, ?_⟩
  intro q _ χ hq hprim hquad hχ
  let y : PrimitiveQuadraticDatum := ⟨q, NeZero.ne q, χ, hprim, hquad, hχ⟩
  have hxy : x ≠ y := by
    intro h
    have hm : x.modulus = q := congrArg PrimitiveQuadraticDatum.modulus h
    omega
  have hv := fourFactor_fixed_zero_value_lower x y hxy hβ hβ1 hη hdη hz
  change c*(q:ℝ)^(-η) ≤ y.value
  convert hv using 1
  dsimp [c, y]
  rw [Nat.cast_mul, Real.mul_rpow (by positivity : (0:ℝ) ≤ x.modulus)
    (by positivity : (0:ℝ) ≤ q)]
  ring

theorem fourFactor_rawLandauSiegelLowerBound : RawLandauSiegelLowerBound := by
  intro η hη
  obtain ⟨δ, _hδ, hδ8, hδη, hw | hn⟩ := fourFactor_siegel_noZero_or_witness η hη
  · obtain ⟨x, β, hβ, hz⟩ := hw
    exact fourFactor_raw_lower_of_fixed_zero x (by linarith [hβ.1]) hβ.2 hη
      (by linarith [hβ.1]) hz
  · exact hn

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.FourFactorUnconditionalEndpoints

noncomputable section

namespace AnalyticNumberTheory.LargeSieve

theorem fourFactor_nonprincipalPrimitivePsiSiegelWalfiszSource :
    NonprincipalPrimitivePsiSiegelWalfiszSource :=
  nonprincipalPrimitivePsiSiegelWalfiszSource_of_rawLandauSiegelLowerBound
    fourFactor_rawLandauSiegelLowerBound
    standardBVCanonicalSmoothing_contDiff standardBVCanonicalSmoothing_nonneg
    standardBVCanonicalSmoothing_support standardBVCanonicalSmoothing_mass_one

theorem fourFactor_standardBombieriVinogradov :
    MathlibNt.SieveTheory.BombieriVinogradov.StandardBombieriVinogradov :=
  standardBombieriVinogradov_of_nonprincipalPrimitivePsi
    fourFactor_nonprincipalPrimitivePsiSiegelWalfiszSource

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowPrimePrefix

namespace AnalyticNumberTheory.LargeSieve.PanLow

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

open MathlibNt.SieveTheory.LiuWeight

noncomputable section

def primePrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ n ∈ range (y + 1), if n.Prime then χ (n : ZMod q) else 0

theorem complex_abel (c : ℕ → ℂ) (w : ℕ → ℝ) (y : ℕ) :
    (∑ n ∈ range (y + 1), (w n : ℂ) * c n) =
      (w y : ℂ) * (∑ n ∈ range (y + 1), c n) +
        ∑ n ∈ range y, ((w n - w (n + 1) : ℝ) : ℂ) *
          (∑ k ∈ range (n + 1), c k) := by
  induction y with
  | zero => simp
  | succ y ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    rw [ih]
    push_cast
    ring

theorem norm_abel_le (c : ℕ → ℂ) (y : ℕ) (M : ℝ)
    (h : ∀ n ≤ y, ‖∑ k ∈ range (n + 1), c k‖ ≤ M) :
    ‖∑ n ∈ range (y + 1), (reciprocalLogWeight n : ℂ) * c n‖ ≤
      discreteAbelAmplifier y * M := by
  rw [complex_abel]
  calc
    _ ≤ ‖(reciprocalLogWeight y : ℂ) * (∑ n ∈ range (y + 1), c n)‖ +
        ∑ n ∈ range y, ‖((reciprocalLogWeight n - reciprocalLogWeight (n + 1) : ℝ) : ℂ) *
          (∑ k ∈ range (n + 1), c k)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ |reciprocalLogWeight y| * M +
        ∑ n ∈ range y, |reciprocalLogWeight n - reciprocalLogWeight (n + 1)| * M := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (h y le_rfl) (abs_nonneg _))
        (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
          (h n (Nat.le_of_lt (mem_range.mp hn))) (abs_nonneg _))
    _ = discreteAbelAmplifier y * M := by
      simp only [discreteAbelAmplifier, add_mul, sum_mul]

private theorem wu750_weight_lambda (n : ℕ) :
    reciprocalLogWeight n * ArithmeticFunction.vonMangoldt n =
      ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
  by_cases hn : 2 ≤ n
  · simp [reciprocalLogWeight, hn, div_eq_mul_inv, mul_comm]
  · have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [reciprocalLogWeight]

theorem primePrefix_eq_abel_sub_correction {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    primePrefix χ y =
      (∑ n ∈ range (y + 1), (reciprocalLogWeight n : ℂ) *
        (lambdaNatCoeff n * χ (n : ZMod q))) -
      ∑ n ∈ range (y + 1),
        ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
          χ (n : ZMod q) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have hw : (reciprocalLogWeight n : ℂ) * lambdaNatCoeff n =
      ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) := by
    unfold lambdaNatCoeff
    exact_mod_cast wu750_weight_lambda n
  rw [← mul_assoc, hw]
  by_cases hp : n.Prime
  · have hl : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, hl]
  · simp [hp]

theorem norm_correction_le {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) :
    ‖∑ n ∈ range (y + 1),
        ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
          χ (n : ZMod q)‖ ≤ globalPrimePowerCorrection y := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hnon : 0 ≤ (if n.Prime then 0 else
      ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) := by
    split_ifs <;> positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
  exact (mul_le_mul_of_nonneg_left (χ.norm_le_one _) hnon).trans_eq (mul_one _)

theorem lambda_le_primitive {N y q : ℕ} (hy : y ≤ N) (χ : PrimitiveCharacter q) :
    ‖lambdaCharacterPrefix y q χ.1‖ ≤ primitivePrefixAmplitude vonMangoldtIntegerCoeff N q χ := by
  have hs := norm_lambdaCharacterPrefix_sq_le_characterPrefixMaxSquare N y q hy χ.1
  have he : characterPrefixMaxSquare χ.1 vonMangoldtIntegerCoeff 0 N =
      primitiveCharacterPrefixMaxSquare vonMangoldtIntegerCoeff 0 N q χ := rfl
  rw [he, ← primitivePrefixAmplitude_sq] at hs
  nlinarith [primitivePrefixAmplitude_nonneg vonMangoldtIntegerCoeff N q χ,
    norm_nonneg (lambdaCharacterPrefix y q χ.1)]

theorem primePrefix_le_psi_add_correction {N y q : ℕ}
    (hy : y ≤ N) (χ : PrimitiveCharacter q) :
    ‖primePrefix χ.1 y‖ ≤
      (2 * (Real.log 2)⁻¹) * primitivePrefixAmplitude vonMangoldtIntegerCoeff N q χ +
        globalPrimePowerCorrection y := by
  rw [primePrefix_eq_abel_sub_correction]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_correction_le χ.1 y))
  refine (norm_abel_le (fun n => lambdaNatCoeff n * χ.1 (n : ZMod q)) y _
    (fun n hn => lambda_le_primitive (hn.trans hy) χ)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (primitivePrefixAmplitude_nonneg _ _ _ _)
  exact (show discreteAbelAmplifier y ≤ discreteAbelAmplifierPrefixMax y from
    Finset.le_max' _ _ (mem_image.mpr ⟨y, mem_range.mpr (Nat.lt_succ_self y), rfl⟩)).trans
      (discreteAbelAmplifierPrefixMax_le_two_inv_log_two y)

theorem eventually_sqrt_le_log_budget (D : ℕ) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ D := by
  have h := (isLittleO_log_rpow_rpow_atTop (D : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  have hn := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [hn, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog : Real.log (N : ℝ) ^ D ≤ Real.sqrt (N : ℝ) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl.le D), abs_of_nonneg (Real.sqrt_nonneg _),
      one_mul] using hN
  apply (le_div_iff₀ (pow_pos hl D)).2
  exact (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

theorem primePrefix_siegelWalfisz (C D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ N →
      ∀ q ∈ Icc 2 (logConductorThreshold N C), ∀ χ : PrimitiveCharacter q,
        χ.1 ≠ 1 → ∀ y ≤ N,
          ‖primePrefix χ.1 y‖ ≤ K * (N : ℝ) / Real.log (N : ℝ) ^ D := by
  obtain ⟨K, hK, hSW⟩ := fourFactor_nonprincipalPrimitivePsiSiegelWalfiszSource C D
  obtain ⟨J, hJ, hPP⟩ := exists_globalPrimePowerCorrection_le_sqrt
  let B : ℝ := 2 * (Real.log 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B * K + J, by positivity, ?_⟩
  filter_upwards [hSW, eventually_sqrt_le_log_budget D] with N hSWN hpay
  intro hN q hq χ hχ y hy
  have hPPN : globalPrimePowerCorrection y ≤ J * ((N : ℝ) / Real.log (N : ℝ) ^ D) :=
    (hPP y).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (by exact_mod_cast hy)).trans hpay) hJ)
  calc
    ‖primePrefix χ.1 y‖ ≤ B * primitivePrefixAmplitude vonMangoldtIntegerCoeff N q χ +
        globalPrimePowerCorrection y := primePrefix_le_psi_add_correction hy χ
    _ ≤ B * (K * (N : ℝ) / Real.log (N : ℝ) ^ D) +
        J * ((N : ℝ) / Real.log (N : ℝ) ^ D) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hSWN hN q hq χ hχ) hB.le) hPPN
    _ = (B * K + J) * (N : ℝ) / Real.log (N : ℝ) ^ D := by ring

end

end AnalyticNumberTheory.LargeSieve.PanLow

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrincipalPNT

namespace AnalyticNumberTheory.LargeSieve.PanPrincipal

open Classical Finset Filter

open MathlibNt.SieveTheory.BombieriVinogradov MathlibNt.SieveTheory.LiuWeight

open scoped BigOperators Topology

noncomputable section

def primeCount (t : ℕ) : ℝ :=
  ∑ p ∈ range (t + 1), if p.Prime then (1 : ℝ) else 0

theorem primeCount_sub_li_eq_standard (t : ℕ) :
    primeCount t - liuLogarithmicIntegral (2 / Real.log 2) t =
      standardPrimeAPError t 1 0 := by
  simp [primeCount, standardPrimeAPError, primesInAP, trueLogarithmicIntegral,
    Nat.ModEq, Finset.sum_boole]
  congr 1
  apply Finset.filter_congr
  intro p _hp
  simp only [Nat.mod_one, and_true]

theorem eventually_log_rpow_le_rpow (b d : ℝ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ b ≤ (N : ℝ) ^ d := by
  have h := (isLittleO_log_rpow_rpow_atTop b hd).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _), one_mul] using hN

theorem eventually_one_le_panModulusCutoff (b : ℝ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ panModulusCutoff N b := by
  filter_upwards [eventually_log_rpow_le_rpow b (1 / 2) (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N h hN
  apply Nat.le_floor
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  simpa only [Nat.cast_one] using (one_le_div (Real.rpow_pos_of_pos hlog b)).mpr h

theorem abs_li_sub_le_short (κ : ℝ) {x y : ℝ}
    (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ x + 1) :
    |liuLogarithmicIntegral κ y - liuLogarithmicIntegral κ x| ≤ 1 / Real.log 2 := by
  have hi := liuLogarithmicIntegrand_intervalIntegrable_of_two_le hx hxy
  have he := intervalIntegral.integral_add_adjacent_intervals
    (liuLogarithmicIntegrand_intervalIntegrable hx) hi
  have hn : 0 ≤ ∫ t in x..y, 1 / Real.log t := by
    apply intervalIntegral.integral_nonneg hxy
    intro t ht
    exact liuLogarithmicIntegrand_nonneg (hx.trans ht.1)
  have hb : (∫ t in x..y, 1 / Real.log t) ≤ (y - x) * (1 / Real.log 2) := by
    calc
      _ ≤ ∫ _t in x..y, 1 / Real.log 2 := by
        apply intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const
        intro t ht
        apply one_div_le_one_div_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        exact Real.log_le_log (by norm_num) (hx.trans ht.1)
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hid : liuLogarithmicIntegral κ y - liuLogarithmicIntegral κ x =
      ∫ t in x..y, 1 / Real.log t := by
    unfold liuLogarithmicIntegral
    linarith
  rw [hid, abs_of_nonneg hn]
  refine hb.trans ?_
  exact (mul_le_mul_of_nonneg_right (by linarith : y - x ≤ 1)
    (by positivity)).trans_eq (one_mul _)

end

end AnalyticNumberTheory.LargeSieve.PanPrincipal

end

section

-- Source: MathlibNt.Wu2004MeanValue.RealEndpoints

namespace Wu2004MeanValue

open Finset

open scoped BigOperators

open AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.LiuWeight

noncomputable section

def wuLi (t : ℝ) : ℝ := liuLogarithmicIntegral 0 t

def scaledPrimeSet (y : ℝ) (d b m : ℕ) : Finset ℕ :=
  (range (⌊y / m⌋₊ + 1)).filter
    (fun p => p.Prime ∧ m * p ≡ b [MOD d])

def scaledPrimeCount (y : ℝ) (d b m : ℕ) : ℕ :=
  (scaledPrimeSet y d b m).card

def ebar (y : ℝ) (d b m : ℕ) : ℝ :=
  (scaledPrimeCount y d b m : ℝ) - wuLi (y / m) / Nat.totient d

theorem mem_scaledPrimeSet {y : ℝ} {d b m p : ℕ}
    (hy : 0 ≤ y) (hm : 0 < m) :
    p ∈ scaledPrimeSet y d b m ↔
      p.Prime ∧ (m : ℝ) * p ≤ y ∧ m * p ≡ b [MOD d] := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [scaledPrimeSet, mem_filter, mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (div_nonneg hy hmR.le)]
  rw [le_div_iff₀ hmR]
  simp only [mul_comm (p : ℝ) (m : ℝ)]
  tauto

theorem wuLi_sub_frozen (t : ℝ) :
    wuLi t = liuLogarithmicIntegral (2 / Real.log 2) t - 2 / Real.log 2 := by
  simp [wuLi, liuLogarithmicIntegral]

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowCarrierCorrection

namespace AnalyticNumberTheory.LargeSieve.PanLow

open Classical Finset Filter

open scoped BigOperators Topology

noncomputable section

def nonprincipalPrimitiveCharacters (q : ℕ) : Finset (PrimitiveCharacter q) :=
  univ.filter (fun χ => χ.1 ≠ 1)

@[simp] theorem nonprincipalPrimitiveCharacters_one : nonprincipalPrimitiveCharacters 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro χ hχ
  have he : χ.1 = 1 := by
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    subst x
    simp
  simp only [nonprincipalPrimitiveCharacters, Finset.mem_filter] at hχ
  exact hχ.2 he

theorem nonprincipalPrimitiveCharacters_eq_univ {q : ℕ} (hq : 2 ≤ q) :
    nonprincipalPrimitiveCharacters q = univ := by
  ext χ
  simp only [nonprincipalPrimitiveCharacters, mem_filter, mem_univ, true_and]
  exact iff_true_intro (primitiveCharacter_ne_one_of_two_le hq χ)

def coprimePrimePrefix {q : ℕ} (χ : DirichletCharacter ℂ q) (y m : ℕ) : ℂ :=
  ∑ n ∈ range (y + 1), if n.Prime ∧ n.Coprime m then χ (n : ZMod q) else 0

theorem primePrefix_sub_coprimePrimePrefix {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) :
    primePrefix χ y - coprimePrimePrefix χ y m =
      ∑ n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m),
        χ (n : ZMod q) := by
  simp only [primePrefix, coprimePrimePrefix, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · rw [ite_eq_left hp]
    by_cases hc : n.Coprime m
    · rw [ite_eq_left ⟨hp, hc⟩, ite_eq_right (by tauto : ¬ (n.Prime ∧ ¬ n.Coprime m))]
      exact sub_self _
    · rw [ite_eq_right (by tauto : ¬ (n.Prime ∧ n.Coprime m)), ite_eq_left ⟨hp, hc⟩, sub_zero]
  · rw [ite_eq_right hp, ite_eq_right (by tauto : ¬ (n.Prime ∧ n.Coprime m)),
      ite_eq_right (by tauto : ¬ (n.Prime ∧ ¬ n.Coprime m)), sub_self]

theorem norm_primePrefix_sub_coprimePrimePrefix_le {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) (hm : 0 < m) :
    ‖primePrefix χ y - coprimePrimePrefix χ y m‖ ≤ (m.primeFactors.card : ℝ) := by
  rw [primePrefix_sub_coprimePrimePrefix]
  calc
    _ ≤ ∑ n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m),
        ‖χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m), (1 : ℝ) :=
      sum_le_sum fun n _ => χ.norm_le_one _
    _ ≤ (m.primeFactors.card : ℝ) := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_le_card (show
        (range (y + 1)).filter (fun n => n.Prime ∧ ¬ n.Coprime m) ⊆ m.primeFactors from by
          intro n hn
          rcases (mem_filter.mp hn).2 with ⟨hp, hc⟩
          exact Nat.mem_primeFactors.mpr ⟨hp, not_not.mp
            (by simpa only [hp.coprime_iff_not_dvd] using hc), hm.ne'⟩)

theorem coprimePrimePrefix_eq_Icc {q : ℕ}
    (χ : DirichletCharacter ℂ q) (y m : ℕ) :
    coprimePrimePrefix χ y m =
      ∑ n ∈ Icc 1 y, (if n.Prime ∧ n.Coprime m then (1 : ℂ) else 0) *
        χ (n : ZMod q) := by
  have hr : range (y + 1) = insert 0 (Icc 1 y) := by
    exact (Nat.range_succ_eq_Icc_zero y).trans
      (by simpa using (insert_Icc_add_one_left_eq_Icc (Nat.zero_le y)).symm)
  unfold coprimePrimePrefix
  rw [hr, sum_insert (by simp)]
  simp only [Nat.not_prime_zero, false_and, ite_false, zero_add]
  apply sum_congr rfl
  intro n _
  split_ifs <;> simp

end

end AnalyticNumberTheory.LargeSieve.PanLow

end

section

-- Source: MathlibNt.Wu2004MeanValue.PrincipalMaximal

namespace Wu2004MeanValue

open Finset Filter

open scoped BigOperators Topology

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.BombieriVinogradov

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanPrincipal

noncomputable section

def realPrimeCount (t : ℝ) : ℝ := primeCount ⌊t⌋₊

def principalError (t : ℝ) : ℝ := realPrimeCount t - wuLi t

theorem realPrimeCount_eq_scaled (t : ℝ) :
    realPrimeCount t = (scaledPrimeCount t 1 0 1 : ℝ) := by
  simp only [realPrimeCount, primeCount, scaledPrimeCount, scaledPrimeSet, Nat.cast_one,
    div_one, Nat.ModEq, Nat.mod_one, and_true]
  rw [Finset.sum_boole]

theorem principalError_le_prefix (N : ℕ) (t : ℝ)
    (ht : 2 ≤ t) (htN : t ≤ N) :
    |principalError t| ≤ standardPrimeAPPrefixMaxError N 1 + 3 / Real.log 2 := by
  have ht0 : 0 ≤ t := by linarith
  have hfloor2 : (2 : ℝ) ≤ ⌊t⌋₊ := by
    exact_mod_cast (Nat.le_floor ht : 2 ≤ ⌊t⌋₊)
  have hfloorN : ⌊t⌋₊ ≤ N := by
    exact_mod_cast (Nat.floor_le ht0).trans htN
  have hprefix :
      |primeCount ⌊t⌋₊ - liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊| ≤
        standardPrimeAPPrefixMaxError N 1 := by
    rw [primeCount_sub_li_eq_standard, ← standardPrimeAPMaxError_one]
    unfold standardPrimeAPPrefixMaxError
    apply Finset.le_max'
    exact mem_image.mpr ⟨⌊t⌋₊, mem_range.mpr (by omega), rfl⟩
  have hshort := abs_li_sub_le_short (2 / Real.log 2) hfloor2
    (Nat.floor_le ht0) (Nat.lt_floor_add_one t).le
  have heq : principalError t =
      (primeCount ⌊t⌋₊ - liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊) +
        (liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊ -
          liuLogarithmicIntegral (2 / Real.log 2) t) + 2 / Real.log 2 := by
    rw [principalError, realPrimeCount, wuLi_sub_frozen]
    ring
  rw [heq]
  have htri := abs_add_le
    (primeCount ⌊t⌋₊ - liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊)
    (liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊ -
      liuLogarithmicIntegral (2 / Real.log 2) t)
  have htri' := abs_add_le
    ((primeCount ⌊t⌋₊ - liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊) +
      (liuLogarithmicIntegral (2 / Real.log 2) ⌊t⌋₊ -
        liuLogarithmicIntegral (2 / Real.log 2) t)) (2 / Real.log 2)
  rw [abs_sub_comm] at hshort
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.log 2)] at htri'
  linarith [show 3 / Real.log 2 = 1 / Real.log 2 + 2 / Real.log 2 by ring]

theorem principal_real_prefix_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ t : ℝ, 2 ≤ t → t ≤ N →
        |principalError t| ≤ C * N / Real.log N ^ A := by
  obtain ⟨B, _hB, C, hC, hBV⟩ := fourFactor_standardBombieriVinogradov A hA
  refine ⟨C + 3 / Real.log 2, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hBV, eventually_one_le_panModulusCutoff B,
    eventually_log_rpow_le_rpow A 1 (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with N hN hcut hpay hN2
  intro t ht htN
  rw [Real.rpow_one] at hpay
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hsingle : standardPrimeAPPrefixMaxError N 1 ≤
      C * N / Real.log N ^ A := by
    calc
      _ ≤ ∑ q ∈ Icc 1 (panModulusCutoff N B), standardPrimeAPPrefixMaxError N q :=
        single_le_sum (fun q _ => standardPrimeAPPrefixMaxError_nonneg N q)
          (mem_Icc.mpr ⟨le_rfl, hcut⟩)
      _ ≤ _ := hN hN2
  have hpay' : 3 / Real.log 2 ≤
      (3 / Real.log 2) * N / Real.log N ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
    exact mul_le_mul_of_nonneg_left hpay (by positivity)
  calc
    _ ≤ standardPrimeAPPrefixMaxError N 1 + 3 / Real.log 2 :=
      principalError_le_prefix N t ht htN
    _ ≤ C * N / Real.log N ^ A +
        (3 / Real.log 2) * N / Real.log N ^ A := add_le_add hsingle hpay'
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.EndpointConsumers

namespace Wu2004MeanValue

open Classical Finset

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open scoped BigOperators

noncomputable section

def realMovingAmplitude {q : ℕ} (A D : ℕ → ℂ) (r : ℕ → ℝ) (L U : ℕ)
    (χ : PrimitiveCharacter q) : ℂ :=
  ∑ a ∈ Ioc L U, A a * χ.1 (a : ZMod q) *
    ∑ p ∈ Icc 1 ⌊r a⌋₊, D p * χ.1 (p : ZMod q)

theorem realMovingAmplitude_eq_natural {q : ℕ} (A D : ℕ → ℂ) (r : ℕ → ℝ)
    (L U : ℕ) (χ : PrimitiveCharacter q) :
    realMovingAmplitude A D r L U χ =
      movingAmplitude A D (fun a => a * ⌊r a⌋₊) L U χ := by
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (Nat.zero_le L).trans_lt (mem_Ioc.mp ha).1
  simp only [Nat.mul_div_cancel_left _ ha0]

theorem naturalProfile_le {x a : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (har : (a : ℝ) * r ≤ x) :
    a * ⌊r⌋₊ ≤ x := by
  have h := (mul_le_mul_of_nonneg_left (Nat.floor_le hr)
    (Nat.cast_nonneg a)).trans har
  exact_mod_cast h

def realMovingHighSource (f : ℕ → ℂ) (r : ℕ → ℝ) (h x L U : ℕ) (B : ℝ) : ℝ :=
  ∑ q ∈ Ioc ⌊lowConductor x B⌋₊ ⌊upperConductor x B⌋₊,
    (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
      ‖realMovingAmplitude (panSourceG f h) (panSourceD h) r L U χ‖

theorem chosen_high_source_real_moving_profile_log_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (h L U : ℕ) (f : ℕ → ℂ) (r : ℕ → ℝ),
      (∀ a ∈ Ioc L U, 0 ≤ r a ∧ (a : ℝ) * r a ≤ x) →
      U ≤ x → (U : ℝ) ≤ (x : ℝ) ^ (1 - ε) →
      Real.log x ^ (2 * B) ≤ L → (∀ n, ‖f n‖ ≤ 1) →
      realMovingHighSource f r h x L U B ≤
        C * (x : ℝ) * Real.log x ^ (6 - B) +
          6984 * (Real.log x) ^ 2 / (x : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := chosen_high_source_common_moving_profile_log_saving
  refine ⟨C, hC, ?_⟩
  intro B ε hB hε
  obtain ⟨X₀, hX⟩ := hbound B ε hB hε
  refine ⟨X₀, ?_⟩
  intro x hx h L U f r hr hUx hUpow hL hf
  have hmain := hX x hx h L U f (fun a => a * ⌊r a⌋₊)
    (fun a ha => naturalProfile_le (hr a ha).1 (hr a ha).2) hUx hUpow hL hf
  simpa only [realMovingHighSource, realMovingAmplitude_eq_natural,
    movingHighSource] using hmain

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.LowPrefix

namespace Wu2004MeanValue

open Filter Finset

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanLow

open scoped Topology

noncomputable section

theorem low_primePrefix_max (b s : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∃ M : ℕ, ∀ N ≥ M,
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log (N : ℝ) ^ b →
      ∀ χ : PrimitiveCharacter q, ∀ y ≤ N,
        ‖primePrefix χ.1 y‖ ≤ J * (N : ℝ) / Real.log (N : ℝ) ^ s := by
  obtain ⟨J, hJ, hSW⟩ := primePrefix_siegelWalfisz ⌈b⌉₊ ⌈s⌉₊
  refine ⟨J, hJ, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  apply eventually_atTop.mp
  filter_upwards [hSW, hlog, eventually_ge_atTop (2 : ℕ)] with N hS hL hN
  intro q hq hqb χ y hy
  have hq' : q ∈ Icc 2 (logConductorThreshold N ⌈b⌉₊) := by
    refine mem_Icc.mpr ⟨hq, Nat.le_floor ?_⟩
    exact hqb.trans (by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil b))
  refine (hS hN q hq' χ (primitiveCharacter_ne_one_of_two_le hq χ) y hy).trans ?_
  apply div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) s)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil s)

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedLowPrefix

namespace Wu2004MeanValue

open Filter Finset

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanLow

open scoped Topology

noncomputable section

theorem balanced_low_primePrefix_nat_div_max (b s eta : ℝ)
    (hb : 0 ≤ b) (hs : 0 < s) (heta : 0 < eta) :
    ∃ J : ℝ, 0 < J ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ (N : ℝ) ^ (1 - eta) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log (N : ℝ) ^ b →
      ∀ χ : PrimitiveCharacter q, ∀ y ≤ N / a,
        ‖primePrefix χ.1 y‖ ≤
          (J * (N : ℝ) / Real.log (N : ℝ) ^ s) / (a : ℝ) := by
  obtain ⟨J, hJ, M, hSW⟩ := low_primePrefix_max (b + 1) s
  have hp := ((tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (M : ℝ))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((eta⁻¹ : ℝ) ^ b / eta))
  refine ⟨2 * J / eta ^ s, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hp, hl, eventually_ge_atTop (3 : ℕ)] with N hP hL hN
  dsimp only [Function.comp_apply] at hP hL
  intro a ha haN q hq hqb χ y hy
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by positivity
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hLN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hroot : (N : ℝ) ^ eta ≤ (N : ℝ) / a := by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ ≤ (N : ℝ) ^ eta * (N : ℝ) ^ (1 - eta) :=
        mul_le_mul_of_nonneg_left haN (by positivity)
      _ = N := by rw [← Real.rpow_add hN0]; simp
  let T : ℕ := ⌈(N : ℝ) / a⌉₊
  have hTlow : (N : ℝ) / a ≤ (T : ℝ) := Nat.le_ceil _
  have hTroot := hroot.trans hTlow
  have hM : M ≤ T := by exact_mod_cast hP.trans hTroot
  have hlogs : eta * Real.log (N : ℝ) ≤ Real.log (T : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN0 eta) hTroot
    rwa [Real.log_rpow hN0] at h
  have hLT : 0 < Real.log (T : ℝ) := (mul_pos heta hLN).trans_le hlogs
  have hlogs' : Real.log (N : ℝ) ≤ eta⁻¹ * Real.log (T : ℝ) := by
    have := (le_div_iff₀ heta).mpr (by simpa only [mul_comm] using hlogs)
    simpa only [div_eq_mul_inv, mul_comm] using this
  have hpay : (eta⁻¹ : ℝ) ^ b ≤ Real.log (T : ℝ) := by
    have := (div_le_iff₀ heta).mp hL
    nlinarith
  have hconductor : Real.log (N : ℝ) ^ b ≤ Real.log (T : ℝ) ^ (b + 1) := by
    calc
      _ ≤ (eta⁻¹ * Real.log (T : ℝ)) ^ b :=
        Real.rpow_le_rpow hLN.le hlogs' hb
      _ = (eta⁻¹ : ℝ) ^ b * Real.log (T : ℝ) ^ b :=
        Real.mul_rpow (by positivity) hLT.le
      _ ≤ Real.log (T : ℝ) * Real.log (T : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hpay (by positivity)
      _ = _ := by rw [Real.rpow_add hLT, Real.rpow_one]; ring
  have hyT : y ≤ T := by
    have hdiv : (N / a : ℕ) ≤ (N : ℝ) / a := by
      apply (le_div_iff₀ ha0).mpr
      exact_mod_cast Nat.div_mul_le_self N a
    exact_mod_cast (by exact_mod_cast hy : (y : ℝ) ≤ (N / a : ℕ)).trans
      (hdiv.trans hTlow)
  have hS := hSW T hM q hq (hqb.trans hconductor) χ y hyT
  have hquot1 : 1 ≤ (N : ℝ) / a :=
    (Real.one_le_rpow hN1 heta.le).trans hroot
  have hTupper : (T : ℝ) * a ≤ 2 * N := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ) / a by positivity)
    change (T : ℝ) < (N : ℝ) / a + 1 at h
    apply (le_div_iff₀ ha0).mp
    calc
      _ ≤ 2 * ((N : ℝ) / a) := by linarith
      _ = _ := by ring
  have hsaving : eta ^ s * Real.log (N : ℝ) ^ s ≤ Real.log (T : ℝ) ^ s := by
    rw [← Real.mul_rpow heta.le hLN.le]
    exact Real.rpow_le_rpow (by positivity) hlogs hs.le
  refine hS.trans ?_
  apply (le_div_iff₀ ha0).mpr
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hLN s)).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hLT s)).mpr
  have hscale := mul_le_mul_of_nonneg_left hsaving
    (show 0 ≤ 2 * J * (N : ℝ) by positivity)
  have hsize := mul_le_mul_of_nonneg_left hTupper
    (show 0 ≤ J * (eta ^ s * Real.log (N : ℝ) ^ s) by positivity)
  rw [show 2 * J / eta ^ s * (N : ℝ) * Real.log (T : ℝ) ^ s =
    (2 * J * N * Real.log (T : ℝ) ^ s) / eta ^ s by ring]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos heta s)).mpr
  nlinarith

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowMass

namespace AnalyticNumberTheory.LargeSieve.PanLow

open Classical Finset Filter

open scoped BigOperators Topology

noncomputable section

theorem low_harmonic_le {N A₁ A₂ : ℕ} (hA : A₂ ≤ N) :
    (∑ a ∈ Ioc A₁ A₂, (a : ℝ)⁻¹) ≤ 1 + Real.log N := by
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (a : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        rcases mem_Ioc.mp ha with ⟨ha, hb⟩
        exact mem_Icc.mpr ⟨by omega, hb.trans hA⟩
      · intros; positivity
    _ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log N

end

end AnalyticNumberTheory.LargeSieve.PanLow

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingLowPayment

namespace AnalyticNumberTheory.LargeSieve.PanLow

open Classical Finset Filter

open scoped BigOperators Topology

noncomputable section

theorem primeFactors_card_le_log_of_le {m : ℕ} {X : ℝ}
    (hm : 0 < m) (hmX : (m : ℝ) ≤ X) :
    (m.primeFactors.card : ℝ) ≤ (Real.log 2)⁻¹ * Real.log X := by
  calc
    _ ≤ (Nat.log2 m : ℝ) := by exact_mod_cast card_primeFactors_le_log2 hm
    _ ≤ Real.log (m : ℝ) / Real.log 2 := Real.log2_le_logb m
    _ ≤ Real.log X / Real.log 2 := by
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hm) hmX)
        (Real.log_nonneg (by norm_num))
    _ = _ := by ring

end

end AnalyticNumberTheory.LargeSieve.PanLow

end

section

-- Source: MathlibNt.Wu2004MeanValue.LowSource

namespace Wu2004MeanValue

open Classical Finset

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanLow

open scoped BigOperators

noncomputable section

def lowMovingSource (f : ℕ → ℂ)
    (t : (q : ℕ) → PrimitiveCharacter q → ℕ → ℕ) (S : Finset ℕ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖∑ a ∈ S, f a * χ.1 (a : ZMod q) * coprimePrimePrefix χ.1 (t q χ a) h‖

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.LowRealEndpoints

namespace Wu2004MeanValue

open Classical Finset

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanLow

open scoped BigOperators

noncomputable section

def lowPrimeSet (r : ℝ) (h : ℕ) : Finset ℕ :=
  (range (⌊r⌋₊ + 1)).filter (fun p => p.Prime ∧ p.Coprime h)

def lowRealMovingSource (f : ℕ → ℂ)
    (r : (q : ℕ) → PrimitiveCharacter q → ℕ → ℝ) (S : Finset ℕ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖∑ a ∈ S, f a * χ.1 (a : ZMod q) *
      ∑ p ∈ lowPrimeSet (r q χ a) h, χ.1 (p : ZMod q)‖

theorem lowRealMovingSource_eq_natural (f : ℕ → ℂ)
    (r : (q : ℕ) → PrimitiveCharacter q → ℕ → ℝ) (S : Finset ℕ) (h Q : ℕ) :
    lowRealMovingSource f r S h Q =
      lowMovingSource f (fun q χ a => ⌊r q χ a⌋₊) S h Q := by
  simp only [lowRealMovingSource, lowMovingSource, lowPrimeSet,
    sum_filter, coprimePrimePrefix]

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedLowSource

namespace Wu2004MeanValue

open Classical Finset Filter

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.PanLow

open scoped BigOperators Topology

noncomputable section

theorem balanced_lowMovingSource_le_budget
    (f : ℕ → ℂ) (t : (q : ℕ) → PrimitiveCharacter q → ℕ → ℕ)
    (S : Finset ℕ) (N U h Q : ℕ) (J s F : ℝ)
    (hN : 3 ≤ N) (hU : U ≤ N) (hS : S ⊆ Icc 1 U)
    (hh : 0 < h) (hJ : 0 ≤ J) (hF : 0 ≤ F)
    (hf : ∀ a ∈ S, ‖f a‖ ≤ F)
    (hp : ∀ a ∈ S, ∀ q ∈ Icc 2 Q, ∀ χ : PrimitiveCharacter q,
      ‖primePrefix χ.1 (t q χ a)‖ ≤ (J * N / Real.log N ^ s) / a) :
    lowMovingSource f t S h Q ≤
      F * ((Q : ℝ) * ((J * N / Real.log N ^ s) * (1 + Real.log N) +
        (U : ℝ) * (h.primeFactors.card : ℝ))) := by
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let B : ℝ := J * N / Real.log N ^ s
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M : ℝ := F * (B * (1 + Real.log N) + (U : ℝ) * h.primeFactors.card)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcard : (S.card : ℝ) ≤ U := by
    exact_mod_cast ((card_le_card hS).trans (by simp : (Icc 1 U).card ≤ U))
  have hharm : (∑ a ∈ S, (a : ℝ)⁻¹) ≤ 1 + Real.log N := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 U, (a : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨ha1, haU⟩ := mem_Icc.mp (hS ha)
          exact mem_Ioc.mpr ⟨by omega, haU⟩
        · intros; positivity
      _ ≤ _ := low_harmonic_le hU
  have hamp : ∀ q ∈ Icc 2 Q, ∀ χ : PrimitiveCharacter q,
      ‖∑ a ∈ S, f a * χ.1 (a : ZMod q) *
        coprimePrimePrefix χ.1 (t q χ a) h‖ ≤ M := by
    intro q hq χ
    calc
      _ ≤ ∑ a ∈ S, ‖f a * χ.1 (a : ZMod q) *
          coprimePrimePrefix χ.1 (t q χ a) h‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S, F * (B / a + (h.primeFactors.card : ℝ)) := by
        apply sum_le_sum
        intro a ha
        have hc : ‖f a * χ.1 (a : ZMod q)‖ ≤ F := by
          rw [norm_mul]
          exact (mul_le_mul (hf a ha) (χ.1.norm_le_one _)
            (norm_nonneg _) hF).trans_eq (mul_one _)
        have hd : ‖coprimePrimePrefix χ.1 (t q χ a) h‖ ≤
            B / a + (h.primeFactors.card : ℝ) := by
          have ht := norm_sub_le (primePrefix χ.1 (t q χ a))
            (primePrefix χ.1 (t q χ a) - coprimePrimePrefix χ.1 (t q χ a) h)
          rw [sub_sub_cancel] at ht
          exact ht.trans (add_le_add (hp a ha q hq χ)
            (norm_primePrefix_sub_coprimePrimePrefix_le χ.1 (t q χ a) h hh))
        rw [norm_mul]
        exact mul_le_mul hc hd (norm_nonneg _) hF
      _ = F * (B * (∑ a ∈ S, (a : ℝ)⁻¹) +
          (S.card : ℝ) * (h.primeFactors.card : ℝ)) := by
        rw [← mul_sum, sum_add_distrib]
        simp only [div_eq_mul_inv, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ M := by
        apply mul_le_mul_of_nonneg_left _ hF
        exact add_le_add (mul_le_mul_of_nonneg_left hharm hB)
          (mul_le_mul_of_nonneg_right hcard (by positivity))
  calc
    lowMovingSource f t S h Q ≤ ∑ _q ∈ Icc 2 Q, M := by
      apply sum_le_sum
      intro q hq
      have hqpos : 0 < q := by have := (mem_Icc.mp hq).1; omega
      have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hqpos
      have hc : (Fintype.card (PrimitiveCharacter q) : ℝ) ≤ q.totient := by
        exact_mod_cast card_primitiveCharacter_le_totient q hqpos
      calc
        _ ≤ (q.totient : ℝ)⁻¹ * ∑ _χ : PrimitiveCharacter q, M :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hamp q hq χ) (by positivity)
        _ = (q.totient : ℝ)⁻¹ * ((Fintype.card (PrimitiveCharacter q) : ℝ) * M) := by simp
        _ ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hM) (by positivity)
        _ = M := by field_simp
    _ ≤ (Q : ℝ) * M := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast (show (Icc 2 Q).card ≤ Q by simp)
    _ = _ := by dsimp [M, B]; ring

theorem balanced_low_source_nat_moving (A b eta F : ℝ)
    (hA : 0 < A) (hb : 0 ≤ b) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (h U Q : ℕ) (S : Finset ℕ) (f : ℕ → ℂ)
        (t : (q : ℕ) → PrimitiveCharacter q → ℕ → ℕ),
      1 ≤ h → h ≤ N →
      (U : ℝ) ≤ (N : ℝ) ^ (1 - eta) → S ⊆ Icc 1 U →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ b →
      (∀ a ∈ S, ‖f a‖ ≤ F) →
      (∀ q ∈ Icc 2 Q, ∀ χ : PrimitiveCharacter q, ∀ a ∈ S, t q χ a ≤ N / a) →
      lowMovingSource f t S h Q ≤ C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨J, hJ, Nsw, hsw⟩ :=
    balanced_low_primePrefix_nat_div_max b (A + b + 1) eta hb (by linarith) heta
  have hlim := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop (A + b + 1) heta).bound
      (show (0 : ℝ) < 1 by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  refine ⟨(F + 1) * (2 * J + (Real.log 2)⁻¹), by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlim, hlog, eventually_ge_atTop (max 3 Nsw)] with N hlim hlog hN
  dsimp only [Function.comp_apply] at hlog
  intro h U Q S f t hh hhN hU hS hQ hf ht
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hNsw : Nsw ≤ N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by positivity
  have hlog0 : 0 < Real.log (N : ℝ) := by linarith
  have hUN : U ≤ N := by
    have hr : (N : ℝ) ^ (1 - eta) ≤ (N : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : 1 - eta ≤ 1)
    exact_mod_cast hU.trans hr
  have hp := balanced_lowMovingSource_le_budget f t S N U h Q J (A + b + 1) F
    hN3 hUN hS hh hJ.le hF hf (by
      intro a ha q hq χ
      obtain ⟨ha1, haU⟩ := mem_Icc.mp (hS ha)
      obtain ⟨hq2, hqQ⟩ := mem_Icc.mp hq
      exact hsw N hNsw a ha1 ((by exact_mod_cast haU : (a : ℝ) ≤ U).trans hU)
        q hq2 ((by exact_mod_cast hqQ : (q : ℝ) ≤ Q).trans hQ)
        χ (t q χ a) (ht q hq χ a ha))
  have hpay : Real.log (N : ℝ) ^ (A + b + 1) ≤ (N : ℝ) ^ eta := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0.le _),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _), one_mul] using hlim
  have hmain :
      Real.log (N : ℝ) ^ b *
        ((J * N / Real.log (N : ℝ) ^ (A + b + 1)) * (1 + Real.log N)) ≤
      2 * J * N / Real.log (N : ℝ) ^ A := by
    calc
      _ ≤ Real.log (N : ℝ) ^ b *
          ((J * N / Real.log (N : ℝ) ^ (A + b + 1)) * (2 * Real.log N)) := by
        gcongr; linarith
      _ = _ := by
        rw [show A + b + 1 = A + (b + 1) by ring,
          Real.rpow_add hlog0, Real.rpow_add hlog0, Real.rpow_one]
        field_simp
  have hdel :
      Real.log (N : ℝ) ^ b * ((U : ℝ) * h.primeFactors.card) ≤
      (Real.log 2)⁻¹ * N / Real.log (N : ℝ) ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog0 A)).mpr
    calc
      _ ≤ Real.log (N : ℝ) ^ b *
          ((N : ℝ) ^ (1 - eta) * ((Real.log 2)⁻¹ * Real.log N)) *
          Real.log (N : ℝ) ^ A := by
        gcongr
        exact primeFactors_card_le_log_of_le hh (by exact_mod_cast hhN)
      _ = (Real.log 2)⁻¹ * (N : ℝ) ^ (1 - eta) *
          Real.log (N : ℝ) ^ (A + b + 1) := by
        rw [show A + b + 1 = A + (b + 1) by ring,
          Real.rpow_add hlog0, Real.rpow_add hlog0, Real.rpow_one]
        ring
      _ ≤ (Real.log 2)⁻¹ * (N : ℝ) ^ (1 - eta) * (N : ℝ) ^ eta := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hN0]; simp
  calc
    _ ≤ F * ((Q : ℝ) * ((J * N / Real.log (N : ℝ) ^ (A + b + 1)) *
        (1 + Real.log N) + (U : ℝ) * h.primeFactors.card)) := hp
    _ ≤ F * (Real.log (N : ℝ) ^ b * ((J * N / Real.log (N : ℝ) ^ (A + b + 1)) *
        (1 + Real.log N) + (U : ℝ) * h.primeFactors.card)) := by gcongr
    _ ≤ F * (2 * J * N / Real.log (N : ℝ) ^ A +
        (Real.log 2)⁻¹ * N / Real.log (N : ℝ) ^ A) := by
      rw [mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hmain hdel) hF
    _ ≤ (F + 1) * (2 * J * N / Real.log (N : ℝ) ^ A +
        (Real.log 2)⁻¹ * N / Real.log (N : ℝ) ^ A) := by gcongr; linarith
    _ = _ := by ring

theorem balanced_low_source_real_moving (A b eta F : ℝ)
    (hA : 0 < A) (hb : 0 ≤ b) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (h Q : ℕ) (S : Finset ℕ) (f : ℕ → ℂ)
        (r : (q : ℕ) → PrimitiveCharacter q → ℕ → ℝ),
      1 ≤ h → h ≤ N →
      (∀ a ∈ S, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - eta)) →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ b →
      (∀ a ∈ S, ‖f a‖ ≤ F) →
      (∀ q ∈ Icc 2 Q, ∀ χ : PrimitiveCharacter q, ∀ a ∈ S,
        0 ≤ r q χ a ∧ (a : ℝ) * r q χ a ≤ N) →
      lowRealMovingSource f r S h Q ≤ C * N / Real.log (N : ℝ) ^ A := by
  obtain ⟨C, hC, N₀, hbound⟩ := balanced_low_source_nat_moving A b eta F hA hb heta hF
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN h Q S f r hh hhN hS hQ hf hr
  rw [lowRealMovingSource_eq_natural]
  apply hbound N hN h ⌊(N : ℝ) ^ (1 - eta)⌋₊ Q S f
    (fun q χ a => ⌊r q χ a⌋₊) hh hhN
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    (fun a ha => mem_Icc.mpr ⟨(hS a ha).1, Nat.le_floor (hS a ha).2⟩) hQ hf
  intro q hq χ a ha
  apply (Nat.le_div_iff_mul_le (hS a ha).1).mpr
  have hp := (mul_le_mul_of_nonneg_left (Nat.floor_le (hr q hq χ a ha).1)
    (Nat.cast_nonneg a)).trans (hr q hq χ a ha).2
  have hp' : a * ⌊r q χ a⌋₊ ≤ N := by exact_mod_cast hp
  simpa only [Nat.mul_comm] using hp'

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimitiveCharacterTransfer

noncomputable section

open scoped BigOperators

open Classical Finset

open AnalyticNumberTheory.LargeSieve

namespace MathlibNt.SieveTheory.LiuWeight

theorem liuPan_screened_character_eq_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (if n.Coprime q then χ (n : ZMod q) else 0) =
      if n.Coprime (q / χ.conductor) then
        χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  have hs : (if n.Coprime q then χ (n : ZMod q) else 0) =
      χ (n : ZMod q) := by
    by_cases h : n.Coprime q
    · simp [h]
    · simp [h, χ.map_nonunit ((ZMod.isUnit_iff_coprime n q).not.mpr h)]
  rw [hs, dirichletCharacter_eq_primitive_mul_coprimeIndicator]
  split_ifs <;> simp

theorem liuPan_coprimePrimePrefix_eq_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (y : ℕ) :
    PanLow.coprimePrimePrefix χ y q =
      PanLow.coprimePrimePrefix χ.primitiveCharacter y (q / χ.conductor) := by
  unfold PanLow.coprimePrimePrefix
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · simpa only [hp, true_and] using liuPan_screened_character_eq_primitive χ n
  · simp [hp]

end MathlibNt.SieveTheory.LiuWeight

end

end

section

-- Source: MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrincipalRemainder

namespace AnalyticNumberTheory.LargeSieve.PanPrincipal

open Classical Finset Filter

open MathlibNt.SieveTheory.LiuWeight

open scoped BigOperators Topology

noncomputable section

def coprimePrimeCount (t q : ℕ) : ℝ :=
  ∑ p ∈ range (t + 1), if p.Prime ∧ p.Coprime q then (1 : ℝ) else 0

theorem abs_primeCount_sub_coprimePrimeCount_le (t q : ℕ) (hq : 0 < q) :
    |primeCount t - coprimePrimeCount t q| ≤ (q.primeFactors.card : ℝ) := by
  have h := PanLow.norm_primePrefix_sub_coprimePrimePrefix_le
    (1 : DirichletCharacter ℂ 1) t q hq
  have hev (p : ℕ) : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    have hx : (p : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hx]
    simp
  have hid : ((primeCount t - coprimePrimeCount t q : ℝ) : ℂ) =
      PanLow.primePrefix (1 : DirichletCharacter ℂ 1) t -
        PanLow.coprimePrimePrefix (1 : DirichletCharacter ℂ 1) t q := by
    unfold primeCount coprimePrimeCount PanLow.primePrefix PanLow.coprimePrimePrefix
    push_cast
    simp only [hev, apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [← hid, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end

end AnalyticNumberTheory.LargeSieve.PanPrincipal

end

section

-- Source: MathlibNt.Wu2004MeanValue.PrincipalWeighted

namespace Wu2004MeanValue

open Classical Finset Filter

open scoped BigOperators Topology ArithmeticFunction

open AnalyticNumberTheory.Sieve AnalyticNumberTheory.LargeSieve

noncomputable section

def coprimePrincipalSum (S : Finset ℕ) (f r : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ S, f m * (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - wuLi (r m))

theorem coprimePrincipalSum_sub_core_le (S : Finset ℕ) (f r : ℕ → ℝ)
    (d : ℕ) (F : ℝ) (hd : 0 < d) (hF : 0 ≤ F)
    (hf : ∀ m ∈ S, |f m| ≤ F) :
    |coprimePrincipalSum S f r d - ∑ m ∈ S, f m * principalError (r m)| ≤
      F * S.card * d.primeFactors.card := by
  have heq : coprimePrincipalSum S f r d -
      ∑ m ∈ S, f m * principalError (r m) =
      ∑ m ∈ S, f m *
        (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - PanPrincipal.primeCount ⌊r m⌋₊) := by
    simp only [coprimePrincipalSum, principalError, realPrimeCount, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    ring
  rw [heq]
  calc
    _ ≤ ∑ m ∈ S, |f m *
        (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d - PanPrincipal.primeCount ⌊r m⌋₊)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ S, F * (d.primeFactors.card : ℝ) := by
      apply sum_le_sum
      intro m hm
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hf m hm)
        (PanPrincipal.abs_primeCount_sub_coprimePrimeCount_le _ d hd)
        (abs_nonneg _) hF
    _ = _ := by simp; ring

def wuModulusWeight (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2 * (3 : ℝ) ^ d.primeFactors.card

theorem wuModulusWeight_nonneg (d : ℕ) : 0 ≤ wuModulusWeight d := by
  unfold wuModulusWeight
  positivity

theorem wu_reciprocal_totient_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ x →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d / Nat.totient d) ≤
        C * Real.log x ^ (6 : ℝ) := by
  obtain ⟨J, hJ, hsum⟩ := panMainTotientWeightedSum_le_polylog
  refine ⟨J * (2 : ℝ) ^ (6 : ℝ), by positivity, ?_⟩
  intro x hx Q hQ
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogs : Real.log (Q + 2 : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ Real.log (x * x) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
  calc
    _ ≤ panMainTotientWeightedSum Q := by
      change (∑ d ∈ Icc 1 Q, wuModulusWeight d / Nat.totient d) ≤
        ∑ d ∈ range (Q + 1), wuModulusWeight d / Nat.totient d
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
      · intro d _ _
        exact div_nonneg (wuModulusWeight_nonneg d) (by positivity)
    _ ≤ J * Real.log (Q + 2) ^ (6 : ℝ) := hsum Q
    _ ≤ J * (2 * Real.log x) ^ (6 : ℝ) := by
      gcongr
      exact Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) Q; linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hlog0.le]; ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedPrincipal

namespace Wu2004MeanValue

open Classical Finset Filter

open scoped BigOperators Topology

open AnalyticNumberTheory.LargeSieve

noncomputable section

theorem balanced_principal_moving_term_bound (A eta : ℝ)
    (hA : 0 < A) (heta : 0 < eta) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ x ^ (1 - eta) →
      ∀ r : ℝ, 2 ≤ r → r ≤ x / m →
      |principalError r| ≤ (C * x / Real.log x ^ A) / m := by
  obtain ⟨K, hK, N₀, hbound⟩ := principal_real_prefix_bound A hA
  refine ⟨2 * K / eta ^ A, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [(tendsto_rpow_atTop heta).eventually
    (eventually_ge_atTop (N₀ : ℝ)), eventually_ge_atTop (Real.exp 1)]
    with x hpower hxexp
  intro m hm hmx r hr hrx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxexp
  have hx0 : 0 < x := by
    have := Real.exp_pos (1 : ℝ)
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hroot : x ^ eta ≤ x / m := by
    apply (le_div_iff₀ hm0).mpr
    calc
      _ ≤ x ^ eta * x ^ (1 - eta) :=
        mul_le_mul_of_nonneg_left hmx (Real.rpow_nonneg hx0.le _)
      _ = x := by rw [← Real.rpow_add hx0]; simp
  let T : ℕ := ⌈x / m⌉₊
  have hTlower : x / m ≤ (T : ℝ) := Nat.le_ceil _
  have hTroot : x ^ eta ≤ (T : ℝ) := hroot.trans hTlower
  have hTlarge : N₀ ≤ T := by exact_mod_cast hpower.trans hTroot
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog0 : 0 < Real.log x := by linarith
  have hlogs : eta * Real.log x ≤ Real.log (T : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 eta) hTroot
    rwa [Real.log_rpow hx0] at h
  have hTlog : 0 < Real.log (T : ℝ) := (mul_pos heta hlog0).trans_le hlogs
  have hquot1 : 1 ≤ x / (m : ℝ) :=
    (Real.one_le_rpow hx1 heta.le).trans hroot
  have hTupper : (T : ℝ) ≤ 2 * x / m := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ x / (m : ℝ) by positivity)
    change (T : ℝ) < x / (m : ℝ) + 1 at h
    calc
      _ ≤ 2 * (x / m) := by linarith
      _ = _ := by ring
  have hsaving : eta ^ A * Real.log x ^ A ≤ Real.log (T : ℝ) ^ A := by
    rw [← Real.mul_rpow heta.le hlog0.le]
    exact Real.rpow_le_rpow (by positivity) hlogs hA.le
  have hmul : (T : ℝ) * m ≤ 2 * x := (le_div_iff₀ hm0).mp hTupper
  refine (hbound T hTlarge r hr (hrx.trans hTlower)).trans ?_
  apply (le_div_iff₀ hm0).mpr
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog0 A)).mpr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hTlog A)).mpr
  have hscale := mul_le_mul_of_nonneg_left hsaving (show 0 ≤ 2 * K * x by positivity)
  have hsize := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ K * (eta ^ A * Real.log x ^ A) by positivity)
  rw [show 2 * K / eta ^ A * x * Real.log (T : ℝ) ^ A =
    (2 * K * x * Real.log (T : ℝ) ^ A) / eta ^ A by ring]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos heta A)).mpr
  nlinarith

theorem balanced_principal_moving_sum_bound (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ (S : Finset ℕ) (f r : ℕ → ℝ),
      (∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ x ^ (1 - eta)) →
      (∀ m ∈ S, |f m| ≤ F) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      |∑ m ∈ S, f m * principalError (r m)| ≤ C * x / Real.log x ^ A := by
  obtain ⟨K, hK, x₀, hterm⟩ :=
    balanced_principal_moving_term_bound (A + 1) eta (by linarith) heta
  refine ⟨2 * (F + 1) * K, by positivity, max x₀ (Real.exp 1), ?_⟩
  intro x hx S f r hS hf hr
  have hxx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hxexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxexp
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog0 : 0 < Real.log x := by linarith
  have hupper : x ^ (1 - eta) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1 - eta ≤ 1)
  have hsubset : S ⊆ Icc 1 ⌊x⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1, Nat.le_floor ((hS m hm).2.trans hupper)⟩
  have hharm : ∑ m ∈ S, (m : ℝ)⁻¹ ≤ 2 * Real.log x := by
    calc
      _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (m : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)
      _ = (harmonic ⌊x⌋₊ : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ 1 + Real.log x := harmonic_floor_le_one_add_log x hx1
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ m ∈ S, |f m * principalError (r m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, ((F + 1) * K * x / Real.log x ^ (A + 1)) * (m : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (hS m hm).1
      have ht := hterm x hxx₀ m (hS m hm).1 (hS m hm).2 (r m) (hr m hm).1
        ((le_div_iff₀ hm0).mpr (by simpa only [mul_comm] using (hr m hm).2))
      rw [abs_mul]
      calc
        _ ≤ (F + 1) * ((K * x / Real.log x ^ (A + 1)) / m) :=
          mul_le_mul (by linarith [hf m hm]) ht (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = ((F + 1) * K * x / Real.log x ^ (A + 1)) *
        (∑ m ∈ S, (m : ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ ((F + 1) * K * x / Real.log x ^ (A + 1)) * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = _ := by
      rw [Real.rpow_add hlog0, Real.rpow_one]
      field_simp

theorem balanced_coprimePrincipalSum_log_saving (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ (d : ℕ) (S : Finset ℕ) (f r : ℕ → ℝ),
      0 < d → (d : ℝ) ≤ x →
      (∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ x ^ (1 - eta)) →
      (∀ m ∈ S, |f m| ≤ F) →
      (∀ m ∈ S, 2 ≤ r m ∧ (m : ℝ) * r m ≤ x) →
      |coprimePrincipalSum S f r d| ≤ C * x / Real.log x ^ A := by
  obtain ⟨J, hJ, x₁, hcore⟩ := balanced_principal_moving_sum_bound A eta F hA heta hF
  have hlim := (isLittleO_log_rpow_rpow_atTop (A + 1) heta).bound
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨J + F / Real.log 2, by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlim, eventually_ge_atTop x₁, eventually_ge_atTop (Real.exp 1)]
    with x hlim hx₁ hxexp
  intro d S f r hd hdx hS hf hr
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxexp
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog0 : 0 < Real.log x := by linarith
  have hpay : Real.log x ^ (A + 1) ≤ x ^ eta := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hlim
  have hcard : (S.card : ℝ) ≤ x ^ (1 - eta) := by
    have hsub : S ⊆ Icc 1 ⌊x ^ (1 - eta)⌋₊ := fun m hm =>
      mem_Icc.mpr ⟨(hS m hm).1, Nat.le_floor (hS m hm).2⟩
    have h := card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (by exact_mod_cast h : (S.card : ℝ) ≤ ⌊x ^ (1 - eta)⌋₊).trans
      (Nat.floor_le (Real.rpow_nonneg hx0.le _))
  have hdel : F * S.card * d.primeFactors.card ≤
      (F / Real.log 2) * x / Real.log x ^ A := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog0 A)).mpr
    calc
      _ ≤ F * x ^ (1 - eta) * ((Real.log 2)⁻¹ * Real.log x) *
          Real.log x ^ A := by
        gcongr
        exact PanLow.primeFactors_card_le_log_of_le hd hdx
      _ = (F / Real.log 2) * x ^ (1 - eta) * Real.log x ^ (A + 1) := by
        rw [Real.rpow_add hlog0, Real.rpow_one]
        ring
      _ ≤ (F / Real.log 2) * x ^ (1 - eta) * x ^ eta := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; simp
  calc
    _ ≤ |∑ m ∈ S, f m * principalError (r m)| +
        |coprimePrincipalSum S f r d - ∑ m ∈ S, f m * principalError (r m)| := by
      simpa only [add_sub_cancel] using
        abs_add_le (∑ m ∈ S, f m * principalError (r m))
          (coprimePrincipalSum S f r d - ∑ m ∈ S, f m * principalError (r m))
    _ ≤ J * x / Real.log x ^ A + (F / Real.log 2) * x / Real.log x ^ A := by
      exact add_le_add (hcore x hx₁ S f r hS hf hr)
        ((coprimePrincipalSum_sub_core_le S f r d F hd hF hf).trans hdel)
    _ = _ := by ring

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.ActualAP

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open AnalyticNumberTheory.LargeSieve

open AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open MathlibNt.SieveTheory.LiuWeight

noncomputable section

def actualAPSum (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) : ℝ :=
  ∑ m ∈ S, if m.Coprime d then f m * ebar ((m : ℝ) * r m) d b m else 0

def actualAmplitude (S : Finset ℕ) (f r : ℕ → ℝ) (d : ℕ)
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ m ∈ S, if m.Coprime d then
    (f m : ℂ) * χ (m : ZMod d) * PanLow.coprimePrimePrefix χ ⌊r m⌋₊ d else 0

def actualNonprincipalMass (S : Finset ℕ) (f r : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), ‖actualAmplitude S f r d χ‖

private theorem wu777_count_characters (r : ℝ) (d b m : ℕ) (hm : 0 < m)
    (hd : 0 < d) (hb : IsUnit (b : ZMod d)) :
    (scaledPrimeCount ((m : ℝ) * r) d b m : ℂ) =
      (d.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ d,
        star (χ (b : ZMod d)) * χ (m : ZMod d) *
          PanLow.coprimePrimePrefix χ ⌊r⌋₊ d := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : (scaledPrimeCount ((m : ℝ) * r) d b m : ℂ) =
      ∑ p ∈ range (⌊r⌋₊ + 1),
        if p.Prime ∧ m * p ≡ b [MOD d] then (1 : ℂ) else 0 := by
    simp [scaledPrimeCount, scaledPrimeSet, hmR]
  rw [hc]
  calc
    _ = ∑ p ∈ range (⌊r⌋₊ + 1), (d.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ d, star (χ (b : ZMod d)) *
          χ (m : ZMod d) *
            (if p.Prime ∧ p.Coprime d then χ (p : ZMod d) else 0) := by
      apply sum_congr rfl
      intro p _
      rw [show (if p.Prime ∧ m * p ≡ b [MOD d] then (1 : ℂ) else 0) =
          (if p.Prime then (1 : ℂ) else 0) *
            (if m * p ≡ b [MOD d] then (1 : ℂ) else 0) by
          split_ifs <;> simp_all]
      rw [charIndicator_ap hd hb (m * p)]
      simp only [Nat.cast_mul, map_mul, mul_sum]
      apply sum_congr rfl
      intro χ _
      by_cases hp : p.Prime
      · by_cases hpd : p.Coprime d
        · simp only [ite_eq_left (show p.Prime ∧ p.Coprime d from ⟨hp, hpd⟩),
            ite_eq_left hp, one_mul]
          ring
        · simp [hp, hpd, χ.map_nonunit ((ZMod.isUnit_iff_coprime p d).not.mpr hpd)]
      · simp [hp]
    _ = _ := by
      simp only [← mul_sum]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro χ _
      simp only [PanLow.coprimePrimePrefix, mul_sum]

theorem actualCount_eq_characterMean (S : Finset ℕ) (f r : ℕ → ℝ)
    (d b : ℕ) (hS : ∀ m ∈ S, 0 < m)
    (hd : 0 < d) (hb : IsUnit (b : ZMod d)) :
    (∑ m ∈ S, if m.Coprime d then
      (f m : ℂ) * (scaledPrimeCount ((m : ℝ) * r m) d b m : ℂ) else 0) =
      (d.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ d,
        star (χ (b : ZMod d)) * actualAmplitude S f r d χ := by
  calc
    _ = ∑ m ∈ S, ∑ χ : DirichletCharacter ℂ d,
        (d.totient : ℂ)⁻¹ * star (χ (b : ZMod d)) *
          (if m.Coprime d then (f m : ℂ) * χ (m : ZMod d) *
            PanLow.coprimePrimePrefix χ ⌊r m⌋₊ d else 0) := by
      apply sum_congr rfl
      intro m hm
      by_cases hc : m.Coprime d
      · rw [ite_eq_left hc, wu777_count_characters (r m) d b m (hS m hm) hd hb]
        simp only [mul_sum]
        apply sum_congr rfl
        intro χ _
        rw [ite_eq_left hc]
        ring
      · simp [hc]
    _ = _ := by
      rw [sum_comm]
      simp only [actualAmplitude, mul_sum, mul_assoc]

private theorem wu777_actualAmplitude_one (S : Finset ℕ) (f r : ℕ → ℝ) (d : ℕ) :
    actualAmplitude S f r d 1 =
      ∑ m ∈ S, if m.Coprime d then
        (f m : ℂ) * (PanPrincipal.coprimePrimeCount ⌊r m⌋₊ d : ℂ) else 0 := by
  unfold actualAmplitude PanLow.coprimePrimePrefix PanPrincipal.coprimePrimeCount
  apply sum_congr rfl
  intro m _
  by_cases hc : m.Coprime d
  · rw [ite_eq_left hc, ite_eq_left hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime m d).mpr hc),
      mul_one]
    congr 1
    simp only [Complex.ofReal_sum]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime ∧ p.Coprime d
    · simp only [ite_eq_left hp,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr hp.2), Complex.ofReal_one]
    · simp [hp]
  · simp [hc]

theorem actualAPSum_eq_characterExpansion (S : Finset ℕ) (f r : ℕ → ℝ)
    (d b : ℕ) (hS : ∀ m ∈ S, 0 < m)
    (hd : 0 < d) (hb : IsUnit (b : ZMod d)) :
    (actualAPSum S f r d b : ℂ) =
      ((∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
          star (χ (b : ZMod d)) * actualAmplitude S f r d χ) +
        (coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d : ℂ)) /
          (d.totient : ℂ) := by
  let M : ℂ := ∑ m ∈ S, if m.Coprime d then (f m : ℂ) * (wuLi (r m) : ℂ) else 0
  have herr : (actualAPSum S f r d b : ℂ) =
      (∑ m ∈ S, if m.Coprime d then
        (f m : ℂ) * (scaledPrimeCount ((m : ℝ) * r m) d b m : ℂ) else 0) -
        M / d.totient := by
    simp only [actualAPSum, Complex.ofReal_sum, M, sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
    by_cases hc : m.Coprime d
    · simp only [ite_eq_left hc, ebar, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel_left₀ _ hmR]
      ring
    · simp [hc]
  have hP : (coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d : ℂ) =
      actualAmplitude S f r d 1 - M := by
    rw [wu777_actualAmplitude_one]
    simp only [coprimePrincipalSum, sum_filter, Complex.ofReal_sum, M, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    by_cases hc : m.Coprime d
    · simp only [ite_eq_left hc, Complex.ofReal_mul, Complex.ofReal_sub]
      ring
    · simp [hc]
  rw [herr, actualCount_eq_characterMean S f r d b hS hd hb, hP]
  have hs := sum_erase_add (univ : Finset (DirichletCharacter ℂ d))
    (fun χ => star (χ (b : ZMod d)) * actualAmplitude S f r d χ)
    (mem_univ (1 : DirichletCharacter ℂ d))
  rw [← hs, MulChar.one_apply hb, star_one, one_mul]
  ring

theorem abs_actualAPSum_le_characterMass (S : Finset ℕ) (f r : ℕ → ℝ)
    (d b : ℕ) (hS : ∀ m ∈ S, 0 < m)
    (hd : 0 < d) (hb : IsUnit (b : ZMod d)) :
    |actualAPSum S f r d b| ≤
      (actualNonprincipalMass S f r d +
        |coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d|) / d.totient := by
  have he := congrArg norm (actualAPSum_eq_characterExpansion S f r d b hS hd hb)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_natCast] at he
  rw [he]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
  refine (norm_sum_le _ _).trans_eq ?_
  unfold actualNonprincipalMass
  apply sum_congr rfl
  intro χ _
  rw [norm_mul, norm_star, dirichletChar_norm_unit χ hb, one_mul]

def cofactorAmplitude (S : Finset ℕ) (f r : ℕ → ℝ) (h : ℕ)
    {q : ℕ} (χ : PrimitiveCharacter q) : ℂ :=
  ∑ m ∈ S, (if m.Coprime h then (f m : ℂ) else 0) * χ.1 (m : ZMod q) *
    ∑ p ∈ Icc 1 ⌊r m⌋₊,
      (if p.Prime ∧ p.Coprime h then (1 : ℂ) else 0) * χ.1 (p : ZMod q)

theorem actualAmplitude_eq_primitive_cofactor (S : Finset ℕ) (f r : ℕ → ℝ)
    (d : ℕ) (hd : 0 < d) (χ : DirichletCharacter ℂ d) :
    actualAmplitude S f r d χ =
      cofactorAmplitude S f r (d / χ.conductor) (conductorPrimitiveCharacter χ) := by
  let : NeZero d := ⟨hd.ne'⟩
  unfold actualAmplitude cofactorAmplitude
  apply sum_congr rfl
  intro m _
  rw [liuPan_coprimePrimePrefix_eq_primitive, PanLow.coprimePrimePrefix_eq_Icc]
  have hs := liuPan_screened_character_eq_primitive χ m
  have hmul := congrArg (fun z : ℂ => (f m : ℂ) * z *
    ∑ p ∈ Icc 1 ⌊r m⌋₊,
      (if p.Prime ∧ p.Coprime (d / χ.conductor) then (1 : ℂ) else 0) *
        χ.primitiveCharacter (p : ZMod χ.conductor)) hs
  simpa only [conductorPrimitiveCharacter_val, mul_ite, ite_mul, mul_zero, zero_mul] using hmul

theorem actualNonprincipalMass_eq_primitive_cofactor (S : Finset ℕ) (f r : ℕ → ℝ)
    (d : ℕ) (hd : 0 < d) :
    actualNonprincipalMass S f r d =
      ∑ q ∈ d.divisors, ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q,
        ‖cofactorAmplitude S f r (d / q) χ‖ := by
  let F : (q : ℕ) → PrimitiveCharacter q → ℝ :=
    fun q χ => ‖cofactorAmplitude S f r (d / q) χ‖
  change actualNonprincipalMass S f r d =
    ∑ q ∈ d.divisors, ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q, F q χ
  calc
    _ = ∑ χ ∈ nonprincipalCharacters d, F χ.conductor (conductorPrimitiveCharacter χ) := by
      apply sum_congr rfl
      intro χ _
      exact congrArg norm (actualAmplitude_eq_primitive_cofactor S f r d hd χ)
    _ = ∑ q ∈ nonprincipalConductors d, ∑ χ : PrimitiveCharacter q, F q χ :=
      sum_nonprincipal_by_conductor hd F
    _ = ∑ q ∈ nonprincipalConductors d,
        ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q, F q χ := by
      apply sum_congr rfl
      intro q hq
      rw [PanLow.nonprincipalPrimitiveCharacters_eq_univ (mem_filter.mp hq).2]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro q hq hn
      have hq0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq).1 hd
      have hq2 : ¬ 2 ≤ q := fun h => hn (mem_filter.mpr ⟨hq, h⟩)
      have hq1 : q = 1 := by omega
      subst q
      simp

def cofactorLedger (S : Finset ℕ) (f r : ℕ → ℝ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ *
    ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q, ‖cofactorAmplitude S f r h χ‖

theorem actualNonprincipal_sum_le_cofactor (S : Finset ℕ) (f r : ℕ → ℝ) (Q : ℕ) :
    (∑ d ∈ Icc 1 Q, (d.totient : ℝ)⁻¹ * actualNonprincipalMass S f r d) ≤
      ∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ * cofactorLedger S f r h Q := by
  let F : ℕ → ℕ → ℝ := fun h q =>
    ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q, ‖cofactorAmplitude S f r h χ‖
  have hF : ∀ h q, 0 ≤ F h q := fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  calc
    _ = ∑ d ∈ Icc 1 Q, (d.totient : ℝ)⁻¹ * ∑ q ∈ d.divisors, F (d / q) q := by
      apply sum_congr rfl
      intro d hd
      rw [actualNonprincipalMass_eq_primitive_cofactor S f r d (mem_Icc.mp hd).1]
    _ ≤ _ := PanCofactor.weighted_sum_divisors_le_rectangle F hF Q

theorem sum_abs_actualAP_le_principal_add_cofactor (S : Finset ℕ)
    (f r : ℕ → ℝ) (Q : ℕ) (b : ℕ → ℕ) (hS : ∀ m ∈ S, 0 < m)
    (hb : ∀ d ∈ Icc 1 Q, (b d).Coprime d) :
    (∑ d ∈ Icc 1 Q, |actualAPSum S f r d (b d)|) ≤
      (∑ d ∈ Icc 1 Q,
        |coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d| / d.totient) +
      ∑ h ∈ Icc 1 Q, (h.totient : ℝ)⁻¹ * cofactorLedger S f r h Q := by
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, (actualNonprincipalMass S f r d +
        |coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d|) / d.totient := by
      apply sum_le_sum
      intro d hd
      exact abs_actualAPSum_le_characterMass S f r d (b d) hS
        (mem_Icc.mp hd).1 ((ZMod.isUnit_iff_coprime (b d) d).mpr (hb d hd))
    _ = (∑ d ∈ Icc 1 Q,
        |coprimePrincipalSum (S.filter (fun m => m.Coprime d)) f r d| / d.totient) +
        ∑ d ∈ Icc 1 Q, (d.totient : ℝ)⁻¹ * actualNonprincipalMass S f r d := by
      simp only [div_eq_mul_inv, add_mul]
      rw [sum_add_distrib]
      simp only [mul_comm (actualNonprincipalMass S f r _) _, add_comm]
    _ ≤ _ := add_le_add_right (actualNonprincipal_sum_le_cofactor S f r Q) _

theorem cofactorAmplitude_interval (f r : ℕ → ℝ) (h L U : ℕ)
    {q : ℕ} (χ : PrimitiveCharacter q) :
    cofactorAmplitude (Ioc L U) f r h χ =
      realMovingAmplitude (panSourceG (fun m => (f m : ℂ)) h) (panSourceD h) r L U χ := by
  simp only [cofactorAmplitude, realMovingAmplitude, panSourceG, panSourceD, and_comm]

theorem cofactorLedger_interval (f r : ℕ → ℝ) (h Q L U : ℕ) :
    cofactorLedger (Ioc L U) f r h Q =
      ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
        ‖realMovingAmplitude (panSourceG (fun m => (f m : ℂ)) h)
          (panSourceD h) r L U χ‖ := by
  symm
  calc
    _ = ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ *
        ∑ χ ∈ PanLow.nonprincipalPrimitiveCharacters q,
          ‖cofactorAmplitude (Ioc L U) f r h χ‖ := by
      apply sum_congr rfl
      intro q hq
      rw [PanLow.nonprincipalPrimitiveCharacters_eq_univ (mem_Icc.mp hq).1]
      simp only [cofactorAmplitude_interval]
    _ = _ := by
      apply sum_subset (Icc_subset_Icc (by omega) le_rfl)
      intro q hq hn
      have hq1 : q = 1 := by
        have := mem_Icc.mp hq
        simp only [mem_Icc, not_and] at hn
        omega
      subst q
      simp

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.BalancedPrincipalSelected

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

open AnalyticNumberTheory.LargeSieve

noncomputable section

theorem balanced_principal_selected_unweighted_log_saving (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ (Q : ℕ) (S : ℕ → Finset ℕ) (f r : ℕ → ℕ → ℝ),
      Q ≤ x →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 1 ≤ m ∧ (m : ℝ) ≤ (x : ℝ) ^ (1 - eta)) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, |f d m| ≤ F) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d,
        2 ≤ r d m ∧ (m : ℝ) * r d m ≤ x) →
      (∑ d ∈ Icc 1 Q,
        |coprimePrincipalSum ((S d).filter (fun m => m.Coprime d)) (f d) (r d) d| /
          d.totient) ≤ C * x / Real.log (x : ℝ) ^ A := by
  obtain ⟨J, hJ, x₁, hbound⟩ :=
    balanced_coprimePrincipalSum_log_saving (A + 2) eta F (by linarith) heta hF
  refine ⟨4 * J, by positivity, max ⌈x₁⌉₊ ⌈Real.exp 1⌉₊, ?_⟩
  intro x hx Q S f r hQ hS hf hr
  have hx₁ : x₁ ≤ (x : ℝ) := (Nat.le_ceil x₁).trans
    (by exact_mod_cast (le_max_left ⌈x₁⌉₊ ⌈Real.exp 1⌉₊).trans hx)
  have hxexp : Real.exp 1 ≤ (x : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right ⌈x₁⌉₊ ⌈Real.exp 1⌉₊).trans hx)
  have hlog1 : 1 ≤ Real.log (x : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlog0 : 0 < Real.log (x : ℝ) := by linarith
  calc
    _ ≤ ∑ d ∈ Icc 1 Q,
        (J * x / Real.log (x : ℝ) ^ (A + 2)) / d.totient := by
      apply sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply hbound x hx₁ d ((S d).filter (fun m => m.Coprime d)) (f d) (r d)
        (mem_Icc.mp hd).1 (by exact_mod_cast (mem_Icc.mp hd).2.trans hQ)
      · exact fun m hm => hS d hd m (mem_filter.mp hm).1
      · exact fun m hm => hf d hd m (mem_filter.mp hm).1
      · exact fun m hm => hr d hd m (mem_filter.mp hm).1
    _ = (J * x / Real.log (x : ℝ) ^ (A + 2)) *
        ∑ d ∈ Icc 1 Q, (d.totient : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, mul_sum]
    _ ≤ (J * x / Real.log (x : ℝ) ^ (A + 2)) *
        (1 + Real.log (x : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (PanCofactor.reciprocal_totient_mass_le_log_sq hQ)
        (by positivity)
    _ ≤ (J * x / Real.log (x : ℝ) ^ (A + 2)) *
        (4 * Real.log (x : ℝ) ^ (2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.rpow_two]
      nlinarith
    _ = _ := by rw [Real.rpow_add hlog0]; field_simp

theorem balanced_principal_error_selected_weighted (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ (Q : ℕ) (S : ℕ → Finset ℕ) (f r : ℕ → ℕ → ℝ),
      (Q : ℝ) ≤ x →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 1 ≤ m ∧ (m : ℝ) ≤ x ^ (1 - eta)) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, |f d m| ≤ F) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d,
        2 ≤ r d m ∧ (m : ℝ) * r d m ≤ x) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d *
        |∑ m ∈ S d, f d m * principalError (r d m)| / d.totient) ≤
          C * x / Real.log x ^ A := by
  obtain ⟨J, hJ, x₁, hcore⟩ :=
    balanced_principal_moving_sum_bound (A + 6) eta F (by linarith) heta hF
  obtain ⟨L, hL, hweight⟩ := wu_reciprocal_totient_sum_bound
  refine ⟨J * L, by positivity, max 2 x₁, ?_⟩
  intro x hx Q S f r hQ hS hf hr
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx₁ : x₁ ≤ x := (le_max_right _ _).trans hx
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, wuModulusWeight d *
        (J * x / Real.log x ^ (A + 6)) / d.totient := by
      apply sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (hcore x hx₁ (S d) (f d) (r d) (hS d hd) (hf d hd) (hr d hd))
        (wuModulusWeight_nonneg d)
    _ = (J * x / Real.log x ^ (A + 6)) *
        (∑ d ∈ Icc 1 Q, wuModulusWeight d / d.totient) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ (J * x / Real.log x ^ (A + 6)) * (L * Real.log x ^ (6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hweight x hx2 Q hQ) (by positivity)
    _ = _ := by rw [Real.rpow_add hlog0]; field_simp

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.SourceMasks

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

noncomputable section

def sourceMask (S : Finset ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ S then f m else 0

theorem abs_sourceMask_le (S : Finset ℕ) (f : ℕ → ℝ) (F : ℝ)
    (hF : 0 ≤ F) (hf : ∀ m ∈ S, |f m| ≤ F) (m : ℕ) :
    |sourceMask S f m| ≤ F := by
  by_cases hm : m ∈ S
  · simpa only [sourceMask, ite_eq_left hm] using hf m hm
  · simpa only [sourceMask, ite_eq_right hm, abs_zero] using hF

theorem ceil_log_source_cutoff (x b : ℝ) (hlog : 2 ≤ Real.log x) (hb : 0 ≤ b) :
    Real.log x ^ (2 * b) ≤ (⌈Real.log x ^ (2 * b)⌉₊ : ℝ) ∧
      (⌈Real.log x ^ (2 * b)⌉₊ : ℝ) ≤ Real.log x ^ (2 * b + 1) := by
  have hlog0 : 0 < Real.log x := by linarith
  have hpow1 : 1 ≤ Real.log x ^ (2 * b) :=
    Real.one_le_rpow (by linarith) (by positivity)
  constructor
  · exact Nat.le_ceil _
  · calc
      _ ≤ Real.log x ^ (2 * b) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2 * Real.log x ^ (2 * b) := by linarith
      _ ≤ Real.log x ^ (2 * b) * Real.log x := by nlinarith
      _ = _ := by rw [Real.rpow_add hlog0, Real.rpow_one]

end

end Wu2004MeanValue

end

section

-- Source: MathlibNt.Wu2004MeanValue.PrimeCentered

namespace Wu2004MeanValue

open Classical Finset

open scoped BigOperators

noncomputable section

def primeCenteredAPSum (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) : ℝ :=
  ∑ m ∈ S, if m.Coprime d then f m *
    ((scaledPrimeCount ((m : ℝ) * r m) d b m : ℝ) -
      realPrimeCount (r m) / d.totient) else 0

theorem primeCenteredAPSum_eq_actual_sub_principal
    (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ)
    (hS : ∀ m ∈ S, 0 < m) :
    primeCenteredAPSum S f r d b = actualAPSum S f r d b -
      (∑ m ∈ S.filter (fun m => m.Coprime d), f m * principalError (r m)) /
        d.totient := by
  simp only [primeCenteredAPSum, actualAPSum, sum_filter, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  by_cases hmd : m.Coprime d
  · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (hS m hm).ne'
    simp only [ite_eq_left hmd, ebar, principalError, mul_div_cancel_left₀ _ hm0]
    ring
  · simp only [ite_eq_right hmd, zero_div, sub_zero]

theorem primeCenteredAPSum_sub_actual_weighted (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ (Q : ℕ) (S : ℕ → Finset ℕ) (f r : ℕ → ℕ → ℝ) (b : ℕ → ℕ),
      (Q : ℝ) ≤ x →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 1 ≤ m ∧ (m : ℝ) ≤ x ^ (1 - eta)) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, |f d m| ≤ F) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 2 ≤ r d m ∧ (m : ℝ) * r d m ≤ x) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d *
        |primeCenteredAPSum (S d) (f d) (r d) d (b d) -
          actualAPSum (S d) (f d) (r d) d (b d)|) ≤ C * x / Real.log x ^ A := by
  obtain ⟨C, hC, x₀, hbound⟩ := balanced_principal_error_selected_weighted A eta F hA heta hF
  refine ⟨C, hC, x₀, ?_⟩
  intro x hx Q S f r b hQ hS hf hr
  have h := hbound x hx Q (fun d => (S d).filter (fun m => m.Coprime d)) f r hQ
    (fun d hd m hm => hS d hd m (mem_filter.mp hm).1)
    (fun d hd m hm => hf d hd m (mem_filter.mp hm).1)
    (fun d hd m hm => hr d hd m (mem_filter.mp hm).1)
  convert h using 1
  apply sum_congr rfl
  intro d hd
  rw [primeCenteredAPSum_eq_actual_sub_principal _ _ _ _ _
    (fun m hm => (hS d hd m hm).1)]
  rw [sub_sub_cancel_left, abs_neg, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (d.totient : ℝ) by positivity), mul_div_assoc]

theorem weighted_primeCenteredAPSum_le_actual_add (A eta F : ℝ)
    (hA : 0 < A) (heta : 0 < eta) (hF : 0 ≤ F) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
      ∀ (Q : ℕ) (S : ℕ → Finset ℕ) (f r : ℕ → ℕ → ℝ) (b : ℕ → ℕ),
      (Q : ℝ) ≤ x →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 1 ≤ m ∧ (m : ℝ) ≤ x ^ (1 - eta)) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, |f d m| ≤ F) →
      (∀ d ∈ Icc 1 Q, ∀ m ∈ S d, 2 ≤ r d m ∧ (m : ℝ) * r d m ≤ x) →
      (∑ d ∈ Icc 1 Q, wuModulusWeight d *
        |primeCenteredAPSum (S d) (f d) (r d) d (b d)|) ≤
        (∑ d ∈ Icc 1 Q, wuModulusWeight d *
          |actualAPSum (S d) (f d) (r d) d (b d)|) + C * x / Real.log x ^ A := by
  obtain ⟨C, hC, x₀, hbound⟩ := primeCenteredAPSum_sub_actual_weighted A eta F hA heta hF
  refine ⟨C, hC, x₀, ?_⟩
  intro x hx Q S f r b hQ hS hf hr
  calc
    _ ≤ ∑ d ∈ Icc 1 Q, wuModulusWeight d *
        (|actualAPSum (S d) (f d) (r d) d (b d)| +
          |primeCenteredAPSum (S d) (f d) (r d) d (b d) -
            actualAPSum (S d) (f d) (r d) d (b d)|) := by
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (wuModulusWeight_nonneg d)
      simpa only [add_sub_cancel] using abs_add_le
        (actualAPSum (S d) (f d) (r d) d (b d))
        (primeCenteredAPSum (S d) (f d) (r d) d (b d) -
          actualAPSum (S d) (f d) (r d) d (b d))
    _ = (∑ d ∈ Icc 1 Q, wuModulusWeight d *
        |actualAPSum (S d) (f d) (r d) d (b d)|) +
        ∑ d ∈ Icc 1 Q, wuModulusWeight d *
          |primeCenteredAPSum (S d) (f d) (r d) d (b d) -
            actualAPSum (S d) (f d) (r d) d (b d)| := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl (hbound x hx Q S f r b hQ hS hf hr)

end

end Wu2004MeanValue

end
