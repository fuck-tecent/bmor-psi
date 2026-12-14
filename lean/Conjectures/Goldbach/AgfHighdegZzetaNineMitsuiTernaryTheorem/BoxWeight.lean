import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxCharacter
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchLattice
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchDirection

/- Extend the tent and the slowly varying phase to the real span of the lattice.
The new variable is divided by the side parameter X. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

private lemma box_circle_lipschitz (x y : ℝ) :
    ‖circleE x - circleE y‖ ≤ 2 * Real.pi * |x-y| := by
  have he : circleE x - circleE y = (circleE (x-y) - 1) * circleE y := by
    rw [sub_mul, one_mul, ← circleE_add, sub_add_cancel]
  rw [he, norm_mul, norm_circleE, mul_one, dirE_exp, mul_comm _ Complex.I]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y))
  rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hh

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

private def boxTent (c : ℤ) (z : Arch K) : ℝ :=
  max 0 (1 - ‖archInv K (z - (c : Arch K))‖)

private def boxPhase (X : ℕ) (h : Fr K) (z : Arch K) : ℝ :=
  ∑ i, liftFr h i * ((X : ℝ) * archInv K z i)

def boxWeight (c : ℤ) (X : ℕ) (h : Fr K) (z : Arch K) : ℂ :=
  (boxTent c z : ℂ) * circleE (boxPhase X h z)

private lemma boxTent_bounds (c : ℤ) (z : Arch K) : 0 ≤ boxTent c z ∧ boxTent c z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (norm_nonneg _))⟩

lemma norm_boxWeight (c : ℤ) (X : ℕ) (h : Fr K) (z : Arch K) :
    ‖boxWeight c X h z‖ ≤ 1 := by
  rw [boxWeight, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTent_bounds c z).1]
  exact (boxTent_bounds c z).2

lemma boxWeight_emb {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K) (x : 𝓞 K) :
    boxWeight c X h ((X : ℝ)⁻¹ • emb x) = boxKernel c X h x := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hcent : emb (center K c X) = (X : ℝ) • (c : Arch K) := by
    funext v
    rw [emb_center, Pi.smul_apply, Pi.intCast_apply, Complex.real_smul,
      Complex.ofReal_natCast, mul_comm]
  have he : (X : ℝ)⁻¹ • emb x - (c : Arch K) =
      (X : ℝ)⁻¹ • emb (x - center K c X) := by
    rw [emb_sub, hcent, smul_sub, inv_smul_smul₀ hXp.ne']
  have hb : boxTent c ((X : ℝ)⁻¹ • emb x) = bump c X x := by
    rw [boxTent, he, map_smul, archInv_emb, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hXp), bump, ht, div_eq_inv_mul]
  have hw : circleE (boxPhase X h ((X : ℝ)⁻¹ • emb x)) = wave h x := by
    rw [boxPhase, map_smul, archInv_emb, wave, fr_apply_eq_lift]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hXp.ne']
    rfl
  rw [boxWeight, hb, hw, boxKernel]

/-- Every nonzero value lies in a fixed ball, independently of X or the frequency. -/
lemma boxWeight_support {c : ℤ} {X : ℕ} {h : Fr K} {z : Arch K} (hz : boxWeight c X h z ≠ 0) :
    ‖z‖ ≤ ‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖ := by
  have ht : ‖archInv K (z - (c : Arch K))‖ ≤ 1 := by
    by_contra! hgt
    have ht : boxTent c z = 0 := max_eq_left (sub_nonpos.mpr hgt.le)
    exact hz (by rw [boxWeight, ht, Complex.ofReal_zero, zero_mul])
  have h1 : ‖z - (c : Arch K)‖ ≤ ‖(archFw K).toContinuousLinearMap‖ := by
    have h2 := (archFw K).toContinuousLinearMap.le_opNorm (archInv K (z - (c : Arch K)))
    change ‖archFw K _‖ ≤ _ at h2
    rw [archFw_archInv] at h2
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) ht)
  exact (norm_le_norm_sub_add z (c : Arch K)).trans (add_le_add_left h1 _)

private lemma boxTent_lipschitz (c : ℤ) (z w : Arch K) :
    |boxTent c z - boxTent c w| ≤ ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
  rw [boxTent, boxTent, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact (archInv K).toContinuousLinearMap.le_opNorm _

private lemma boxPhase_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K}
    (hh : near Q X h) (z w : Arch K) :
    |boxPhase X h z - boxPhase X h w| ≤
      (deg K : ℝ) * Q * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hF (i : Idx K) : |liftFr h i| * X ≤ (Q : ℝ) := by
    apply (le_div_iff₀ hXp).mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_liftFr h).le.trans hh)
  have hA (i : Idx K) : |archInv K z i - archInv K w i| ≤
      ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
    rw [← Pi.sub_apply, ← map_sub, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((archInv K).toContinuousLinearMap.le_opNorm _)
  rw [boxPhase, boxPhase, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Idx K, (Q : ℝ) * (‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hXp, ← mul_assoc]
      exact mul_le_mul (hF i) (hA i) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deg]; ring

def boxLip (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] : ℝ :=
  (1 + 2 * Real.pi * (deg K : ℝ)) * ‖(archInv K).toContinuousLinearMap‖

lemma boxLip_nonneg (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    0 ≤ boxLip K := by unfold boxLip; positivity

lemma boxWeight_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K}
    (hh : near Q X h) (c : ℤ) (z w : Arch K) :
    ‖boxWeight c X h z - boxWeight c X h w‖ ≤ boxLip K * (Q + 1 : ℝ) * ‖z-w‖ := by
  have h1 := boxTent_lipschitz c z w
  have h2 := (box_circle_lipschitz (boxPhase X h z) (boxPhase X h w)).trans
    (mul_le_mul_of_nonneg_left (boxPhase_lipschitz hX hh z w) (by positivity))
  have he : boxWeight c X h z - boxWeight c X h w =
      ((boxTent c z : ℂ) - boxTent c w) * circleE (boxPhase X h z) +
      (boxTent c w : ℂ) * (circleE (boxPhase X h z) - circleE (boxPhase X h w)) := by
    unfold boxWeight
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circleE, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTent_bounds c w).1]
  refine (add_le_add h1 ((mul_le_of_le_one_left (norm_nonneg _)
    (boxTent_bounds c w).2).trans h2)).trans ?_
  unfold boxLip
  have ht := norm_nonneg (archInv K).toContinuousLinearMap
  have hn := norm_nonneg (z-w)
  have hq : 0 ≤ (Q : ℝ) * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by positivity
  have hd : 0 ≤ Real.pi * deg K * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by positivity
  linarith only [hq, hd]

end CMGoldNine
end
