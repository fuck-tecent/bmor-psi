import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainLift
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainKernel
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYMixedOrbitWindow

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold Filter Finset MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors
noncomputable section
namespace N23Main

theorem residue (K : Type) [Field K] [NumberField K] :
    ResidueEstimate K (dedekindZeta_residue K)⁻¹ := by
  intro A B
  filter_upwards [vm_orbit_uniform K 1 (by norm_num) ((A+1:ℕ):ℝ) (B:ℝ)
    (by positivity) (by positivity), Minor.log_ge 1] with X hv hl
  intro Y hY d hd hn a g hg F hs hb hlip
  have hg' : HasGenerators (1:(Ideal (𝓞 K))⁰) g := by
    intro I hI hclass
    rw [map_one, inv_one, idealClass_eq hI, ClassGroup.mk0_eq_one_iff] at hclass
    change I * 1 = _
    rw [mul_one]
    exact hg _ hI hclass
  have hYY : (X:ℝ)^(1:ℝ) ≤ (Y:ℝ) := by rw [Real.rpow_one]; exact_mod_cast hY
  have hd' : spanI d ≠ 0 := mt spanI_eq_zero.mp hd
  have hn' : ((spanI d).absNorm:ℝ) ≤ (Real.log X)^(B:ℝ) := by
    rwa [absNorm_spanI,Real.rpow_natCast]
  have hF : ShellWeight F ((Real.log X)^(B:ℝ)) := by
    rw [Real.rpow_natCast]
    exact ⟨hs,hb,hlip⟩
  have hu := hv _ hYY _ hd' hn' (J:=1) (by exact isCoprime_one_left) hg' a F hF
  rw [Nat.floor_natCast, Real.rpow_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib] at hu
  refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg Y)
    (pow_pos (zero_lt_one.trans_le hl) A) (pow_le_pow_right₀ hl (Nat.le_succ A)))
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) hu
  intro I hi
  have hdir : normDir (emb (g I)) = direction (g I) := normDir_emb (hg'.on_ball hi).1
  simp only [orbitResidue, orbitSum, hdir]
  rfl

theorem major (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Finite (𝓞 K)ˣ]
    {c : ℤ} (hc : geoConst K + 2 ≤ |(c : ℝ)|) :
    MajorEstimate K c (dedekindZeta_residue K)⁻¹ := by
  let D := ⌈|(c:ℝ)| + geoConst K⌉₊
  obtain ⟨g,hg⟩ := main_gen_exists K
  exact finish (single_of_residue (residue K)) (kernel K hc _ D (Nat.le_ceil _)) hg

end N23Main
end
