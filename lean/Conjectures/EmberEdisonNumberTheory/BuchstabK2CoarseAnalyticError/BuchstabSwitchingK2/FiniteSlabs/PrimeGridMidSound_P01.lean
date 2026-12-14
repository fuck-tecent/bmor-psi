import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeGridSharedValid_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

open BuchstabSwitchingK2.SmoothExplicitFormula

theorem log_one_add_le_deg7 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤
      t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 + t ^ 7 / 7 := by
  let g : ℝ → ℝ := fun u =>
    (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 + u ^ 7 / 7) -
      Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Icc 0 t, HasDerivAt g (u ^ 7 / (1 + u)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hpoly : HasDerivAt
        (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4 + v ^ 5 / 5 - v ^ 6 / 6 + v ^ 7 / 7)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4 - u ^ 5 + u ^ 6) u := by
      have d1 := hasDerivAt_id u
      have d2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      have d6 := (hasDerivAt_pow 6 u).div_const (6 : ℝ)
      have d7 := (hasDerivAt_pow 7 u).div_const (7 : ℝ)
      refine ((((((d1.sub d2).add d3).sub d4).add d5).sub d6).add d7).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu1.ne'
      refine h1.congr_deriv ?_
      simp [one_div]
    refine (hpoly.sub hlog).congr_deriv ?_
    field_simp [hu1.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => ?_)
    have hu' := interior_subset hu
    exact div_nonneg (pow_nonneg hu'.1 7) (by linarith [hu'.1])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0 hg0
  linarith

theorem exp_le_one_add_add_two_thirds_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    Real.exp x ≤ 1 + x + (2 / 3 : ℝ) * x ^ 2 := by
  have h := exp_le_sum_pow_div_fact_add hx0 (by linarith) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hcube : x ^ 3 ≤ (1 / 3 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

private lemma exp_sixteenth_bounds :
    (106449445891785942956 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 16 : ℝ) ∧
      Real.exp (1 / 16 : ℝ) ≤ (106449445891785942957 : ℝ) / (M20 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp (x := (1 / 16 : ℝ)) (by norm_num) 14
  have hhi := exp_le_sum_pow_div_fact_add (x := (1 / 16 : ℝ)) (by norm_num) (by norm_num) 14
  have hlo_num : (106449445891785942956 : ℝ) / (M20 : ℝ) ≤
      ∑ k ∈ Finset.range 14, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 14, (1 / 16 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 16 : ℝ) ^ 14 / (Nat.factorial 14 : ℝ) ≤
      (106449445891785942957 : ℝ) / (M20 : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma exp_eighth_mid_bounds :
    (113314845306682631682 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
      Real.exp (1 / 8 : ℝ) ≤ (E8_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_sixteenth_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 8 : ℝ) = Real.exp (1 / 16 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E8_HI M20; norm_num)

private lemma exp_quarter_mid_bounds :
    (128402541668774148405 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
      Real.exp (1 / 4 : ℝ) ≤ (E4_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_eighth_mid_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 4 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E4_HI E8_HI M20; norm_num)

private lemma exp_half_mid_bounds :
    (164872127070012814678 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
      Real.exp (1 / 2 : ℝ) ≤ (164872127070012814700 : ℝ) / (M20 : ℝ) := by
  rcases exp_quarter_mid_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E4_HI M20; norm_num)

theorem exp_quarter_le_E4_HI : Real.exp (1 / 4 : ℝ) ≤ (E4_HI : ℝ) / (M20 : ℝ) :=
  exp_quarter_mid_bounds.2

theorem exp_eighth_le_E8_HI : Real.exp (1 / 8 : ℝ) ≤ (E8_HI : ℝ) / (M20 : ℝ) :=
  exp_eighth_mid_bounds.2

theorem one_sub_exp_neg_quarter_le :
    1 - Real.exp (-(1 / 4 : ℝ)) ≤ (ONE_M_EM4_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_quarter_mid_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E4_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 4 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  have hnum : 1 - ((E4_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM4_HI : ℝ) / (M20 : ℝ) := by
    unfold E4_HI ONE_M_EM4_HI M20; norm_num
  linarith

theorem one_sub_exp_neg_eighth_le :
    1 - Real.exp (-(1 / 8 : ℝ)) ≤ (ONE_M_EM8_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_eighth_mid_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E8_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 8 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  have hnum : 1 - ((E8_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM8_HI : ℝ) / (M20 : ℝ) := by
    unfold E8_HI ONE_M_EM8_HI M20; norm_num
  linarith

theorem exp_neg_half_mid_bounds :
    (EM2_1_LO : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) ∧
      Real.exp (-(1 / 2 : ℝ)) ≤ (EM2_1_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_half_mid_bounds with ⟨hlo, hhi⟩
  rw [Real.exp_neg]
  constructor
  · have hinv : ((164872127070012814700 : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hhi
    exact le_trans (by unfold EM2_1_LO M20; norm_num) hinv
  · have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ ((164872127070012814678 : ℝ) / (M20 : ℝ))⁻¹ :=
      inv_anti₀ (by unfold M20; positivity) hlo
    exact hinv.trans (by unfold EM2_1_HI M20; norm_num)

theorem exp_neg_quarter_lo :
    (EM2_2_LO : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have hhi := exp_quarter_mid_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E4_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 4 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  exact le_trans (by unfold EM2_2_LO E4_HI M20; norm_num) hinv

theorem exp_neg_eighth_lo :
    (EM2_4_LO : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
  have hhi := exp_eighth_mid_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E8_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 8 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  exact le_trans (by unfold EM2_4_LO E8_HI M20; norm_num) hinv

theorem exp_neg_sixteenth_bounds :
    (EM2_8_LO : ℝ) / (M20 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) ∧
      Real.exp (-(1 / 16 : ℝ)) ≤ (EM2_8_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_sixteenth_bounds with ⟨hlo, hhi⟩
  rw [Real.exp_neg]
  constructor
  · have hinv : ((106449445891785942957 : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 16 : ℝ))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hhi
    exact le_trans (by unfold EM2_8_LO M20; norm_num) hinv
  · have hinv : (Real.exp (1 / 16 : ℝ))⁻¹ ≤ ((106449445891785942956 : ℝ) / (M20 : ℝ))⁻¹ :=
      inv_anti₀ (by unfold M20; positivity) hlo
    exact hinv.trans (by unfold EM2_8_HI M20; norm_num)

def PsiSchoenfeldBound19 : Prop :=
  ∀ x : ℝ, Real.exp 19 ≤ x →
    |Chebyshev.psi x - x| ≤ (199 / 5000 : ℝ) * Real.sqrt x * (Real.log x) ^ 2

private lemma sqrt_exp_eq (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos t).le (Real.exp_pos _).le, ← Real.exp_add]
  congr 1; ring

private lemma chebyshev_theta_sub_le_psi_sub {u v : ℝ} (huv : u ≤ v) :
    Chebyshev.theta (Real.exp v) - Chebyshev.theta (Real.exp u) ≤
      Chebyshev.psi (Real.exp v) - Chebyshev.psi (Real.exp u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hdisj_all : Disjoint (Finset.Ioc 0 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_Ioc.mp hm1).2
    have h2 := (Finset.mem_Ioc.mp hm2).1
    lia
  have hunion_all : Finset.Ioc 0 A ∪ Finset.Ioc A B = Finset.Ioc 0 B := by
    ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; lia
  have hpsi_sub : Chebyshev.psi (Real.exp v) - Chebyshev.psi (Real.exp u) =
      ∑ m ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt m := by
    unfold Chebyshev.psi
    change ∑ m ∈ Finset.Ioc 0 B, ArithmeticFunction.vonMangoldt m -
        ∑ m ∈ Finset.Ioc 0 A, ArithmeticFunction.vonMangoldt m = _
    rw [← hunion_all, Finset.sum_union hdisj_all, add_sub_cancel_left]
  have hdisj_pr : Disjoint ((Finset.Ioc 0 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    lia
  have hunion_pr : (Finset.Ioc 0 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime =
      (Finset.Ioc 0 B).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by lia, by lia⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ A
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
  have htheta_sub : Chebyshev.theta (Real.exp v) - Chebyshev.theta (Real.exp u) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    unfold Chebyshev.theta
    change ∑ p ∈ (Finset.Ioc 0 B).filter Nat.Prime, Real.log (p : ℝ) -
        ∑ p ∈ (Finset.Ioc 0 A).filter Nat.Prime, Real.log (p : ℝ) = _
    rw [← hunion_pr, Finset.sum_union hdisj_pr, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun p hp =>
      (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [htheta_sub, hpsi_sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Ioc A B))
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem oddPrimeBinCount_le_of_psi (hPsi : PsiSchoenfeldBound19)
    {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    (oddPrimeBinCount u v : ℝ) ≤
      Real.exp v * ((1 - Real.exp (-(v - u))) +
        (199 / 5000 : ℝ) * Real.exp (-(v / 2)) *
          (v ^ 2 + u ^ 2 * Real.exp (-((v - u) / 2)))) / u := by
  have hu_pos : 0 < u := by linarith
  have h1 := oddPrimeBinCount_le_theta_div (hi := v) hu_pos
  rw [chebyshevBinTheta_eq_sub (by linarith) huv] at h1
  have h2 := chebyshev_theta_sub_le_psi_sub huv
  have hbv := abs_le.mp (hPsi (Real.exp v) (Real.exp_le_exp.mpr (hu.trans huv)))
  have hbu := abs_le.mp (hPsi (Real.exp u) (Real.exp_le_exp.mpr hu))
  rw [sqrt_exp_eq, Real.log_exp] at hbv hbu
  have hnum : Chebyshev.psi (Real.exp v) - Chebyshev.psi (Real.exp u) ≤
      Real.exp v - Real.exp u +
        (199 / 5000 : ℝ) * Real.exp (v / 2) * v ^ 2 +
        (199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2 := by
    linarith [hbv.2, hbu.1]
  have hfac : Real.exp v - Real.exp u +
        (199 / 5000 : ℝ) * Real.exp (v / 2) * v ^ 2 +
        (199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2 =
      Real.exp v * ((1 - Real.exp (-(v - u))) +
        (199 / 5000 : ℝ) * Real.exp (-(v / 2)) *
          (v ^ 2 + u ^ 2 * Real.exp (-((v - u) / 2)))) := by
    have he1 : Real.exp v * Real.exp (-(v - u)) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp v * Real.exp (-(v / 2)) = Real.exp (v / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (v / 2) * Real.exp (-((v - u) / 2)) = Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp v - Real.exp u +
            (199 / 5000 : ℝ) * Real.exp (v / 2) * v ^ 2 +
            (199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2
        = Real.exp v - Real.exp v * Real.exp (-(v - u)) +
            (199 / 5000 : ℝ) * (Real.exp v * Real.exp (-(v / 2))) * v ^ 2 +
            (199 / 5000 : ℝ) * ((Real.exp v * Real.exp (-(v / 2))) * Real.exp (-((v - u) / 2))) * u ^ 2 := by
          rw [he1, he2, he3]
      _ = _ := by ring
  rw [hfac] at hnum
  exact h1.trans (div_le_div_of_nonneg_right (h2.trans hnum) hu_pos.le)

private noncomputable def invNLogMid (t : ℝ) : ℝ := 1 / (t * Real.log t)

private lemma psi_nat_sub {m : ℕ} (hm : 1 ≤ m) :
    Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) =
      ArithmeticFunction.vonMangoldt m := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hm_eq : m = (m - 1) + 1 := by lia
  conv_lhs => arg 1; rw [hm_eq, Finset.sum_Ioc_succ_top (by lia)]
  rw [← hm_eq, add_sub_cancel_left]

private lemma invNLogMid_anti : AntitoneOn invNLogMid (Set.Ioi (1 : ℝ)) := by
  intro a ha b hb hab
  have ha1 : 1 < a := ha
  have ha0 : 0 < a := by linarith
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  unfold invNLogMid
  exact one_div_le_one_div_of_le (mul_pos ha0 hla) (mul_le_mul hab hlb hla.le (by linarith))

private lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => Real.log (Real.log x)) (invNLogMid t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := (Real.hasDerivAt_log ht0).log hlt
  refine h.congr_deriv ?_
  unfold invNLogMid
  field_simp [ht0, hlt]

private lemma sum_Ioc_invNLogMid_bounds {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - Real.log (Real.log ((A + 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ) ∧
      ∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ) ≤
        Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) := by
  have hstep_lo : ∀ m : ℕ, 3 ≤ m →
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) ≤
        invNLogMid (m : ℝ) := by
    intro m hm
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by lia)
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    let F : ℝ → ℝ := fun t => invNLogMid (m : ℝ) * (t - (m : ℝ)) - Real.log (Real.log t)
    have hderiv : ∀ t ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt F (invNLogMid (m : ℝ) - invNLogMid t) t := by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le hm1 ht.1
      have d1 : HasDerivAt (fun x => invNLogMid (m : ℝ) * (x - (m : ℝ))) (invNLogMid (m : ℝ)) t := by
        simpa using ((hasDerivAt_id t).sub_const (m : ℝ)).const_mul (invNLogMid (m : ℝ))
      exact d1.sub (hasDerivAt_log_log ht1)
    have hmono : MonotoneOn F (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      have hanti := invNLogMid_anti hm1 (lt_of_lt_of_le hm1 ht'.1) ht'.1
      linarith
    have hcmp := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [F] at hcmp
    have hm1eq : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hm1eq, mul_one, sub_self, mul_zero, zero_sub] at hcmp
    linarith
  have hstep_hi : ∀ m : ℕ, 3 ≤ m →
      invNLogMid (m : ℝ) ≤
        Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : (1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m - 1 by lia)
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    let F : ℝ → ℝ := fun t => Real.log (Real.log t) - invNLogMid (m : ℝ) * t
    have hderiv : ∀ t ∈ Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ),
        HasDerivAt F (invNLogMid t - invNLogMid (m : ℝ)) t := by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le hm1 ht.1
      have d2 : HasDerivAt (fun x => invNLogMid (m : ℝ) * x) (invNLogMid (m : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (invNLogMid (m : ℝ))
      exact (hasDerivAt_log_log ht1).sub d2
    have hmono : MonotoneOn F (Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      have hanti := invNLogMid_anti (lt_of_lt_of_le hm1 ht'.1) (lt_of_lt_of_le hm1 hle) ht'.2
      linarith
    have hcmp := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp [F] at hcmp
    have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    have hmul : invNLogMid (m : ℝ) * (m : ℝ) - invNLogMid (m : ℝ) * ((m - 1 : ℕ) : ℝ) =
        invNLogMid (m : ℝ) := by
      calc invNLogMid (m : ℝ) * (m : ℝ) - invNLogMid (m : ℝ) * ((m - 1 : ℕ) : ℝ)
          = invNLogMid (m : ℝ) * ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) := by ring
        _ = invNLogMid (m : ℝ) := by rw [hsub, mul_one]
    linarith
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hAk ih =>
    rw [Finset.sum_Ioc_succ_top hAk]
    have hk3 : 3 ≤ k + 1 := by lia
    have hlo := hstep_lo (k + 1) hk3
    have hhi := hstep_hi (k + 1) hk3
    rw [Nat.add_sub_cancel] at hhi
    exact ⟨by linarith [ih.1, hlo], by linarith [ih.2, hhi]⟩

private noncomputable def abelG (t : ℝ) : ℝ := -2 * ((Real.log t + 3) / Real.sqrt t)

private lemma hasDerivAt_abelG {t : ℝ} (ht : 0 < t) :
    HasDerivAt abelG ((Real.log t + 1) / (t * Real.sqrt t)) t := by
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have d_num : HasDerivAt (fun x => Real.log x + 3) (t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').add_const 3
  have d_den : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using Real.hasDerivAt_sqrt ht.ne'
  have d_div := d_num.div d_den hsq.ne'
  have d_all := d_div.const_mul (-2 : ℝ)
  refine d_all.congr_deriv ?_
  have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [hsq2]
  field_simp [ht.ne', hsq.ne']
  have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  nlinarith [hsq_mul]

private lemma abelG_mono : MonotoneOn abelG (Set.Ici (1 : ℝ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (fun t ht => (hasDerivAt_abelG (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_abelG (by linarith [Set.mem_Ici.mp (interior_subset ht)])).hasDerivWithinAt)
    (fun t ht => ?_)
  have ht1 : 1 ≤ t := interior_subset ht
  have ht0 : 0 < t := by linarith
  exact div_nonneg (by linarith [Real.log_nonneg ht1]) (mul_pos ht0 (Real.sqrt_pos.mpr ht0)).le

private lemma hasDerivAt_invNLogMid {t : ℝ} (ht : 1 < t) :
    HasDerivAt invNLogMid (-((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))) t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have d_prod : HasDerivAt (fun x => x * Real.log x) (Real.log t + 1) t := by
    have h : HasDerivAt (fun x => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0.ne')
    refine h.congr_deriv ?_
    rw [one_mul, mul_inv_cancel₀ ht0.ne']
  have hinv := d_prod.inv (mul_pos ht0 hlt).ne'
  have hfn : (fun x => x * Real.log x)⁻¹ = invNLogMid := by
    ext x; simp [invNLogMid, one_div]
  rw [hfn] at hinv
  refine hinv.congr_deriv ?_
  field_simp [ht0.ne', hlt.ne']

private lemma sqrt_log_sq_mul_invNLogMid_sub_le {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
        (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ)) ≤
      abelG ((n + 1 : ℕ) : ℝ) - abelG (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by lia)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  set K : ℝ := Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2
  let H : ℝ → ℝ := fun t => abelG t + K * invNLogMid t
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt H ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) *
        (Real.sqrt t * (Real.log t) ^ 2 - K)) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hn1 ht.1
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have h1 := hasDerivAt_abelG ht0
    have h2 := (hasDerivAt_invNLogMid ht1).const_mul K
    refine (h1.add h2).congr_deriv ?_
    have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    field_simp [ht0.ne', hlt.ne', hsq.ne']
    nlinarith [hsq_mul]
  have hmono : MonotoneOn H (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have ht1 : 1 < t := lt_of_lt_of_le hn1 ht'.1
    have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt ht'.1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log t := Real.log_le_log hn0 ht'.1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos hn1).le
    have hsq_log : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log t) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hK_le : K ≤ Real.sqrt t * (Real.log t) ^ 2 :=
      mul_le_mul hsq_le hsq_log (sq_nonneg _) (Real.sqrt_nonneg _)
    exact mul_nonneg
      (div_nonneg (by linarith [Real.log_pos ht1]) (by positivity))
      (by linarith)
  have hcmp := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp [H, K] at hcmp
  linarith

private lemma invNLogMid_sub_succ_le {n : ℕ} (hn : 3 ≤ n) :
    invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ) ≤
      2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by lia)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hn0).mpr this
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  let F : ℝ → ℝ := fun t => invNLogMid t + (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * t
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) -
        (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hn1 ht.1
    have d2 : HasDerivAt (fun x => (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * x)
        (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)))
    refine ((hasDerivAt_invNLogMid ht1).add d2).congr_deriv ?_
    ring
  have hmono : MonotoneOn F (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have ht' := interior_subset ht
    have ht1 : 1 < t := lt_of_lt_of_le hn1 ht'.1
    have hlt_ge1 : 1 ≤ Real.log t := hln_ge1.trans (Real.log_le_log hn0 ht'.1)
    have h1 : (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ 2 / (t ^ 2 * Real.log t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2l : 0 ≤ t ^ 2 * Real.log t := by positivity
      nlinarith [ht2l, hlt_ge1]
    have h2 : 2 / (t ^ 2 * Real.log t) ≤ 2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (pow_le_pow_left₀ hn0.le ht'.1 2) (Real.log_le_log hn0 ht'.1)
          (by linarith) (sq_nonneg t))
    linarith
  have hcmp := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp [F] at hcmp
  have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  have hmul : (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * ((n + 1 : ℕ) : ℝ) -
      (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * (n : ℝ) =
      2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    calc (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * ((n + 1 : ℕ) : ℝ) -
            (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * (n : ℝ)
        = (2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) * (((n + 1 : ℕ) : ℝ) - (n : ℝ)) := by ring
      _ = 2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by rw [hsub, mul_one]
  linarith

lemma exp_ge_178482300 {x : ℝ} (hx : 19 ≤ x) : (178482300 : ℝ) < Real.exp x :=
  lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hx)

private lemma exp_half_ge_13359 {x : ℝ} (hx : 19 ≤ x) : (13359 : ℝ) ≤ Real.exp (x / 2) := by
  have h1 : (13359 : ℝ) ^ 2 ≤ Real.exp x := by
    have := exp_ge_178482300 hx; nlinarith
  have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← hsq] at h1
  nlinarith [Real.exp_pos (x / 2)]

private lemma v_mul_v1_div_exp_half_le {x : ℝ} (hx : 19 ≤ x) :
    x * (x + 1) / Real.exp (x / 2) ≤ 1 := by
  rw [div_le_one (Real.exp_pos _)]
  have h5 := sum_pow_div_fact_le_exp (x := x / 2) (by linarith) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h5
  have hsq : 0 ≤ (x - 19) ^ 2 := sq_nonneg (x - 19)
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hpow4 : 361 * x ^ 2 ≤ x ^ 4 := by
    have : 19 ^ 2 ≤ x ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right this hx2
    linarith
  have hpow3 : 19 * x ^ 2 ≤ x ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hx hx2
    linarith
  nlinarith

private lemma abel_main_term_bd {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    |(∑ m ∈ Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)), invNLogMid (m : ℝ)) -
      Real.log (v / u)| ≤ (101 / 100 : ℝ) / (u * Real.exp u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hexp_u : (178482300 : ℝ) < Real.exp u := exp_ge_178482300 hu
  have hA_ge : 178482300 ≤ A := Nat.le_floor hexp_u.le
  have hB_ge : 178482300 ≤ B := hA_ge.trans hAB
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hAR : (178482300 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by lia)
  have hA_999 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
  have hlogB_le : Real.log (B : ℝ) ≤ v := by
    rw [← Real.log_exp v]; exact Real.log_le_log hB_pos hB_le
  have hu_sub_logA : u - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
    have h1 : Real.log (Real.exp u / (A : ℝ)) ≤ Real.exp u / (A : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
    rw [Real.log_div (Real.exp_pos u).ne' hA_pos.ne', Real.log_exp] at h1
    have h2 : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by
      field_simp [hA_pos.ne']
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hA_pos.le)
  have hlogA_999 : (999 / 1000 : ℝ) * u ≤ Real.log (A : ℝ) := by
    have : 1 / (A : ℝ) ≤ (1 / 1000 : ℝ) * u := by rw [div_le_iff₀ hA_pos]; nlinarith
    linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by lia))
  have hinvA_le : invNLogMid (A : ℝ) ≤ (101 / 100 : ℝ) / (u * Real.exp u) := by
    unfold invNLogMid
    rw [div_le_div_iff₀ (mul_pos hA_pos hlogA_pos) (by positivity)]
    have hmul := mul_le_mul hA_999 hlogA_999 (by positivity) hA_pos.le
    nlinarith [Real.exp_pos u]
  have hb := sum_Ioc_invNLogMid_bounds (by lia) hAB
  rw [Real.log_div (by linarith) (by linarith), abs_le]
  constructor
  · have hB1 : Real.exp v < ((B + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (Real.exp v)
    have hlogB1 : v < Real.log ((B + 1 : ℕ) : ℝ) := by
      rw [← Real.log_exp v]; exact Real.log_lt_log (Real.exp_pos v) hB1
    have hllB1 : Real.log v ≤ Real.log (Real.log ((B + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) hlogB1.le
    have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos A)
    have hlogA1_pos : 0 < Real.log ((A + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < A + 1 by lia))
    have hlogA1_sub : Real.log ((A + 1 : ℕ) : ℝ) - u ≤ 1 / Real.exp u := by
      have h1 : Real.log (((A + 1 : ℕ) : ℝ) / Real.exp u) ≤
          ((A + 1 : ℕ) : ℝ) / Real.exp u - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hA1_pos (Real.exp_pos u))
      rw [Real.log_div hA1_pos.ne' (Real.exp_pos u).ne', Real.log_exp] at h1
      have h2 : ((A + 1 : ℕ) : ℝ) / Real.exp u - 1 = (((A : ℝ) + 1) - Real.exp u) / Real.exp u := by
        push_cast; field_simp [(Real.exp_pos u).ne']
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) (Real.exp_pos u).le)
    have hllA1_sub : Real.log (Real.log ((A + 1 : ℕ) : ℝ)) - Real.log u ≤ 1 / (u * Real.exp u) := by
      have h1 : Real.log (Real.log ((A + 1 : ℕ) : ℝ) / u) ≤
          Real.log ((A + 1 : ℕ) : ℝ) / u - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogA1_pos (by linarith))
      rw [Real.log_div hlogA1_pos.ne' (by linarith)] at h1
      have h2 : Real.log ((A + 1 : ℕ) : ℝ) / u - 1 = (Real.log ((A + 1 : ℕ) : ℝ) - u) / u := by
        field_simp [(show u ≠ 0 by linarith)]
      rw [h2] at h1
      calc Real.log (Real.log ((A + 1 : ℕ) : ℝ)) - Real.log u
          ≤ (Real.log ((A + 1 : ℕ) : ℝ) - u) / u := h1
        _ ≤ (1 / Real.exp u) / u := div_le_div_of_nonneg_right hlogA1_sub (by linarith)
        _ = 1 / (u * Real.exp u) := by ring
    have h101 : 1 / (u * Real.exp u) ≤ (101 / 100 : ℝ) / (u * Real.exp u) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [hb.1, hllB1, hllA1_sub, h101]
  · have hllB : Real.log (Real.log (B : ℝ)) ≤ Real.log v :=
      Real.log_le_log hlogB_pos hlogB_le
    have hllA : Real.log u - Real.log (Real.log (A : ℝ)) ≤ invNLogMid (A : ℝ) := by
      have h1 : Real.log (u / Real.log (A : ℝ)) ≤ u / Real.log (A : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) hlogA_pos)
      rw [Real.log_div (by linarith) hlogA_pos.ne'] at h1
      have h2 : u / Real.log (A : ℝ) - 1 = (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp [hlogA_pos.ne']
      rw [h2] at h1
      calc Real.log u - Real.log (Real.log (A : ℝ))
          ≤ (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := h1
        _ ≤ (1 / (A : ℝ)) / Real.log (A : ℝ) := div_le_div_of_nonneg_right hu_sub_logA hlogA_pos.le
        _ = invNLogMid (A : ℝ) := by unfold invNLogMid; ring
    linarith [hb.2, hllB, hllA, hinvA_le]

private lemma abel_end_term_bd (hPsi : PsiSchoenfeldBound19) {w : ℝ} (hw : 19 ≤ w) :
    |(Chebyshev.psi ((Nat.floor (Real.exp w) : ℕ) : ℝ) - (Nat.floor (Real.exp w) : ℝ)) *
        invNLogMid ((Nat.floor (Real.exp w) : ℕ) : ℝ)| ≤
      (199 / 5000 : ℝ) * w * Real.exp (-(w / 2)) + (106 / 100 : ℝ) / (w * Real.exp w) := by
  set N := Nat.floor (Real.exp w)
  have hexp_w : (178482300 : ℝ) < Real.exp w := exp_ge_178482300 hw
  have hN_ge : 178482300 ≤ N := Nat.le_floor hexp_w.le
  have hN_le : (N : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hN_gt : Real.exp w - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp w)]
  have hNR : (178482300 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN999 : (999 / 1000 : ℝ) * Real.exp w ≤ (N : ℝ) := by linarith
  have hw_sub : w - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
    have h1 : Real.log (Real.exp w / (N : ℝ)) ≤ Real.exp w / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos w) hN_pos)
    rw [Real.log_div (Real.exp_pos w).ne' hN_pos.ne', Real.log_exp] at h1
    have h2 : Real.exp w / (N : ℝ) - 1 = (Real.exp w - (N : ℝ)) / (N : ℝ) := by
      field_simp [hN_pos.ne']
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hN_pos.le)
  have hlogN999 : (999 / 1000 : ℝ) * w ≤ Real.log (N : ℝ) := by
    have : 1 / (N : ℝ) ≤ (1 / 1000 : ℝ) * w := by rw [div_le_iff₀ hN_pos]; nlinarith
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hRN : |Chebyshev.psi (N : ℝ) - (N : ℝ)| ≤ (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 + 1 := by
    have hpsiN : Chebyshev.psi (N : ℝ) = Chebyshev.psi (Real.exp w) := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]
    have h1 := hPsi (Real.exp w) (Real.exp_le_exp.mpr hw)
    rw [sqrt_exp_eq, Real.log_exp] at h1
    rw [hpsiN]
    have hsub : Chebyshev.psi (Real.exp w) - (N : ℝ) =
        (Chebyshev.psi (Real.exp w) - Real.exp w) + (Real.exp w - (N : ℝ)) := by ring
    rw [hsub]
    have htri := abs_add_le (Chebyshev.psi (Real.exp w) - Real.exp w) (Real.exp w - (N : ℝ))
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp w - (N : ℝ))] at htri
    linarith
  have hinvN_nn : 0 ≤ invNLogMid (N : ℝ) := by unfold invNLogMid; positivity
  rw [abs_mul, abs_of_nonneg hinvN_nn]
  have hinvN_le : invNLogMid (N : ℝ) ≤ (101 / 100 : ℝ) / (w * Real.exp w) := by
    unfold invNLogMid
    rw [div_le_div_iff₀ (mul_pos hN_pos hlogN_pos) (by positivity)]
    have hm := mul_le_mul hN999 hlogN999 (by positivity) hN_pos.le
    nlinarith [Real.exp_pos w]
  have hdiff_inv : invNLogMid (N : ℝ) - 1 / (w * Real.exp w) ≤
      (w + 1) / ((N : ℝ) * Real.log (N : ℝ) * (w * Real.exp w)) := by
    unfold invNLogMid
    rw [div_sub_div _ _ (mul_pos hN_pos hlogN_pos).ne' (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : w * Real.exp w - (N : ℝ) * Real.log (N : ℝ) =
        w * (Real.exp w - (N : ℝ)) + (N : ℝ) * (w - Real.log (N : ℝ)) := by ring
    have h2 : (N : ℝ) * (w - Real.log (N : ℝ)) ≤ 1 := by
      calc (N : ℝ) * (w - Real.log (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hw_sub hN_pos.le
        _ = 1 := mul_one_div_cancel hN_pos.ne'
    nlinarith
  have hprod_eq : (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 * (1 / (w * Real.exp w)) =
      (199 / 5000 : ℝ) * w * Real.exp (-(w / 2)) := by
    have he : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
      rw [← Real.exp_add]; congr 1; ring
    have hen : Real.exp (-(w / 2)) = (Real.exp (w / 2))⁻¹ := Real.exp_neg (w / 2)
    rw [hen]
    field_simp [(Real.exp_pos (w / 2)).ne', (Real.exp_pos w).ne', (show w ≠ 0 by linarith)]
    nlinarith [he]
  have hcorr : (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 *
      (invNLogMid (N : ℝ) - 1 / (w * Real.exp w)) ≤ (5 / 100 : ℝ) / (w * Real.exp w) := by
    have h1 : (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 *
        ((w + 1) / ((N : ℝ) * Real.log (N : ℝ) * (w * Real.exp w))) =
        ((199 / 5000 : ℝ) * (w * (w + 1) / Real.exp (w / 2)) *
          ((Real.exp w / (N : ℝ)) * (w / Real.log (N : ℝ)))) / (w * Real.exp w) := by
      have he : Real.exp (w / 2) * Real.exp (w / 2) = Real.exp w := by
        rw [← Real.exp_add]; congr 1; ring
      field_simp [hN_pos.ne', hlogN_pos.ne', (Real.exp_pos w).ne', (Real.exp_pos (w / 2)).ne',
        (show w ≠ 0 by linarith)]
      nlinarith [he]
    have h2 : (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 *
        (invNLogMid (N : ℝ) - 1 / (w * Real.exp w)) ≤
        ((199 / 5000 : ℝ) * (w * (w + 1) / Real.exp (w / 2)) *
          ((Real.exp w / (N : ℝ)) * (w / Real.log (N : ℝ)))) / (w * Real.exp w) := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hdiff_inv (by positivity)
    have hr1 : Real.exp w / (N : ℝ) ≤ 1000 / 999 := by rw [div_le_iff₀ hN_pos]; linarith
    have hr2 : w / Real.log (N : ℝ) ≤ 1000 / 999 := by rw [div_le_iff₀ hlogN_pos]; linarith
    have hr3 : w * (w + 1) / Real.exp (w / 2) ≤ 1 := v_mul_v1_div_exp_half_le hw
    have hnum_le : (199 / 5000 : ℝ) * (w * (w + 1) / Real.exp (w / 2)) *
        ((Real.exp w / (N : ℝ)) * (w / Real.log (N : ℝ))) ≤ 5 / 100 := by
      have h12 : (Real.exp w / (N : ℝ)) * (w / Real.log (N : ℝ)) ≤ (1000 / 999) * (1000 / 999) :=
        mul_le_mul hr1 hr2 (by positivity) (by norm_num)
      have h3' : 0 ≤ w * (w + 1) / Real.exp (w / 2) := by positivity
      nlinarith
    exact h2.trans (div_le_div_of_nonneg_right hnum_le (by positivity))
  have hmul_le := mul_le_mul_of_nonneg_right hRN hinvN_nn
  have hmul_split : ((199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 + 1) * invNLogMid (N : ℝ) =
      (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 * (1 / (w * Real.exp w)) +
      (199 / 5000 : ℝ) * Real.exp (w / 2) * w ^ 2 * (invNLogMid (N : ℝ) - 1 / (w * Real.exp w)) +
      invNLogMid (N : ℝ) := by ring
  have hadd : (5 / 100 : ℝ) / (w * Real.exp w) + (101 / 100 : ℝ) / (w * Real.exp w) =
      (106 / 100 : ℝ) / (w * Real.exp w) := by ring
  linarith

private lemma abel_interior_bd (hPsi : PsiSchoenfeldBound19) {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    |∑ n ∈ Finset.Ico (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)),
        (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))| ≤
      (199 / 5000 : ℝ) * (2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2)))) +
        1 / (u * Real.exp u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hexp_u : (178482300 : ℝ) < Real.exp u := exp_ge_178482300 hu
  have hA_ge : 178482300 ≤ A := Nat.le_floor hexp_u.le
  have hB_ge : 178482300 ≤ B := hA_ge.trans hAB
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hAR : (178482300 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA_999 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
  have hlogA_999 : (999 / 1000 : ℝ) * u ≤ Real.log (A : ℝ) := by
    have h1 : Real.log (Real.exp u / (A : ℝ)) ≤ Real.exp u / (A : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
    rw [Real.log_div (Real.exp_pos u).ne' hA_pos.ne', Real.log_exp] at h1
    have h2 : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by
      field_simp [hA_pos.ne']
    rw [h2] at h1
    have hsub : u - Real.log (A : ℝ) ≤ 1 / (A : ℝ) :=
      h1.trans (div_le_div_of_nonneg_right (by linarith) hA_pos.le)
    have : 1 / (A : ℝ) ≤ (1 / 1000 : ℝ) * u := by rw [div_le_iff₀ hA_pos]; nlinarith
    linarith
  by_cases hAB_eq : A = B
  · rw [hAB_eq]; simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]
    have hGu_le_Gv : abelG (Real.exp u) ≤ abelG (Real.exp v) :=
      abelG_mono (Real.one_le_exp (by linarith)) (Real.one_le_exp (by linarith))
        (Real.exp_le_exp.mpr huv)
    have hG_diff : abelG (Real.exp v) - abelG (Real.exp u) =
        2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2))) := by
      unfold abelG
      rw [Real.log_exp, Real.log_exp, sqrt_exp_eq, sqrt_exp_eq, Real.exp_neg, Real.exp_neg]
      ring
    have hnn : 0 ≤ 2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2))) := by linarith
    positivity
  · have hAB_lt : A < B := lt_of_le_of_ne hAB hAB_eq
    rw [Finset.sum_eq_sum_Ico_succ_bot hAB_lt]
    have hRA : |Chebyshev.psi (A : ℝ) - (A : ℝ)| ≤ (199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2 + 1 := by
      have hpsiA : Chebyshev.psi (A : ℝ) = Chebyshev.psi (Real.exp u) := by
        unfold Chebyshev.psi; rw [Nat.floor_natCast]
      have h1 := hPsi (Real.exp u) (Real.exp_le_exp.mpr hu)
      rw [sqrt_exp_eq, Real.log_exp] at h1
      rw [hpsiA]
      have hsub : Chebyshev.psi (Real.exp u) - (A : ℝ) =
          (Chebyshev.psi (Real.exp u) - Real.exp u) + (Real.exp u - (A : ℝ)) := by ring
      rw [hsub]
      have htri := abs_add_le (Chebyshev.psi (Real.exp u) - Real.exp u) (Real.exp u - (A : ℝ))
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp u - (A : ℝ))] at htri
      linarith
    have htermA : |(Chebyshev.psi (A : ℝ) - (A : ℝ)) *
          (invNLogMid (A : ℝ) - invNLogMid ((A + 1 : ℕ) : ℝ))| ≤ 1 / (u * Real.exp u) := by
      have hdiff_nn : 0 ≤ invNLogMid (A : ℝ) - invNLogMid ((A + 1 : ℕ) : ℝ) := by
        have h1A : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (show 1 < A by lia)
        have h1A1 : (1 : ℝ) < ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < A + 1 by lia)
        have hAA1 : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
        have := invNLogMid_anti (Set.mem_Ioi.mpr h1A) (Set.mem_Ioi.mpr h1A1) hAA1
        linarith
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      have hd := invNLogMid_sub_succ_le (n := A) (by lia)
      have h1 := mul_le_mul hRA hd hdiff_nn (by positivity)
      have hden : (99 / 100 : ℝ) * (Real.exp u) ^ 2 * u ≤ (A : ℝ) ^ 2 * Real.log (A : ℝ) := by
        have hAsq : (998 / 1000 : ℝ) * (Real.exp u) ^ 2 ≤ (A : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hA_999 2
          nlinarith [sq_nonneg (Real.exp u)]
        have hm := mul_le_mul hAsq hlogA_999 (by positivity) (sq_nonneg (A : ℝ))
        nlinarith [sq_nonneg (Real.exp u)]
      have hu2_le : ((199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2 + 1) * 2 ≤
          (99 / 100 : ℝ) * Real.exp u := by
        have h2' : u * (u + 1) ≤ Real.exp (u / 2) :=
          (div_le_one (Real.exp_pos (u / 2))).mp (v_mul_v1_div_exp_half_le hu)
        have h3' : u ^ 2 ≤ Real.exp (u / 2) := by nlinarith
        have hesq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        have h4' : Real.exp (u / 2) * u ^ 2 ≤ Real.exp u := by
          calc Real.exp (u / 2) * u ^ 2 ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
                mul_le_mul_of_nonneg_left h3' (Real.exp_pos _).le
            _ = Real.exp u := hesq
        nlinarith [Real.exp_pos u]
      have h2 : ((199 / 5000 : ℝ) * Real.exp (u / 2) * u ^ 2 + 1) *
          (2 / ((A : ℝ) ^ 2 * Real.log (A : ℝ))) ≤ 1 / (u * Real.exp u) := by
        have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hu2_le (show 0 ≤ u * Real.exp u by positivity)
        have heq : (99 / 100 : ℝ) * Real.exp u * (u * Real.exp u) =
            (99 / 100 : ℝ) * (Real.exp u) ^ 2 * u := by ring
        linarith
      exact h1.trans h2
    have hrest : |∑ n ∈ Finset.Ico (A + 1) B,
          (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))| ≤
        (199 / 5000 : ℝ) * (2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2)))) := by
      calc |∑ n ∈ Finset.Ico (A + 1) B,
              (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Finset.Ico (A + 1) B,
              |(Chebyshev.psi (n : ℝ) - (n : ℝ)) * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (A + 1) B,
              (199 / 5000 : ℝ) * (abelG ((n + 1 : ℕ) : ℝ) - abelG (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnA1 : A + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_gt_exp : Real.exp u < (n : ℝ) := by
              have : ((A + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnA1
              push_cast at this; linarith [Nat.lt_floor_add_one (Real.exp u)]
            have hRn := hPsi (n : ℝ) ((Real.exp_le_exp.mpr hu).trans hn_gt_exp.le)
            have hdiff_nn : 0 ≤ invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ) := by
              have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by lia)
              have h1n1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by lia)
              have hnn1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
              have := invNLogMid_anti (Set.mem_Ioi.mpr h1n) (Set.mem_Ioi.mpr h1n1) hnn1
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            have hstep := sqrt_log_sq_mul_invNLogMid_sub_le (n := n) (by lia)
            calc |Chebyshev.psi (n : ℝ) - (n : ℝ)| *
                    (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))
                ≤ ((199 / 5000 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) *
                    (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hRn hdiff_nn
              _ = (199 / 5000 : ℝ) * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                    (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))) := by ring
              _ ≤ (199 / 5000 : ℝ) * (abelG ((n + 1 : ℕ) : ℝ) - abelG (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (199 / 5000 : ℝ) * ∑ n ∈ Finset.Ico (A + 1) B,
              (abelG ((n + 1 : ℕ) : ℝ) - abelG (n : ℝ)) := by rw [Finset.mul_sum]
        _ = (199 / 5000 : ℝ) * (abelG (B : ℝ) - abelG ((A + 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_Ico_sub (fun k => abelG (k : ℝ)) hAB_lt]
        _ ≤ (199 / 5000 : ℝ) * (abelG (Real.exp v) - abelG (Real.exp u)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hGB : abelG (B : ℝ) ≤ abelG (Real.exp v) :=
              abelG_mono (Set.mem_Ici.mpr (by exact_mod_cast (show 1 ≤ B by lia)))
                (Set.mem_Ici.mpr (Real.one_le_exp (by linarith))) hB_le
            have hGA : abelG (Real.exp u) ≤ abelG ((A + 1 : ℕ) : ℝ) :=
              abelG_mono (Set.mem_Ici.mpr (Real.one_le_exp (by linarith)))
                (Set.mem_Ici.mpr (by exact_mod_cast (show 1 ≤ A + 1 by lia)))
                (by push_cast; exact (Nat.lt_floor_add_one (Real.exp u)).le)
            linarith
        _ = (199 / 5000 : ℝ) * (2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2)))) := by
            congr 1; unfold abelG
            rw [Real.log_exp, Real.log_exp, sqrt_exp_eq, sqrt_exp_eq, Real.exp_neg, Real.exp_neg]
            ring
    have htri := abs_add_le
      ((Chebyshev.psi (A : ℝ) - (A : ℝ)) * (invNLogMid (A : ℝ) - invNLogMid ((A + 1 : ℕ) : ℝ)))
      (∑ n ∈ Finset.Ico (A + 1) B,
        (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ)))
    linarith

theorem abs_sum_vonMangoldt_div_sub_log_div_le_of_psi (hPsi : PsiSchoenfeldBound19)
    {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    |∑ m ∈ Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) -
      Real.log (v / u)| ≤
      (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
        6 / (u * Real.exp u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  let R : ℕ → ℝ := fun n => Chebyshev.psi (n : ℝ) - (n : ℝ)
  have hsplit : ∑ m ∈ Finset.Ioc A B,
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      (∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) +
      (R B * invNLogMid (B : ℝ) - R A * invNLogMid (A : ℝ)) +
      (∑ n ∈ Finset.Ico A B, R n * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))) := by
    have hlhs : ∑ m ∈ Finset.Ioc A B,
          ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
        (∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) +
        ∑ m ∈ Finset.Ioc A B, (R m - R (m - 1)) * invNLogMid (m : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
      have hps := psi_nat_sub hm1
      have hR : R m - R (m - 1) = ArithmeticFunction.vonMangoldt m - 1 := by
        have hsub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
        dsimp [R]; linarith [hps, hsub_cast]
      rw [hR]; unfold invNLogMid; ring
    rw [hlhs, abel_sum_Ioc R (fun n => invNLogMid (n : ℝ)) hAB]
    ring
  have hmain_bd := abel_main_term_bd hu huv
  have hbd_A := abel_end_term_bd hPsi hu
  have hbd_B0 := abel_end_term_bd hPsi (hu.trans huv)
  have hv_exp_ge : u * Real.exp u ≤ v * Real.exp v :=
    mul_le_mul huv (Real.exp_le_exp.mpr huv) (Real.exp_pos u).le (by linarith)
  have hbd_B : |R B * invNLogMid (B : ℝ)| ≤
      (199 / 5000 : ℝ) * v * Real.exp (-(v / 2)) + (106 / 100 : ℝ) / (u * Real.exp u) := by
    have h2 : (106 / 100 : ℝ) / (v * Real.exp v) ≤ (106 / 100 : ℝ) / (u * Real.exp u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hv_exp_ge
    linarith [hbd_B0, h2]
  have hint_bd := abel_interior_bd hPsi hu huv
  rw [hsplit]
  have hrearr : (∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) +
        (R B * invNLogMid (B : ℝ) - R A * invNLogMid (A : ℝ)) +
        (∑ n ∈ Finset.Ico A B, R n * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))) -
        Real.log (v / u) =
      ((∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) - Real.log (v / u)) +
      (R B * invNLogMid (B : ℝ) - R A * invNLogMid (A : ℝ)) +
      (∑ n ∈ Finset.Ico A B, R n * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ))) := by ring
  rw [hrearr]
  have ht1 := abs_add_le
    (((∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) - Real.log (v / u)) +
      (R B * invNLogMid (B : ℝ) - R A * invNLogMid (A : ℝ)))
    (∑ n ∈ Finset.Ico A B, R n * (invNLogMid (n : ℝ) - invNLogMid ((n + 1 : ℕ) : ℝ)))
  have ht2 := abs_add_le
    ((∑ m ∈ Finset.Ioc A B, invNLogMid (m : ℝ)) - Real.log (v / u))
    (R B * invNLogMid (B : ℝ) - R A * invNLogMid (A : ℝ))
  have ht3 := abs_sub (R B * invNLogMid (B : ℝ)) (R A * invNLogMid (A : ℝ))
  have hcombine :
      (199 / 5000 : ℝ) * v * Real.exp (-(v / 2)) +
      (199 / 5000 : ℝ) * u * Real.exp (-(u / 2)) +
      (199 / 5000 : ℝ) * (2 * ((u + 3) * Real.exp (-(u / 2)) - (v + 3) * Real.exp (-(v / 2)))) =
      (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) := by ring
  have hdisc : (101 / 100 : ℝ) / (u * Real.exp u) + (106 / 100 : ℝ) / (u * Real.exp u) +
      (106 / 100 : ℝ) / (u * Real.exp u) + 1 / (u * Real.exp u) ≤ 6 / (u * Real.exp u) := by
    have : (101 / 100 : ℝ) / (u * Real.exp u) + (106 / 100 : ℝ) / (u * Real.exp u) +
        (106 / 100 : ℝ) / (u * Real.exp u) + 1 / (u * Real.exp u) =
        (413 / 100 : ℝ) / (u * Real.exp u) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

private lemma oddPrimeBinInvMass_eq_prime_vonMangoldt {u v : ℝ} (hu : 1 ≤ u) :
    oddPrimeBinInvMass u v =
      ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) := by
  unfold oddPrimeBinInvMass
  rw [oddPrimesInBin_eq_primesInBin_of_ge_one hu]
  unfold primesInBin primesIoc
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
  have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  field_simp [hlp]

theorem oddPrimeBinMass_le_of_psi (hPsi : PsiSchoenfeldBound19)
    {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) (hstep : v ≤ u + 1) :
    oddPrimeBinMass u v ≤
      Real.log (v / u) +
        (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
        8 / (u * Real.exp u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hinv_le_lam : oddPrimeBinInvMass u v ≤
      ∑ m ∈ Finset.Ioc A B, ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [oddPrimeBinInvMass_eq_prime_vonMangoldt (by linarith)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Ioc A B)) ?_
    intro m hm _
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      have hA : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
      have := (Finset.mem_Ioc.mp hm).1
      exact_mod_cast (show 1 < m by lia)
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_pos (by linarith) (Real.log_pos hm1)).le
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi hu huv)).2
  have hinv_ub : oddPrimeBinInvMass u v ≤
      Real.log (v / u) +
        (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) +
        6 / (u * Real.exp u) := by linarith
  have hsq_le_inv : oddPrimeBinSquareMass u v ≤ oddPrimeBinInvMass u v / (Real.exp u - 1) := by
    have hexp_u : (178482300 : ℝ) < Real.exp u := exp_ge_178482300 hu
    unfold oddPrimeBinSquareMass oddPrimeBinInvMass
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases mem_oddPrimesInBin_iff.mp hp with ⟨hlo, _, _, hp2⟩
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by lia)
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hdiv : (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = (1 / (p : ℝ)) / ((p : ℝ) - 1) := by
      field_simp [hp0.ne', hpm1.ne']
    rw [hdiv]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hinv_le_small : oddPrimeBinInvMass u v ≤ (19 / 10 : ℝ) / u := by
    have hlog_le : Real.log (v / u) ≤ 1 / u := by
      have h1 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      have h2 : v / u - 1 = (v - u) / u := by field_simp [(show u ≠ 0 by linarith)]
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
    have h3u6 : (3 * u + 6) * Real.exp (-(u / 2)) ≤ (4 * u) / Real.exp (u / 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have herr_le : (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) ≤
        (1 / 2 : ℝ) / u := by
      have hsub_nn : 0 ≤ (v + 6) * Real.exp (-(v / 2)) := mul_nonneg (by linarith) (Real.exp_pos _).le
      have h1 : (3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2)) ≤
          4 * u / Real.exp (u / 2) := by linarith
      have hu2 : u * (u + 1) ≤ Real.exp (u / 2) :=
        (div_le_one (Real.exp_pos (u / 2))).mp (v_mul_v1_div_exp_half_le hu)
      have h2 : (4 * u / Real.exp (u / 2)) * u ≤ 4 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      have h3 : 4 * u / Real.exp (u / 2) ≤ 4 / u := (le_div_iff₀ (by linarith)).mpr h2
      have h4 : (199 / 5000 : ℝ) * (4 / u) ≤ (1 / 2 : ℝ) / u := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    have h6_le : 6 / (u * Real.exp u) ≤ (1 / 10 : ℝ) / u := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have := exp_ge_178482300 hu; nlinarith
    have hcomb : 1 / u + (1 / 2 : ℝ) / u + (1 / 10 : ℝ) / u ≤ (19 / 10 : ℝ) / u := by
      rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  have hsq_ub : oddPrimeBinSquareMass u v ≤ 2 / (u * Real.exp u) := by
    have hexp_u : (178482300 : ℝ) < Real.exp u := exp_ge_178482300 hu
    calc oddPrimeBinSquareMass u v
        ≤ oddPrimeBinInvMass u v / (Real.exp u - 1) := hsq_le_inv
      _ ≤ ((19 / 10 : ℝ) / u) / (Real.exp u - 1) :=
          div_le_div_of_nonneg_right hinv_le_small (by linarith)
      _ = (19 / 10 : ℝ) / (u * (Real.exp u - 1)) := div_div _ _ _
      _ ≤ 2 / (u * Real.exp u) := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
  have hdiff := oddPrimeBinMass_sub_invMass_eq_squareMass u v
  have h62 : 6 / (u * Real.exp u) + 2 / (u * Real.exp u) = 8 / (u * Real.exp u) := by ring
  linarith

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] {f : α → ℝ} {s₁ s₂ : Finset α}
    (hnn : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hnn x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le fun x _ => hnn x).trans (add_le_add le_rfl ih)

private def coprime30Res : Finset ℕ := (Finset.Ioc 0 30).filter (fun r => Nat.Coprime r 30)

private lemma coprime30Res_card : coprime30Res.card = 8 := by decide

private lemma primesIoc_block30_card_le (q : ℕ) (hq : 1 ≤ q) :
    (primesIoc (30 * q) (30 * (q + 1))).card ≤ 8 := by
  have hsub : primesIoc (30 * q) (30 * (q + 1)) ⊆ coprime30Res.image (fun r => 30 * q + r) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp1, hp2⟩
    refine Finset.mem_image.mpr ⟨p - 30 * q, ?_, by lia⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, ?_⟩
    have hp_cop : Nat.Coprime p 30 :=
      hpr.coprime_iff_not_dvd.mpr fun hdvd =>
        absurd (Nat.le_of_dvd (by decide : 0 < 30) hdvd) (by lia)
    have hmod : p = (p - 30 * q) + q * 30 := by lia
    rw [hmod] at hp_cop
    exact (Nat.coprime_add_mul_right_left (p - 30 * q) 30 q).mp hp_cop
  calc (primesIoc (30 * q) (30 * (q + 1))).card
      ≤ (coprime30Res.image (fun r => 30 * q + r)).card := Finset.card_le_card hsub
    _ ≤ coprime30Res.card := Finset.card_image_le
    _ = 8 := coprime30Res_card

private lemma sum_primesIoc_inv_sq_le_mod30 {X Y : ℕ} (hX : 13350 ≤ X) (hXY : X ≤ Y) :
    (1 / 2 : ℝ) * ∑ p ∈ primesIoc X Y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (134 / 1000 : ℝ) * (1 / (X : ℝ) - 1 / (Y : ℝ)) + 8 / ((X : ℝ) ^ 2) := by
  set q₀ := X / 30
  set q₁ := Y / 30
  have hq₀ : 445 ≤ q₀ := by dsimp [q₀]; lia
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by lia)
  let S_first := (primesIoc X Y).filter (fun p => p ≤ 30 * (q₀ + 1))
  let S_last := (primesIoc X Y).filter (fun p => 30 * q₁ < p)
  let S_mid := (primesIoc X Y).filter (fun p => 30 * (q₀ + 1) < p ∧ p ≤ 30 * q₁)
  have hsplit_sub : primesIoc X Y ⊆ S_first ∪ (S_mid ∪ S_last) := by
    intro p hp
    by_cases h1 : p ≤ 30 * (q₀ + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · by_cases h2 : 30 * q₁ < p
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, by lia, by lia⟩))
  have hsum_le : ∑ p ∈ primesIoc X Y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (∑ p ∈ S_first, (1 : ℝ) / ((p : ℝ) ^ 2)) +
      (∑ p ∈ S_mid, (1 : ℝ) / ((p : ℝ) ^ 2)) +
      (∑ p ∈ S_last, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
      hsplit_sub fun _ _ _ => by positivity
    have h2 := finset_sum_union_le (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
      (s₁ := S_first) (s₂ := S_mid ∪ S_last) (fun _ _ => by positivity)
    have h3 := finset_sum_union_le (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
      (s₁ := S_mid) (s₂ := S_last) (fun _ _ => by positivity)
    linarith
  have hfirst_bd : ∑ p ∈ S_first, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 8 / ((X : ℝ) ^ 2) := by
    have hsub : S_first ⊆ primesIoc (30 * q₀) (30 * (q₀ + 1)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hle⟩
      rcases Finset.mem_filter.mp hp' with ⟨hpIoc, hpr⟩
      have := (Finset.mem_Ioc.mp hpIoc).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp [q₀] at *; lia, hle⟩, hpr⟩
    have hcard : S_first.card ≤ 8 :=
      (Finset.card_le_card hsub).trans (primesIoc_block30_card_le q₀ (by lia))
    calc ∑ p ∈ S_first, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ _p ∈ S_first, (1 : ℝ) / ((X : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpX : (X : ℝ) < (p : ℝ) := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hX_pos.le hpX.le 2)
      _ = (S_first.card : ℝ) / ((X : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 8 / ((X : ℝ) ^ 2) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hlast_bd : ∑ p ∈ S_last, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 8 / ((X : ℝ) ^ 2) := by
    have hsub : S_last ⊆ primesIoc (30 * q₁) (30 * (q₁ + 1)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hgt⟩
      rcases Finset.mem_filter.mp hp' with ⟨hpIoc, hpr⟩
      have := (Finset.mem_Ioc.mp hpIoc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by dsimp [q₁] at *; lia⟩, hpr⟩
    have hcard : S_last.card ≤ 8 :=
      (Finset.card_le_card hsub).trans (primesIoc_block30_card_le q₁ (by dsimp [q₁]; lia))
    calc ∑ p ∈ S_last, (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ _p ∈ S_last, (1 : ℝ) / ((X : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpX : (X : ℝ) < (p : ℝ) := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            exact_mod_cast this
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hX_pos.le hpX.le 2)
      _ = (S_last.card : ℝ) / ((X : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 8 / ((X : ℝ) ^ 2) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hmid_bd : ∑ p ∈ S_mid, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (268 / 1000 : ℝ) * (1 / (X : ℝ) - 1 / (Y : ℝ)) := by
    have hmid_sub : S_mid ⊆ (Finset.Ico (q₀ + 1) q₁).biUnion (fun q => primesIoc (30 * q) (30 * (q + 1))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hgt, hle⟩
      have hpr := (Finset.mem_filter.mp hp').2
      refine Finset.mem_biUnion.mpr ⟨(p - 1) / 30, Finset.mem_Ico.mpr ⟨by lia, by lia⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, hpr⟩⟩
    have hstep1 : ∑ p ∈ S_mid, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        ∑ q ∈ Finset.Ico (q₀ + 1) q₁, ∑ p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / ((p : ℝ) ^ 2) := by
      calc ∑ p ∈ S_mid, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ p ∈ (Finset.Ico (q₀ + 1) q₁).biUnion (fun q => primesIoc (30 * q) (30 * (q + 1))),
              (1 : ℝ) / ((p : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
              hmid_sub fun _ _ _ => by positivity
        _ ≤ _ := finset_sum_biUnion_le (fun _ => by positivity)
    have hblock : ∀ q ∈ Finset.Ico (q₀ + 1) q₁,
        ∑ p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / ((p : ℝ) ^ 2) ≤
          (268 / 1000 : ℝ) * (1 / ((30 * q : ℕ) : ℝ) - 1 / ((30 * (q + 1) : ℕ) : ℝ)) := by
      intro q hq
      have hq445 : 445 ≤ q := by have := (Finset.mem_Ico.mp hq).1; lia
      have hqR : (445 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq445
      have hcard := primesIoc_block30_card_le q (by lia)
      have hsum_q : ∑ p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / ((p : ℝ) ^ 2) ≤
          8 / (((30 * q : ℕ) : ℝ) ^ 2) := by
        calc ∑ p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / ((p : ℝ) ^ 2)
            ≤ ∑ _p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / (((30 * q : ℕ) : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp1 : 30 * q < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              exact one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp1.le) 2)
          _ = ((primesIoc (30 * q) (30 * (q + 1))).card : ℝ) / (((30 * q : ℕ) : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 8 / (((30 * q : ℕ) : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      have halg : 8 / (((30 * q : ℕ) : ℝ) ^ 2) ≤
          (268 / 1000 : ℝ) * (1 / ((30 * q : ℕ) : ℝ) - 1 / ((30 * (q + 1) : ℕ) : ℝ)) := by
        push_cast
        have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
        have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
        have hdiff : 1 / (30 * (q : ℝ)) - 1 / (30 * ((q : ℝ) + 1)) =
            1 / (30 * (q : ℝ) * ((q : ℝ) + 1)) := by
          field_simp [hq0.ne', hq1.ne']; ring
        rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hsum_q.trans halg
    have hstep2 : ∑ q ∈ Finset.Ico (q₀ + 1) q₁,
          ∑ p ∈ primesIoc (30 * q) (30 * (q + 1)), (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        (268 / 1000 : ℝ) * (1 / (X : ℝ) - 1 / (Y : ℝ)) := by
      by_cases hle : q₀ + 1 ≤ q₁
      · calc _ ≤ ∑ q ∈ Finset.Ico (q₀ + 1) q₁,
                (268 / 1000 : ℝ) * (1 / ((30 * q : ℕ) : ℝ) - 1 / ((30 * (q + 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum hblock
          _ = (268 / 1000 : ℝ) * ∑ q ∈ Finset.Ico (q₀ + 1) q₁,
                (1 / ((30 * q : ℕ) : ℝ) - 1 / ((30 * (q + 1) : ℕ) : ℝ)) := by rw [Finset.mul_sum]
          _ = (268 / 1000 : ℝ) * (1 / ((30 * (q₀ + 1) : ℕ) : ℝ) - 1 / ((30 * q₁ : ℕ) : ℝ)) := by
              congr 1
              have htel := Finset.sum_Ico_sub (fun q => -(1 / ((30 * q : ℕ) : ℝ))) hle
              have heq : ∀ q, -(1 / ((30 * (q + 1) : ℕ) : ℝ)) - -(1 / ((30 * q : ℕ) : ℝ)) =
                  1 / ((30 * q : ℕ) : ℝ) - 1 / ((30 * (q + 1) : ℕ) : ℝ) := fun _ => by ring
              simp_rw [heq] at htel
              linarith
          _ ≤ (268 / 1000 : ℝ) * (1 / (X : ℝ) - 1 / (Y : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have h1 : 1 / ((30 * (q₀ + 1) : ℕ) : ℝ) ≤ 1 / (X : ℝ) :=
                one_div_le_one_div_of_le hX_pos (by exact_mod_cast (show X ≤ 30 * (q₀ + 1) by dsimp [q₀]; lia))
              have h2 : 1 / (Y : ℝ) ≤ 1 / ((30 * q₁ : ℕ) : ℝ) :=
                one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 30 * q₁ by lia))
                  (by exact_mod_cast (show 30 * q₁ ≤ Y by dsimp [q₁]; lia))
              linarith
      · have hemp : Finset.Ico (q₀ + 1) q₁ = ∅ := Finset.Ico_eq_empty (by lia)
        rw [hemp, Finset.sum_empty]
        have hsub_nn : 0 ≤ 1 / (X : ℝ) - 1 / (Y : ℝ) := by
          have := one_div_le_one_div_of_le hX_pos (show (X : ℝ) ≤ (Y : ℝ) by exact_mod_cast hXY)
          linarith
        positivity
    exact hstep1.trans hstep2
  linarith

private lemma sum_primesIoc_inv_cube_le_odd {X Y : ℕ} (hX : 560 ≤ X) (hXY : X ≤ Y) :
    (1 / 3 : ℝ) * ∑ p ∈ primesIoc X Y, (1 : ℝ) / ((p : ℝ) ^ 3) ≤
      (1 / 12 : ℝ) * (1 / (((X - 1 : ℕ) : ℝ) ^ 2) - 1 / ((Y : ℝ) ^ 2)) := by
  set m₀ := (X + 1) / 2
  set m₁ := (Y + 1) / 2
  have hm₀_le : m₀ ≤ m₁ := Nat.div_le_div_right (by lia)
  have hm₀_pos : 2 ≤ m₀ := by dsimp [m₀]; lia
  have hsub : primesIoc X Y ⊆ (Finset.Ico m₀ m₁).image (fun m => 2 * m + 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpr⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp1, hp2⟩
    have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hpr).resolve_left (by lia)
    refine Finset.mem_image.mpr ⟨p / 2, Finset.mem_Ico.mpr ⟨by dsimp [m₀]; lia, by dsimp [m₁]; lia⟩, by lia⟩
  have hsum1 : ∑ p ∈ primesIoc X Y, (1 : ℝ) / ((p : ℝ) ^ 3) ≤
      ∑ m ∈ Finset.Ico m₀ m₁, (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) ^ 3) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 3)) hsub fun _ _ _ => by positivity
    have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1) (Finset.Ico m₀ m₁ : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel hab)
    rw [Finset.sum_image (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 3)) hinj] at hle
    exact hle
  have hterm : ∀ m ∈ Finset.Ico m₀ m₁,
      (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) ^ 3) ≤
        (1 / 4 : ℝ) * (1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hm
    have hm2 : 2 ≤ m := hm₀_pos.trans (Finset.mem_Ico.mp hm).1
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by lia), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    push_cast
    have hp_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
    have hdiff : 1 / (2 * (m : ℝ) - 1) ^ 2 - 1 / (2 * (m : ℝ) + 1) ^ 2 =
        (8 * (m : ℝ)) / ((2 * (m : ℝ) - 1) ^ 2 * (2 * (m : ℝ) + 1) ^ 2) := by
      field_simp [hp_pos.ne', hm_pos.ne']; ring
    rw [hdiff, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum2 : ∑ m ∈ Finset.Ico m₀ m₁, (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) ^ 3) ≤
      (1 / 4 : ℝ) * (1 / (((2 * m₀ - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m₁ - 1 : ℕ) : ℝ) ^ 2)) := by
    calc ∑ m ∈ Finset.Ico m₀ m₁, (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) ^ 3)
        ≤ ∑ m ∈ Finset.Ico m₀ m₁,
            (1 / 4 : ℝ) * (1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * ∑ m ∈ Finset.Ico m₀ m₁,
            (1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
          rw [Finset.mul_sum]
      _ = (1 / 4 : ℝ) * (1 / (((2 * m₀ - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m₁ - 1 : ℕ) : ℝ) ^ 2)) := by
          congr 1
          have htel := Finset.sum_Ico_sub (fun m => -(1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2))) hm₀_le
          have heq : ∀ m ∈ Finset.Ico m₀ m₁,
              -(1 / (((2 * (m + 1) - 1 : ℕ) : ℝ) ^ 2)) - -(1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2)) =
              1 / (((2 * m - 1 : ℕ) : ℝ) ^ 2) - 1 / (((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
            intro m _
            have : 2 * (m + 1) - 1 = 2 * m + 1 := by lia
            rw [this]; ring
          rw [← Finset.sum_congr rfl heq, htel]; ring
  have hXm1_pos : (0 : ℝ) < (((X - 1 : ℕ) : ℝ) ^ 2) := by
    have : 0 < (X - 1) := by lia
    positivity
  have hm1_pos : (0 : ℝ) < (((2 * m₁ - 1 : ℕ) : ℝ) ^ 2) := by
    have : 0 < 2 * m₁ - 1 := by dsimp [m₁]; lia
    positivity
  have hend1 : 1 / (((2 * m₀ - 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (((X - 1 : ℕ) : ℝ) ^ 2) :=
    one_div_le_one_div_of_le hXm1_pos
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show X - 1 ≤ 2 * m₀ - 1 by dsimp [m₀]; lia)) 2)
  have hend2 : 1 / ((Y : ℝ) ^ 2) ≤ 1 / (((2 * m₁ - 1 : ℕ) : ℝ) ^ 2) :=
    one_div_le_one_div_of_le hm1_pos
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2 * m₁ - 1 ≤ Y by dsimp [m₁]; lia)) 2)
  linarith

private lemma harmonic_tail_4_le {K : ℕ} (hK : 38 ≤ K) :
    ∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / (k : ℝ) ≤ (K : ℝ) / 8 := by
  have hsplit : Finset.Icc 4 K = Finset.Icc 4 7 ∪ Finset.Icc 8 K := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; lia
  have hdisj : Disjoint (Finset.Icc 4 7) (Finset.Icc 8 K) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; lia
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ k ∈ (Finset.Icc 4 7 : Finset ℕ), (1 : ℝ) / (k : ℝ) = 319 / 420 := by
    have h47 : (Finset.Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} := by decide
    rw [h47]; norm_num
  have htail : ∑ k ∈ Finset.Icc 8 K, (1 : ℝ) / (k : ℝ) ≤ (((K + 1 - 8 : ℕ) : ℝ) / 8) := by
    calc ∑ k ∈ Finset.Icc 8 K, (1 : ℝ) / (k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 8 K, (1 : ℝ) / (8 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact one_div_le_one_div_of_le (by norm_num) hk8
      _ = ((Finset.Icc 8 K).card : ℝ) / 8 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ((K + 1 - 8 : ℕ) : ℝ) / 8 := by rw [Nat.card_Icc]
  have hcast : ((K + 1 - 8 : ℕ) : ℝ) = (K : ℝ) - 7 := by
    rw [Nat.cast_sub (by lia), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [hcast] at htail
  linarith

private lemma rpow_sub_le_div_mul {a b : ℝ} {k : ℕ} (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k) :
    b ^ (1 / (k : ℝ)) - a ^ (1 / (k : ℝ)) ≤
      ((b - a) / ((k : ℝ) * a)) * a ^ (1 / (k : ℝ)) := by
  set x := a ^ (1 / (k : ℝ))
  set y := b ^ (1 / (k : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos ha _
  have hxy : x ≤ y := Real.rpow_le_rpow ha.le hab (by positivity)
  have hxk : x ^ k = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hyk : y ^ k = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha.le.trans hab),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  have hpow_sub : (y - x) * ((k : ℝ) * x ^ (k - 1)) ≤ y ^ k - x ^ k := by
    have hgeom : (y - x) * ∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i) = y ^ k - x ^ k := by
      have h := geom_sum₂_mul y x k; linarith
    rw [← hgeom]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc (k : ℝ) * x ^ (k - 1)
        = ∑ _i ∈ Finset.range k, x ^ (k - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ k - 1 := by have := Finset.mem_range.mp hi; lia
          have hpow_eq : x ^ (k - 1) = x ^ i * x ^ (k - 1 - i) := by
            rw [← pow_add]; congr 1; lia
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hxy i) (pow_nonneg hx_pos.le _)
  rw [hxk, hyk] at hpow_sub
  have hx_mul : x ^ (k - 1) * x = a := by
    rw [← pow_succ, show k - 1 + 1 = k by lia, hxk]
  have hden_pos : 0 < (k : ℝ) * a := by positivity
  have h1 : (y - x) * ((k : ℝ) * a) = (y - x) * ((k : ℝ) * x ^ (k - 1)) * x := by
    calc (y - x) * ((k : ℝ) * a) = (y - x) * ((k : ℝ) * (x ^ (k - 1) * x)) := by rw [hx_mul]
      _ = _ := by ring
  have h2 : (y - x) * ((k : ℝ) * a) ≤ (b - a) * x := by
    rw [h1]; exact mul_le_mul_of_nonneg_right hpow_sub hx_pos.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

private noncomputable def primePowBaseSet (A B k : ℕ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))))
    (Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))))).filter Nat.Prime

private lemma nonprime_k2_bd {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primePowBaseSet (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)) 2,
        (1 : ℝ) / ((2 : ℝ) * (p : ℝ) ^ 2) ≤
      (134 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
        (85 / 10 : ℝ) * Real.exp (-u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by lia)
  set X2 := Nat.floor ((A : ℝ) ^ (1 / (2 : ℝ)))
  set Y2 := Nat.floor ((B : ℝ) ^ (1 / (2 : ℝ)))
  have hA_sq_gt : (13359 : ℝ) < (A : ℝ) ^ (1 / (2 : ℝ)) := by
    rw [← Real.sqrt_eq_rpow]
    have hA_178 : (178482300 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
    have hsq : (13359 : ℝ) ^ 2 < (A : ℝ) := by nlinarith
    nlinarith [Real.sq_sqrt hA_pos.le, Real.sqrt_nonneg (A : ℝ)]
  have hX2_ge : 13359 ≤ X2 := Nat.le_floor hA_sq_gt.le
  have hX2_le_Y2 : X2 ≤ Y2 := Nat.floor_mono (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num))
  have hfactor : ∑ p ∈ primePowBaseSet A B 2, (1 : ℝ) / ((2 : ℝ) * (p : ℝ) ^ 2) =
      (1 / 2 : ℝ) * ∑ p ∈ primesIoc X2 Y2, (1 : ℝ) / ((p : ℝ) ^ 2) := by
    unfold primePowBaseSet primesIoc
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hfactor]
  have hmod := sum_primesIoc_inv_sq_le_mod30 (by lia : 13350 ≤ X2) hX2_le_Y2
  have hX2_gt : Real.exp (u / 2) - 2 < (X2 : ℝ) := by
    have h1 : Real.exp (u / 2) - Real.sqrt (A : ℝ) ≤ 1 := by
      have hsum : (1 : ℝ) ≤ Real.sqrt (Real.exp u) + Real.sqrt (A : ℝ) := by
        rw [sqrt_exp_eq]; linarith [exp_half_ge_13359 hu, Real.sqrt_nonneg (A : ℝ)]
      have hsq : Real.sqrt (Real.exp u) ^ 2 - Real.sqrt (A : ℝ) ^ 2 = Real.exp u - (A : ℝ) := by
        rw [Real.sq_sqrt (Real.exp_pos u).le, Real.sq_sqrt hA_pos.le]
      rw [sqrt_exp_eq] at hsq hsum
      nlinarith
    have h2 : Real.sqrt (A : ℝ) < (X2 : ℝ) + 1 := by
      have h2' : (A : ℝ) ^ (1 / (2 : ℝ)) < (X2 : ℝ) + 1 := Nat.lt_floor_add_one _
      rwa [← Real.sqrt_eq_rpow] at h2'
    linarith
  have hX2_999 : (999 / 1000 : ℝ) * Real.exp (u / 2) ≤ (X2 : ℝ) := by
    have := exp_half_ge_13359 hu; linarith
  have hX2_pos : (0 : ℝ) < (X2 : ℝ) := by exact_mod_cast (show 0 < X2 by lia)
  have h1X2 : 1 / (X2 : ℝ) ≤ Real.exp (-(u / 2)) + 3 * Real.exp (-u) := by
    have he_sq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div]
    have hsub : 1 / (X2 : ℝ) - 1 / Real.exp (u / 2) =
        (Real.exp (u / 2) - (X2 : ℝ)) / ((X2 : ℝ) * Real.exp (u / 2)) := by
      field_simp [hX2_pos.ne', (Real.exp_pos (u / 2)).ne']
    have hbd : (Real.exp (u / 2) - (X2 : ℝ)) / ((X2 : ℝ) * Real.exp (u / 2)) ≤ 3 / Real.exp u := by
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos u)]
      have h1 : (Real.exp (u / 2) - (X2 : ℝ)) * Real.exp u ≤ 2 * Real.exp u :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos u).le
      have h2 : 3 * ((999 / 1000 : ℝ) * Real.exp (u / 2) * Real.exp (u / 2)) ≤
          3 * ((X2 : ℝ) * Real.exp (u / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX2_999 (Real.exp_pos _).le) (by norm_num)
      nlinarith [he_sq, Real.exp_pos u]
    rw [mul_one_div]; linarith
  have h1Y2 : Real.exp (-(v / 2)) ≤ 1 / (Y2 : ℝ) := by
    have hY2_le : (Y2 : ℝ) ≤ Real.exp (v / 2) := by
      calc (Y2 : ℝ) ≤ (B : ℝ) ^ (1 / (2 : ℝ)) := Nat.floor_le (by positivity)
        _ ≤ (Real.exp v) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow hB_pos.le hB_le (by norm_num)
        _ = Real.exp (v / 2) := by rw [← Real.sqrt_eq_rpow, sqrt_exp_eq]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < Y2 by lia)) hY2_le
  have h8X2 : 8 / ((X2 : ℝ) ^ 2) ≤ (805 / 100 : ℝ) * Real.exp (-u) := by
    have he_sq : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.exp_pos u)]
    have hsq : ((999 / 1000 : ℝ) * Real.exp (u / 2)) ^ 2 ≤ (X2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX2_999 2
    nlinarith [Real.exp_pos u, he_sq]
  linarith [Real.exp_pos (-u)]

private lemma nonprime_k3_exp_ratio {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    (1 / 12 : ℝ) * (Real.exp (-(2 * u / 3)) - Real.exp (-(2 * v / 3))) ≤
      (5 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) := by
  set z := Real.exp (-((v - u) / 6))
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz3 : Real.exp (-((v - u) / 2)) = z ^ 3 := by
    dsimp [z]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hz4 : Real.exp (-(2 * (v - u) / 3)) = z ^ 4 := by
    dsimp [z]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hfactor_z : 1 - z ^ 4 ≤ (4 / 3 : ℝ) * (1 - z ^ 3) := by
    have h1 : 1 - z ^ 4 = (1 - z) * (1 + z + z ^ 2 + z ^ 3) := by ring
    have h2 : 1 - z ^ 3 = (1 - z) * (1 + z + z ^ 2) := by ring
    rw [h1, h2]
    have h3 : 3 * (1 + z + z ^ 2 + z ^ 3) ≤ 4 * (1 + z + z ^ 2) := by nlinarith [sq_nonneg z]
    nlinarith
  have hratio : Real.exp (-(2 * u / 3)) - Real.exp (-(2 * v / 3)) =
      Real.exp (-(u / 6)) * Real.exp (-(u / 2)) * (1 - z ^ 4) := by
    have ha : -(2 * u / 3) = -(u / 6) + -(u / 2) := by ring
    have hb : -(2 * v / 3) = -(2 * u / 3) + -(2 * (v - u) / 3) := by ring
    rw [← hz4, mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← ha, ← hb]
  have hratio2 : Real.exp (-(u / 2)) - Real.exp (-(v / 2)) =
      Real.exp (-(u / 2)) * (1 - z ^ 3) := by
    have hb : -(v / 2) = -(u / 2) + -((v - u) / 2) := by ring
    rw [← hz3, mul_sub, mul_one, ← Real.exp_add, ← hb]
  have heu6 : Real.exp (-(u / 6)) ≤ 1 / 23 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h23 : (23 : ℝ) ^ (6 : ℕ) ≤ Real.exp u := by
      have h1 := exp_ge_178482300 hu
      have h2 : (23 : ℝ) ^ (6 : ℕ) ≤ 178482300 := by norm_num
      linarith
    have h6 : Real.exp (u / 6) ^ (6 : ℕ) = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← h6] at h23
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
    linarith
  rw [hratio, hratio2]
  have h1 : Real.exp (-(u / 6)) * Real.exp (-(u / 2)) * (1 - z ^ 4) ≤
      (1 / 23 : ℝ) * Real.exp (-(u / 2)) * ((4 / 3 : ℝ) * (1 - z ^ 3)) := by
    have hnn : 0 ≤ 1 - z ^ 4 := by nlinarith [pow_le_one₀ hz0 hz1 (n := 4)]
    have ha : Real.exp (-(u / 6)) * Real.exp (-(u / 2)) ≤ (1 / 23 : ℝ) * Real.exp (-(u / 2)) :=
      mul_le_mul_of_nonneg_right heu6 (Real.exp_pos _).le
    exact mul_le_mul ha hfactor_z hnn (by positivity)
  have hnn2 : 0 ≤ Real.exp (-(u / 2)) * (1 - z ^ 3) := by
    have := pow_le_one₀ hz0 hz1 (n := 3); exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hrew : (1 / 23 : ℝ) * Real.exp (-(u / 2)) * ((4 / 3 : ℝ) * (1 - z ^ 3)) =
      (4 / 69 : ℝ) * (Real.exp (-(u / 2)) * (1 - z ^ 3)) := by ring
  rw [hrew] at h1
  linarith

private lemma nonprime_k3_bd {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primePowBaseSet (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)) 3,
        (1 : ℝ) / ((3 : ℝ) * (p : ℝ) ^ 3) ≤
      (5 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
        (6 / 10 : ℝ) * Real.exp (-u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by lia)
  set X3 := Nat.floor ((A : ℝ) ^ (1 / (3 : ℝ)))
  set Y3 := Nat.floor ((B : ℝ) ^ (1 / (3 : ℝ)))
  have hA_cb_gt : (562 : ℝ) < (A : ℝ) ^ (1 / (3 : ℝ)) := by
    have hA_178 : (178482300 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
    have h562 : (562 : ℝ) ^ (3 : ℕ) < (A : ℝ) := by
      have : (562 : ℝ) ^ (3 : ℕ) < 178482300 := by norm_num
      linarith
    have h := Real.rpow_lt_rpow (by positivity) h562 (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (562 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h; exact h
  have hX3_ge : 562 ≤ X3 := Nat.le_floor hA_cb_gt.le
  have hX3_le_Y3 : X3 ≤ Y3 := Nat.floor_mono (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num))
  have hfactor : ∑ p ∈ primePowBaseSet A B 3, (1 : ℝ) / ((3 : ℝ) * (p : ℝ) ^ 3) =
      (1 / 3 : ℝ) * ∑ p ∈ primesIoc X3 Y3, (1 : ℝ) / ((p : ℝ) ^ 3) := by
    unfold primePowBaseSet primesIoc
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hfactor]
  have hodd := sum_primesIoc_inv_cube_le_odd (by lia : 560 ≤ X3) hX3_le_Y3
  have hX3_gt : Real.exp (u / 3) - 3 < ((X3 - 1 : ℕ) : ℝ) := by
    have hA_sub : Real.exp (u / 3) - (A : ℝ) ^ (1 / (3 : ℝ)) ≤ 1 := by
      have h1 : (Real.exp u) ^ (1 / (3 : ℝ)) - (A : ℝ) ^ (1 / (3 : ℝ)) ≤
          ((Real.exp u - (A : ℝ)) / (3 * (A : ℝ))) * (A : ℝ) ^ (1 / (3 : ℝ)) := by
        simpa using rpow_sub_le_div_mul hA_pos hA_le (k := 3) (by lia)
      have h2 : (Real.exp u) ^ (1 / (3 : ℝ)) = Real.exp (u / 3) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [h2] at h1
      have h3 : (A : ℝ) ^ (1 / (3 : ℝ)) ≤ (A : ℝ) := by
        calc (A : ℝ) ^ (1 / (3 : ℝ)) ≤ (A : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ A by lia)) (by norm_num)
          _ = (A : ℝ) := Real.rpow_one _
      have h4 : (Real.exp u - (A : ℝ)) / (3 * (A : ℝ)) * (A : ℝ) ^ (1 / (3 : ℝ)) ≤ 1 := by
        have hnum : Real.exp u - (A : ℝ) ≤ 1 := by linarith
        calc (Real.exp u - (A : ℝ)) / (3 * (A : ℝ)) * (A : ℝ) ^ (1 / (3 : ℝ))
            ≤ (1 / (3 * (A : ℝ))) * (A : ℝ) :=
              mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) h3 (by positivity) (by positivity)
          _ = 1 / 3 := by field_simp [hA_pos.ne']
          _ ≤ 1 := by norm_num
      linarith
    have h2 : (A : ℝ) ^ (1 / (3 : ℝ)) < (X3 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : ((X3 - 1 : ℕ) : ℝ) = (X3 : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
    rw [hcast]; linarith
  have heu3_ge : (562 : ℝ) < Real.exp (u / 3) := by
    have h562 : (562 : ℝ) ^ (3 : ℕ) < Real.exp u := by
      have h1 := exp_ge_178482300 hu
      have h2 : (562 : ℝ) ^ (3 : ℕ) < 178482300 := by norm_num
      linarith
    have h := Real.rpow_lt_rpow (by positivity) h562 (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (562 : ℝ) 3, ← Real.rpow_mul (by norm_num), ← Real.exp_mul] at h
    rw [Nat.cast_ofNat, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      show u * (1 / 3 : ℝ) = u / 3 by ring] at h
    exact h
  have hX3m1_99 : (99 / 100 : ℝ) * Real.exp (u / 3) ≤ ((X3 - 1 : ℕ) : ℝ) := by linarith
  have hX3m1_pos : (0 : ℝ) < ((X3 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < X3 - 1 by lia)
  have h1X3 : 1 / (((X3 - 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-(2 * u / 3)) + 7 * Real.exp (-u) := by
    have he23 : Real.exp (u / 3) ^ 2 = Real.exp (2 * u / 3) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (u / 3) ^ 3 = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [Real.exp_neg, Real.exp_neg, ← one_div, ← one_div]
    have hsub : 1 / (((X3 - 1 : ℕ) : ℝ) ^ 2) - 1 / Real.exp (2 * u / 3) =
        (Real.exp (u / 3) - ((X3 - 1 : ℕ) : ℝ)) * (Real.exp (u / 3) + ((X3 - 1 : ℕ) : ℝ)) /
          (((X3 - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u / 3)) := by
      rw [← he23]; field_simp [hX3m1_pos.ne', (Real.exp_pos (u / 3)).ne']; ring
    have hX3_le_exp : ((X3 - 1 : ℕ) : ℝ) ≤ Real.exp (u / 3) := by
      have h1 : (X3 : ℝ) ≤ (A : ℝ) ^ (1 / (3 : ℝ)) := Nat.floor_le (by positivity)
      have h2 : (A : ℝ) ^ (1 / (3 : ℝ)) ≤ Real.exp (u / 3) := by
        calc (A : ℝ) ^ (1 / (3 : ℝ)) ≤ (Real.exp u) ^ (1 / (3 : ℝ)) :=
              Real.rpow_le_rpow hA_pos.le hA_le (by norm_num)
          _ = Real.exp (u / 3) := by rw [← Real.exp_mul]; congr 1; ring
      have h3 : ((X3 - 1 : ℕ) : ℝ) ≤ (X3 : ℝ) := by exact_mod_cast Nat.sub_le X3 1
      linarith
    have hbd : (Real.exp (u / 3) - ((X3 - 1 : ℕ) : ℝ)) * (Real.exp (u / 3) + ((X3 - 1 : ℕ) : ℝ)) /
          (((X3 - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u / 3)) ≤ 7 / Real.exp u := by
      rw [div_le_div_iff₀ (by positivity) (Real.exp_pos u)]
      have hnum : (Real.exp (u / 3) - ((X3 - 1 : ℕ) : ℝ)) * (Real.exp (u / 3) + ((X3 - 1 : ℕ) : ℝ)) ≤
          6 * Real.exp (u / 3) := by nlinarith
      have hden : (98 / 100 : ℝ) * Real.exp (u / 3) ^ 2 ≤ ((X3 - 1 : ℕ) : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hX3m1_99 2; nlinarith [sq_nonneg (Real.exp (u / 3))]
      have hprod : Real.exp (u / 3) * Real.exp u = Real.exp (u / 3) ^ 2 * Real.exp (2 * u / 3) := by
        rw [← he3, ← he23]; ring
      have h1' : (Real.exp (u / 3) - ((X3 - 1 : ℕ) : ℝ)) * (Real.exp (u / 3) + ((X3 - 1 : ℕ) : ℝ)) *
          Real.exp u ≤ 6 * Real.exp (u / 3) * Real.exp u :=
        mul_le_mul_of_nonneg_right hnum (Real.exp_pos u).le
      have h2' : 7 * ((98 / 100 : ℝ) * Real.exp (u / 3) ^ 2 * Real.exp (2 * u / 3)) ≤
          7 * (((X3 - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u / 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (Real.exp_pos _).le) (by norm_num)
      nlinarith [hprod, Real.exp_pos (u / 3), Real.exp_pos u]
    rw [mul_one_div]
    linarith
  have h1Y3 : Real.exp (-(2 * v / 3)) ≤ 1 / ((Y3 : ℝ) ^ 2) := by
    have hY3_le : (Y3 : ℝ) ≤ Real.exp (v / 3) := by
      calc (Y3 : ℝ) ≤ (B : ℝ) ^ (1 / (3 : ℝ)) := Nat.floor_le (by positivity)
        _ ≤ (Real.exp v) ^ (1 / (3 : ℝ)) := Real.rpow_le_rpow hB_pos.le hB_le (by norm_num)
        _ = Real.exp (v / 3) := by rw [← Real.exp_mul]; congr 1; ring
    have he23 : Real.exp (v / 3) ^ 2 = Real.exp (2 * v / 3) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [Real.exp_neg, ← one_div, ← he23]
    have hY3_pos : (0 : ℝ) < ((Y3 : ℝ) ^ 2) := by
      have : 0 < Y3 := by lia
      positivity
    exact one_div_le_one_div_of_le hY3_pos (pow_le_pow_left₀ (Nat.cast_nonneg _) hY3_le 2)
  have h23_le_12 := nonprime_k3_exp_ratio hu huv
  linarith [Real.exp_pos (-u)]

private lemma nonprime_k4_BA_bd {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) (hstep : v ≤ u + 1) :
    (((Nat.floor (Real.exp v) : ℕ) : ℝ) - ((Nat.floor (Real.exp u) : ℕ) : ℝ)) /
        (((Nat.floor (Real.exp u) : ℕ) : ℝ) ^ 2) *
        (((Nat.floor (Real.exp u) : ℕ) : ℝ) ^ (1 / (4 : ℝ)) / 6) ≤
      (9 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
        (1 / 10 : ℝ) * Real.exp (-u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by lia)

  have hBA_le : (B : ℝ) - (A : ℝ) ≤ Real.exp u * (Real.exp (v - u) - 1) + 1 := by
    have : Real.exp u * Real.exp (v - u) = Real.exp v := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hA_pow : (A : ℝ) ^ (1 / (4 : ℝ)) / ((A : ℝ) ^ 2) = 1 / ((A : ℝ) ^ (7 / 4 : ℝ)) := by
    have h1 : (A : ℝ) ^ (1 / (4 : ℝ)) * (A : ℝ) ^ (7 / 4 : ℝ) = (A : ℝ) ^ 2 := by
      rw [← Real.rpow_add hA_pos, show (1 / 4 : ℝ) + 7 / 4 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    field_simp [hA_pos.ne', (Real.rpow_pos_of_pos hA_pos (7 / 4 : ℝ)).ne']
    linarith
  have hA74 : (99 / 100 : ℝ) * Real.exp (7 * u / 4) ≤ (A : ℝ) ^ (7 / 4 : ℝ) := by
    have hA999 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by
      have := exp_ge_178482300 hu; linarith
    have hr := Real.rpow_le_rpow (by positivity) hA999 (show (0 : ℝ) ≤ 7 / 4 by norm_num)
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul,
      show u * (7 / 4 : ℝ) = 7 * u / 4 by ring] at hr
    have hc : (99 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ (7 / 4 : ℝ) := by
      have h1 : (99 / 100 : ℝ) ^ (4 : ℕ) ≤ (999 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast (99 / 100 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (999 / 1000 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans hr
  have h_eq : ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * ((A : ℝ) ^ (1 / (4 : ℝ)) / 6) =
      ((B : ℝ) - (A : ℝ)) / (6 * (A : ℝ) ^ (7 / 4 : ℝ)) := by
    calc ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * ((A : ℝ) ^ (1 / (4 : ℝ)) / 6)
        = ((B : ℝ) - (A : ℝ)) * ((A : ℝ) ^ (1 / (4 : ℝ)) / ((A : ℝ) ^ 2)) / 6 := by ring
      _ = ((B : ℝ) - (A : ℝ)) * (1 / (A : ℝ) ^ (7 / 4 : ℝ)) / 6 := by rw [hA_pow]
      _ = _ := by ring
  rw [h_eq]
  have hpart : ((B : ℝ) - (A : ℝ)) / (6 * (A : ℝ) ^ (7 / 4 : ℝ)) ≤
      (Real.exp u * (Real.exp (v - u) - 1)) / (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) +
        1 / (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) := by
    have hBA_nn : 0 ≤ (B : ℝ) - (A : ℝ) := by
      have : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
      linarith
    calc ((B : ℝ) - (A : ℝ)) / (6 * (A : ℝ) ^ (7 / 4 : ℝ))
        ≤ ((B : ℝ) - (A : ℝ)) / (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) :=
          div_le_div_of_nonneg_left hBA_nn (by positivity) (by linarith)
      _ ≤ (Real.exp u * (Real.exp (v - u) - 1) + 1) / (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) :=
          div_le_div_of_nonneg_right hBA_le (by positivity)
      _ = _ := by ring
  have hexp_ratio : Real.exp (v - u) - 1 ≤ (9 / 2 : ℝ) * (1 - Real.exp (-((v - u) / 2))) := by
    set z := Real.exp ((v - u) / 2)
    have hz1 : 1 ≤ z := Real.one_le_exp (by linarith)
    have hz_hi : z ≤ 165 / 100 := by
      calc z ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 165 / 100 := by have := exp_half_mid_bounds.2; unfold M20 at this; linarith
    have hz2 : Real.exp (v - u) = z ^ 2 := by dsimp [z]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hzn : Real.exp (-((v - u) / 2)) = z⁻¹ := Real.exp_neg _
    rw [hz2, hzn]
    have h1 : 1 - z⁻¹ = (z - 1) / z := by field_simp [(show z ≠ 0 by linarith)]
    rw [h1]
    have h2 : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [h2, mul_div_assoc', le_div_iff₀ (by linarith)]
    have hz_sub : 0 ≤ z - 1 := by linarith
    have hzz : (z + 1) * z ≤ 9 / 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hzz hz_sub
    linarith
  have heu4 : Real.exp (-(u / 4)) ≤ 1 / 115 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h115 : (115 : ℝ) ^ (4 : ℕ) ≤ Real.exp u := by
      have := exp_ge_178482300 hu; norm_num at *; linarith
    have h4 : Real.exp (u / 4) ^ (4 : ℕ) = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← h4] at h115
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    linarith
  have hterm1 : (Real.exp u * (Real.exp (v - u) - 1)) /
        (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) ≤
      (9 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) := by
    have hsimp : Real.exp u / Real.exp (7 * u / 4) =
        Real.exp (-(u / 4)) * Real.exp (-(u / 2)) := by
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    have hdiff_eq : Real.exp (-(u / 2)) - Real.exp (-(v / 2)) =
        Real.exp (-(u / 2)) * (1 - Real.exp (-((v - u) / 2))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hrew : (Real.exp u * (Real.exp (v - u) - 1)) /
          (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) =
        (1 / (6 * (99 / 100 : ℝ))) * (Real.exp (-(u / 4)) * Real.exp (-(u / 2))) *
          (Real.exp (v - u) - 1) := by
      rw [← hsimp]; ring
    rw [hrew, hdiff_eq]
    have hnn1 : 0 ≤ Real.exp (v - u) - 1 := by linarith [Real.one_le_exp (show 0 ≤ v - u by linarith)]
    have hnn2 : 0 ≤ Real.exp (-(u / 2)) * (1 - Real.exp (-((v - u) / 2))) :=
      mul_nonneg (Real.exp_pos _).le (by linarith [Real.exp_le_one_iff.mpr (show -((v - u) / 2) ≤ 0 by linarith)])
    have hstep1 : Real.exp (-(u / 4)) * Real.exp (-(u / 2)) * (Real.exp (v - u) - 1) ≤
        (1 / 115 : ℝ) * Real.exp (-(u / 2)) * ((9 / 2 : ℝ) * (1 - Real.exp (-((v - u) / 2)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right heu4 (Real.exp_pos _).le) hexp_ratio hnn1 (by positivity)
    have hcoef : (1 / (6 * (99 / 100 : ℝ))) * ((1 / 115 : ℝ) * (9 / 2 : ℝ)) ≤ 9 / 1000 := by norm_num
    calc (1 / (6 * (99 / 100 : ℝ))) * (Real.exp (-(u / 4)) * Real.exp (-(u / 2))) * (Real.exp (v - u) - 1)
        = (1 / (6 * (99 / 100 : ℝ))) * (Real.exp (-(u / 4)) * Real.exp (-(u / 2)) * (Real.exp (v - u) - 1)) := by ring
      _ ≤ (1 / (6 * (99 / 100 : ℝ))) * ((1 / 115 : ℝ) * Real.exp (-(u / 2)) * ((9 / 2 : ℝ) * (1 - Real.exp (-((v - u) / 2))))) :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = ((1 / (6 * (99 / 100 : ℝ))) * ((1 / 115 : ℝ) * (9 / 2 : ℝ))) *
            (Real.exp (-(u / 2)) * (1 - Real.exp (-((v - u) / 2)))) := by ring
      _ ≤ (9 / 1000 : ℝ) * (Real.exp (-(u / 2)) * (1 - Real.exp (-((v - u) / 2)))) :=
          mul_le_mul_of_nonneg_right hcoef hnn2
  have hterm2 : 1 / (6 * ((99 / 100 : ℝ) * Real.exp (7 * u / 4))) ≤ (1 / 10 : ℝ) * Real.exp (-u) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (Real.exp_pos u)]
    have hsplit : Real.exp (7 * u / 4) = Real.exp u * Real.exp (3 * u / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbig : (2 : ℝ) ≤ Real.exp (3 * u / 4) := by
      linarith [Real.add_one_le_exp (3 * u / 4)]
    rw [hsplit]
    nlinarith [Real.exp_pos u]
  linarith

private lemma nonprime_k4_bd {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) (hstep : v ≤ u + 1) :
    ∑ k ∈ Finset.Icc 4 (Nat.floor (2 * v)),
        ∑ p ∈ primePowBaseSet (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)) k,
          (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
      (9 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
        ((1 / 10 : ℝ) + v / 3) * Real.exp (-u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  set K := Nat.floor (2 * v)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by lia)
  have hK38 : 38 ≤ K := Nat.le_floor (by linarith : (38 : ℝ) ≤ 2 * v)
  have hK_le : (K : ℝ) ≤ 2 * v := Nat.floor_le (by linarith)
  have hinner : ∀ k ∈ Finset.Icc 4 K,
      ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
        ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * ((A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)) +
          1 / ((k : ℝ) * (A : ℝ)) := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by lia)
    have hterm_le : ∀ p ∈ primePowBaseSet A B k,
        (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤ 1 / ((k : ℝ) * (A : ℝ)) := by
      intro p hp
      have hpA : (A : ℝ) < (p : ℝ) ^ k := by
        have hp1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have h1 : (A : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((A : ℝ) ^ (1 / (k : ℝ)))
          have hle : ((Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hp1)
          push_cast at hle; linarith
        have h2 := pow_lt_pow_left₀ h1 (by positivity) (by lia : k ≠ 0)
        rwa [← Real.rpow_natCast ((A : ℝ) ^ _), ← Real.rpow_mul hA_pos.le,
          one_div_mul_cancel hk_pos.ne', Real.rpow_one] at h2
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpA.le hk_pos.le)
    have hcard_le : ((primePowBaseSet A B k).card : ℝ) ≤
        (B : ℝ) ^ (1 / (k : ℝ)) - (A : ℝ) ^ (1 / (k : ℝ)) + 1 := by
      have h1 : (primePowBaseSet A B k).card ≤
          Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))) - Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))) := by
        unfold primePowBaseSet
        have hsub := Finset.card_le_card (Finset.filter_subset Nat.Prime
          (Finset.Ioc (Nat.floor ((A : ℝ) ^ (1 / (k : ℝ)))) (Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))))))
        rwa [Nat.card_Ioc] at hsub
      have hfl_le : Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))) ≤ Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))) :=
        Nat.floor_mono (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by positivity))
      calc ((primePowBaseSet A B k).card : ℝ)
          ≤ ((Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))) - Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))) : ℕ) : ℝ) := by
            exact_mod_cast h1
        _ = (Nat.floor ((B : ℝ) ^ (1 / (k : ℝ))) : ℝ) - (Nat.floor ((A : ℝ) ^ (1 / (k : ℝ))) : ℝ) := by
            rw [Nat.cast_sub hfl_le]
        _ ≤ (B : ℝ) ^ (1 / (k : ℝ)) - (A : ℝ) ^ (1 / (k : ℝ)) + 1 := by
            have hb1 := Nat.floor_le (Real.rpow_nonneg hB_pos.le (1 / (k : ℝ)))
            have ha1 := Nat.lt_floor_add_one ((A : ℝ) ^ (1 / (k : ℝ)))
            linarith
    have hrpow := rpow_sub_le_div_mul hA_pos (show (A : ℝ) ≤ (B : ℝ) by exact_mod_cast hAB) (by lia : 1 ≤ k)
    calc ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k)
        ≤ ∑ _p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (A : ℝ)) := Finset.sum_le_sum hterm_le
      _ = ((primePowBaseSet A B k).card : ℝ) * (1 / ((k : ℝ) * (A : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((B : ℝ) - (A : ℝ)) / ((k : ℝ) * (A : ℝ)) * (A : ℝ) ^ (1 / (k : ℝ)) + 1) *
            (1 / ((k : ℝ) * (A : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * ((A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)) +
            1 / ((k : ℝ) * (A : ℝ)) := by field_simp [hk_pos.ne', hA_pos.ne']
  have hsum_k : ∑ k ∈ Finset.Icc 4 K, ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤
      ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 4 K, (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)) +
        (1 / (A : ℝ)) * (∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / (k : ℝ)) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 4 K,
            (((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) * ((A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)) +
              1 / ((k : ℝ) * (A : ℝ))) := Finset.sum_le_sum hinner
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hAk_sum : ∑ k ∈ Finset.Icc 4 K, (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2) ≤
      (A : ℝ) ^ (1 / (4 : ℝ)) / 6 := by
    have hsplit4 : Finset.Icc 4 K = insert 4 (Finset.Icc 5 K) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; lia
    rw [hsplit4, Finset.sum_insert (by simp)]
    have hA5_le : (A : ℝ) ^ (1 / (5 : ℝ)) ≤ (2 / 5 : ℝ) * (A : ℝ) ^ (1 / (4 : ℝ)) := by
      have hA_178 : (178482300 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
      have h25 : ((5 / 2 : ℝ) ^ (20 : ℕ)) ≤ (A : ℝ) :=
        (by norm_num : ((5 / 2 : ℝ) ^ (20 : ℕ)) ≤ 178482300).trans hA_178
      have h20 : (5 / 2 : ℝ) ≤ (A : ℝ) ^ (1 / (20 : ℝ)) := by
        have h := Real.rpow_le_rpow (by positivity) h25 (show (0 : ℝ) ≤ 1 / 20 by norm_num)
        rw [← Real.rpow_natCast (5 / 2 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at h
        norm_num at h; exact h
      have hmul : (A : ℝ) ^ (1 / (5 : ℝ)) * (A : ℝ) ^ (1 / (20 : ℝ)) = (A : ℝ) ^ (1 / (4 : ℝ)) := by
        rw [← Real.rpow_add hA_pos]; congr 1; norm_num
      nlinarith [Real.rpow_nonneg hA_pos.le (1 / (5 : ℝ))]
    have htail5 : ∑ k ∈ Finset.Icc 5 K, (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2) ≤
        (A : ℝ) ^ (1 / (5 : ℝ)) / 4 := by
      have h1 : ∀ k ∈ Finset.Icc 5 K,
          (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2) ≤
            (A : ℝ) ^ (1 / (5 : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        intro k hk
        have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
        have hAk : (A : ℝ) ^ (1 / (k : ℝ)) ≤ (A : ℝ) ^ (1 / (5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ A by lia))
            (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk5))
        have hinv2 : 1 / ((k : ℝ) ^ 2) ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          rw [Nat.cast_sub (by lia), Nat.cast_one]
          have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
          have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [(show (k : ℝ) - 1 ≠ 0 by linarith), (show (k : ℝ) ≠ 0 by linarith)]; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        calc (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)
            = (A : ℝ) ^ (1 / (k : ℝ)) * (1 / ((k : ℝ) ^ 2)) := by ring
          _ ≤ (A : ℝ) ^ (1 / (5 : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
              mul_le_mul hAk hinv2 (by positivity) (by positivity)
      calc ∑ k ∈ Finset.Icc 5 K, (A : ℝ) ^ (1 / (k : ℝ)) / ((k : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 5 K, (A : ℝ) ^ (1 / (5 : ℝ)) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum h1
        _ = (A : ℝ) ^ (1 / (5 : ℝ)) * ∑ k ∈ Finset.Icc 5 K, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ (A : ℝ) ^ (1 / (5 : ℝ)) * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hIco : Finset.Icc 5 K = Finset.Ico 5 (K + 1) := rfl
            rw [hIco]
            have htel := Finset.sum_Ico_sub (fun k => -(1 / ((k - 1 : ℕ) : ℝ))) (by lia : 5 ≤ K + 1)
            have heq : ∀ k ∈ Finset.Ico 5 (K + 1),
                -(1 / (((k + 1) - 1 : ℕ) : ℝ)) - -(1 / ((k - 1 : ℕ) : ℝ)) =
                1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
              intro k _; simp only [Nat.add_sub_cancel]; ring
            rw [← Finset.sum_congr rfl heq, htel]
            simp only [Nat.add_sub_cancel]
            have hKpos : 0 ≤ 1 / (K : ℝ) := by positivity
            have h4cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
            rw [h4cast]
            linarith
        _ = (A : ℝ) ^ (1 / (5 : ℝ)) / 4 := by ring
    have h4sq : ((4 : ℕ) : ℝ) ^ 2 = 16 := by norm_num
    have h4c : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4sq, h4c]
    have hA4_nn : 0 ≤ (A : ℝ) ^ (1 / (4 : ℝ)) := Real.rpow_nonneg hA_pos.le _
    linarith
  have hharm : (1 / (A : ℝ)) * (∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / (k : ℝ)) ≤
      (v / 3) * Real.exp (-u) := by
    have hh := harmonic_tail_4_le hK38
    have hA999 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by
      have := exp_ge_178482300 hu; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv]
    calc (1 / (A : ℝ)) * (∑ k ∈ Finset.Icc 4 K, (1 : ℝ) / (k : ℝ))
        ≤ (1 / (A : ℝ)) * ((K : ℝ) / 8) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (1 / ((999 / 1000 : ℝ) * Real.exp u)) * (2 * v / 8) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hA999) (by linarith)
            (by positivity) (by positivity)
      _ ≤ (v / 3) / Real.exp u := by
          have : (1 / ((999 / 1000 : ℝ) * Real.exp u)) * (2 * v / 8) =
              ((250 / 999 : ℝ) * v) / Real.exp u := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos u).le
  have hBA_bd := nonprime_k4_BA_bd hu huv hstep
  have hBA_nn : 0 ≤ ((B : ℝ) - (A : ℝ)) / ((A : ℝ) ^ 2) := by
    have : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hcomb1 := mul_le_mul_of_nonneg_left hAk_sum hBA_nn
  linarith

theorem sum_nonprime_vonMangoldt_div_le_mid {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) (hstep : v ≤ u + 1) :
    ∑ m ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) +
        (10 + v / 3) * Real.exp (-u) := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  set K := Nat.floor (2 * v)
  have hA_ge : 178482300 ≤ A := Nat.le_floor (exp_ge_178482300 hu).le
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by lia)
  have hB_le : (B : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hmem_Pk : ∀ {p k : ℕ}, 2 ≤ k → p.Prime → A < p ^ k → p ^ k ≤ B → p ∈ primePowBaseSet A B k := by
    intro p k hk hpr h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · have h1R : (A : ℝ) < (p : ℝ) ^ k := by exact_mod_cast h1
      have h1' : (A : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
        have hlt := Real.rpow_lt_rpow hA_pos.le h1R (show (0 : ℝ) < 1 / (k : ℝ) by positivity)
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_one_div_cancel (by positivity), Real.rpow_one] at hlt
        exact hlt
      exact (Nat.floor_lt (Real.rpow_nonneg hA_pos.le _)).mpr h1'
    · have h2R : (p : ℝ) ^ k ≤ (B : ℝ) := by exact_mod_cast h2
      have h2' : (p : ℝ) ≤ (B : ℝ) ^ (1 / (k : ℝ)) := by
        have hle := Real.rpow_le_rpow (by positivity) h2R (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_one_div_cancel (by positivity), Real.rpow_one] at hle
        exact hle
      exact Nat.le_floor h2'
  let S_pp := (Finset.Ioc A B).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hsum_eq_pp : ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    symm
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
    · rcases Finset.mem_filter.mp hm with ⟨hm1, hnp, _⟩
      exact Finset.mem_filter.mpr ⟨hm1, hnp⟩
    · rcases Finset.mem_filter.mp hm with ⟨hm1, hnp⟩
      have hnotpp : ¬ IsPrimePow m := fun hpp => hnot (Finset.mem_filter.mpr ⟨hm1, hnp, hpp⟩)
      simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  have hpp_sub : S_pp ⊆
      ((primePowBaseSet A B 2).image (· ^ 2)) ∪
      (((primePowBaseSet A B 3).image (· ^ 3)) ∪
        (Finset.Icc 4 K).biUnion (fun k => (primePowBaseSet A B k).image (· ^ k))) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIoc, hnp, hpp⟩
    rcases Finset.mem_Ioc.mp hmIoc with ⟨hm1, hm2⟩
    rcases (isPrimePow_nat_iff m).mp hpp with ⟨p, k, hpr, hk1, rfl⟩
    have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hgt
      · simp [hpr] at hnp
      · exact hgt
    have hp_mem : p ∈ primePowBaseSet A B k := hmem_Pk hk2 hpr hm1 hm2
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩)
    · by_cases hk_eq3 : k = 3
      · subst hk_eq3
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩))
      · have hk4 : 4 ≤ k := by lia
        have hkK : k ≤ K := by
          have h2k : (2 : ℝ) ^ k ≤ Real.exp v := by
            have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hpr.two_le k
            exact (show (2 : ℝ) ^ k ≤ (B : ℝ) by exact_mod_cast (h1.trans hm2)).trans hB_le
          have hlog : (k : ℝ) * Real.log 2 ≤ v := by
            have h := Real.log_le_log (by positivity) h2k
            rwa [Real.log_pow, Real.log_exp] at h
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
            have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
              have := exp_half_mid_bounds.2; unfold M20 at this; linarith
            have h2 := Real.log_lt_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at h2
          exact Nat.le_floor (by nlinarith : (k : ℝ) ≤ 2 * v)
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk4, hkK⟩,
            Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩⟩))
  have hterm_pk : ∀ {p k : ℕ}, 2 ≤ k → p.Prime →
      ArithmeticFunction.vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ) * Real.log ((p ^ k : ℕ) : ℝ)) =
        1 / ((k : ℝ) * (p : ℝ) ^ k) := by
    intro p k hk hpr
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by lia),
      ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
    field_simp [hlp, hk0]
  have hterm_nn : ∀ m : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    intro m
    rcases le_or_gt m 1 with hm1 | hm1
    · interval_cases m <;> simp
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_pos (by exact_mod_cast (show 0 < m by lia))
          (Real.log_pos (by exact_mod_cast hm1))).le
  have himg : ∀ k : ℕ, 2 ≤ k →
      ∑ m ∈ (primePowBaseSet A B k).image (· ^ k),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    intro k hk
    rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.pow_left_injective (by lia) hab)]
    exact Finset.sum_congr rfl fun p hp => hterm_pk hk (Finset.mem_filter.mp hp).2
  have hsplit_sum : ∑ m ∈ S_pp, ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      (∑ p ∈ primePowBaseSet A B 2, (1 : ℝ) / ((2 : ℝ) * (p : ℝ) ^ 2)) +
      (∑ p ∈ primePowBaseSet A B 3, (1 : ℝ) / ((3 : ℝ) * (p : ℝ) ^ 3)) +
      ∑ k ∈ Finset.Icc 4 K, ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hpp_sub fun m _ _ => hterm_nn m
    have h2 := finset_sum_union_le
      (f := fun m : ℕ => ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
      (s₁ := (primePowBaseSet A B 2).image (· ^ 2))
      (s₂ := (primePowBaseSet A B 3).image (· ^ 3) ∪
        (Finset.Icc 4 K).biUnion (fun k => (primePowBaseSet A B k).image (· ^ k)))
      (fun m _ => hterm_nn m)
    have h3 := finset_sum_union_le
      (f := fun m : ℕ => ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
      (s₁ := (primePowBaseSet A B 3).image (· ^ 3))
      (s₂ := (Finset.Icc 4 K).biUnion (fun k => (primePowBaseSet A B k).image (· ^ k)))
      (fun m _ => hterm_nn m)
    have h4 : ∑ m ∈ (Finset.Icc 4 K).biUnion (fun k => (primePowBaseSet A B k).image (· ^ k)),
          ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ∑ k ∈ Finset.Icc 4 K, ∑ m ∈ (primePowBaseSet A B k).image (· ^ k),
          ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) :=
      finset_sum_biUnion_le hterm_nn
    rw [himg 2 (by lia)] at h2
    rw [himg 3 (by lia)] at h3
    simp only [Nat.cast_ofNat] at h2 h3
    have h4' : ∑ k ∈ Finset.Icc 4 K, ∑ m ∈ (primePowBaseSet A B k).image (· ^ k),
          ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ k ∈ Finset.Icc 4 K, ∑ p ∈ primePowBaseSet A B k, (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) :=
      Finset.sum_congr rfl fun k hk => himg k (by have := (Finset.mem_Icc.mp hk).1; lia)
    rw [h4'] at h4
    linarith
  have hk2 := nonprime_k2_bd hu huv
  have hk3 := nonprime_k3_bd hu huv
  have hk4 := nonprime_k4_bd hu huv hstep
  rw [hsum_eq_pp]
  have heu_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hcomb : (85 / 10 : ℝ) * Real.exp (-u) + (6 / 10 : ℝ) * Real.exp (-u) +
      ((1 / 10 : ℝ) + v / 3) * Real.exp (-u) ≤ (10 + v / 3) * Real.exp (-u) := by
    have hdiff : (10 + v / 3) * Real.exp (-u) -
        ((85 / 10 : ℝ) * Real.exp (-u) + (6 / 10 : ℝ) * Real.exp (-u) +
          ((1 / 10 : ℝ) + v / 3) * Real.exp (-u)) = (8 / 10 : ℝ) * Real.exp (-u) := by ring
    linarith
  linarith

theorem oddPrimeBinMass_ge_of_psi (hPsi : PsiSchoenfeldBound19)
    {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) (hstep : v ≤ u + 1) :
    Real.log (v / u) -
      (199 / 5000 : ℝ) * ((3 * u + 6) * Real.exp (-(u / 2)) - (v + 6) * Real.exp (-(v / 2))) -
      (148 / 1000 : ℝ) * (Real.exp (-(u / 2)) - Real.exp (-(v / 2))) -
      (10 + v / 3) * Real.exp (-u) - 6 / (u * Real.exp u) ≤
      oddPrimeBinMass u v := by
  set A := Nat.floor (Real.exp u)
  set B := Nat.floor (Real.exp v)
  have hsplit : ∑ m ∈ Finset.Ioc A B,
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      oddPrimeBinInvMass u v +
      ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [oddPrimeBinInvMass_eq_prime_vonMangoldt (by linarith)]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Ioc A B) Nat.Prime _).symm
  have hlam := (abs_le.mp (abs_sum_vonMangoldt_div_sub_log_div_le_of_psi hPsi hu huv)).1
  have hnp := sum_nonprime_vonMangoldt_div_le_mid hu huv hstep
  have hinv_le := oddPrimeBinInvMass_le_mass u v
  linarith

lemma nat_div_real_le_mid (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

lemma le_ceilDivN_real_mid (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((ceilDivN a b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivN
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    lia
  exact_mod_cast hle

lemma normSci20_ge_mid (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((normSci20 m e).1 : ℝ) * (10 : ℝ) ^ (normSci20 m e).2 := by
  unfold normSci20
  split_ifs
  · have hcd := le_ceilDivN_real_mid m 10 (by decide)
    have h10 : (10 : ℝ) ^ (e + 1) = (10 : ℝ) * (10 : ℝ) ^ e := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    dsimp only
    rw [h10]
    have hmul := mul_le_mul_of_nonneg_right hcd (by positivity : 0 ≤ (10 : ℝ) * (10 : ℝ) ^ e)
    have hsimp : ((m : ℝ) / (10 : ℝ)) * ((10 : ℝ) * (10 : ℝ) ^ e) = (m : ℝ) * (10 : ℝ) ^ e := by ring
    linarith
  · exact le_rfl

end BuchstabSwitchingK2.FiniteSlabs
