import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletLFunctionsCharacters
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletLFunctionsGaussSums
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.PrimeDistributionChebyshev
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.PrimeDistributionArithmeticProgressions
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

/- Adapted from AnalyticNumberTheory.SieveMethods.LargeSieve, lixiang90 and contributors, Apache 2.0. -/
noncomputable section

open Complex Real Finset MeasureTheory Filter
open scoped Topology Matrix ArithmeticFunction.Moebius Classical InnerProductSpace
open AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.PrimeDistribution
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.SieveMethods

section AdditiveCharacterAndSpacing

def e (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * α * Complex.I)

@[simp]
theorem e_add_one (α : ℝ) : e (α + 1) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

@[simp]
theorem e_add_int (α : ℝ) (k : ℤ) : e (α + k) = e α := by
  unfold e
  have h : 2 * Real.pi * ((α + k : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (α : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
theorem e_zero : e 0 = 1 := by
  simp [e]

theorem e_add (α β : ℝ) : e (α + β) = e α * e β := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_neg (α : ℝ) : e (-α) = star (e α) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

@[simp]
theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : 2 * Real.pi * (α : ℂ) * Complex.I = (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, h, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem e_mul_star_e (α : ℝ) : e α * star (e α) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

def distToInt (α : ℝ) : ℝ :=
  |α - round α|

theorem distToInt_le_abs_sub (α : ℝ) (k : ℤ) : distToInt α ≤ |α - k| :=
  round_le α k

theorem distToInt_neg (α : ℝ) : distToInt (-α) = distToInt α := by
  refine le_antisymm ?_ ?_
  · calc
      distToInt (-α) ≤ |-α - ((-round α : ℤ) : ℝ)| := distToInt_le_abs_sub (-α) (-round α)
      _ = |-(α - round α)| := by push_cast; ring_nf
      _ = distToInt α := abs_neg _
  · calc
      distToInt α ≤ |α - ((-round (-α) : ℤ) : ℝ)| := distToInt_le_abs_sub α (-round (-α))
      _ = |-((-α) - round (-α))| := by push_cast; ring_nf
      _ = distToInt (-α) := abs_neg _

@[simp]
theorem distToInt_add_intCast (α : ℝ) (k : ℤ) : distToInt (α + k) = distToInt α := by
  refine le_antisymm ?_ ?_
  · calc
      distToInt (α + k) ≤ |(α + k) - ((round α + k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub (α + k) (round α + k)
      _ = |α - round α| := by push_cast; ring_nf
      _ = distToInt α := rfl
  · calc
      distToInt α ≤ |α - ((round (α + k) - k : ℤ) : ℝ)| :=
        distToInt_le_abs_sub α (round (α + k) - k)
      _ = |(α + k) - round (α + k)| := by push_cast; ring_nf
      _ = distToInt (α + k) := rfl

end AdditiveCharacterAndSpacing

section GallagherSobolev

end GallagherSobolev

section DualityPrinciple

end DualityPrinciple

section HilbertAndAnalyticLargeSieve

private theorem sum_inv_sq_spaced_le {R : ℕ} {x : Fin R → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i j : Fin R, i < j → δ ≤ x j - x i) (s : Fin R) :
    ∑ r : Fin R, (if r = s then 0 else (x r - x s)⁻¹ ^ 2) ≤ Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by
  have hgap : ∀ i j : Fin R, i ≤ j → (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) * δ ≤ x j - x i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | _
    · simp
    · have hind : ∀ d : ℕ, ∀ (a b : Fin R), (b : ℕ) = (a : ℕ) + d → (d : ℝ) * δ ≤ x b - x a := by
        intro d
        induction d with
        | zero =>
          intro a b hab
          have : a = b := Fin.ext (by omega)
          subst this; simp
        | succ d ih =>
          intro a b hab
          have hm_lt : (a : ℕ) + d < R := by omega
          let m : Fin R := ⟨(a : ℕ) + d, hm_lt⟩
          have hm1 : (d : ℝ) * δ ≤ x m - x a := ih a m rfl
          have hm2 : δ ≤ x b - x m := hx m b (Fin.mk_lt_mk.mpr (by omega))
          push_cast
          linarith
      have hdiff : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by
        have : (i : ℕ) ≤ (j : ℕ) := hij
        omega
      exact hind ((j : ℕ) - (i : ℕ)) i j hdiff
  have hterm_le : ∀ r : Fin R,
      (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2) ≤
        if r = s then 0 else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
    intro r
    split_ifs with hrs
    · exact le_rfl
    · have hne : (r : ℕ) ≠ (s : ℕ) := fun h => hrs (Fin.ext h)
      have hdist : (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) * δ ≤ |x r - x s| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : r ≤ s := Fin.le_def.mpr hlt.le
          have hg := hgap r s hle
          have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (s : ℕ) - (r : ℕ) := by omega
          have hnonneg : 0 ≤ x s - x r := by
            have h0 : 0 ≤ (((s : ℕ) - (r : ℕ) : ℕ) : ℝ) * δ := by positivity
            linarith
          rw [hab, abs_sub_comm, abs_of_nonneg hnonneg]
          exact hg
        · have hle : s ≤ r := Fin.le_def.mpr hgt.le
          have hg := hgap s r hle
          have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (r : ℕ) - (s : ℕ) := by omega
          have hnonneg : 0 ≤ x r - x s := by
            have h0 : 0 ≤ (((r : ℕ) - (s : ℕ) : ℕ) : ℝ) * δ := by positivity
            linarith
          rw [hab, abs_of_nonneg hnonneg]
          exact hg
      have hnat_pos : 0 < Int.natAbs ((r : ℤ) - (s : ℤ)) := Int.natAbs_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < Int.natAbs ((r : ℤ) - (s : ℤ)) := Nat.cast_pos.mpr hnat_pos
      have hprod_pos : 0 < (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) * δ := mul_pos hk_pos hδ
      have hinv_le : |x r - x s|⁻¹ ≤ δ⁻¹ * (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ)⁻¹ := by
        rw [← mul_inv_rev]
        exact inv_anti₀ hprod_pos hdist
      calc
        (x r - x s)⁻¹ ^ 2 = |x r - x s|⁻¹ ^ 2 := by rw [← abs_inv, sq_abs]
        _ ≤ (δ⁻¹ * (Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hinv_le 2
        _ = δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
            rw [mul_pow, inv_pow, inv_pow]
  have hsplit : ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) ≤
      2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
    have hlt_eq : ∑ r ∈ Finset.univ.filter (· < s),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 1 (s : ℕ), ((k : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun r _ => (s : ℕ) - (r : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        simp only [Finset.mem_Icc]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr₁ hr₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨⟨(s : ℕ) - k, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (s : ℕ) - (r : ℕ) := by omega
        rw [hab]
    have hgt_eq : ∑ r ∈ Finset.univ.filter (s < ·),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 1 (R - 1 - (s : ℕ)), ((k : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun r _ => (r : ℕ) - (s : ℕ)) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        simp only [Finset.mem_Icc]
        have hrlt : (r : ℕ) < R := r.isLt
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr₁ hr₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hslt : (s : ℕ) < R := s.isLt
        refine ⟨⟨(s : ℕ) + k, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hr
        have hab : Int.natAbs ((r : ℤ) - (s : ℤ)) = (r : ℕ) - (s : ℕ) := by omega
        rw [hab]
    have hlt : ∑ r ∈ Finset.univ.filter (· < s),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
      rw [hlt_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.le_of_lt s.isLt)) (fun _ _ _ => by positivity)
    have hgt : ∑ r ∈ Finset.univ.filter (s < ·),
        ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by
      rw [hgt_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => by positivity)
    have hpart : (Finset.univ : Finset (Fin R)) =
        insert s (Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy r s with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnot1 : s ∉ Finset.univ.filter (· < s) ∪ Finset.univ.filter (s < ·) := by simp
    have hdisj : Disjoint (Finset.univ.filter (· < s)) (Finset.univ.filter (s < ·)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter] at hr1 hr2
      exact lt_asymm hr1.2 hr2.2
    calc
      ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹)
          = ∑ r ∈ Finset.univ.filter (· < s), δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ +
              ∑ r ∈ Finset.univ.filter (s < ·), δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ := by
            conv_lhs => rw [hpart, Finset.sum_insert hnot1, Finset.sum_union hdisj]
            simp only [↓reduceIte, zero_add]
            congr 1
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hne : r ≠ s := (Finset.mem_filter.mp hr).2.ne
              simp [hne]
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hne : r ≠ s := (Finset.mem_filter.mp hr).2.ne'
              simp [hne]
      _ = δ⁻¹ ^ 2 * (∑ r ∈ Finset.univ.filter (· < s), ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹ +
            ∑ r ∈ Finset.univ.filter (s < ·), ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ δ⁻¹ ^ 2 * (∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ + ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹) := by
            gcongr
      _ = 2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := by ring
  have hzeta2 : ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
      hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 R) fun n _ => by positivity
    rw [hasSum_zeta_two.tsum_eq] at hsum_le
    simpa [one_div] using hsum_le
  calc
    ∑ r : Fin R, (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2)
        ≤ ∑ r : Fin R, (if r = s then (0 : ℝ) else δ⁻¹ ^ 2 * ((Int.natAbs ((r : ℤ) - (s : ℤ)) : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun r _ => hterm_le r
    _ ≤ 2 * δ⁻¹ ^ 2 * ∑ k ∈ Finset.Icc 1 R, ((k : ℝ) ^ 2)⁻¹ := hsplit
    _ ≤ 2 * δ⁻¹ ^ 2 * (Real.pi ^ 2 / 6) := by gcongr
    _ = Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by ring

theorem hilbert_inequality_real {R : ℕ} {x : Fin R → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i j : Fin R, i < j → δ ≤ x j - x i) (u : Fin R → ℂ) :
    ‖∑ r : Fin R, ∑ s : Fin R,
        (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ))‖ ≤
      Real.pi * δ⁻¹ * ∑ r : Fin R, ‖u r‖ ^ 2 := by
  let A : Matrix (Fin R) (Fin R) ℂ := fun r s =>
    if r = s then 0 else -Complex.I / ((x r - x s : ℝ) : ℂ)
  have hA : A.IsHermitian := by
    ext r s
    rw [Matrix.conjTranspose_apply]
    dsimp [A]
    by_cases hrs : r = s
    · subst hrs
      simp
    · simp only [hrs, Ne.symm hrs, ↓reduceIte, map_div₀, map_neg,
        Complex.conj_I, neg_neg, Complex.conj_ofReal]
      have hne : ((x r : ℂ) - (x s : ℂ)) ≠ 0 := by
        have hneR : x r ≠ x s := by
          rcases lt_or_gt_of_ne hrs with h | h
          · linarith [hx r s h]
          · linarith [hx s r h]
        exact_mod_cast sub_ne_zero.mpr hneR
      have hne' : ((x s : ℂ) - (x r : ℂ)) ≠ 0 := by
        have : ((x s : ℂ) - (x r : ℂ)) = -((x r : ℂ) - (x s : ℂ)) := by ring
        rw [this]
        exact neg_ne_zero.mpr hne
      push_cast
      field_simp [hne, hne']
      ring
  have heig_bd : ∀ j : Fin R, |hA.eigenvalues j| ≤ Real.pi * δ⁻¹ := by
    intro j
    let lam : ℝ := hA.eigenvalues j
    let v : Fin R → ℂ := ⇑(hA.eigenvectorBasis j)
    have hv_norm : ∑ r : Fin R, ‖v r‖ ^ 2 = 1 := by
      have h1 : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow]
      have h2 := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis j)
      rw [h1] at h2
      exact h2.symm
    have hv_eig : A *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
    have hv_coord : ∀ r : Fin R,
        ∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ)) =
          Complex.I * (lam : ℂ) * v r := by
      intro r
      have hrow := congrFun hv_eig r
      simp only [Matrix.mulVec, dotProduct, A, Pi.smul_apply, smul_eq_mul] at hrow
      have hmul := congrArg (Complex.I * ·) hrow
      rw [Finset.mul_sum] at hmul
      calc
        ∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))
            = ∑ s : Fin R, Complex.I * ((if r = s then (0 : ℂ) else -Complex.I / ((x r - x s : ℝ) : ℂ)) * v s) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              by_cases hsr : s = r
              · simp [hsr]
              · simp only [hsr, Ne.symm hsr, ↓reduceIte]
                ring_nf
                rw [Complex.I_sq]
                ring
        _ = Complex.I * ((lam : ℂ) * v r) := hmul
        _ = Complex.I * (lam : ℂ) * v r := by ring
    have hlam_sq : ((lam ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) := by
      have h1 : ((lam ^ 2 : ℝ) : ℂ) =
          ∑ r : Fin R, ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) := by
        have hr : ∑ r : Fin R, ‖(lam : ℂ) * v r‖ ^ 2 = lam ^ 2 * ∑ r : Fin R, ‖v r‖ ^ 2 := by
          simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
        rw [hv_norm, mul_one] at hr
        have hsumC : ((∑ r : Fin R, ‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) =
            ∑ r : Fin R, ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) := Complex.ofReal_sum _ _
        rw [← hsumC, hr]
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h2 : ((‖(lam : ℂ) * v r‖ ^ 2 : ℝ) : ℂ) =
          (Complex.I * (lam : ℂ) * v r) * star (Complex.I * (lam : ℂ) * v r) := by
        have hn : ‖Complex.I * (lam : ℂ) * v r‖ = ‖(lam : ℂ) * v r‖ := by
          rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
        rw [← hn, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [h2, ← hv_coord r, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    have hsum_expand :
        ∑ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) =
        ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
            ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
          ∑ s : Fin R, ∑ t : Fin R,
            if s = t then 0 else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                  ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
      have hexp1 : ∀ r : Fin R,
          (∑ s : Fin R, (if s = r then (0 : ℂ) else v s / ((x r - x s : ℝ) : ℂ))) *
          (∑ t : Fin R, (if t = r then (0 : ℂ) else star (v t) / ((x r - x t : ℝ) : ℂ))) =
          ∑ s : Fin R, ∑ t : Fin R,
            if r = s ∨ r = t then 0 else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) := by
        intro r
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hsr : s = r <;> by_cases htr : t = r
        · simp [hsr, htr]
        · simp [hsr, htr]
        · simp [hsr, htr]
        · simp only [hsr, htr, Ne.symm hsr, Ne.symm htr, or_self, ↓reduceIte]
          ring
      simp_rw [hexp1]
      rw [Finset.sum_comm]
      have hswap2 : (∑ s : Fin R, ∑ r : Fin R, ∑ t : Fin R,
          if r = s ∨ r = t then (0 : ℂ) else
            v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
          ∑ s : Fin R, ∑ t : Fin R, ∑ r : Fin R,
            if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
      rw [hswap2]
      
      have hsplit_st : ∀ s : Fin R,
          (∑ t : Fin R, ∑ r : Fin R,
            if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
          ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
            ∑ t : Fin R, if s = t then 0 else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                  ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
        intro s
        have hdiag_t :
            (∑ r : Fin R, if r = s ∨ r = s then (0 : ℂ) else
              v s * star (v s) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x s : ℝ) : ℂ)⁻¹)) =
            ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hrs : r = s
          · simp [hrs]
          · simp only [hrs, or_self, ↓reduceIte, RCLike.star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow, Complex.ofReal_inv]
            ring
        have hoff_t : ∀ t : Fin R, s ≠ t →
            (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else
              v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹)) =
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
          intro t hst
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hcond : r = s ∨ r = t
          · simp [hcond]
          · simp only [hcond, ↓reduceIte]
            rw [not_or] at hcond
            have h1 : ((x r - x s : ℝ) : ℂ) ≠ 0 := by
              have hne : x r ≠ x s := by
                rcases lt_or_gt_of_ne hcond.1 with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            have h2 : ((x r - x t : ℝ) : ℂ) ≠ 0 := by
              have hne : x r ≠ x t := by
                rcases lt_or_gt_of_ne hcond.2 with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            have h3 : ((x s - x t : ℝ) : ℂ) ≠ 0 := by
              have hne : x s ≠ x t := by
                rcases lt_or_gt_of_ne hst with h | h <;> linarith [hx _ _ h]
              exact_mod_cast sub_ne_zero.mpr hne
            push_cast at h1 h2 h3 ⊢
            field_simp [h1, h2, h3]
            ring
        calc
          (∑ t : Fin R, ∑ r : Fin R,
              if r = s ∨ r = t then (0 : ℂ) else
                v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹))
              = (∑ r : Fin R, if r = s ∨ r = s then (0 : ℂ) else
                  v s * star (v s) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x s : ℝ) : ℂ)⁻¹)) +
                ∑ t ∈ Finset.univ.erase s, ∑ r : Fin R,
                  if r = s ∨ r = t then (0 : ℂ) else
                    v s * star (v t) * (((x r - x s : ℝ) : ℂ)⁻¹ * ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
          _ = ((‖v s‖ ^ 2 : ℝ) : ℂ) *
                ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) +
              ∑ t : Fin R, if s = t then 0 else
                v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                  ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                    ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [hdiag_t]
                congr 1
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
                simp only [ite_true, zero_add]
                refine Finset.sum_congr rfl fun t ht => ?_
                have hst : s ≠ t := (Finset.mem_erase.mp ht).1.symm
                simp only [hst, ↓reduceIte]
                exact hoff_t t hst
      simp_rw [hsplit_st, Finset.sum_add_distrib]
    have hinner_split : ∀ s t : Fin R, s ≠ t →
        ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
            ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
            (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) +
            2 * ((x s - x t : ℝ) : ℂ)⁻¹ := by
      intro s t hst
      have hs_val : (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
            ((x t - x s : ℝ) : ℂ)⁻¹ := by
        have h1 : ∀ r : Fin R,
            (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) =
              (if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
                (if r = t then ((x t - x s : ℝ) : ℂ)⁻¹ else 0) := by
          intro r
          by_cases hrs : r = s <;> by_cases hrt : r = t
          · exact absurd (hrs.symm.trans hrt) hst
          · simp [hrs, hst]
          · simp [hrt, hst.symm]
          · simp [hrs, hrt]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      have ht_val : (∑ r : Fin R, if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) =
          (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) -
            ((x s - x t : ℝ) : ℂ)⁻¹ := by
        have h1 : ∀ r : Fin R,
            (if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) =
              (if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) -
                (if r = s then ((x s - x t : ℝ) : ℂ)⁻¹ else 0) := by
          intro r
          by_cases hrs : r = s <;> by_cases hrt : r = t
          · exact absurd (hrs.symm.trans hrt) hst
          · simp [hrs, hst]
          · simp [hrt, hst.symm]
          · simp [hrs, hrt]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      have hterm_sub : ∀ r : Fin R,
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹) =
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) -
          (if r = s ∨ r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := fun r => by
        split_ifs <;> simp
      simp_rw [hterm_sub, Finset.sum_sub_distrib, hs_val, ht_val]
      have hneg_inv : ((x t - x s : ℝ) : ℂ)⁻¹ = -((x s - x t : ℝ) : ℂ)⁻¹ := by
        rw [show (x t - x s : ℝ) = -(x s - x t) by ring, Complex.ofReal_neg, inv_neg]
      rw [hneg_inv]
      ring
    have hoff_cancel :
        (∑ s : Fin R, ∑ t : Fin R,
          if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹)) =
        2 * ∑ s : Fin R, ∑ t : Fin R,
          if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ) := by
      have hrew : ∀ s t : Fin R,
          (if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              ∑ r : Fin R, (if r = s ∨ r = t then (0 : ℂ) else
                ((x r - x s : ℝ) : ℂ)⁻¹ - ((x r - x t : ℝ) : ℂ)⁻¹)) =
          (if s = t then 0 else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) -
          (if s = t then 0 else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) +
          (if s = t then 0 else
            2 * (v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ))) := by
        intro s t
        by_cases hst : s = t
        · simp [hst]
        · simp only [hst, ↓reduceIte, hinner_split s t hst, Complex.ofReal_pow, Complex.ofReal_inv]
          ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h34 :
          (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) =
          (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
            v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) := by
        have hS3 :
            (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹)) =
            -Complex.I * (lam : ℂ) * ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
              (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) := by
          calc
            _ = ∑ s : Fin R, v s * (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) *
                  (∑ t : Fin R, if t = s then (0 : ℂ) else star (v t) / ((x s - x t : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                by_cases hst : s = t
                · simp [hst]
                · simp only [hst, Ne.symm hst, ↓reduceIte]; ring
            _ = ∑ s : Fin R, v s * (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) *
                  (-Complex.I * (lam : ℂ) * star (v s)) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have hstar := congrArg star (hv_coord s)
                rw [star_sum] at hstar
                have hstar_eq : (∑ t : Fin R, if t = s then (0 : ℂ) else star (v t) / ((x s - x t : ℝ) : ℂ)) =
                    ∑ t : Fin R, star (if t = s then (0 : ℂ) else v t / ((x s - x t : ℝ) : ℂ)) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  split_ifs <;> simp
                rw [hstar_eq, hstar]
                simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
            _ = -Complex.I * (lam : ℂ) * ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
                  (∑ r : Fin R, if r = s then (0 : ℂ) else ((x r - x s : ℝ) : ℂ)⁻¹) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                have hvsq : v s * star (v s) = ((‖v s‖ ^ 2 : ℝ) : ℂ) := by
                  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
                rw [← hvsq]
                ring
        have hS4 :
            (∑ s : Fin R, ∑ t : Fin R, if s = t then (0 : ℂ) else
              v s * star (v t) / ((x s - x t : ℝ) : ℂ) *
                (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹)) =
            -Complex.I * (lam : ℂ) * ∑ t : Fin R, ((‖v t‖ ^ 2 : ℝ) : ℂ) *
              (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := by
          rw [Finset.sum_comm]
          calc
            _ = ∑ t : Fin R, star (v t) * (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) *
                  (∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x s - x t : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                by_cases hst : s = t
                · simp [hst]
                · simp only [hst, ↓reduceIte]; ring
            _ = ∑ t : Fin R, star (v t) * (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) *
                  (-Complex.I * (lam : ℂ) * v t) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                have hneg : (∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x s - x t : ℝ) : ℂ)) =
                    -(∑ s : Fin R, if s = t then (0 : ℂ) else v s / ((x t - x s : ℝ) : ℂ)) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  split_ifs with hst
                  · simp
                  · rw [show (x s - x t : ℝ) = -(x t - x s) by ring, Complex.ofReal_neg, div_neg]
                rw [hneg, hv_coord t]
                ring
            _ = -Complex.I * (lam : ℂ) * ∑ t : Fin R, ((‖v t‖ ^ 2 : ℝ) : ℂ) *
                  (∑ r : Fin R, if r = t then (0 : ℂ) else ((x r - x t : ℝ) : ℂ)⁻¹) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hvsq : v t * star (v t) = ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
                  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
                rw [← hvsq]
                ring
        rw [hS3, hS4]
      rw [h34, sub_self, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hlam_eq := hlam_sq.trans hsum_expand
    rw [hoff_cancel] at hlam_eq
    let S1 : ℝ := ∑ s : Fin R, ‖v s‖ ^ 2 *
      ∑ r : Fin R, (if r = s then (0 : ℝ) else (x r - x s)⁻¹ ^ 2)
    have hS1_eq : ((S1 : ℝ) : ℂ) =
        ∑ s : Fin R, ((‖v s‖ ^ 2 : ℝ) : ℂ) *
          ∑ r : Fin R, (if r = s then (0 : ℂ) else (((x r - x s)⁻¹ ^ 2 : ℝ) : ℂ)) := by
      dsimp [S1]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    have hS5_norm : ‖∑ s : Fin R, ∑ t : Fin R,
        if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ S1 := by
      calc
        ‖∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖
            ≤ ∑ s : Fin R, ∑ t : Fin R,
                ‖if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => norm_sum_le _ _)
        _ ≤ ∑ s : Fin R, ∑ t : Fin R,
              (if s = t then (0 : ℝ) else ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) * (x s - x t)⁻¹ ^ 2) := by
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
            by_cases hst : s = t
            · simp [hst]
            · simp only [hst, ↓reduceIte, norm_mul, norm_star, Complex.norm_real,
                Real.norm_of_nonneg (sq_nonneg _)]
              have ham : ‖v s‖ * ‖v t‖ ≤ (‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2 := by
                nlinarith [sq_nonneg (‖v s‖ - ‖v t‖)]
              exact mul_le_mul_of_nonneg_right ham (sq_nonneg _)
        _ = (1 / 2 : ℝ) * (∑ s : Fin R, ‖v s‖ ^ 2 *
                ∑ t : Fin R, (if t = s then (0 : ℝ) else (x t - x s)⁻¹ ^ 2)) +
              (1 / 2 : ℝ) * (∑ t : Fin R, ‖v t‖ ^ 2 *
                ∑ s : Fin R, (if s = t then (0 : ℝ) else (x s - x t)⁻¹ ^ 2)) := by
            have hhalf : ∀ s t : Fin R,
                (if s = t then (0 : ℝ) else ((‖v s‖ ^ 2 + ‖v t‖ ^ 2) / 2) * (x s - x t)⁻¹ ^ 2) =
                (1 / 2 : ℝ) * (‖v s‖ ^ 2 * (if t = s then (0 : ℝ) else (x t - x s)⁻¹ ^ 2)) +
                (1 / 2 : ℝ) * (‖v t‖ ^ 2 * (if s = t then (0 : ℝ) else (x s - x t)⁻¹ ^ 2)) := by
              intro s t
              by_cases hst : s = t
              · simp [hst]
              · simp only [hst, Ne.symm hst, ↓reduceIte]
                have hsq : (x t - x s)⁻¹ ^ 2 = (x s - x t)⁻¹ ^ 2 := by
                  rw [show x t - x s = -(x s - x t) by ring, inv_neg, neg_sq]
                rw [hsq]
                ring
            simp_rw [hhalf, Finset.sum_add_distrib]
            congr 1
            · simp_rw [← Finset.mul_sum]
            · rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
        _ = S1 := by dsimp [S1]; ring
    have hS1_le : S1 ≤ Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by
      calc
        S1 ≤ ∑ s : Fin R, ‖v s‖ ^ 2 * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_spaced_le hδ hx s) (sq_nonneg _)
        _ = (∑ s : Fin R, ‖v s‖ ^ 2) * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by rw [← Finset.sum_mul]
        _ = Real.pi ^ 2 * δ⁻¹ ^ 2 / 3 := by rw [hv_norm, one_mul]
    have hlam_norm : lam ^ 2 ≤ 3 * S1 := by
      have hnorm_eq := congrArg norm hlam_eq
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg lam), ← hS1_eq] at hnorm_eq
      calc
        lam ^ 2 ≤ ‖((S1 : ℝ) : ℂ)‖ + ‖2 * ∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ :=
          hnorm_eq.le.trans (norm_add_le _ _)
        _ = S1 + 2 * ‖∑ s : Fin R, ∑ t : Fin R,
            if s = t then (0 : ℂ) else v s * star (v t) * (((x s - x t)⁻¹ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun s _ =>
            mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun t _ => by split_ifs <;> positivity)),
            norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ S1 + 2 * S1 := by gcongr
        _ = 3 * S1 := by ring
    have hlam_sq_le : lam ^ 2 ≤ (Real.pi * δ⁻¹) ^ 2 := by
      calc
        lam ^ 2 ≤ 3 * S1 := hlam_norm
        _ ≤ 3 * (Real.pi ^ 2 * δ⁻¹ ^ 2 / 3) := by gcongr
        _ = (Real.pi * δ⁻¹) ^ 2 := by ring
    have hpi_nn : 0 ≤ Real.pi * δ⁻¹ := mul_nonneg Real.pi_pos.le (inv_pos.mpr hδ).le
    rw [← abs_of_nonneg hpi_nn]
    exact sq_le_sq.mp (by simpa [sq_abs] using hlam_sq_le)
  
  let b := hA.eigenvectorBasis
  let uVec : EuclideanSpace ℂ (Fin R) := WithLp.toLp 2 u
  have hinner_eq :
      ⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ =
        -Complex.I * ∑ r : Fin R, ∑ s : Fin R,
          (if r = s then (0 : ℂ) else star (u r) * u s / ((x r - x s : ℝ) : ℂ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, uVec, WithLp.ofLp_toLp, dotProduct, Matrix.mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [A]
    split_ifs <;> ring
  have hspec_sum :
      ⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ =
        ∑ j : Fin R, ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hu_exp : uVec = ∑ j : Fin R, ⟪b j, uVec⟫_ℂ • b j := (b.sum_repr' uVec).symm
    have hAu : Matrix.toEuclideanLin A uVec =
        ∑ j : Fin R, (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) • b j := by
      calc
        Matrix.toEuclideanLin A uVec
            = Matrix.toEuclideanLin A (∑ j : Fin R, ⟪b j, uVec⟫_ℂ • b j) := by rw [← hu_exp]
        _ = ∑ j : Fin R, ⟪b j, uVec⟫_ℂ • Matrix.toEuclideanLin A (b j) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
        _ = ∑ j : Fin R, (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) • b j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have heig : Matrix.toEuclideanLin A (b j) = (hA.eigenvalues j : ℂ) • b j := by
              ext k
              have hmv := congrFun (hA.mulVec_eigenvectorBasis j) k
              simpa [Matrix.toLpLin_apply, b, RCLike.real_smul_eq_coe_smul] using hmv
            rw [heig, smul_smul]
    rw [hAu, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right]
    have h1 : ⟪uVec, b j⟫_ℂ = star ⟪b j, uVec⟫_ℂ := by
      simp
    have h2 : star ⟪b j, uVec⟫_ℂ * ⟪b j, uVec⟫_ℂ = ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc
      (⟪b j, uVec⟫_ℂ * (hA.eigenvalues j : ℂ)) * ⟪uVec, b j⟫_ℂ
          = (hA.eigenvalues j : ℂ) * (star ⟪b j, uVec⟫_ℂ * ⟪b j, uVec⟫_ℂ) := by
            rw [h1]; ring
      _ = ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [h2]
  have hnorm_parseval : ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 = ∑ r : Fin R, ‖u r‖ ^ 2 := by
    have h1 : ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 = ‖uVec‖ ^ 2 :=
      b.sum_sq_norm_inner_right uVec
    have h2 : ‖uVec‖ ^ 2 = ∑ r : Fin R, ‖u r‖ ^ 2 := by
      simpa [uVec] using EuclideanSpace.norm_sq_eq uVec
    exact h1.trans h2
  have hstar_sum :
      ‖∑ r : Fin R, ∑ s : Fin R,
          (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ))‖ =
        ‖⟪uVec, Matrix.toEuclideanLin A uVec⟫_ℂ‖ := by
    rw [hinner_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [← norm_star]
    congr 1
    rw [star_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hstar_sum, hspec_sum]
  calc
    ‖∑ j : Fin R, ((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖
        ≤ ∑ j : Fin R, ‖((hA.eigenvalues j : ℝ) : ℂ) * ((‖⟪b j, uVec⟫_ℂ‖ ^ 2 : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin R, |hA.eigenvalues j| * ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ j : Fin R, (Real.pi * δ⁻¹) * ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (heig_bd j) (sq_nonneg _)
    _ = Real.pi * δ⁻¹ * ∑ j : Fin R, ‖⟪b j, uVec⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = Real.pi * δ⁻¹ * ∑ r : Fin R, ‖u r‖ ^ 2 := by rw [hnorm_parseval]

end HilbertAndAnalyticLargeSieve

section ArithmeticLargeSieve

end ArithmeticLargeSieve

section BrunTitchmarshAndSelberg

end BrunTitchmarshAndSelberg

end AnalyticNumberTheory.SieveMethods
