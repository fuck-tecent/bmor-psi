import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52.
Source SHA256 f4ad5f11827b15745caf691cc446674121093bb05c130fa944c9da016cb0b97e; Git blob c6521fbdddaa9353702aef1d57be87e930d45240.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Lemma 5.2 (interpolation) of the fixed-shift paper, abstract form

Proof: the squared norms `n j = ‖A^j f‖²` are log-convex (`n (j+1)² ≤ n j * n (j+2)`, from
Cauchy and the Hermitian property), hence `n 1 ^ R ≤ n 0 ^ (R-1) * n R`; with
`|⟨f, A f⟩|² ≤ n 0 * n 1` this gives `|⟨f, A f⟩| ^ (2R) ≤ n 0 ^ (2R-1) * n R`.
Finally `n R ≤ K s² T_R` by expanding `A^R f = Σ_v f v • A^R e_v` and AM-GM.
-/

namespace KcShiftTII
namespace C2L52

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared norm of a vector. -/
noncomputable def nrm (x : ι → ℂ) : ℝ := ∑ w, ‖x w‖ ^ 2

lemma nrm_nonneg (x : ι → ℂ) : 0 ≤ nrm x := Finset.sum_nonneg (fun _ _ => by positivity)

lemma dot_self (x : ι → ℂ) : dotProduct (star x) x = ((nrm x : ℝ) : ℂ) := by
  unfold nrm dotProduct
  push_cast
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [Pi.star_apply]
  exact Complex.conj_mul' (x w)

lemma cs (x y : ι → ℂ) : ‖dotProduct (star x) y‖ ^ 2 ≤ nrm x * nrm y := by
  have h1 : ‖dotProduct (star x) y‖ ≤ ∑ w, ‖x w‖ * ‖y w‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun w _ => ?_)))
    simp [Pi.star_apply, norm_mul]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun w => ‖x w‖) (fun w => ‖y w‖)
  have h0 : 0 ≤ ‖dotProduct (star x) y‖ := norm_nonneg _
  calc ‖dotProduct (star x) y‖ ^ 2 ≤ (∑ w, ‖x w‖ * ‖y w‖) ^ 2 := by gcongr
    _ ≤ _ := h2

lemma herm_dot (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (x y : ι → ℂ) :
    dotProduct (star (Matrix.mulVec A x)) y = dotProduct (star x) (Matrix.mulVec A y) := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

lemma pow_succ_mulVec (A : Matrix ι ι ℂ) (j : ℕ) (f : ι → ℂ) :
    Matrix.mulVec (A ^ (j + 1)) f = Matrix.mulVec A (Matrix.mulVec (A ^ j) f) := by
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- Log-convexity of `n j = ‖A^j f‖²`. -/
lemma logconv (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ι → ℂ) (j : ℕ) :
    nrm (Matrix.mulVec (A ^ (j + 1)) f) ^ 2 ≤
      nrm (Matrix.mulVec (A ^ j) f) * nrm (Matrix.mulVec (A ^ (j + 2)) f) := by
  set v := Matrix.mulVec (A ^ j) f
  have e1 : Matrix.mulVec (A ^ (j + 1)) f = Matrix.mulVec A v := pow_succ_mulVec A j f
  have e2 : Matrix.mulVec (A ^ (j + 2)) f = Matrix.mulVec A (Matrix.mulVec A v) := by
    rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ_mulVec, e1]
  have key : dotProduct (star (Matrix.mulVec A v)) (Matrix.mulVec A v) =
      dotProduct (star v) (Matrix.mulVec (A ^ (j + 2)) f) := by
    rw [herm_dot A hA, e2]
  rw [dot_self] at key
  have hn : nrm (Matrix.mulVec A v) = ‖dotProduct (star v) (Matrix.mulVec (A ^ (j + 2)) f)‖ := by
    rw [← key, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg _)]
  rw [e1, hn]
  exact cs _ _

lemma ratio_step (n : ℕ → ℝ) (hn : ∀ j, 0 ≤ n j) (hlc : ∀ j, n (j + 1) ^ 2 ≤ n j * n (j + 2)) :
    ∀ j, n j * n 1 ≤ n 0 * n (j + 1) := by
  intro j
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    rcases (hn (j + 1)).lt_or_eq with hpos | hz
    · have h3 : n (j + 1) * (n (j + 1) * n 1) ≤ n (j + 1) * (n 0 * n (j + 2)) := by
        calc n (j + 1) * (n (j + 1) * n 1) = n (j + 1) ^ 2 * n 1 := by ring
          _ ≤ (n j * n (j + 2)) * n 1 := by gcongr; exact hn 1; exact hlc j
          _ = (n j * n 1) * n (j + 2) := by ring
          _ ≤ (n 0 * n (j + 1)) * n (j + 2) := by gcongr; exact hn _
          _ = n (j + 1) * (n 0 * n (j + 2)) := by ring
      exact le_of_mul_le_mul_left h3 hpos
    · rw [← hz, zero_mul]; exact mul_nonneg (hn 0) (hn _)

lemma pow_bound (n : ℕ → ℝ) (hn : ∀ j, 0 ≤ n j) (hlc : ∀ j, n (j + 1) ^ 2 ≤ n j * n (j + 2)) :
    ∀ R, 1 ≤ R → n 1 ^ R ≤ n 0 ^ (R - 1) * n R := by
  intro R hR
  induction R with
  | zero => omega
  | succ R ih =>
    rcases Nat.eq_zero_or_pos R with h0 | hpos
    · subst h0; simp
    · have ih' := ih hpos
      have hs := ratio_step n hn hlc R
      calc n 1 ^ (R + 1) = n 1 ^ R * n 1 := pow_succ _ _
        _ ≤ (n 0 ^ (R - 1) * n R) * n 1 := by gcongr; exact hn 1
        _ = n 0 ^ (R - 1) * (n R * n 1) := by ring
        _ ≤ n 0 ^ (R - 1) * (n 0 * n (R + 1)) := by gcongr; exact pow_nonneg (hn 0) _
        _ = n 0 ^ (R + 1 - 1) * n (R + 1) := by
          rw [show R + 1 - 1 = (R - 1) + 1 by omega, pow_succ]; ring

/-- `n R ≤ K s² T_R`. -/
lemma nR_bound (A : Matrix ι ι ℂ) (R : ℕ) (Sset : Finset ι) (f : ι → ℂ)
    (hf : ∀ v, v ∉ Sset → f v = 0) (K s : ℝ) (hs : 0 ≤ s) (hfs : ∀ v, ‖f v‖ ≤ s)
    (hK : ∀ v ∈ Sset, ((Sset.filter (fun v' =>
        dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1)))
          (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).card : ℝ) ≤ K) :
    nrm (Matrix.mulVec (A ^ R) f) ≤
      K * s ^ 2 * ∑ v ∈ Sset, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2 := by
  set g : ι → ι → ℂ := fun v => Matrix.mulVec (A ^ R) (Pi.single v 1) with hg
  set t : ι → ℝ := fun v => nrm (g v) with ht
  have hfsum : f = ∑ v ∈ Sset, f v • (Pi.single v (1 : ℂ) : ι → ℂ) := by
    funext w
    rw [Finset.sum_apply]
    by_cases hw : w ∈ Sset
    · rw [Finset.sum_eq_single w]
      · simp
      · intro b _ hb; simp [Pi.single_apply, Ne.symm hb]
      · intro h; exact absurd hw h
    · rw [hf w hw, Finset.sum_eq_zero]
      intro b hb
      have : w ≠ b := fun h => hw (h ▸ hb)
      simp [Pi.single_apply, this]
  have hAf : Matrix.mulVec (A ^ R) f = ∑ v ∈ Sset, f v • g v := by
    conv_lhs => rw [hfsum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Matrix.mulVec_smul]
  have hexp : dotProduct (star (Matrix.mulVec (A ^ R) f)) (Matrix.mulVec (A ^ R) f) =
      ∑ v ∈ Sset, ∑ v' ∈ Sset, star (f v) * f v' * dotProduct (star (g v)) (g v') := by
    rw [hAf, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hnorm : nrm (Matrix.mulVec (A ^ R) f) =
      ‖dotProduct (star (Matrix.mulVec (A ^ R) f)) (Matrix.mulVec (A ^ R) f)‖ := by
    rw [dot_self, Complex.norm_real, Real.norm_of_nonneg (nrm_nonneg _)]
  -- each term
  have hterm : ∀ v ∈ Sset, ∀ v' ∈ Sset,
      ‖star (f v) * f v' * dotProduct (star (g v)) (g v')‖ ≤
        if dotProduct (star (g v)) (g v') ≠ 0 then s ^ 2 * ((t v + t v') / 2) else 0 := by
    intro v _ v' _
    split_ifs with hne
    · rw [norm_mul, norm_mul, norm_star]
      have hcs := cs (g v) (g v')
      have hd : ‖dotProduct (star (g v)) (g v')‖ ≤ (t v + t v') / 2 := by
        have htv : 0 ≤ t v := nrm_nonneg _
        have htv' : 0 ≤ t v' := nrm_nonneg _
        nlinarith [sq_nonneg (t v - t v'), norm_nonneg (dotProduct (star (g v)) (g v')),
          sq_nonneg (‖dotProduct (star (g v)) (g v')‖ - (t v + t v') / 2)]
      have h1 := hfs v
      have h2 := hfs v'
      calc ‖f v‖ * ‖f v'‖ * ‖dotProduct (star (g v)) (g v')‖ ≤ s * s * ((t v + t v') / 2) := by
            gcongr
        _ = s ^ 2 * ((t v + t v') / 2) := by ring
    · push_neg at hne; rw [hne, mul_zero, norm_zero]
  have hsym : ∀ v v', dotProduct (star (g v)) (g v') ≠ 0 ↔ dotProduct (star (g v')) (g v) ≠ 0 := by
    intro v v'
    have : dotProduct (star (g v')) (g v) = star (dotProduct (star (g v)) (g v')) := by
      exact Matrix.star_dotProduct (g v') (g v)
    rw [this]; simp
  rw [hnorm, hexp]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun v _ => norm_sum_le _ _)).trans ?_
  refine (Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun v' hv' => hterm v hv v' hv'))).trans ?_
  -- split the AM-GM sum
  have hsplit : ∀ v ∈ Sset, ∀ v' ∈ Sset,
      (if dotProduct (star (g v)) (g v') ≠ 0 then s ^ 2 * ((t v + t v') / 2) else 0) =
        s ^ 2 / 2 * ((if dotProduct (star (g v)) (g v') ≠ 0 then t v else 0) +
          (if dotProduct (star (g v')) (g v) ≠ 0 then t v' else 0)) := by
    intro v _ v' _
    by_cases h : dotProduct (star (g v)) (g v') ≠ 0
    · rw [if_pos h, if_pos h, if_pos ((hsym v v').1 h)]; ring
    · rw [if_neg h, if_neg h, if_neg (fun h' => h ((hsym v v').2 h'))]; ring
  rw [Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun v' hv' => hsplit v hv v' hv'))]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v v' =>
    if dotProduct (star (g v')) (g v) ≠ 0 then t v' else (0 : ℝ))]
  have hdeg : ∑ v ∈ Sset, ∑ v' ∈ Sset,
      (if dotProduct (star (g v)) (g v') ≠ 0 then t v else (0 : ℝ)) ≤ K * ∑ v ∈ Sset, t v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun v hv => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hK v hv) (nrm_nonneg (g v))
  have hst : 0 ≤ s ^ 2 / 2 := by positivity
  calc s ^ 2 / 2 * (∑ v ∈ Sset, ∑ v' ∈ Sset,
        (if dotProduct (star (g v)) (g v') ≠ 0 then t v else 0) +
        ∑ v ∈ Sset, ∑ v' ∈ Sset, (if dotProduct (star (g v)) (g v') ≠ 0 then t v else 0))
      ≤ s ^ 2 / 2 * (K * ∑ v ∈ Sset, t v + K * ∑ v ∈ Sset, t v) := by gcongr
    _ = K * s ^ 2 * ∑ v ∈ Sset, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2 := by
      simp only [ht, hg, nrm]; ring

end C2L52

open C2L52 in
theorem lem52 : Lem52Stmt := by
  intro ι _ _ A hA R hR Sset f hf K s hs hfs hK
  set n : ℕ → ℝ := fun j => nrm (Matrix.mulVec (A ^ j) f) with hn_def
  have hn : ∀ j, 0 ≤ n j := fun j => nrm_nonneg _
  have hlc : ∀ j, n (j + 1) ^ 2 ≤ n j * n (j + 2) := fun j => logconv A hA f j
  have hpow := pow_bound n hn hlc R hR
  have h0 : n 0 = ∑ v, ‖f v‖ ^ 2 := by simp [hn_def, nrm]
  set P := ‖dotProduct (star f) (Matrix.mulVec A f)‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  have hP2 : P ^ 2 ≤ n 0 * n 1 := by
    have := cs f (Matrix.mulVec A f)
    simpa [hn_def] using this
  set Q := K * s ^ 2 * ∑ v ∈ Sset, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2 with hQ
  have hnR : n R ≤ Q := nR_bound A R Sset f hf K s hs hfs hK
  have hQ0 : 0 ≤ Q := (hn R).trans hnR
  -- P^(2R) ≤ n0^(2R-1) * Q
  have hmain : P ^ (2 * R) ≤ n 0 ^ (2 * R - 1) * Q := by
    calc P ^ (2 * R) = (P ^ 2) ^ R := by rw [pow_mul]
      _ ≤ (n 0 * n 1) ^ R := by gcongr
      _ = n 0 ^ R * n 1 ^ R := mul_pow _ _ _
      _ ≤ n 0 ^ R * (n 0 ^ (R - 1) * n R) := by gcongr; exact pow_nonneg (hn 0) _
      _ = n 0 ^ (2 * R - 1) * n R := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ n 0 ^ (2 * R - 1) * Q := by gcongr; exact pow_nonneg (hn 0) _
  have hR2 : (2 * R : ℕ) ≠ 0 := by omega
  have hRr : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  have hexp : (1 : ℝ) / (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ)⁻¹ := by push_cast; ring
  rw [← h0]
  calc P = (P ^ (2 * R)) ^ (((2 * R : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hP0 hR2).symm
    _ ≤ (n 0 ^ (2 * R - 1) * Q) ^ (((2 * R : ℕ) : ℝ)⁻¹) := by
      gcongr
    _ = (n 0 ^ (2 * R - 1)) ^ (((2 * R : ℕ) : ℝ)⁻¹) * Q ^ (((2 * R : ℕ) : ℝ)⁻¹) :=
      Real.mul_rpow (pow_nonneg (hn 0) _) hQ0
    _ = n 0 ^ (1 - 1 / (2 * (R : ℝ))) * Q ^ (1 / (2 * (R : ℝ))) := by
      rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul (hn 0)]
      congr 2
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp

end KcShiftTII
end SourcePart001

