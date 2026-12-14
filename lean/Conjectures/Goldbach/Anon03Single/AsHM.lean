import Mathlib

/-!
Weighted Halász–Montgomery estimate. The Cauchy–Schwarz step uses the normalized
weights on the support, whereas the Gram matrix is taken on the larger set.
This is the finite duality argument used for character sums in Goldbach-Proofs,
MoebiusShiftedPrimesLargeShift.lean, lemma qgs (Apache-2.0).
-/

open Finset
open scoped Classical ComplexConjugate
namespace ASingle.MA

variable {ι τ : Type*} {S U : Finset ι} {T : Finset τ} {w : ι → ℝ}
  {c : ι → ℂ} {e : τ → ι → ℂ} {A : τ → ℂ}

private theorem hm_pair (T : Finset τ) (hsub : S ⊆ U) (hw : ∀ i ∈ U, 0 ≤ w i)
    (hws : ∑ i ∈ S, w i = 1) (hc : ∀ i ∈ S, ‖c i‖ ≤ 4 * w i)
    (hA : ∀ t, A t = ∑ i ∈ S, c i * e t i) :
    (∑ t ∈ T, ‖A t‖ ^ 2) ^ 2 ≤
      16 * ∑ i ∈ U, w i * ‖∑ t ∈ T, conj (A t) * e t i‖ ^ 2 := by
  let B (i : ι) := ∑ t ∈ T, conj (A t) * e t i
  have hp : ((∑ t ∈ T, ‖A t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, c i * B i := by
    rw [Complex.ofReal_sum]
    simp only [B, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [Complex.sq_norm, ← Complex.mul_conj]
    conv_lhs => lhs; rw [hA t]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hn : 0 ≤ ∑ t ∈ T, ‖A t‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : (∑ t ∈ T, ‖A t‖ ^ 2) ≤ 4 * ∑ i ∈ S, w i * ‖B i‖ := by
    have he := congrArg norm hp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at he
    rw [he, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i hi) (norm_nonneg _)
  have hwB : ∀ i ∈ U, 0 ≤ w i * ‖B i‖ ^ 2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun i => w i * ‖B i‖) (f := w) (g := fun i => w i * ‖B i‖ ^ 2)
    (fun i hi => hw i (hsub hi)) (fun i hi => hwB i (hsub hi))
    (fun _ _ => by exact le_of_eq (by ring))
  rw [hws, one_mul] at hcs
  refine (pow_le_pow_left₀ hn hb 2).trans ?_
  rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hwB i hi))) (by norm_num)

private theorem hm_expand (U : Finset ι) (T : Finset τ) (w : ι → ℝ)
    (e : τ → ι → ℂ) (d : τ → ℂ) :
    ((∑ i ∈ U, w i * ‖∑ t ∈ T, d t * e t i‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ T, ∑ u ∈ T, d t * conj (d u) *
        ∑ i ∈ U, (w i : ℂ) * (e t i * conj (e u i)) := by
  have hi (i : ι) :
      ((w i * ‖∑ t ∈ T, d t * e t i‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ T, ∑ u ∈ T, d t * conj (d u) * ((w i : ℂ) * (e t i * conj (e u i))) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by rw [map_mul]; ring
  simp only [Complex.ofReal_sum, hi]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

private theorem hm_gram {d : τ → ℂ} {K : τ → τ → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i)
    (hd : ∀ t ∈ T, ‖d t‖ ≤ 4) (hK : ∀ t ∈ T, ∀ u ∈ T, 0 ≤ K t u)
    (hg : ∀ t ∈ T, ∀ u ∈ T,
      ‖∑ i ∈ U, (w i : ℂ) * (e t i * conj (e u i))‖ ≤ K t u) :
    (∑ i ∈ U, w i * ‖∑ t ∈ T, d t * e t i‖ ^ 2) ≤
      16 * ∑ t ∈ T, ∑ u ∈ T, K t u := by
  have he := congrArg norm (hm_expand U T w e d)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))] at he
  rw [he, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm, mul_comm (16 : ℝ)]
  have hdu : ‖d t‖ * ‖d u‖ ≤ 16 :=
    (mul_le_mul (hd t ht) (hd u hu) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact mul_le_mul (hg t ht u hu) hdu (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hK t ht u hu)

/-- A weighted large-values bound from diagonal and off-diagonal correlations. -/
theorem spot_hm {ι : Type} {S U : Finset ι} {T : Finset ℝ} {w : ι → ℝ}
    {c : ι → ℂ} {e : ℝ → ι → ℂ} {A : ℝ → ℂ} {L δ η : ℝ}
    (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsub : S ⊆ U) (hw : ∀ i ∈ U, 0 ≤ w i) (hws : ∑ i ∈ S, w i = 1)
    (hc : ∀ i ∈ S, ‖c i‖ ≤ 4 * w i) (hA : ∀ t, A t = ∑ i ∈ S, c i * e t i)
    (h4 : ∀ t, ‖A t‖ ≤ 4) (hbad : ∀ t ∈ T, δ ≤ ‖A t‖ ^ 2)
    (hg : ∀ t ∈ T, ∀ u ∈ T,
      ‖∑ i ∈ U, (w i : ℂ) * (e t i * conj (e u i))‖ ≤ (if t = u then 16 * L else 0) + 8 * η) :
    ((T.card : ℝ) * δ) ^ 2 ≤ 256 * T.card * (16 * L + T.card * 8 * η) := by
  let K (t u : ℝ) := (if t = u then 16 * L else 0) + 8 * η
  have hK : ∀ t ∈ T, ∀ u ∈ T, 0 ≤ K t u := by
    intro t _ u _
    have hL0 : 0 ≤ L := le_trans zero_le_one hL
    unfold K
    split <;> positivity
  have hsum : (∑ t ∈ T, ∑ u ∈ T, K t u) = T.card * (16 * L + T.card * 8 * η) := by
    trans ∑ _t ∈ T, (16 * L + T.card * 8 * η)
    · refine sum_congr rfl fun t ht => ?_
      unfold K
      rw [sum_add_distrib, sum_ite_eq_of_mem T t (fun _ => 16 * L) ht,
        sum_const, nsmul_eq_mul, mul_assoc]
    · rw [sum_const, nsmul_eq_mul]
  have hd : ∀ t ∈ T, ‖conj (A t)‖ ≤ 4 := by
    intro t _
    rw [Complex.norm_conj]
    exact h4 t
  have hlow : (T.card : ℝ) * δ ≤ ∑ t ∈ T, ‖A t‖ ^ 2 := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hbad
  have hgram := hm_gram (d := fun t => conj (A t)) hw hd hK hg
  rw [hsum] at hgram
  refine (pow_le_pow_left₀ (by positivity) hlow 2).trans ((hm_pair T hsub hw hws hc hA).trans ?_)
  exact (mul_le_mul_of_nonneg_left hgram (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)

end ASingle.MA
