import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Cauchy with weights 1/t and t, retaining the signs of both Ramanujan
sums until after summation over the common interval. The harmonic
estimate is ChowlaCore.harmonic_sum_le from Goldbach-Proofs contributors,
ChowlaTypicalLiouvilleCancellation (Apache-2.0).
-/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ASingle.TI

private lemma product_sums {A : Type} [CommSemiring A] (S P : Finset ℕ)
    (d : ℕ → A) (f g : ℕ → ℕ → A) :
    (∑ t ∈ S, d t * (∑ p ∈ P, f p t) * (∑ q ∈ P, g q t)) =
    ∑ p ∈ P, ∑ q ∈ P, ∑ t ∈ S, d t * f p t * g q t := by
  calc
    _ = ∑ t ∈ S, ∑ p ∈ P, ∑ q ∈ P, d t * f p t * g q t := by
      refine sum_congr rfl fun t _ => ?_
      conv_lhs => lhs; rw [mul_sum]
      rw [sum_mul]
      simp_rw [mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => sum_comm

private lemma weighted {X : ℕ} (hX : 1 ≤ X) (G Z : ℕ → ℂ) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖∑ t ∈ Icc 1 X, G t * Z t‖ ^ 2 ≤ Lg X * ∑ t ∈ Icc 1 X, (t:ℝ) * ‖Z t‖ ^ 2 := by
  let f := fun t : ℕ => (Real.sqrt t)⁻¹
  let g := fun t : ℕ => Real.sqrt t * ‖Z t‖
  have hm : ‖∑ t ∈ Icc 1 X, G t * Z t‖ ≤ ∑ t ∈ Icc 1 X, f t * g t := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ht).1
    rw [norm_mul,show f t * g t = ‖Z t‖ by
      unfold f g
      rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr ht0).ne',one_mul]]
    exact mul_le_of_le_one_left (norm_nonneg _) (hG t)
  have hf : (∑ t ∈ Icc 1 X, f t ^ 2) ≤ Lg X := by
    simp only [f,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [Lg,one_div] using ChowlaCore.harmonic_sum_le X hX
  have hg : (∑ t ∈ Icc 1 X, g t ^ 2) = ∑ t ∈ Icc 1 X, (t:ℝ) * ‖Z t‖ ^ 2 := by
    simp only [g,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
    ((sum_mul_sq_le_sq_mul_sq (Icc 1 X) f g).trans ?_)
  rw [hg]
  exact mul_le_mul_of_nonneg_right hf (sum_nonneg fun _ _ => by positivity)

private lemma endpt_le (X h p : ℕ) : endpt X h p ≤ X :=
  (Nat.div_le_self _ _).trans (by omega)

private lemma trim {X Y : ℕ} (h : Y ≤ X) :
    (Icc 1 X).filter (fun t => t ≤ Y) = Icc 1 Y := by
  ext t
  simp only [mem_filter,mem_Icc]
  omega

private def row (X h : ℕ) (σ : ℕ → ℂ) (K : ℕ → ℕ → ℝ) (p t : ℕ) : ℂ :=
  if t ≤ endpt X h p then σ p * (K p t : ℂ) else 0

private lemma bil_rows (X h : ℕ) (P : Finset ℕ) (σ G : ℕ → ℂ) (K : ℕ → ℕ → ℝ) :
    bil X h P σ G K = ∑ t ∈ Icc 1 X, G t * ∑ p ∈ P, row X h σ K p t := by
  unfold bil
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 X)]
  refine sum_congr rfl fun p _ => ?_
  rw [← trim (endpt_le X h p),sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t ≤ endpt X h p
  · simp only [row,ite_eq_left ht]
    ring
  · simp [row,ht]

private lemma row_pair (X h : ℕ) (σ : ℕ → ℂ) (K : ℕ → ℕ → ℝ) (p q : ℕ) :
    (∑ t ∈ Icc 1 X, (t:ℂ) * row X h σ K p t * conj (row X h σ K q t)) =
      σ p * conj (σ q) * ↑(∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * K p t * K q t) := by
  rw [← trim ((min_le_left _ (endpt X h q)).trans (endpt_le X h p)),sum_filter,
    Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases hp : t ≤ endpt X h p
  · by_cases hq : t ≤ endpt X h q
    · simp only [row,ite_eq_left hp,ite_eq_left hq,ite_eq_left (le_min hp hq),
        Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,Complex.conj_ofReal]
      ring
    · simp [row,le_min_iff,hq]
  · simp [row,le_min_iff,hp]

private lemma energy (X h : ℕ) (P : Finset ℕ) (σ : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (K : ℕ → ℕ → ℝ) :
    (∑ t ∈ Icc 1 X, (t:ℝ) * ‖∑ p ∈ P, row X h σ K p t‖ ^ 2) ≤
      ∑ p ∈ P, ∑ q ∈ P, |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
        (t:ℝ) * K p t * K q t| := by
  let f := row X h σ K
  let E := ∑ t ∈ Icc 1 X, (t:ℝ) * ‖∑ p ∈ P, f p t‖ ^ 2
  have hn : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  have he : (E:ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ t ∈ Icc 1 X, (t:ℂ)*f p t*conj (f q t) := by
    unfold E
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow,← Complex.mul_conj',map_sum]
    simp_rw [← mul_assoc]
    exact product_sums (Icc 1 X) P (fun t => (t:ℂ)) f (fun q t => conj (f q t))
  change E ≤ _
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  unfold f
  rw [row_pair,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hσ p)).trans (hσ q)

private lemma expand_big (R Q h p q T : ℕ) (a : ℕ → ℕ → ℝ) :
    |∑ t ∈ Icc 1 T, (t:ℝ) * big R Q a h p t * big R Q a h q t| ≤
      ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q, |a p r| * |a q s| *
        |∑ t ∈ Icc 1 T, (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)| := by
  unfold big
  rw [product_sums (Icc 1 T) (Ioc R Q) (fun t => (t:ℝ))
    (fun r t => a p r * rc r (p*t+h)) (fun s t => a q s * rc s (q*t+h))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← abs_mul,← abs_mul,mul_sum]
  exact le_of_eq (congrArg abs (sum_congr rfl fun t _ => by ring))

lemma bil_big_cs {X h R Q : ℕ} (hX : 1 ≤ X) (P : Finset ℕ) (σ G : ℕ → ℂ)
    (hσ : ∀ n, ‖σ n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) (a : ℕ → ℕ → ℝ) :
    ‖bil X h P σ G (big R Q a h)‖ ^ 2 ≤
      Lg X * (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ Ioc R Q, ∑ s ∈ Ioc R Q,
        |a p r| * |a q s| * |∑ t ∈ Icc 1 (min (endpt X h p) (endpt X h q)),
          (t:ℝ) * rc r (p*t+h) * rc s (q*t+h)|) := by
  rw [bil_rows]
  refine (weighted hX G (fun t => ∑ p ∈ P, row X h σ (big R Q a h) p t) hG).trans ?_
  have hL : 0 ≤ Lg X := by
    unfold Lg
    have := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
    positivity
  refine mul_le_mul_of_nonneg_left ((energy X h P σ hσ (big R Q a h)).trans ?_) hL
  exact sum_le_sum fun p _ => sum_le_sum fun q _ => expand_big R Q h p q _ a

end ASingle.TI
end
