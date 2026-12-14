import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseConcatArith
import Conjectures.Goldbach.Ogp07CancellationFull.VPCube

open Finset
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

lemma fejer_bound {μ : DirWeight} {b : ℝ} (hw : ∀ x, μ.w x ≤ b) (z : ℤ) :
    μ.fejer.w z ≤ b := by
  rw [DirWeight.w_eq_re_sum_ite,DirWeight.fejer,DirWeight.sum_sub μ μ
    (fun x => if x = z then 1 else 0), Complex.re_sum]
  calc
    _ ≤ ∑ x ∈ μ.supp, μ.w x * b := by
      refine sum_le_sum fun x _ => ?_
      have eq : ∑ y ∈ μ.supp, (μ.w x : ℂ) * (μ.w y : ℂ) * (if x-y = z then 1 else 0) =
          (μ.w x : ℂ) * (μ.w (x-z) : ℂ) := by
        rw [DirWeight.w_eq_sum_ite μ (x-z), mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [mul_assoc,show x-y = z ↔ y = x-z by omega]
      rw [eq, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (hw _) (μ.nonneg _)
    _ = b := by rw [← sum_mul,μ.sum_eq_one,one_mul]

lemma box_flat {s : ℕ} (μ : Fin s → DirWeight) (F : ℤ → ℂ) {b : ℝ}
    (hw : ∀ i z, (μ i).w z ≤ b) :
    boxPowR μ F ^ 2 ≤ b ^ s * ∑ d ∈ Fintype.piFinset (fun i => (μ i).fejer.supp),
      ‖∑' x : ℤ, deltaVec d F x‖ ^ 2 := by
  let S := Fintype.piFinset (fun i => (μ i).fejer.supp)
  let W := fun d : Fin s → ℤ => ∏ i, (μ i).fejer.w (d i)
  have hw₀ : ∀ d, 0 ≤ W d := fun d => prod_nonneg fun i _ => (μ i).fejer.nonneg _
  have hw₁ : ∑ d ∈ S, W d = 1 := by
    unfold S W
    rw [← prod_univ_sum (fun i => (μ i).fejer.supp) (fun i z => (μ i).fejer.w z)]
    exact prod_eq_one fun i _ => (μ i).fejer.sum_eq_one
  have h : (boxPowR μ F) ^ 2 ≤ ‖boxPow μ F‖ ^ 2 := by
    rw [boxPowR, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  rw [boxPow_eq_fejer] at h
  refine h.trans ((norm_sum_sq_le_of_prob S W (fun d _ => hw₀ d) hw₁
    (fun d => ∑' x, deltaVec d F x)).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ ∏ _i : Fin s, b := prod_le_prod₀ (fun i _ => (μ i).fejer.nonneg _) (fun i _ => fejer_bound (hw i) _)
    _ = _ := by simp

open OGPWindow

lemma card_upper (s M : ℕ) (hm : 1 ≤ M) :
    ((cubes s M).card : ℝ) ≤ (M:ℝ) * (3*M:ℝ)^s := by
  suffices (cubes s M).card ≤ M * (3*M)^s by exact_mod_cast this
  unfold cubes
  apply (card_filter_le _ _).trans
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Int.card_Icc,Int.card_Icc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

lemma box_upper {s M H : ℕ} (hm : 1 ≤ M) (f : ℕ → ℂ) (hf : B f)
    (μ : Fin s → DirWeight) (hw : ∀ i z, (μ i).w z ≤ 1 / (H:ℝ)) :
    boxPowR μ (cut M f) ^ 2 ≤
      (1/(H:ℝ))^s * (U (s+1) M f * (M * (3*(M:ℝ))^(s+1))) := by
  let D := Fintype.piFinset (fun i => (μ i).fejer.supp)
  let T := D ∪ Fintype.piFinset (fun _ : Fin s => Icc (-(M:ℤ)) (M:ℤ))
  refine (box_flat μ (cut M f) hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply (sum_le_sum_of_subset_of_nonneg (show D ⊆ T from subset_union_left)
    (fun d _ _ => sq_nonneg _)).trans
  rw [squares_total M s f T subset_union_right]
  have hc : (0:ℝ) < (cubes (s+1) M).card :=
    by exact_mod_cast card_pos.mpr (cubes_nonempty _ hm)
  have hn : 0 ≤ U (s+1) M f := by unfold U; positivity
  have hp := pow_le_of_le_one hn (U_le_one hm hf) (by positivity : (2^(s+1):ℕ) ≠ 0)
  rw [U_pow] at hp
  exact ((div_le_iff₀ hc).mp hp).trans (mul_le_mul_of_nonneg_left (card_upper _ _ hm) hn)

end Conjectures.Goldbach.Ogp07.Peluse.Varied
