import Mathlib

open Finset
namespace SqrtPole

theorem compare (a T : ℕ → ℝ) (N : ℕ) (E J C : ℝ) (hN : 1 ≤ N)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hJE : J ≤ E) (ha : ∀ d, 0 ≤ a d) (ha0 : a 0 = 0)
    (hs : Summable (fun d : ℕ => a d/(d:ℝ)))
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (heuler : C*(∑' d : ℕ, a d/(d:ℝ))=1)
    (hp : (∑ d ∈ Icc 1 N,a d) ≤ 3*(1+Real.log N))
    (ht : (∑' d : ℕ, if N<d then a d/(d:ℝ) else 0) ≤ 6/(N:ℝ))
    (hT : ∀ d > 0, 0 ≤ T d ∧ T d ≤ E*(N:ℝ)/(2*d))
    (herr : ∀ d > 0, |T d-J*(N:ℝ)/(2*d)| ≤ E) :
    Summable (fun d => a d*T d) ∧
    |2*C*(∑' d, a d*T d)-(N:ℝ)*J| ≤ 20*E*(1+Real.log N) := by
  classical
  let M := fun d : ℕ => J*(N:ℝ)/(2*d)
  let L := fun d : ℕ => if d ∈ Icc 1 N then a d else 0
  let U := fun d : ℕ => if N<d then a d/(d:ℝ) else 0
  have hL : HasSum L (∑ d ∈ Icc 1 N, a d) := by
    have he : (∑ d ∈ Icc 1 N, L d) = ∑ d ∈ Icc 1 N, a d := sum_congr rfl fun d hd => if_pos hd
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (fun d hd => if_neg hd)
  have hU : Summable U := by
    apply Summable.of_nonneg_of_le _ _ hs
    · intro d; dsimp [U]; split_ifs <;> first | exact div_nonneg (ha _) (Nat.cast_nonneg _) | rfl
    · intro d; dsimp [U]; split_ifs <;> first | exact div_nonneg (ha _) (Nat.cast_nonneg _) | rfl
  have hmain : HasSum (fun d => a d*M d) ((J*N/2)*(∑' d : ℕ, a d/(d:ℝ))) := by
    apply (hs.hasSum.mul_left (J*N/2)).congr_fun
    intro d; dsimp [M]; ring
  let err := fun d => a d*(T d-M d)
  have bound (d : ℕ) : ‖err d‖ ≤ E*L d+(E*N/2)*U d := by
    dsimp only [err]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha d)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [L,U,ha0]
    by_cases hlow : d ≤ N
    · simp only [L,U,mem_Icc.mpr ⟨hd,hlow⟩,ite_true,not_lt_of_ge hlow,ite_false,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left (herr d hd) (ha d)).trans_eq (mul_comm _ _)
    · have hd' : (d:ℝ) > 0 := by exact_mod_cast hd
      have hn' : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
      have hm0 : 0 ≤ M d := by dsimp [M]; positivity
      have hme : M d ≤ E*N/(2*d) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJE hn') (by positivity)
      have hdiff : |T d-M d| ≤ E*N/(2*d) := abs_le.mpr
        ⟨by linarith [(hT d hd).1],by linarith [(hT d hd).2]⟩
      have hout : d ∉ Icc 1 N := fun h => hlow (mem_Icc.mp h).2
      simp only [L,U,hout,ite_false,lt_of_not_ge hlow,ite_true,mul_zero,zero_add]
      exact (mul_le_mul_of_nonneg_left hdiff (ha d)).trans_eq (by ring)
  have hb := (hL.mul_left E).add (hU.hasSum.mul_left (E*N/2))
  have herror := Summable.of_norm_bounded hb.summable bound
  have hnorm := tsum_of_norm_bounded hb bound
  rw [Real.norm_eq_abs] at hnorm
  have hsum := (herror.hasSum.add hmain).congr_fun (g:=fun d => a d*T d)
    (fun d => by dsimp only [Pi.add_apply,err]; ring)
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq,show 2*C*((∑' d, err d)+(J*N/2)*(∑' d : ℕ, a d/(d:ℝ)))-N*J =
      (2*C)*(∑' d, err d) by linear_combination (N:ℝ)*J*heuler,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*C)]
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlarge : (E*N/2)*(∑' d, U d) ≤ 3*E := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E*N/2)).trans_eq
    field_simp
    <;> ring
  have hsmall := mul_le_mul_of_nonneg_left hp hE
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ 2*|(∑' d, err d)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by nlinarith only [hnorm,hlarge,hsmall,hE,mul_nonneg hE hl]
end SqrtPole
