
import Mathlib

open MeasureTheory Complex
open scoped ComplexConjugate
namespace Cube64

noncomputable section
variable {K : ℕ}
abbrev X (K : ℕ) := Fin (K+1) → ℝ
def cube (K : ℕ) := Set.Icc (0 : X K) (fun _ => 1)
def wave (a : Fin (K+1) → ℤ) (x : X K) : ℂ :=
  Complex.exp (I * ((∑ p : Fin (K+1), (a p : ℝ) * (2*Real.pi*x p) : ℝ) : ℂ))

theorem wc (a : Fin (K+1) → ℤ) : Continuous (wave a) := by
  unfold wave
  fun_prop

theorem wave_zero (x : X K) : wave 0 x = 1 := by
  simp [wave]

def factor (m n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((((m:ℂ)-(n:ℂ))*(2*Real.pi*I))*x)

theorem factor_mean (m n : ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1, factor m n x) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    simp [factor, Real.volume_real_Icc]
  have hc : (m:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd : ((m:ℂ)-(n:ℂ))*(2*Real.pi*I) ≠ 0 := by
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [ite_eq_right h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold factor
  rw [integral_exp_mul_complex hd]
  simp [sub_mul, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I]

theorem pair_factor (a b : Fin (K+1) → ℤ) (x : X K) :
    wave a x * conj (wave b x) = ∏ p, factor (a p) (b p) (x p) := by
  unfold wave factor
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

theorem orth (a b : Fin (K+1) → ℤ) :
    (∫ x in cube K, wave a x * conj (wave b x)) = if a = b then 1 else 0 := by
  classical
  simp_rw [pair_factor]
  unfold cube
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i => factor (a i) (b i))]
  simp only [Pi.zero_apply, factor_mean]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext h)
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem energy {α : Type} (S : Finset α) (a : α → Fin (K+1) → ℤ) (v : α → ℂ)
    (ha : Set.InjOn a (↑S : Set α)) :
    (∫ x in cube K, ‖∑ n ∈ S, v n * wave (a n) x‖^2) = ∑ n ∈ S, ‖v n‖^2 := by
  classical
  let B (i j : α) (x : X K) := (v i * conj (v j)) * (wave (a i) x * conj (wave (a j) x))
  have hB (i j : α) : Continuous (B i j) := by
    unfold B
    exact continuous_const.mul ((wc _).mul (wc _).star)
  have hpoint (x : X K) : ((‖∑ i ∈ S, v i * wave (a i) x‖^2 : ℝ) : ℂ)
      = ∑ i ∈ S, ∑ j ∈ S, B i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold B
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hpoint]
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun i _ => (show Continuous (fun x => ∑ j ∈ S, B i j x) from
    continuous_finsetSum _ (fun j _ => hB i j)).integrableOn_Icc)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun j _ => (hB i j).integrableOn_Icc)]
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold B
    rw [integral_const_mul, orth, ite_eq_left rfl, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro j hj hne
    have hd : a i ≠ a j := fun h => hne (ha hi hj h).symm
    unfold B
    rw [integral_const_mul, orth, ite_eq_right hd, mul_zero]

end
end Cube64

namespace Cube64
noncomputable section
open Finset

abbrev Vec := Fin 4 → ℤ
abbrev Box := Fin 4 → ℝ
abbrev Lattice := Fin 4 → Fin 3

def chi (a : Vec) (x : Box) := Complex.exp (I * ((2*Real.pi*∑ j, (a j:ℝ)*x j:ℝ):ℂ))
def unit (m : ℤ) := Complex.exp ((m:ℂ)/3*(2*Real.pi*I))
def shift (u : Lattice) : Box := fun j => ((u j).val:ℝ) / 3

lemma root (m : ℤ) :
    (∑ i : Fin 3, unit m ^ i.val) = if 3 ∣ m then 3 else 0 := by
  have hz : unit m ^ 3 = 1 := by
    rw [unit,← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I m using 2
    push_cast
    ring
  rw [Fin.sum_univ_three]
  change unit m ^ 0 + unit m ^ 1 + unit m ^ 2 = _
  by_cases hd : 3 ∣ m
  · have he : unit m = 1 := by
      apply Complex.exp_eq_one_iff.mpr
      obtain ⟨r,hr⟩ := hd
      refine ⟨r,?_⟩
      rw [hr]
      push_cast
      ring
    rw [ite_eq_left hd,he]
    norm_num
  have he : unit m ≠ 1 := by
    intro hu
    obtain ⟨r,hr⟩ := Complex.exp_eq_one_iff.mp hu
    have hc : (2*Real.pi*I:ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hl : (m:ℂ)/3 = r := mul_right_cancel₀ hc hr
    apply hd
    refine ⟨r,?_⟩
    rw [mul_comm]
    exact_mod_cast (div_eq_iff (by norm_num : (3:ℂ) ≠ 0)).mp hl
  rw [ite_eq_right hd]
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  rw [zero_mul]
  linear_combination hz

lemma split (a b : Vec) (x : Box) (u : Lattice) :
    chi a (x+shift u)*chi (-b) (x+shift u) =
      chi (a-b) x * (∏ j, unit (a j-b j) ^ (u j).val) := by
  unfold chi unit
  simp only [← Complex.exp_nat_mul,← Complex.exp_sum,← Complex.exp_add]
  congr 1
  push_cast
  simp only [mul_sum,← sum_add_distrib,shift,Pi.neg_apply,Pi.add_apply,Pi.sub_apply]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

lemma project (a b : Vec) (x : Box) :
    (∑ u : Lattice, chi a (x+shift u)*chi (-b) (x+shift u)) =
    chi (a-b) x * (if ∀ j, (3:ℤ) ∣ a j-b j then 81 else 0) := by
  simp_rw [split]
  rw [← mul_sum, ← Fintype.prod_sum (fun j (i : Fin 3) => unit (a j-b j)^i.val)]
  congr 1
  simp_rw [root]
  by_cases h : ∀ j, (3:ℤ) ∣ a j-b j
  · simp [h]
    norm_num
  obtain ⟨j,hj⟩ := not_forall.mp h
  rw [ite_eq_right (show ¬∀ i, (3:ℤ) ∣ a i-b i from fun hh => hj (hh j))]
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

lemma chi_wave (a : Vec) (x : Box) : chi a x = wave (K:=3) a x := by
  unfold chi wave
  rw [mul_sum]
  congr 3
  exact sum_congr rfl (fun _ _ => by ring)

lemma avg (B : Finset Vec) (c : Vec → ℂ) (h : Vec) (x : Box) :
    (∑ u : Lattice, (∑ k ∈ B, c k * chi k (x+shift u)) * chi (-h) (x+shift u))/81 =
      ∑ k ∈ B.filter (fun k => ∀ j, (3:ℤ) ∣ k j - h j), c k * chi (k-h) x := by
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm,sum_div,sum_filter]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum,project]
  split <;> ring

end
end Cube64

open Cube64 in
theorem Conjectures.TriangleLogSaving.Am64 : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let X := Fin 4 → ℝ
let V := Fin 4 → ℤ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let h : V := fun i => if i.val < 2 then 1 else -1
let χ := fun (k : V) (x : X) => e (2*Real.pi*∑ j, (k j:ℝ)*x j)
∀ (B : Finset V) (c : V → ℂ), h ∈ B →
 let F := fun x => ∑ k ∈ B, c k*χ k x
 let D := fun (x : X) => (∑ u : Fin 4 → Fin 3,
   let y : X := fun j => x j + ((u j).val:ℝ)/3
   F y*χ (-h) y)/81
 let A := B.filter fun k => ∀ j, (3:ℤ) ∣ k j-h j
 (∀ x, D x = ∑ k ∈ A, c k*χ (k-h) x) ∧
 (∫ x, ‖D x-c h‖^2 ∂μ) = ∑ k ∈ A.erase h, ‖c k‖^2) := by
  intro e X V μ h χ B c hb F D A
  have hg (x : X) : D x = ∑ k ∈ A, c k * Cube64.chi (k-h) x := avg B c h x
  refine ⟨hg,?_⟩
  have hh : h ∈ A := Finset.mem_filter.mpr ⟨hb,fun _ => by simp⟩
  have he (x : X) : D x-c h =
      ∑ k ∈ A.erase h, c k * wave (K:=3) (k-h) x := by
    rw [hg, ← Finset.sum_erase_add _ _ hh]
    simp only [chi_wave,sub_self,wave_zero,mul_one,add_sub_cancel_right]
  simp_rw [he]
  exact energy (K:=3) (A.erase h) (fun k => k-h) c
    (fun _ _ _ _ hh' => sub_left_inj.mp hh')
