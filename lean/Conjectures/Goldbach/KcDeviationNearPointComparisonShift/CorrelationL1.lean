import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.FourierCorrelation

noncomputable section
open Finset KcNpc
open scoped Classical

namespace KcNpcShift

def realSignWeight (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem realSignWeight_mul (x : ℝ) : realSignWeight x * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [realSignWeight, hx, abs_of_nonneg hx]
  · simp [realSignWeight, hx, abs_of_neg (lt_of_not_ge hx)]

theorem norm_realSignWeight (x : ℝ) : ‖(realSignWeight x : ℂ)‖ ≤ 1 := by
  by_cases hx : 0 ≤ x <;> simp [realSignWeight, hx]

def dispersedWeight {ι A : Type*} [AddCommMonoid A] (S : Finset ι)
    (shift : ι → ℕ) (c : ι → A) (n : ℕ) : A :=
  ∑ i ∈ S, if shift i = n then c i else 0

theorem dispersedWeight_pairing {ι A : Type*} [CommSemiring A]
    (N : ℕ) (S : Finset ι) (shift : ι → ℕ) (c : ι → A) (f : ℕ → A)
    (hshift : ∀ i ∈ S, shift i < N) :
    ∑ n ∈ range N, dispersedWeight S shift c n * f n = ∑ i ∈ S, c i * f (shift i) := by
  classical
  unfold dispersedWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (shift i)]
  · simp
  · intro n hn hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (hshift i hi)))

theorem dft_dispersedWeight {ι : Type*} (N : ℕ) (S : Finset ι)
    (shift : ι → ℕ) (c : ι → ℝ) (hshift : ∀ i ∈ S, shift i < N) (j : ℕ) :
    dft N (dispersedWeight S shift c) j =
      ∑ i ∈ S, (c i : ℂ) * eK ((shift i : ℝ) * (j : ℝ) / (N : ℝ)) := by
  have hcast (n : ℕ) : ((dispersedWeight S shift c n : ℝ) : ℂ) =
      dispersedWeight S shift (fun i => (c i : ℂ)) n := by
    simp only [dispersedWeight, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  unfold dft
  simp_rw [hcast]
  exact dispersedWeight_pairing N S shift (fun i => (c i : ℂ))
    (fun n => eK ((n : ℝ) * (j : ℝ) / (N : ℝ))) hshift

theorem correlation_l1_le_fourier {ι : Type*} (N : ℕ) (hN : 1 ≤ N)
    (u g : ℕ → ℝ) (S : Finset ι) (shift : ι → ℕ)
    (hshift : ∀ i ∈ S, shift i < N) :
    (∑ i ∈ S, |cyclicCorrelation N u g (shift i)|) ≤
      (1 / (N : ℝ)) * ∑ j ∈ range N,
        ‖dft N u j‖ * ‖dft N g j‖ *
          ‖∑ i ∈ S, (realSignWeight (cyclicCorrelation N u g (shift i)) : ℂ) *
            eK ((shift i : ℝ) * (j : ℝ) / (N : ℝ))‖ := by
  let c : ι → ℝ := fun i => realSignWeight (cyclicCorrelation N u g (shift i))
  have hdual : (∑ n ∈ range N, cyclicCorrelation N u g n * dispersedWeight S shift c n) =
      ∑ i ∈ S, |cyclicCorrelation N u g (shift i)| := by
    calc
      _ = ∑ n ∈ range N, dispersedWeight S shift c n * cyclicCorrelation N u g n := by
        apply Finset.sum_congr rfl
        intro n hn
        exact mul_comm _ _
      _ = ∑ i ∈ S, c i * cyclicCorrelation N u g (shift i) :=
        dispersedWeight_pairing N S shift c (cyclicCorrelation N u g) hshift
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        exact realSignWeight_mul _
  rw [← hdual]
  have h := correlation_pairing_le_fourier N hN u g (dispersedWeight S shift c)
  simpa only [dft_dispersedWeight N S shift c hshift, c] using h

end KcNpcShift
