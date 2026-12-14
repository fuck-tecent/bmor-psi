import Conjectures.Goldbach.Ogp07CancellationFull.VPRebase

noncomputable section
open Finset
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

def rootY (d N : ℕ) := ⌊(N:ℝ)^(1/(d:ℝ))⌋₊

lemma root_spec {d N A : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ A) (hn : A^d ≤ N) :
    A ≤ rootY d N ∧ rootY d N ^ d ≤ N ∧ N ≤ 2^d * rootY d N ^ d := by
  let z := (N:ℝ)^(1/(d:ℝ))
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z^d = (N:ℝ) := by
    unfold z
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have hA : A ≤ rootY d N := by
    apply Nat.le_floor
    change (A:ℝ) ≤ z
    by_contra! h
    have hp := pow_lt_pow_left₀ h hz (by omega : d ≠ 0)
    rw [he] at hp
    exact hp.not_ge (by exact_mod_cast hn)
  refine ⟨hA,?_,?_⟩
  · have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ (rootY d N:ℝ) by positivity)
      (show (rootY d N:ℝ) ≤ z from Nat.floor_le hz) d
    rw [he] at hl
    exact_mod_cast hl
  · have h1 : (1:ℝ) ≤ rootY d N := by exact_mod_cast ha.trans hA
    have h2 : z < (rootY d N:ℝ)+1 := Nat.lt_floor_add_one _
    have hu := pow_le_pow_left₀ hz (show z ≤ 2*(rootY d N:ℝ) by linarith) d
    rw [he,mul_pow] at hu
    exact_mod_cast hu

variable {k : ℕ}
lemma amount_norm {P : Family k} {N Y : ℕ}
    {f : Fin (k+1) → ℕ → ℂ} {w : ℕ → ℂ}
    (hf : ∀ i n, 0 < n → ‖f i n‖ ≤ 1) (hw : ∀ y, ‖w y‖ ≤ 1) :
    ‖amount P N Y f w‖ ≤ (N:ℝ)*Y := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ area P N Y, (1:ℝ) := by
      refine sum_le_sum fun z hz => ?_
      rw [norm_mul,norm_prod]
      have hnorm (i) : ‖f i (arg P z i).toNat‖ ≤ 1 :=
        hf _ _ (by have h := (mem_filter.mp hz).2 i; omega)
      apply (mul_le_of_le_one_left (by positivity) (hw _)).trans
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hnorm i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      have h : (area P N Y).card ≤ N*Y := by
        apply (card_filter_le _ _).trans
        simp [card_product,Nat.card_Icc]
      exact_mod_cast h

lemma distinguished {P : Family k} (hk : 1 ≤ k) (hP : P 0 = 0)
    (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0) :
    1 ≤ degreeMax P := by
  let a := Fin.last k
  have h : a ≠ 0 := by
    intro ha
    have := congrArg Fin.val ha
    simp [a,Fin.last] at this
    omega
  apply le_trans _ (le_sup (f := fun i => (P i).natDegree) (mem_univ a))
  by_contra! hn
  have hz := Polynomial.eq_C_of_natDegree_eq_zero (show (P a).natDegree = 0 by omega)
  rw [Polynomial.coeff_zero_eq_eval_zero, he, map_zero] at hz
  exact h (hi (hz.trans hP.symm))

end Conjectures.Goldbach.Ogp07.Peluse.Varied
