import Conjectures.BenGreen.ParityPredecessor.TIIAux53

noncomputable section
open Finset Filter
open scoped Classical
namespace BG53.TII

def cell (W : ℕ) (Y : ℕ → ℕ) (G n j : ℕ) : Prop :=
  W ≤ Y n ∧ (Y n - W)/G = j

lemma cell_le {W : ℕ} {Y : ℕ → ℕ} {G n j : ℕ} (h : cell W Y G n j) :
    W+j*G ≤ Y n := by
  rw [← h.2]
  have hm := Nat.div_mul_le_self (Y n - W) G
  have hw := h.1
  omega

lemma row (W : ℕ) (Y : ℕ → ℕ) (G J n : ℕ) (hg : 0 < G) (hy : Y n < J*G)
    (f : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ∀ m, |f m| ≤ L) :
    |(∑ m ∈ Ioc W (Y n), f m) -
      ∑ j ∈ range J, if cell W Y G n j then ∑ m ∈ Ioc W (W+j*G), f m else 0| ≤
      ((G-1:ℕ):ℝ)*L := by
  by_cases h : W ≤ Y n
  · let j := (Y n-W)/G
    have hj : j ∈ range J := mem_range.mpr ((Nat.div_lt_iff_lt_mul hg).mpr (by omega))
    have hsj : cell W Y G n j := ⟨h,rfl⟩
    rw [sum_eq_single_of_mem j hj (fun i _ hij => ite_eq_right
      (fun h' : cell W Y G n i => hij h'.2.symm)), ite_eq_left hsj]
    rw [split (Nat.le_add_right W (j*G)) (cell_le hsj), add_sub_cancel_left]
    refine (sumBound _ _ L (fun m _ => hf m)).trans (mul_le_mul_of_nonneg_right ?_ hL)
    rw [Nat.card_Ioc]
    have hmod := Nat.mod_lt (Y n-W) hg
    have hdiv : j*G + (Y n-W) % G = Y n-W := by rw [mul_comm]; exact Nat.div_add_mod _ _
    exact_mod_cast (show Y n - (W+j*G) ≤ G-1 by omega)
  · have empty : Ioc W (Y n) = ∅ := Ioc_eq_empty_of_le (by omega)
    rw [empty, sum_empty, sum_eq_zero (fun j _ => ite_eq_right
      (fun h' : cell W Y G n j => h h'.1)), sub_zero, abs_zero]
    positivity

lemma grid (W : ℕ) (Y : ℕ → ℕ) (G J : ℕ) (s : Finset ℕ) (hg : 0 < G)
    (hy : ∀ n ∈ s, Y n < J*G) (f : ℕ → ℕ → ℝ)
    (L A : ℝ) (hL : 0 ≤ L) (hf : ∀ n ∈ s, ∀ m, |f n m| ≤ L)
    (hb : ∀ j ∈ range J, |∑ n ∈ s, if cell W Y G n j then
        ∑ m ∈ Ioc W (W+j*G), f n m else 0| ≤ A) :
    |∑ n ∈ s, ∑ m ∈ Ioc W (Y n), f n m| ≤ J*A + s.card*(((G-1:ℕ):ℝ)*L) := by
  let p := fun j n => if cell W Y G n j then ∑ m ∈ Ioc W (W+j*G), f n m else 0
  have h1 : |∑ n ∈ s, ∑ j ∈ range J, p j n| ≤ J*A := by
    rw [sum_comm]
    simpa only [card_range] using sumBound (range J) (fun j => ∑ n ∈ s, p j n) A hb
  have h2 := sumBound s (fun n => (∑ m ∈ Ioc W (Y n), f n m) - ∑ j ∈ range J, p j n)
    (((G-1:ℕ):ℝ)*L) (fun n hn => row W Y G J n hg (hy n hn) (f n) L hL (hf n hn))
  rw [sum_sub_distrib] at h2
  have h3 := (abs_sub_abs_le_abs_sub _ _).trans h2
  linarith only [h1,h3]

lemma dyad (W k : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (hf : ∀ N : ℕ, W ≤ N → |∑ n ∈ Ioc N (2*N), f n| ≤ B) :
    |∑ n ∈ Ioc W (W*2^k), f n| ≤ k*B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw := Nat.le_mul_of_pos_right W (by positivity : 0 < 2^k)
    rw [show W*2^(k+1) = 2*(W*2^k) by ring, split hw (show W*2^k ≤ 2*(W*2^k) by omega)]
    push_cast
    exact (abs_add_le _ _).trans (by linarith only [ih,hf _ hw])

end BG53.TII
