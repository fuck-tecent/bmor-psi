import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Core

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Window.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Finset

def selbergScale (D N : ℕ) := 11 * (D*N) / 4

lemma scale_left (D N : ℕ) : D*N ≤ selbergScale D N := by
  unfold selbergScale
  omega

lemma scale_right (D N : ℕ) : selbergScale D N ≤ 3*(D*N) := by
  unfold selbergScale
  omega

lemma shift_range {D N r H : ℕ} {c n : ℤ}
    (h0 : 1000 ≤ D*N) (hc : 100*c.natAbs ≤ D*N)
    (hh : 100*(r*(H+1)) ≤ D*N)
    (hn : 3*(N:ℤ) ≤ 4*n) (hn' : n ≤ 5*N) :
    c + D*n - (r:ℤ)*(H+1) ∈
        Icc ((selbergScale D N / 4 : ℕ) : ℤ) ((2 * selbergScale D N - 1 : ℕ) : ℤ) := by
  have hlo : 3*↑(D*N : ℕ) ≤ 4*((D:ℤ)*n) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg D)]
  have hhi : (D:ℤ)*n ≤ 5*↑(D*N : ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg D)]
  have hre : 100 * ((r:ℤ)*(H+1)) ≤ ↑(D*N : ℕ) := by exact_mod_cast hh
  have hnn : 0 ≤ (r:ℤ)*(H+1) := by positivity
  unfold selbergScale
  rw [Finset.mem_Icc]
  omega

lemma base_inj {D : ℕ} (hD : 0 < D) (c : ℤ) :
    Function.Injective (fun n : ℤ => c + (D:ℤ)*n) := by
  intro n n' h
  exact mul_left_cancel₀ (show (D:ℤ) ≠ 0 by omega) (add_left_cancel h)

end Q27
