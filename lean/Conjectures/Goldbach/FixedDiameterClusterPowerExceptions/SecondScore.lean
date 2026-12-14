import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Score
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Second

namespace FixedCluster
open Finset

private theorem gain_after_error {m k L T r d t e : ℝ}
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hL : 0 ≤ L) (hT : 0 ≤ T) (hr : 0 ≤ r) (hd : 1 ≤ d)
    (hgain : 100 * m * L ≤ k * r * d) (ht : T/2 ≤ t) (he : |e| ≤ T/4) :
    10 * m * L * T ≤ k * (r * (d * t + e)) := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hmain : d * (T/4) ≤ d * t + e := by
    linarith only [mul_le_mul_of_nonneg_left ht hd0, (abs_le.mp he).1,
      mul_le_mul_of_nonneg_right hd hT]
  calc
    _ ≤ 100 * m * L * (T/4) := by
      linarith only [show 0 ≤ m * L * T by positivity]
    _ ≤ k * r * d * (T/4) := mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = k * (r * (d * (T/4))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain hr) hk

/-- The model mass and Fourier error give the prime lower bound in each slot
of the second sieve. The first sieve weight stays inside both sums. -/
theorem second_score {E S : Finset ℕ} {X D R Y m k K U : ℕ} {C ε T : ℝ}
    {ι : Fin k ↪ Fin K} {h : Fin k → ℤ}
    (q : Score X D R Y h C ε (100 * (m : ℝ))) (g : ℕ → ℝ)
    (hh : ∀ i, h i = ((U * (ι i).val : ℕ) : ℤ))
    (hX : 2 ≤ X) (hm : 1 ≤ m) (hk : 1 ≤ k) (hE : E ⊆ Icc X (2*X))
    (hg : ∀ n ∈ S, 0 ≤ g n)
    (hp : ∀ n ∈ S, g n ≠ 0 → ∀ i : Fin k, (n + U*(ι i).val).Prime)
    (had : ∀ N ∈ E, ∀ n ∈ S, ∀ i : Fin k, R < N-n-U*(ι i).val ∧
      (N-n-U*(ι i).val).Coprime (primorial D))
    (hT : 0 ≤ T)
    (ht : (∑ N ∈ E, ∑ n ∈ S, g n * q.f ((N:ℤ)-n)) ≤ 2*T)
    (hmain : ∀ i : Fin k, T/2 ≤ ∑ N ∈ E, ∑ n ∈ S, g n * q.T i ((N:ℤ)-n))
    (herr : ∀ i : Fin k,
      |∑ N ∈ E, ∑ n ∈ S, g n * q.fj i ((N:ℤ)-n) *
        (PrimeMid.w (N-n-U*(ι i).val) - PrimeMid.model Y (N-n-U*(ι i).val))| ≤ T/4) :
    T ≤ (k:ℝ) * ∑ N ∈ E, ∑ n ∈ S.filter (fun n => m ≤ (pairHits K U N n).card),
      g n * q.f ((N:ℤ)-n) := by
  refine second_select (ι := ι) (ν := fun N n => g n * q.f ((N:ℤ)-n))
    hX hm hk hE ?_ ?_ hT ht ?_
  · exact fun _ _ n hn => mul_nonneg (hg n hn) (q.fnonneg _)
  · exact fun _ _ n hn hv => hp n hn (left_ne_zero_of_mul hv)
  intro i
  let d := (primorial D : ℝ) / (primorial D).totient
  have hd : 1 ≤ d := by
    have hd0 : (0:ℝ) < (primorial D).totient := by
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos D)
    exact (one_le_div hd0).mpr (by exact_mod_cast Nat.totient_le (primorial D))
  have hL := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega))
  refine (gain_after_error (Nat.cast_nonneg m) (Nat.cast_nonneg k) hL hT
    (q.rpos i) hd (q.gain i) (hmain i) (herr i)).trans_eq ?_
  congr 1
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun N hN => sum_congr rfl fun n hn => ?_
  obtain ⟨hR, hc⟩ := had N hN n hn i
  have he : ((N:ℤ)-n) - h i = ((N-n-U*(ι i).val : ℕ) : ℤ) := by
    rw [hh]
    omega
  rw [mul_assoc (g n) (q.f _), q.hit i _ _ hR he, mul_left_comm d (g n)]
  have hmod := q.model i _ _ he hc
  change _ = d * _ at hmod
  rw [← hmod]
  ring

end FixedCluster
