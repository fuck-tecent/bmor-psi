import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Score
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.First
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales

/-!
# Transferring the model score to the first sieve

On admissible progressions the auxiliary score is a fixed multiple of its
model polynomial, up to an error controlled by the Fourier estimate.
-/

namespace FixedCluster

open Finset

theorem Score.lower {X D R Y K k : ℕ} {C ε : ℝ} {h : Fin K → ℤ}
    (q : Score X D R Y h C ε (100*k)) (i : Fin K) (hX : 2 ≤ X)
    {A Z V : ℝ} (hA : 0 ≤ A) (ht : A / 2 ≤ V)
    (he : |Z - ((primorial D:ℝ)/(primorial D).totient) * V| ≤ A / 4) :
    10 * (k:ℝ) * Real.log X * A ≤ K * (q.ratio i * Z) := by
  let L := (primorial D:ℝ)/(primorial D).totient
  have hL : 1 ≤ L := by
    have ht' := Nat.totient_pos.mpr (primorial_pos D)
    unfold L
    rw [one_le_div (by positivity)]
    exact_mod_cast Nat.totient_le _
  have hz : L * (A / 4) ≤ Z := by
    have h₀ := (abs_le.mp he).1
    change -(A / 4) ≤ Z - L * V at h₀
    linarith only [h₀, mul_le_mul_of_nonneg_left ht (zero_le_one.trans hL),
      le_mul_of_one_le_left hA hL]
  have hlog := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega))
  have hr := q.rpos i
  calc
    _ ≤ (100 * (k:ℝ) * Real.log X) * (A / 4) := by
      linarith only [show 0 ≤ k * Real.log X * A by positivity]
    _ ≤ (K * q.ratio i * L) * (A / 4) :=
      mul_le_mul_of_nonneg_right (q.gain i) (by positivity)
    _ = K * q.ratio i * (L * (A / 4)) := by ring
    _ ≤ _ := by rw [← mul_assoc (K:ℝ) (q.ratio i) Z]; gcongr

theorem first_score {S : Finset ℕ} {X D R Y k K U : ℕ} {C ε : ℝ}
    {h : Fin K → ℤ} (fh : ∀ i, h i = -((U*i.val : ℕ) : ℤ))
    (q : Score X D R Y h C ε (100*k))
    (hX : 2 ≤ X) (hk : 1 ≤ k) (hkK : k ≤ K)
    (hb : ∀ n ∈ S, ∀ i : Fin K, n + U*i.val ≤ 2*X)
    (hs : ∀ n ∈ S, ∀ i : Fin K, R < n + U*i.val ∧ (n + U*i.val).Coprime (primorial D))
    (hm : ∑ n ∈ S, q.f n ≤ 2*(S.card : ℝ))
    (ht : ∀ i, (S.card : ℝ)/2 ≤ ∑ n ∈ S, q.T i n)
    (he : ∀ i : Fin K, |∑ n ∈ S, q.fj i n *
      (PrimeMid.w (n + U*i.val) - PrimeMid.model Y (n + U*i.val))| ≤ (S.card : ℝ)/4) :
    ∃ (ι : Fin k ↪ Fin K) (g : ℕ → ℝ), (∀ n ∈ S, 0 ≤ g n ∧ g n ≤ q.f n) ∧
      (∀ n ∈ S, g n ≠ 0 → ∀ j : Fin k, (n + U*(ι j).val).Prime) ∧
      (S.card : ℝ) ≤ (K:ℝ)*2^K * ∑ n ∈ S, g n := by
  refine first_select (f := fun n => q.f n) hX hk hkK (fun _ _ => q.fnonneg _) hb hm ?_
  intro i
  have hshift (n : ℕ) : (n:ℤ) - h i = ((n + U*i.val : ℕ) : ℤ) := by
    rw [fh, sub_neg_eq_add, Nat.cast_add]
  have hsum : (∑ n ∈ S, q.f n * PrimeMid.w (n + U*i.val)) =
      q.ratio i * ∑ n ∈ S, q.fj i n * PrimeMid.w (n + U*i.val) := by
    rw [mul_sum]
    exact sum_congr rfl fun n hn => q.hit i n _ (hs n hn i).1 (hshift n)
  rw [hsum]
  refine q.lower i hX (by positivity) (ht i) ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs ?_)) (he i)
  apply sum_congr rfl
  intro n hn
  rw [mul_sub, q.model i n _ (hshift n) (hs n hn i).2]

end FixedCluster
