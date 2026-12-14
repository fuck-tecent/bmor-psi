import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-!
A common choice of prime slots. A large total logarithmic score forces
mass on the rows with at least k primes. Averaging over k-subsets then
fixes the same k shifts on the support of a subweight.
-/

namespace FixedCluster
open Finset

private theorem weight_sum_le {X K : ℕ} (hX : 2 ≤ X) (v : Fin K → ℕ)
    (hv : ∀ i, v i ≤ 2*X) :
    ∑ i, PrimeMid.w (v i) ≤
      ((univ.filter fun i => (v i).Prime).card : ℝ) * (2*Real.log X) := by
  let P := univ.filter fun i => (v i).Prime
  have he : ∑ i, PrimeMid.w (v i) = ∑ i ∈ P, Real.log (v i) := by
    rw [show P = univ.filter (fun i => (v i).Prime) from rfl, sum_filter]
    rfl
  rw [he]
  calc
    _ ≤ ∑ _ ∈ P, 2*Real.log X := by
      apply sum_le_sum
      intro i hi
      have hp := (mem_filter.mp hi).2.pos
      have hsq : v i ≤ X^2 := (hv i).trans (by nlinarith)
      have hr := Real.log_le_log (show (0:ℝ) < v i by exact_mod_cast hp)
        (show (v i : ℝ) ≤ (X : ℝ)^2 by exact_mod_cast hsq)
      rwa [Real.log_pow, Nat.cast_ofNat] at hr
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem score_mass {S : Finset ℕ} {f a : ℕ → ℝ} {X k K U : ℕ}
    (hX : 2 ≤ X) (hk : 1 ≤ k) (hkK : k ≤ K)
    (hf : ∀ n ∈ S, 0 ≤ f n)
    (hb : ∀ n ∈ S, ∀ i : Fin K, n + U*i.val ≤ 2*X)
    (hm : ∑ n ∈ S, f n ≤ 2*(S.card : ℝ))
    (hw : ∀ i : Fin K, 10*(k:ℝ)*Real.log X*S.card ≤
      (K:ℝ) * ∑ n ∈ S, f n * PrimeMid.w (n + U*i.val))
    (ha : ∀ n ∈ S, 0 ≤ a n)
    (hc : ∀ n ∈ S, k ≤ (univ.filter fun i : Fin K => (n+U*i.val).Prime).card → f n ≤ a n) :
    (S.card : ℝ) ≤ (K:ℝ) * ∑ n ∈ S, a n := by
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hscore := sum_le_sum (s := univ) fun i _ => hw i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_comm] at hscore
  have hall := (mul_le_mul_iff_right₀ hK0).mp hscore
  have hrow (n : ℕ) (hn : n ∈ S) :
      ∑ i : Fin K, f n * PrimeMid.w (n + U*i.val) ≤
        ((k:ℝ)*f n + (K:ℝ)*a n) * (2*Real.log X) := by
    let P := univ.filter fun i : Fin K => (n+U*i.val).Prime
    have hbound : f n * (P.card : ℝ) ≤ (k:ℝ)*f n + (K:ℝ)*a n := by
      rw [mul_comm]
      by_cases h : k ≤ P.card
      · have hp : P.card ≤ K := (card_le_univ _).trans (by rw [Fintype.card_fin])
        have hp' : (P.card : ℝ) ≤ K := by exact_mod_cast hp
        exact (mul_le_mul hp' (hc n hn h) (hf n hn) hK0.le).trans
          (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hf n hn)))
      · have hp' : (P.card : ℝ) ≤ k := by exact_mod_cast (le_of_not_ge h)
        exact (mul_le_mul_of_nonneg_right hp' (hf n hn)).trans
          (le_add_of_nonneg_right (mul_nonneg hK0.le (ha n hn)))
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (weight_sum_le hX _ (hb n hn)) (hf n hn)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound (by positivity)
  have htot := hall.trans (sum_le_sum hrow)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at htot
  have hnorm : 10*(k:ℝ)*S.card ≤
      ((k:ℝ)*(∑ n ∈ S, f n) + (K:ℝ)*(∑ n ∈ S, a n)) * 2 := by
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith only [htot]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ k := by positivity
  have hs0 : (0:ℝ) ≤ S.card := by positivity
  linarith only [hnorm, mul_le_mul_of_nonneg_left hm hk0,
    mul_le_mul_of_nonneg_right hk' hs0, hs0]

theorem first_select {S : Finset ℕ} {f : ℕ → ℝ} {X k K U : ℕ}
    (hX : 2 ≤ X) (hk : 1 ≤ k) (hkK : k ≤ K)
    (hf : ∀ n ∈ S, 0 ≤ f n)
    (hb : ∀ n ∈ S, ∀ i : Fin K, n + U*i.val ≤ 2*X)
    (hm : ∑ n ∈ S, f n ≤ 2*(S.card : ℝ))
    (hw : ∀ i : Fin K, 10*(k:ℝ)*Real.log X*S.card ≤
      (K:ℝ) * ∑ n ∈ S, f n * PrimeMid.w (n + U*i.val)) :
    ∃ (ι : Fin k ↪ Fin K) (g : ℕ → ℝ), (∀ n ∈ S, 0 ≤ g n ∧ g n ≤ f n) ∧
      (∀ n ∈ S, g n ≠ 0 → ∀ j : Fin k, (n + U*(ι j).val).Prime) ∧
      (S.card : ℝ) ≤ (K:ℝ)*2^K * ∑ n ∈ S, g n := by
  classical
  let P (n : ℕ) := univ.filter fun i : Fin K => (n+U*i.val).Prime
  let T := powersetCard k (univ : Finset (Fin K))
  let g (B : Finset (Fin K)) (n : ℕ) := if B ⊆ P n then f n else 0
  let a (n : ℕ) := ∑ B ∈ T, g B n
  have hg (n : ℕ) (hn : n ∈ S) (B : Finset (Fin K)) : 0 ≤ g B n ∧ g B n ≤ f n := by
    unfold g
    split <;> simp [hf n hn]
  have ha : ∀ n ∈ S, 0 ≤ a n :=
    fun n hn => sum_nonneg fun B _ => (hg n hn B).1
  have hc (n : ℕ) (hn : n ∈ S) (hP : k ≤ (P n).card) : f n ≤ a n := by
    obtain ⟨B,hB,hkB⟩ := exists_subset_card_eq hP
    have hBT : B ∈ T := mem_powersetCard.mpr ⟨subset_univ _,hkB⟩
    have he : g B n = f n := ite_eq_left hB
    rw [← he]
    exact single_le_sum (f := fun b => g b n) (fun b _ => (hg n hn b).1) hBT
  have hmass := score_mass hX hk hkK hf hb hm hw ha hc
  have ht : T.Nonempty := powersetCard_nonempty.mpr (by simpa using hkK)
  obtain ⟨B,hB,hmax⟩ := exists_max_image T (fun b => ∑ n ∈ S, g b n) ht
  have hBk := (mem_powersetCard.mp hB).2
  refine ⟨(B.orderEmbOfFin hBk).toEmbedding,g B,fun n hn => hg n hn B,?_,?_⟩
  · intro n _ hn j
    have hBP : B ⊆ P n := by
      by_contra h
      exact hn (ite_eq_right h)
    exact (mem_filter.mp (hBP (B.orderEmbOfFin_mem hBk j))).2
  · have hsub : T ⊆ (univ : Finset (Fin K)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    have hcard : T.card ≤ 2^K := by
      simpa only [card_powerset,card_univ,Fintype.card_fin] using card_le_card hsub
    have hsum : (∑ n ∈ S, a n) ≤ (2:ℝ)^K * ∑ n ∈ S, g B n := by
      unfold a
      rw [sum_comm]
      refine (sum_le_sum hmax).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (sum_nonneg fun n hn => (hg n hn B).1)
    rw [mul_assoc]
    exact hmass.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

end FixedCluster
