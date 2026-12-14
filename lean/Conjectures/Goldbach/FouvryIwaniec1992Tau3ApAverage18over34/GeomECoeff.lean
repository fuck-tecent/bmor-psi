import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomECollisions

/-!
First and second moments of the coefficients in the shifted square.
A row fixes the product of the two denominators. We use Cauchy only
over the factorizations of this fixed product, then sum the common
divisor estimates over all denominator pairs.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Dwork.Tau.Mean.Geom
namespace Collisions

variable {a : ℤ} {α : ℕ → ℕ → ℂ} {U H r : ℕ} {D : ℝ}

private lemma norm_le (a : ℤ) (U H r : ℕ) (n : ℤ) (hα : ∀ h x, ‖α h x‖ ≤ 1) :
    ‖cSum a U H α r n‖ ≤ ∑ p ∈ divisors U r, ((hits a H p n).card : ℝ) := by
  have hb : ‖cSum a U H α r n‖ ≤ ((fibre a U H r n).card : ℝ) := by
    unfold cSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ fibre a U H r n, (1 : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hα _ _)).trans (hα _ _)
      _ = _ := by simp
  exact hb.trans (by exact_mod_cast card_fibre_le a U H r n)

private lemma row_sq (ha : a ≠ 0) (hH : H ≤ U) (hα : ∀ h x, ‖α h x‖ ≤ 1)
    (hr : r ∈ rows U) (hD : 0 ≤ D) (hd : (r.divisors.card : ℝ) ≤ D) (N : Finset ℤ) :
    (∑ n ∈ N, ‖cSum a U H α r n‖ ^ 2) ≤
      D * (2 * (H : ℝ) ^ 2) * ∑ p ∈ divisors U r, (p.1.gcd p.2 : ℝ) := by
  have hc : ((divisors U r).card : ℝ) ≤ D := (by exact_mod_cast card_divisors hr :
    ((divisors U r).card : ℝ) ≤ r.divisors.card).trans hd
  have hcs (n : ℤ) : ‖cSum a U H α r n‖ ^ 2 ≤
      D * ∑ p ∈ divisors U r, ((hits a H p n).card : ℝ) ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le a U H r n hα) 2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    simpa using sum_mul_sq_le_sq_mul_sq (divisors U r)
      (fun _ => (1 : ℝ)) (fun p => ((hits a H p n).card : ℝ))
  refine (sum_le_sum (fun n (_ : n ∈ N) => hcs n)).trans ?_
  rw [← mul_sum, mul_assoc D, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [mul_right_comm]
  exact_mod_cast sum_hits_sq ha (mem_filter.mp hp).1 hH N

private lemma row_one (a : ℤ) (U H r : ℕ) (hα : ∀ h x, ‖α h x‖ ≤ 1) (N : Finset ℤ) :
    (∑ n ∈ N, ‖cSum a U H α r n‖) ≤
      (H : ℝ) ^ 2 * ∑ p ∈ divisors U r, (p.1.gcd p.2 : ℝ) := by
  refine (sum_le_sum fun n (_ : n ∈ N) => norm_le a U H r n hα).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hg := Nat.gcd_pos_of_pos_left p.2 (left_pos (mem_filter.mp hp).1)
  have hn := (sum_hits_le a H p N).trans (Nat.le_mul_of_pos_right _ hg)
  exact_mod_cast hn

private lemma row_zero (ha : a ≠ 0) (U H r : ℕ) (hα : ∀ h x, ‖α h x‖ ≤ 1) :
    (U : ℝ) * ‖cSum a U H α r 0‖ ≤
      2 * (H : ℝ) * ∑ p ∈ divisors U r, (p.1.gcd p.2 : ℝ) := by
  refine (mul_le_mul_of_nonneg_left (norm_le a U H r 0 hα) (by positivity : (0:ℝ) ≤ U)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  exact_mod_cast hits_zero ha (mem_filter.mp hp).1 H

lemma moments (ha : a ≠ 0) (hU : 1 ≤ U) (hH : H ≤ U)
    (hα : ∀ h x, ‖α h x‖ ≤ 1) (hD : 1 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U ^ 2 → (n.divisors.card : ℝ) ≤ D) (N : Finset ℤ) :
    (∑ r ∈ rows U, ‖cSum a U H α r 0‖) ≤ 2 * D ^ 2 * H * U ∧
    (∑ r ∈ rows U, ∑ n ∈ N, ‖cSum a U H α r n‖ ^ 2) ≤ 2 * D ^ 2 * H ^ 2 * U ^ 2 ∧
    (∑ r ∈ rows U, ∑ n ∈ N, ‖cSum a U H α r n‖) ≤ 2 * D ^ 2 * H ^ 2 * U ^ 2 := by
  have hd := zero_le_one.trans hD
  have hsq : D ≤ D ^ 2 := by nlinarith
  have hg : (∑ r ∈ rows U, ∑ p ∈ divisors U r, (p.1.gcd p.2 : ℝ)) ≤ D * U ^ 2 :=
    (sum_divisors U _ (fun _ => by positivity)).trans (sum_gcd hd hdiv)
  have hu : (0 : ℝ) < U := by exact_mod_cast hU
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_sum]
    refine (sum_le_sum fun r (_ : r ∈ rows U) => row_zero ha U H r hα).trans ?_
    rw [← mul_sum]
    have hg' := hg.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
    exact (mul_le_mul_of_nonneg_left hg' (by positivity)).trans_eq (by ring)
  · have hr (r : ℕ) (hr : r ∈ rows U) := mem_Icc.mp (mem_filter.mp hr).1
    refine (sum_le_sum fun r (h : r ∈ rows U) =>
      row_sq ha hH hα h hd (hdiv r (hr r h).1 (hr r h).2) N).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
  · refine (sum_le_sum fun r (_ : r ∈ rows U) => row_one a U H r hα N).trans ?_
    rw [← mul_sum]
    have hg' := hg.trans (mul_le_mul_of_nonneg_right (by linarith : D ≤ 2 * D ^ 2)
      (by positivity))
    exact (mul_le_mul_of_nonneg_left hg' (by positivity)).trans_eq (by ring)

end Collisions

theorem cSum_bounds {a : ℤ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ U H : ℕ, 1 ≤ H → H ≤ U →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
      (∑ r ∈ rows U, ‖cSum a U H α r 0‖) ≤ K * (U : ℝ) ^ ε * H * U ∧
      (∑ r ∈ rows U, ∑ n ∈ ns a U H, ‖cSum a U H α r n‖ ^ 2) ≤
        K * (U : ℝ) ^ ε * (H : ℝ) ^ 2 * (U : ℝ) ^ 2 ∧
      (∑ r ∈ rows U, ∑ n ∈ ns a U H, ‖cSum a U H α r n‖) ≤
        K * (U : ℝ) ^ ε * (H : ℝ) ^ 2 * (U : ℝ) ^ 2 := by
  obtain ⟨M,hM,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε / 4) (by positivity)
  refine ⟨2 * M ^ 2,by positivity,?_⟩
  intro U H hH hHU α hα
  have hU := hH.trans hHU
  have hu : (1 : ℝ) ≤ U := by exact_mod_cast hU
  let D := M * (U : ℝ) ^ (ε / 2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow hu (by positivity))
  have hd (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ U ^ 2) : (n.divisors.card : ℝ) ≤ D := by
    refine (hτ n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm : (n : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast hn'
    refine (Real.rpow_le_rpow (by positivity) hm (by positivity : 0 ≤ ε / 4)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  have he : 2 * M ^ 2 * (U : ℝ) ^ ε = 2 * D ^ 2 := by
    unfold D
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show ε / 2 * (↑(2 : ℕ) : ℝ) = ε by push_cast; ring, mul_assoc]
  rw [he]
  exact Collisions.moments ha hU hHU hα hD hd (ns a U H)

end Dwork.Tau.Mean.Geom
