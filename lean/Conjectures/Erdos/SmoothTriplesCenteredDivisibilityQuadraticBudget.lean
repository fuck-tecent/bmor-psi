import Mathlib

namespace DV4

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma count (p H : ℕ) (hp : 0 < p) :
    |(∑ n ∈ Finset.Icc 1 H, hit p n) - (H:ℝ)/p| ≤ 1 := by
  have hI : Finset.Icc 1 H = Finset.Ioc 0 H := by
    ext n
    simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have hsum : (∑ n ∈ Finset.Icc 1 H, hit p n) = ((H / p : ℕ) : ℝ) := by
    simp only [hit, hI, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.Ioc_filter_dvd_card_eq_div]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmod : ((H % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt H hp
  have hdiv : ((H % p : ℕ) : ℝ) + p * ((H / p : ℕ) : ℝ) = H := by
    exact_mod_cast Nat.mod_add_div H p
  rw [hsum, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp').2 (by
    exact_mod_cast Nat.div_mul_le_self H p))), sub_le_iff_le_add, div_le_iff₀ hp']
  linarith

end DV4

namespace DV4

lemma pair (p q H : ℕ) (hp : p.Prime) (hq : q.Prime) :
    |(∑ n ∈ Finset.Icc 1 H, hit p n * hit q n) - ((H:ℝ)/p/q +
      (if p = q then (H:ℝ) * (1/(p:ℝ) - 1/(p:ℝ)^2) else 0))| ≤ 1 := by
  by_cases h : p = q
  · subst q
    have he : (H:ℝ)/p/p + (H:ℝ) * (1/(p:ℝ) - 1/(p:ℝ)^2) = (H:ℝ)/p := by
      ring
    have hi : ∀ n, hit p n * hit p n = hit p n := by
      intro n
      unfold hit
      split <;> simp
    simp only [ite_true, hi, he]
    exact count p H hp.pos
  · have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr h
    have hi : ∀ n, hit p n * hit q n = hit (p*q) n := by
      intro n
      have hd : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun hn => ⟨dvd_of_mul_right_dvd hn, dvd_of_mul_left_dvd hn⟩,
          fun hn => hc.mul_dvd_of_dvd_of_dvd hn.1 hn.2⟩
      unfold hit
      by_cases hpn : p ∣ n <;> simp [hd, hpn]
    simp only [ite_eq_right h, hi, add_zero, div_div]
    simpa only [Nat.cast_mul] using
      count (p*q) H (Nat.mul_pos hp.pos hq.pos)

end DV4

namespace DV4

lemma bound (p q H : ℕ) (hp : p.Prime) (hq : q.Prime) :
    |(∑ n ∈ Finset.Icc 1 H, (hit p n - 1/(p:ℝ)) * (hit q n - 1/(q:ℝ))) -
      (if p = q then (H:ℝ) * (1/(p:ℝ) - 1/(p:ℝ)^2) else 0)| ≤ 2 := by
  let D := if p = q then (H:ℝ) * (1/(p:ℝ) - 1/(p:ℝ)^2) else 0
  let err := fun r : ℕ => (∑ n ∈ Finset.Icc 1 H, hit r n) - (H:ℝ)/r
  have half (r t : ℕ) (hr : r.Prime) (ht : t.Prime) :
      |err r * (1/(t:ℝ))| ≤ 1/2 := by
    have ht2 : (2:ℝ) ≤ t := by exact_mod_cast ht.two_le
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(t:ℝ))]
    exact (mul_le_mul_of_nonneg_right (count r H hr.pos)
      (by positivity : (0:ℝ) ≤ 1/(t:ℝ))).trans (by
        rw [one_mul]
        exact one_div_le_one_div_of_le (by norm_num) ht2)
  calc
    _ = |((∑ n ∈ Finset.Icc 1 H, hit p n * hit q n) - ((H:ℝ)/p/q + D)) -
          err p * (1/(q:ℝ)) - err q * (1/(p:ℝ))| := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      dsimp [err, D]
      congr 1
      ring_nf
    _ ≤ 1 + 1/2 + 1/2 :=
      (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (pair p q H hp hq) (half p q hp hq)))
        (half q p hq hp))
    _ = 2 := by norm_num

end DV4

open DV4

theorem Conjectures.Erdos.SmoothTriplesCenteredDivisibilityQuadraticBudget : (by
  classical
  exact ∀ (H : ℕ) (I : Finset ℕ) (w : ℕ → ℝ),
    (∀ p ∈ I, p.Prime) →
    let μ := ∑ p ∈ I, w p / (p : ℝ)
    let G := fun n : ℕ => ∑ p ∈ I, if p ∣ n then w p else 0
    |(∑ n ∈ Finset.Icc 1 H, (G n - μ) ^ 2) -
      (H : ℝ) * (∑ p ∈ I, (w p) ^ 2 * (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2))| ≤
      2 * (∑ p ∈ I, |w p|) ^ 2) := by
  classical
  intro H I w hp μ G
  let A := fun (p n : ℕ) => hit p n - 1 / (p:ℝ)
  let B := fun p q : ℕ => if p = q then (H:ℝ) * (1/(p:ℝ) - 1/(p:ℝ)^2) else 0
  have hs (n : ℕ) : G n - μ = ∑ p ∈ I, w p * A p n := by
    dsimp only [G, μ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p ∣ n <;> simp [A, hit, h, mul_sub, div_eq_mul_inv]
  have hquad :
      (∑ n ∈ Finset.Icc 1 H, (G n - μ)^2) =
      ∑ p ∈ I, ∑ q ∈ I, w p * w q * (∑ n ∈ Finset.Icc 1 H, A p n * A q n) := by
    simp only [hs, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Finset.sum_congr rfl fun n _ => by ring
  have hdiag :
      (H : ℝ) * (∑ p ∈ I, (w p) ^ 2 * (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2)) =
      ∑ p ∈ I, ∑ q ∈ I, w p * w q * B p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp' => ?_
    simp [B, mul_ite, hp']
    ring
  rw [hquad, hdiag, ← Finset.sum_sub_distrib]
  have rhs : 2 * (∑ p ∈ I, |w p|) ^ 2 = ∑ p ∈ I, ∑ q ∈ I, |w p| * |w q| * 2 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [rhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp' => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq' => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (bound p q H (hp p hp') (hp q hq')) (by positivity)
