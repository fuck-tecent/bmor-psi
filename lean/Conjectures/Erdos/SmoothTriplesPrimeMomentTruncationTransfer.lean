import Mathlib

namespace MomentBudget4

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

end MomentBudget4

namespace MomentBudget4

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

end MomentBudget4

namespace MomentBudget4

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

end MomentBudget4

open MomentBudget4

private lemma budget4 : (by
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

theorem Conjectures.Erdos.SmoothTriplesPrimeMomentTruncationTransfer : (by
  classical
  exact ∀ (H : ℕ) (I : Finset ℕ) (u z : ℕ → ℝ) (c : ℝ),
    (∀ p ∈ I, p.Prime) → 0 ≤ c → c ≤ 1 →
    (∀ p : ℕ, p.Prime → 0 ≤ u p ∧ u p ≤ 1) →
    (∀ n ∈ Finset.Icc 1 H, |z n| ≤ 1 ∧
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * u p) ≤ 1) →
    let w := fun p : ℕ => u p * (u p - c)
    let μ := ∑ p ∈ I, w p / (p : ℝ)
    let V := (H : ℝ) * (∑ p ∈ I, (w p) ^ 2 / (p : ℝ)) +
      2 * (∑ p ∈ I, |w p|) ^ 2
    let P := fun n : ℕ => ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u p) ^ 2
    let G := fun n : ℕ => ∑ p ∈ n.primeFactors \ I, w p
    |∑ n ∈ Finset.Icc 1 H, z n * (P n - G n - c - μ)| ≤
      Real.sqrt ((∑ n ∈ Finset.Icc 1 H, (z n) ^ 2) * V) +
        ∑ n ∈ Finset.Icc 1 H, (1 - ∑ p ∈ n.primeFactors, u p)) := by
  classical
  intro H I u z c hI hc hc1 hu hn w μ V P G
  let S := Finset.Icc 1 H
  let X := fun n : ℕ => ∑ p ∈ I, if p ∣ n then w p else 0
  have hv : ∑ n ∈ S, (X n - μ)^2 ≤ V := by
    have h := (abs_le.mp (budget4 H I w hI)).2
    refine (sub_le_iff_le_add.mp h).trans ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => by
      rw [mul_sub, mul_one_div, mul_one_div]
      exact sub_le_self _ (by positivity)) (by positivity)) le_rfl
  have hcs : |∑ n ∈ S, z n * (X n - μ)| ≤ Real.sqrt ((∑ n ∈ S, (z n)^2) * V) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.sum_mul_sq_le_sq_mul_sq S z (fun n => X n - μ)).trans
      (mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have herr (n : ℕ) (hn' : n ∈ S) :
      |z n * (P n - G n - c - X n)| ≤ 1 - ∑ p ∈ n.primeFactors, u p := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn').1
    have HX : G n + X n = ∑ p ∈ n.primeFactors, w p := by
      dsimp only [G, X]
      rw [← Finset.sum_filter]
      have heq : I.filter (fun p => p ∣ n) = n.primeFactors ∩ I := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_inter, Nat.mem_primeFactors]
        exact ⟨fun h => ⟨⟨hI p h.1, h.2, hn0⟩, h.1⟩, fun h => ⟨h.2, h.1.2.1⟩⟩
      rw [heq, show n.primeFactors \ I = n.primeFactors \ (n.primeFactors ∩ I) by ext; simp]
      exact Finset.sum_sdiff Finset.inter_subset_left
    let a := ∑ p ∈ n.primeFactors, u p
    let r := ∑ p ∈ n.primeFactors, ((n.factorization p : ℝ) - 1) * (u p)^2
    have hp (p : ℕ) (hh : p ∈ n.primeFactors) :
        0 ≤ (n.factorization p : ℝ) - 1 ∧ 0 ≤ u p ∧ u p ≤ 1 := by
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hh
      exact ⟨sub_nonneg.mpr (by exact_mod_cast hp'.factorization_pos_of_dvd hn0 hd), hu p hp'⟩
    have hr : 0 ≤ r := Finset.sum_nonneg fun p hh => mul_nonneg (hp p hh).1 (sq_nonneg _)
    have hra : r + a ≤ 1 := by
      dsimp only [r, a]
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum ?_).trans (hn n hn').2
      intro p hh
      obtain ⟨hd, hu0, hu1⟩ := hp p hh
      nlinarith [mul_nonneg hd (show 0 ≤ u p - (u p)^2 by nlinarith)]
    have hid : P n - (G n + X n) = r + c * a := by
      rw [HX]
      dsimp only [P, r, w, a]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hn n hn').1).trans ?_
    change _ ≤ 1 - a
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hc (show 0 ≤ 1 - a by linarith),
      mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1 - a by linarith)]
  have splitSum : (∑ n ∈ S, z n * (P n - G n - c - μ)) =
      (∑ n ∈ S, z n * (X n - μ)) + ∑ n ∈ S, z n * (P n - G n - c - X n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [splitSum]
  exact (abs_add_le _ _).trans (add_le_add hcs
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr)))
