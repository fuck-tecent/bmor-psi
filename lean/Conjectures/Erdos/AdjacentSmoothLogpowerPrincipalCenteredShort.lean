import Mathlib

open Finset

namespace ShortCoprimeWeights

private theorem subset_product_dvd {q n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ q.primeFactors) (hn : n ≠ 0) :
    T.prod id ∣ n ↔ ∀ p ∈ T, p ∣ n := by
  constructor
  · exact fun hd p hp => (dvd_prod_of_mem id hp).trans hd
  · intro all
    have sub : T ⊆ n.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (hT hp), all p hp, hn⟩
    exact (prod_dvd_prod_of_subset T _ id sub).trans (Nat.prod_primeFactors_dvd n)

private theorem coprime_mask {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    (if n.Coprime q then (1 : ℝ) else 0) =
      ∑ T ∈ q.primeFactors.powerset, if T.prod id ∣ n then (-1 : ℝ)^T.card else 0 := by
  classical
  let g := fun p : ℕ => if p ∣ n then (-1 : ℝ) else 0
  have mask : (if n.Coprime q then (1 : ℝ) else 0) =
      ∏ p ∈ q.primeFactors, (1 + g p) := by
    by_cases h : n.Coprime q
    · rw [ite_eq_left h]
      symm
      apply prod_eq_one
      intro p hp
      obtain ⟨hprime, hdq, _⟩ := Nat.mem_primeFactors.mp hp
      have hnd : ¬p ∣ n := fun hd => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,hdq⟩) h
      simp [g, hnd]
    · rw [ite_eq_right h]
      obtain ⟨p,hp,hdn,hdq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact (prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,hdq,hq.ne'⟩) (by simp [g,hdn])).symm
  rw [mask, prod_one_add]
  refine sum_congr rfl fun T hT => ?_
  dsimp only [g]
  simp only [prod_ite_zero, prod_const, subset_product_dvd (mem_powerset.mp hT) hn.ne']

private theorem multiples_sum {N q d : ℕ} (hq : 0 < q) (hdq : d ∣ q)
    (a : ℕ → ℝ) (c : ℝ) (ha : ∀ m, a (d*m) = a m) :
    (∑ n ∈ (Ioc N (2*N)).filter (fun n => d ∣ n), (a n-c)) =
      ∑ m ∈ Ioc (N/d) ((2*N)/d), (a m-c) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have mem (m : ℕ) : m ∈ Ioc (N/d) ((2*N)/d) ↔ d*m ∈ Ioc N (2*N) := by
    simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.mul_comm d m]
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ ?_
  · intro m hm; exact mem_filter.mpr ⟨(mem m).mp hm, dvd_mul_right d m⟩
  · intro m _ k _ he; exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hr, m, rfl⟩ := mem_filter.mp hn
    exact ⟨m, (mem m).mpr hr, rfl⟩
  · intro m _; rw [ha]

private theorem global_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q)
    (a : ℕ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (ha : ∀ d : ℕ, d ∣ q → ∀ m, a (d*m) = a m)
    (hB : ∀ d : ℕ, d ∣ q → |∑ m ∈ Ioc (N/d) ((2*N)/d), (a m-c)| ≤ B d) :
    |∑ n ∈ Ioc N (2*N), (if n.Coprime q then (1 : ℝ) else 0) * (a n-c)| ≤
      ∑ T ∈ q.primeFactors.powerset, B (T.prod id) := by
  classical
  let I := Ioc N (2*N)
  let S := q.primeFactors.powerset
  have swap :
      (∑ n ∈ I, (if n.Coprime q then (1 : ℝ) else 0) * (a n-c)) =
        ∑ T ∈ S, (-1 : ℝ)^T.card * ∑ n ∈ I.filter (fun n => T.prod id ∣ n), (a n-c) := by
    calc
      _ = ∑ n ∈ I, ∑ T ∈ S, (if T.prod id ∣ n then (-1 : ℝ)^T.card else 0) * (a n-c) := by
        refine sum_congr rfl fun n hn => ?_
        rw [coprime_mask hq (hN.trans (mem_Ioc.mp hn).1), sum_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [sum_filter, mul_sum]
        exact sum_congr rfl fun n _ => by split_ifs <;> simp
  change |∑ n ∈ I, _| ≤ ∑ T ∈ S, _
  rw [swap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun T hT => ?_
  have hd : T.prod id ∣ q := (prod_dvd_prod_of_subset T _ id (mem_powerset.mp hT)).trans (Nat.prod_primeFactors_dvd q)
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [multiples_sum hq hd a c (ha _ hd)]
  exact hB _ hd

end ShortCoprimeWeights

theorem Conjectures.Erdos.AdjacentSmoothLogpowerPrincipalCenteredShort : (by
  classical
  exact ∀ (N H q : ℕ) (a : ℕ → ℝ) (c eA eI : ℝ) (B : ℕ → ℝ),
    0 < N → 0 < q →
    (∀ d : ℕ, d ∣ q → ∀ m : ℕ, a (d * m) = a m) →
    (∀ d : ℕ, d ∣ q → |∑ m ∈ Finset.Ioc (N / d) ((2 * N) / d), (a m - c)| ≤ B d) →
    let unit : ℕ → ℝ := fun n => if Nat.Coprime n q then 1 else 0
    let coeff : ℕ → ℝ := fun n => unit n * a n
    let osc : (ℕ → ℝ) → ℝ := fun w =>
      ∑ s ∈ Finset.Ioc N (2 * N),
        |(∑ k ∈ Finset.Icc 1 H, w (s + k)) -
          ((H : ℝ) / N) * ∑ n ∈ Finset.Ioc N (2 * N), w n|
    osc coeff ≤ eA → osc unit ≤ eI →
    (∑ s ∈ Finset.Ioc N (2 * N),
      |∑ k ∈ Finset.Icc 1 H, unit (s + k) * (a (s + k) - c)|) ≤
        eA + |c| * eI + (H : ℝ) * ∑ T ∈ q.primeFactors.powerset, B (T.prod id)) := by
  classical
  intro N H q a c eA eI B hN hq ha hB
  let I := Ioc N (2*N)
  let K := Icc 1 H
  let u := fun n : ℕ => if n.Coprime q then (1 : ℝ) else 0
  let w := fun n => u n * a n
  let L := fun (f : ℕ → ℝ) (s : ℕ) => ∑ k ∈ K, f (s+k)
  let G := fun f : ℕ → ℝ => ∑ n ∈ I, f n
  let α := (H : ℝ)/N
  let D := ∑ T ∈ q.primeFactors.powerset, B (T.prod id)
  change (∑ s ∈ I, |L w s - α * G w|) ≤ eA →
    (∑ s ∈ I, |L u s - α * G u|) ≤ eI → _ ≤ eA + |c| * eI + (H : ℝ)*D
  intro hA hI
  have subtract (S : Finset ℕ) (t : ℕ → ℕ) :
      (∑ k ∈ S, u (t k) * (a (t k) - c)) =
        (∑ k ∈ S, w (t k)) - c * ∑ k ∈ S, u (t k) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by dsimp [w]; ring
  have hG : |G w - c * G u| ≤ D := by
    rw [show G w - c * G u = ∑ n ∈ I, u n * (a n - c) from (subtract I id).symm]
    exact ShortCoprimeWeights.global_error hN hq a c B ha hB
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have local_bound (s : ℕ) : |∑ k ∈ K, u (s+k) * (a (s+k)-c)| ≤
      |L w s - α * G w| + |c| * |L u s - α * G u| + α * D := by
    have he : (∑ k ∈ K, u (s+k) * (a (s+k)-c)) =
        ((L w s - α * G w) - c * (L u s - α * G u)) + α * (G w - c * G u) := by
      rw [subtract K (fun k => s+k)]
      dsimp only [L]
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [abs_mul] using abs_sub (L w s - α * G w) (c * (L u s - α * G u))
    · rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hG hα
  have hcard : (I.card : ℝ) = N := by simp [I, two_mul]
  have hmean : (N : ℝ) * (α*D) = (H : ℝ) * D := by
    dsimp [α]
    field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
  calc
    _ ≤ ∑ s ∈ I, (|L w s - α * G w| + |c| * |L u s - α * G u| + α * D) :=
      sum_le_sum fun s _ => local_bound s
    _ = (∑ s ∈ I, |L w s - α * G w|) + |c| * (∑ s ∈ I, |L u s - α * G u|) + (H : ℝ)*D := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard, hmean]
    _ ≤ _ := by gcongr
