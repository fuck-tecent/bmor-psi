import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Wave15Alias : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w (m-1) →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    (∑ k ∈ Finset.range (m-1), (F k)^2) =
     ((m-1 : ℕ) : ℂ) * ((R : ℂ) + if P (m-1) then 1 else 0)) := by
  classical
  intro m w hm hw
  let n := m - 1
  have hn : 0 < n := by unfold n; omega
  have hmn : m = n + 1 := by unfold n; omega
  intro I P F R A
  have zero : ¬ P 0 := Nat.not_prime_one
  have mem (i : ℕ) : i ∈ I ↔ i ≤ n := by
    simp only [I, Finset.mem_range]
    omega
  have orth (t : ℕ) :
      (∑ k ∈ Finset.range n, w ^ (t*k)) = if n ∣ t then (n : ℂ) else 0 := by
    simp only [pow_mul]
    by_cases h : n ∣ t
    · simp [h, (hw.pow_eq_one_iff_dvd t).mpr h]
    · have hne : w ^ t ≠ 1 := mt (hw.pow_eq_one_iff_dvd t).mp h
      have he : (w ^ t) ^ n = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, show w ^ n = 1 from hw.pow_eq_one, one_pow]
      rw [ite_eq_right h, geom_sum_eq hne, he, sub_self, zero_div]
  let f := fun i k : ℕ => if P i then w^(i*k) else 0
  have pair (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      (∑ k ∈ Finset.range n, f i k * f j k) =
      (if j = n-i then (if P i ∧ P (n-i) then (n : ℂ) else 0) else 0) +
      (if j = n then (if i = n then (if P n then (n : ℂ) else 0) else 0) else 0) := by
    have a := (mem i).mp hi
    have b := (mem j).mp hj
    have eq : (∑ k ∈ Finset.range n, f i k * f j k) =
        if P i ∧ P j then (if n ∣ i+j then (n : ℂ) else 0) else 0 := by
      by_cases pi : P i
      · by_cases pj : P j
        · simpa only [f, ite_eq_left pi, ite_eq_left pj, ite_eq_left (And.intro pi pj),
            Nat.add_mul, pow_add] using orth (i+j)
        · simp [f, pj]
      · simp [f, pi]
    rw [eq]
    by_cases h : j = n-i
    · have d : n ∣ i+j := by rw [show i+j = n by omega]
      have hne : i ≠ n ∨ j ≠ n := by omega
      rcases hne with hne | hne <;> rw [ite_eq_left h, ite_eq_left d] <;> simp [hne, ← h]
    rw [ite_eq_right h, zero_add]
    by_cases e : i = n ∧ j = n
    · rw [e.1, e.2]
      simp [dvd_add (dvd_refl n) (dvd_refl n)]
    have no : ¬(P i ∧ P j) ∨ ¬ n ∣ i+j := by
      by_cases hp : P i ∧ P j
      · right
        have ip : i ≠ 0 := fun ht => zero (ht ▸ hp.1)
        intro hd
        have hl := Nat.le_of_dvd (show 0 < i+j by omega) hd
        have hd' := Nat.dvd_sub hd (dvd_refl n)
        have := Nat.le_of_dvd (show 0 < i+j-n by omega) hd'
        omega
      · exact Or.inl hp
    have he : i ≠ n ∨ j ≠ n := by omega
    rcases no with no | no <;> rcases he with he | he <;> simp [no, he]
  change (∑ k ∈ Finset.range n, (∑ i ∈ I, f i k)^2) =
    (n : ℂ) * ((R : ℂ) + if P n then 1 else 0)
  simp only [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ I, ((if P i ∧ P (n-i) then (n : ℂ) else 0) +
        (if i = n then (if P n then (n : ℂ) else 0) else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      have h1 := (mem (n-i)).mpr (Nat.sub_le n i)
      have h2 := (mem n).mpr le_rfl
      rw [Finset.sum_congr rfl (pair i hi)]
      simp only [Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left h1, ite_eq_left h2]
    _ = _ := by
      have h2 := (mem n).mpr le_rfl
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left h2, mul_add]
      have hr : (R : ℂ) = ∑ i ∈ I, if P i ∧ P (n-i) then (1 : ℂ) else 0 :=
        (Finset.sum_boole _ _).symm
      rw [hr, Finset.mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
