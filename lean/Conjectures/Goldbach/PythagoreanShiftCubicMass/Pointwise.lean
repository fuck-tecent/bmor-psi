import Conjectures.Goldbach.PythagoreanShiftCubicMass.PointDensity
import Conjectures.Goldbach.PythagoreanShiftCubicMass.PointSieve

/-!
# Uniform upper bound for each shifted prime triple

For the left count use the variable n = a, for the right count n = N − a.
The three prime values are n, n − A, D − n. To use the common-constant
tuple sieve, take coefficients A and D and constant −AD. Their product
introduces no extra primes beyond the discriminant.
-/

noncomputable section
open Filter Finset KcShiftTuple ShiftCube.PointSieve

namespace ShiftCube

private lemma disc_eq {A D : ℕ} (h : A ≤ D) :
    tupleDiscriminant (-((A*D : ℕ) : ℤ)) ![A, D] =
      A*D * (A*D) * ((D-A)*(D-A)) := by
  simp [tupleDiscriminant, Fin.prod_univ_two, Int.natAbs_mul, Int.natAbs_natCast_sub_natCast_of_le h,
    Int.natAbs_natCast_sub_natCast_of_ge h]

private lemma value_eq {A D n : ℕ} (hA : A ≤ n) (hD : n ≤ D) :
    (sieveValue (-((A*D : ℕ) : ℤ)) ![A, D] (n : ℤ)).natAbs =
      n * (A * D) * ((n - A) * (D - n)) := by
  have he : sieveValue (-((A*D : ℕ) : ℤ)) ![A, D] (n : ℤ) =
      -((n * (A * D) * ((n - A) * (D - n)) : ℕ) : ℤ) := by
    simp [sieveValue, Fin.prod_univ_two, Nat.cast_sub hA, Nat.cast_sub hD]
    ring
  rw [he, Int.natAbs_neg, Int.natAbs_natCast]

private lemma avoid_prime {N p m : ℕ} (hp : 5 < p) (hsmall : 6*p ≤ N)
    (h : m.Prime) (hlarge : N < 6*m) : ¬ p ∣ m := by
  intro hd
  have := (h.dvd_iff_eq (by omega : p ≠ 1)).mp hd
  omega

private lemma count_triple {W P : Finset ℕ} {A D N ξ : ℕ} (hAD : A ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 < p ∧ 6*p ≤ N ∧ ¬p ∣ A ∧ ¬p ∣ D ∧ ¬p ∣ D-A)
    (hξ : 1 < ξ)
    (hm : 2 * ∑ p ∈ P, (3 / (p : ℝ)) * Real.log p ≤ Real.log ξ)
    (hW : ∀ n ∈ W, n < N ∧ A ≤ n ∧ n ≤ D ∧ n.Prime ∧ (n-A).Prime ∧ (D-n).Prime ∧
      N < 6*n ∧ N < 6*(n-A) ∧ N < 6*(D-n)) :
    (W.card : ℝ) ≤ 2 * (N : ℝ) * (∏ p ∈ P, (1 - 3 / (p : ℝ))) + (ξ : ℝ)^8 := by
  have hdisc (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ 2+1 < p ∧ ¬p ∣ tupleDiscriminant (-((A*D : ℕ) : ℤ)) ![A,D] := by
    obtain ⟨hp', h5, _, ha, hd, he⟩ := hP p hp
    rw [disc_eq hAD]
    have hab := hp'.not_dvd_mul ha hd
    exact ⟨hp', by omega, hp'.not_dvd_mul (hp'.not_dvd_mul hab hab) (hp'.not_dvd_mul he he)⟩
  have hs := tuple_selberg (-((A*D : ℕ) : ℤ)) ![A, D] 0 N P hdisc hξ (by
    norm_num
    exact hm)
  have hsub : W ⊆ (Ico 0 (0+N)).filter (fun n : ℕ => ∀ p ∈ P,
      ¬p ∣ (sieveValue (-((A*D : ℕ) : ℤ)) ![A, D] (n : ℤ)).natAbs) := by
    intro n hn
    obtain ⟨hlt, hA, hD, h1, h2, h3, hl1, hl2, hl3⟩ := hW n hn
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le n, by omega⟩, ?_⟩
    intro p hp
    obtain ⟨hp', h5, hsmall, ha, hd, _⟩ := hP p hp
    rw [value_eq hA hD]
    exact hp'.not_dvd_mul
      (hp'.not_dvd_mul (avoid_prime h5 hsmall h1 hl1) (hp'.not_dvd_mul ha hd))
      (hp'.not_dvd_mul (avoid_prime h5 hsmall h2 hl2) (avoid_prime h5 hsmall h3 hl3))
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  norm_num at hs ⊢
  exact hs

private lemma good_prime {N k p : ℕ} {z : ℝ} (hz0 : 5 ≤ z) (hz : z ≤ (N : ℝ)/6)
    (h : p ∈ selbergPrimes 5 z (badValue N k)) :
    p.Prime ∧ 5 < p ∧ 6*p ≤ N ∧ ¬p ∣ 32*k^2 ∧ ¬p ∣ 18*k^2 ∧
      ¬p ∣ N-18*k^2 ∧ ¬p ∣ N-32*k^2 ∧ ¬p ∣ N-50*k^2 := by
  obtain ⟨hpz, h5, hd⟩ := mem_filter.mp h
  obtain ⟨hpr, hp⟩ := mem_filter.mp hpz
  have h5' : 5 < p := by exact_mod_cast h5
  have hpz' : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith :
    0 ≤ z)).mp (mem_Ioc.mp hpr).2
  have hpN : 6 * p ≤ N := by
    exact_mod_cast (by linarith : 6 * (p : ℝ) ≤ (N : ℝ))
  have hn : ((¬p ∣ k ∧ ¬p ∣ N-18*k^2) ∧ ¬p ∣ N-32*k^2) ∧ ¬p ∣ N-50*k^2 := by
    simpa only [badValue, hp.dvd_mul, not_or] using hd
  obtain ⟨⟨⟨hk, h18⟩, h32⟩, h50⟩ := hn
  have hk2 : ¬ p ∣ k^2 := fun h => hk (hp.dvd_of_dvd_pow h)
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨hp, h5', hpN, hp.not_dvd_mul ?_ hk2, hp.not_dvd_mul ?_ hk2, h18, h32, h50⟩
  · change ¬ p ∣ 2^5
    exact fun h => h2 (hp.dvd_of_dvd_pow h)
  · change ¬ p ∣ 2 * 3^2
    exact hp.not_dvd_mul h2 (fun h => h3 (hp.dvd_of_dvd_pow h))

theorem pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ shifts N,
      ((left N k).card : ℝ) + ((right N k).card : ℝ) ≤
        C * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)) := by
  obtain ⟨C, hC, hbudget⟩ := point_budget
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hbudget, eventually_small_shift] with N hb hs
  intro k hk
  obtain ⟨hk1, hkN⟩ := hs k hk
  have hd : badValue N k ≠ 0 := by
    have h18 : 0 < N - 18*k^2 := by omega
    have h32 : 0 < N - 32*k^2 := by omega
    have h50 : 0 < N - 50*k^2 := by omega
    unfold badValue
    positivity
  obtain ⟨z, ξ, hz, hzN, hξ, hm, hbound⟩ := hb k hd
  let P := selbergPrimes 5 z (badValue N k)
  have hlog : 2 * ∑ p ∈ P, (3 / (p : ℝ)) * Real.log p ≤ Real.log ξ := by
    have h := selberg_log_moment (w := 5) (by linarith : 1 ≤ z) (badValue N k) 3
    norm_num at h
    exact (mul_le_mul_of_nonneg_left h two_pos.le).trans (by linarith)
  have hl : ((left N k).card : ℝ) ≤ C * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)) := by
    refine (count_triple (A := 32*k^2) (D := N-18*k^2) (N := N)
      (by omega) ?_ hξ hlog ?_).trans hbound
    · intro p hp
      obtain ⟨hp', h5, hsmall, ha, _, hd', _, he⟩ := good_prime hz hzN hp
      rw [show N-18*k^2-32*k^2 = N-50*k^2 by omega]
      exact ⟨hp', h5, hsmall, ha, hd', he⟩
    · intro n hn
      obtain ⟨hm, hp⟩ := mem_filter.mp hn
      obtain ⟨_, h1, h2, h3, h4, hp1, hp2⟩ := mem_filter.mp hm
      rw [show N-18*k^2-n = N-n-18*k^2 by omega]
      exact ⟨by omega, by omega, by omega, hp, hp1, hp2, by omega, by omega, by omega⟩
  have hr : ((right N k).card : ℝ) ≤ C * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)) := by
    have hinj : Set.InjOn (fun n : ℕ => N-n) ↑(right N k) := by
      intro n hn m hm he
      have hn' := mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1
      have hm' := mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1
      dsimp at he
      omega
    rw [← card_image_iff.mpr hinj]
    refine (count_triple (A := 18*k^2) (D := N-32*k^2) (N := N)
      (by omega) ?_ hξ hlog ?_).trans hbound
    · intro p hp
      obtain ⟨hp', h5, hsmall, _, ha, _, hd', he⟩ := good_prime hz hzN hp
      rw [show N-32*k^2-18*k^2 = N-50*k^2 by omega]
      exact ⟨hp', h5, hsmall, ha, hd', he⟩
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      obtain ⟨hm, hp⟩ := mem_filter.mp ha
      obtain ⟨_, h1, h2, h3, h4, hp1, hp2⟩ := mem_filter.mp hm
      rw [show N-32*k^2-(N-a) = a-32*k^2 by omega]
      exact ⟨by omega, by omega, by omega, hp, hp2, hp1, by omega, by omega, by omega⟩
  apply (add_le_add hl hr).trans_eq
  ring

end ShiftCube
