import Mathlib

open Finset

theorem Conjectures.Goldbach.OrigB54CuberootRoughPurePrimeOnesidedReduction : (letI := Classical.propDecidable;
∀ (N z p_star : ℕ) (w : ℕ → ℝ),
  Even N → 8 ≤ N → 2 ≤ z → N < (z + 1) ^ 3 →
  p_star.Prime → z < p_star → (∀ q : ℕ, q.Prime → z < q → p_star ≤ q) →
  (∀ n : ℕ, 0 ≤ w n) →
  let Rz : Finset ℕ := (Finset.Icc 2 (N - 1)).filter (fun m => ∀ p ≤ z, p.Prime → ¬ (p ∣ m))
  let P1z : Finset ℕ := Rz.filter Nat.Prime
  let P2z : Finset ℕ := Rz.filter (fun m => m.primeFactorsList.length = 2)
  let Qvis : Finset ℕ := Rz.filter (fun m => m ≤ N / p_star)
  let G : Finset ℕ → Finset ℕ → ℝ := fun A B =>
    A.sum (fun n => (B.filter (fun m => n + m = N)).sum (fun m => w n * w m))
  (∀ m ∈ Rz, m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2) ∧
  (Rz = P1z ∪ P2z ∧ Disjoint P1z P2z) ∧
  (∀ m ∈ Qvis, m.Prime) ∧
  (G Rz Rz - 2 * G Rz P2z ≤ G P1z P1z)) := by
  let inst := Classical.propDecidable
  intro N z p w _ _ hz hN hp hzp hmin hw R A B Q G
  have hc : N < p^3 := hN.trans_le (Nat.pow_le_pow_left hzp 3)
  have bound (m : ℕ) (hm : m ∈ R) :
      2 ≤ m ∧ m < N ∧ p^m.primeFactorsList.length ≤ m := by
    obtain ⟨hi, hr⟩ := mem_filter.mp hm
    obtain ⟨h2, hub⟩ := mem_Icc.mp hi
    have hm0 : m ≠ 0 := by clear inst; omega
    refine ⟨h2, by clear inst; omega, ?_⟩
    apply le_trans _ (Nat.prod_primeFactorsList hm0).le
    apply List.pow_length_le_prod
    intro q hq
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hm0).mp hq
    exact hmin q hpr (lt_of_not_ge fun h => hr q h hpr hd)
  have casesR (m : ℕ) (hm : m ∈ R) :
      m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by
    obtain ⟨h2,hub,hb⟩ := bound m hm
    have hn : m.primeFactorsList.length ≠ 0 := by
      rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
      clear inst; omega
    have hlt : m.primeFactorsList.length < 3 :=
      lt_of_not_ge fun h => (hub.trans hc).not_ge ((Nat.pow_le_pow_right hp.pos h).trans hb)
    clear inst; omega
  have single (m : ℕ) (hm : m ∈ R) (he : m.primeFactorsList.length = 1) : m.Prime := by
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp he
    have h2 := (bound m hm).1
    have h := Nat.prod_primeFactorsList (show m ≠ 0 by clear inst; omega)
    rw [hq, List.prod_singleton] at h
    exact h ▸ Nat.prime_of_mem_primeFactorsList (n := m) (p := q) (by simp [hq])
  have hu : R = A ∪ B := by
    ext m
    simp only [A, B, mem_union, mem_filter]
    exact ⟨fun h => (casesR m h).imp (fun e => ⟨h, single m h e⟩) (fun e => ⟨h,e⟩),
      fun h => h.elim And.left And.left⟩
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun m ha hb => ?_
    have h := (mem_filter.mp hb).2
    rw [Nat.primeFactorsList_prime (mem_filter.mp ha).2] at h
    simp at h
  refine ⟨casesR, ⟨hu,hd⟩, ?_, ?_⟩
  · intro m hm
    obtain ⟨hr, hle⟩ := mem_filter.mp hm
    rcases casesR m hr with he|he
    · exact single m hr he
    have hb := (bound m hr).2.2
    rw [he] at hb
    have hmp := (Nat.le_div_iff_mul_le hp.pos).mp hle
    exact (hc.not_ge (by rw [pow_succ]; exact (Nat.mul_le_mul_right p hb).trans hmp)).elim
  · have split (T : Finset ℕ) : G R T = G A T + G B T := by
      unfold G
      rw [hu, sum_union hd]
    have symm (S T : Finset ℕ) : G S T = G T S := by
      simp only [G, sum_filter]
      rw [sum_comm]
      simp [add_comm, mul_comm]
    have hbb : 0 ≤ G B B := sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (hw _) (hw i)
    rw [split R, symm A R, symm B R, split A, split B, symm B A]
    linarith
