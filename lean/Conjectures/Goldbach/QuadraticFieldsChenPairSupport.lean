import Mathlib

namespace QfChenPairAux

theorem key (N M : ℕ) (hM : 0 < M)
    (hnog : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (hMem : ∀ p ∈ Finset.Icc (N/3) (2*N/3), p.Prime → ∀ q r : ℕ,
      q.Prime → r.Prime → q < r → N - p = q * r → q ∣ M ∧ r ∣ M)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ Finset.Icc (N/3) (2*N/3) ∧ p.Prime ∧
      ((N - p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N - p = q * r)) :
    S.card ≤ M.primeFactors.card.choose 2 := by
  classical
  have hle : ∀ p ∈ S, p ≤ N := by
    intro p hp
    have := (Finset.mem_Icc.mp (hS p hp).1).2
    omega
  have hmaps : ∀ p ∈ S, N - p ∈
      (Finset.powersetCard 2 M.primeFactors).image (fun s => ∏ x ∈ s, x) := by
    intro p hp
    obtain ⟨hI, hpp, hm⟩ := hS p hp
    rcases hm with hm | ⟨q, r, hq, hr, hqr, hqrN⟩
    · exact absurd ⟨p, N - p, hpp, hm, by have := hle p hp; omega⟩ hnog
    · obtain ⟨hqM, hrM⟩ := hMem p hI hpp q r hq hr hqr hqrN
      rw [Finset.mem_image]
      refine ⟨{q, r}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hqr.ne⟩
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_primeFactors.mpr ⟨hq, hqM, hM.ne'⟩
        · exact Nat.mem_primeFactors.mpr ⟨hr, hrM, hM.ne'⟩
      · rw [Finset.prod_pair hqr.ne]
        exact hqrN.symm
  have hinj : Set.InjOn (fun p : ℕ => N - p) (S : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hle a ha
    have h2 := hle b hb
    simp only at hab
    omega
  calc S.card = (S.image (fun p => N - p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.powersetCard 2 M.primeFactors).image (fun s => ∏ x ∈ s, x)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps p hp
    _ ≤ (Finset.powersetCard 2 M.primeFactors).card := Finset.card_image_le
    _ = M.primeFactors.card.choose 2 := Finset.card_powersetCard _ _

end QfChenPairAux

theorem Conjectures.Goldbach.QuadraticFieldsChenPairSupport :
(
  by
    classical
    exact
      let good : ℕ → ℕ := fun N =>
        ((Finset.Icc (N / 3) (2 * N / 3)).filter (fun p : ℕ =>
          let m := N - p
          p.Prime ∧ (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r) ∧
            Nat.Coprime ((p - 1) / 2) ((m - 1) / 2) ∧
            Nat.Coprime ((p + 1) / 2) ((m + 1) / 2))).card
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → 12 ∣ N →
          c * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤ (good N : ℝ)
) → (
  by
    classical
    exact
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 12 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → 12 ∣ N →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) →
        ∀ M : ℕ, 0 < M →
          (∀ p ∈ Finset.Icc (N/3) (2*N/3), p.Prime → ∀ q r : ℕ,
            q.Prime → r.Prime → q<r → N-p=q*r → q ∣ M ∧ r ∣ M) →
          c*(N : ℝ) / (Real.log (N : ℝ)^2 * Real.log (Real.log (N : ℝ))) ≤
            ((Nat.choose M.primeFactors.card 2 : ℕ) : ℝ)
)
 := by
  classical
  intro hA
  obtain ⟨c, hc, N0, hN0, h⟩ := hA
  refine ⟨c, hc, N0, hN0, ?_⟩
  intro N hN h12 hnog M hM hMem
  refine le_trans (h N hN h12) (Nat.cast_le.mpr ?_)
  apply QfChenPairAux.key N M hM hnog hMem
  intro p hp
  rw [Finset.mem_filter] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
