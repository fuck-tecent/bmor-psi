import Mathlib
import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAHeavyHub
import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAPairEnd

theorem Conjectures.OddPerfect.RedASoleHubAndWindow : (by
  classical
  exact
    let sig := fun x : ℕ => x.divisors.sum id
    let sqCover := fun s : ℕ => ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))
    let oddSet := fun s : ℕ => s.primeFactors.filter fun p => Odd (s.factorization p)
    let liftSupport := fun (s m : ℕ) =>
      m.primeFactors.filter fun q => (sqCover s).factorization q < m.factorization q
    ∀ (j n r s m P C : ℕ) (K : Finset ℕ),
      24 ≤ j → 0 < n → r.Prime → j < r → r ∣ n → 0 < s → s.Coprime n →
      (∀ q ∈ s.primeFactors, j < q) → sig n = 2 * (n / r) * s →
      j * (2 * n - sig n) < n →
      20 * j * sig (sqCover s) * s + s * sqCover s ≤ 20 * j * r * sqCover s →
      0 < m → n.Coprime m → (∀ p, Even (m.factorization p)) → (n * m).Perfect →
      P.Prime → 48 * j ≤ P → K ⊆ s.primeFactors →
      (∀ p ∈ K, P ≤ p ∧ s.factorization p = P - 1) →
      0 < C → (2 * j + 5) * C ≤ K.card → 2 * (oddSet s).card ≤ C →
      ((∀ q ∈ m.primeFactors, P ≤ q →
          (∀ t ∈ m.primeFactors, P ≤ t → t ≠ q → m.factorization t ≤ (sqCover s).factorization t) →
          (j * C) * (j * C) ≤ (m / s).factorization q) ∧
       ((∀ t : ℕ, t.Prime → 2 * j < t → 37 * t < 960 * j → t ∣ n * s) →
          3 ≤ (liftSupport s m).card))) := by
  dsimp only
  intro j n r s m P C K hj hn hr hjr hrn hs hcop hrough hbal hclose hroom hm hcm heven hperf hP hPj hK hKprop hC hKC hO
  have d : RedAMulti.Seed j n r s := ⟨by omega, hn, hr, hjr, hrn, hs, hcop, hrough, hbal⟩
  have hd : RedAMulti.CloseSeed j n := hclose
  have room : RedAMulti.Room j r s := hroom
  have a : RedAMulti.Completion n m := ⟨hm, hcm, heven, hperf⟩
  have b : RedAMulti.LargeBlock P s K :=
    ⟨hP, by omega, hK, fun p hp => (hKprop p hp).1, fun p hp => (hKprop p hp).2⟩
  refine ⟨?_, ?_⟩
  · intro q hqm _hP honly
    exact RedAMulti.sole_large_hub d a b hqm hKC hO hC
      (fun t ht htq => by
        have ht' := Finset.mem_filter.mp ht
        have hle := honly t ht'.1 ht'.2 htq
        exact Nat.sub_eq_zero_of_le hle)
  · intro hclosed
    exact RedAMulti.window_exclusion d hd room a b hj hPj hKC hO hC hclosed
