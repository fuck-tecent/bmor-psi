import Mathlib
import Conjectures.OddPerfect.RedANoSingleLift.RedATwoLifts

theorem Conjectures.OddPerfect.RedANoSingleLift : (by
  classical
  exact
    let sig := fun x : ℕ => x.divisors.sum id
    let sqCover := fun s : ℕ => ∏ q ∈ s.primeFactors, q ^ (2 * ((s.factorization q + 1) / 2))
    let oddSet := fun s : ℕ => s.primeFactors.filter fun p => Odd (s.factorization p)
    let liftSupport := fun (s m : ℕ) =>
      m.primeFactors.filter fun q => (sqCover s).factorization q < m.factorization q
    ∀ (j n r s m P : ℕ) (K : Finset ℕ),
      24 ≤ j → 0 < n → r.Prime → j < r → r ∣ n → 0 < s → s.Coprime n →
      (∀ q ∈ s.primeFactors, j < q) → sig n = 2 * (n / r) * s →
      j * (2 * n - sig n) < n →
      20 * j * sig (sqCover s) * s + s * sqCover s ≤ 20 * j * r * sqCover s →
      0 < m → n.Coprime m → (∀ p, Even (m.factorization p)) → (n * m).Perfect →
      P.Prime → 48 * j ≤ P → K ⊆ s.primeFactors →
      (∀ p ∈ K, P ≤ p ∧ s.factorization p = P - 1) →
      1 + (oddSet s).card < K.card →
      2 ≤ (liftSupport s m).card) := by
  dsimp only
  intro j n r s m P K hj hn hr hjr hrn hs hcop hrough hbal hclose hroom hm hcm heven hperf hP hPj hK hKprop hcard
  have d : RedAMulti.Seed j n r s := ⟨by omega, hn, hr, hjr, hrn, hs, hcop, hrough, hbal⟩
  have hd : RedAMulti.CloseSeed j n := hclose
  have room : RedAMulti.Room j r s := hroom
  have a : RedAMulti.Completion n m := ⟨hm, hcm, heven, hperf⟩
  have b : RedAMulti.LargeBlock P s K :=
    ⟨hP, by omega, hK, fun p hp => (hKprop p hp).1, fun p hp => (hKprop p hp).2⟩
  exact RedAMulti.two_lifts d hd room a b hcard hj hPj
