import Mathlib

namespace GoldbachOtherForceWindow

private noncomputable def nextPrime (m : ℕ) : ℕ :=
  (Nat.exists_infinite_primes (m + 1)).choose

private lemma nextPrime_gt (m : ℕ) : m < nextPrime m := by
  have h := (Nat.exists_infinite_primes (m + 1)).choose_spec.1
  change m + 1 ≤ nextPrime m at h
  omega

private lemma nextPrime_prime (m : ℕ) : (nextPrime m).Prime :=
  (Nat.exists_infinite_primes (m + 1)).choose_spec.2

private noncomputable def primeSeq (B : ℕ) : ℕ → ℕ
  | 0 => nextPrime B
  | k + 1 => nextPrime (primeSeq B k)

private lemma primeSeq_strictMono (B : ℕ) : StrictMono (primeSeq B) :=
  strictMono_nat_of_lt_succ fun k => nextPrime_gt (primeSeq B k)

private lemma primeSeq_prime (B k : ℕ) : (primeSeq B k).Prime := by
  cases k with
  | zero => exact nextPrime_prime B
  | succ k => exact nextPrime_prime (primeSeq B k)

private lemma primeSeq_gt (B k : ℕ) : B < primeSeq B k := by
  induction k with
  | zero => exact nextPrime_gt B
  | succ k ih => exact lt_trans ih (nextPrime_gt (primeSeq B k))

private lemma crt_finset (S : Finset ℕ) (m a : ℕ → ℕ)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ x : ℕ, ∀ i ∈ S, Nat.ModEq (m i) x (a i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert k s hk ih =>
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) := by
      intro i hi j hj hij
      exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨y, hy⟩ := ih hcop_s
    have hcop_k : Nat.Coprime (m k) (∏ i ∈ s, m i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact hcop k (Finset.mem_insert_self k s) i (Finset.mem_insert_of_mem hi)
        (fun h => hk (h ▸ hi))
    let z := Nat.chineseRemainder hcop_k (a k) y
    refine ⟨z.val, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact z.property.1
    · have hdvd : m i ∣ ∏ j ∈ s, m j := Finset.dvd_prod_of_mem m his
      exact (z.property.2.of_dvd hdvd).trans (hy i his)

private lemma not_prime_of_proper_dvd {p n : ℕ} (hp : 1 < p) (hpn : p < n) (hd : p ∣ n) :
    ¬ Nat.Prime n := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hd with h1 | h2
  · omega
  · omega

private lemma dvd_sub_of_modEq {d a b : ℕ} (hba : b ≤ a) (h : Nat.ModEq d a b) :
    d ∣ a - b :=
  (Nat.modEq_iff_dvd' hba).mp h.symm

end GoldbachOtherForceWindow

theorem Conjectures.GoldbachOther.ForceWindow : (by
  classical
  exact ∀ K t : ℕ, 1 ≤ t → t ≤ K →
    ∃ M r B : ℕ, 0 < M ∧ Even M ∧ r < M ∧ Odd r ∧
      Nat.Coprime (r + M - ((2 * t ^ 2) % M)) M ∧
      ∀ n : ℕ, B < n → Nat.ModEq M n r → (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ K → i ≠ t →
          1 < n - 2 * i ^ 2 ∧ ¬ Nat.Prime (n - 2 * i ^ 2)) := by
  classical
  intro K t ht1 htK
  let P := GoldbachOtherForceWindow.primeSeq (2 * K ^ 2 + 2)
  have hP_prime : ∀ i, (P i).Prime := GoldbachOtherForceWindow.primeSeq_prime _
  have hP_gt : ∀ i, 2 * K ^ 2 + 2 < P i := GoldbachOtherForceWindow.primeSeq_gt _
  have hP_mono : StrictMono P := GoldbachOtherForceWindow.primeSeq_strictMono _
  let I : Finset ℕ := (Finset.range (K + 1)).erase t
  have h0I : 0 ∈ I := by
    simp [I]
    omega
  have hK1_not_I : K + 1 ∉ I := by
    simp [I]
  let Q : ℕ := ∏ i ∈ I, P i
  have hQ_pos : 0 < Q := Finset.prod_pos fun i _ => (hP_prime i).pos
  let M : ℕ := 2 * Q
  have hM_pos : 0 < M := by omega
  have hM_even : Even M := ⟨Q, by omega⟩
  have h2_dvd_M : 2 ∣ M := ⟨Q, rfl⟩
  have hP_dvd_M : ∀ i ∈ I, P i ∣ M := fun i hi =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem P hi) 2
  let S : Finset ℕ := insert (K + 1) I
  let m : ℕ → ℕ := fun i => if i = K + 1 then 2 else P i
  let a : ℕ → ℕ := fun i => if i = K + 1 then 1 else 2 * i ^ 2
  have hcop_S : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (m i) (m j) := by
    intro i hi j hj hij
    by_cases hi' : i = K + 1
    · subst hi'
      have hj' : j ≠ K + 1 := fun h => hij h.symm
      simp only [m, ↓reduceIte, hj']
      have hgt2 : 2 < P j := by have := hP_gt j; omega
      exact (Nat.coprime_primes Nat.prime_two (hP_prime j)).mpr (by omega)
    · by_cases hj' : j = K + 1
      · subst hj'
        simp only [m, ↓reduceIte, hi']
        have hgt2 : 2 < P i := by have := hP_gt i; omega
        exact (Nat.coprime_primes (hP_prime i) Nat.prime_two).mpr (by omega)
      · simp only [m, hi', hj', ↓reduceIte]
        exact (Nat.coprime_primes (hP_prime i) (hP_prime j)).mpr (fun h => hij (hP_mono.injective h))
  obtain ⟨r0, hr0⟩ := GoldbachOtherForceWindow.crt_finset S m a hcop_S
  let r : ℕ := r0 % M
  have hr_lt : r < M := Nat.mod_lt r0 hM_pos
  have hr_modEq_r0 : Nat.ModEq M r r0 := Nat.mod_modEq r0 M
  have hr_mod2 : Nat.ModEq 2 r 1 := by
    have h1 := hr0 (K + 1) (Finset.mem_insert_self (K + 1) I)
    simp only [m, a, ↓reduceIte] at h1
    exact (hr_modEq_r0.of_dvd h2_dvd_M).trans h1
  have hr_odd : Odd r := by
    rw [Nat.odd_iff]
    exact hr_mod2
  have hr_modP : ∀ i ∈ I, Nat.ModEq (P i) r (2 * i ^ 2) := by
    intro i hi
    have hne : i ≠ K + 1 := fun h => hK1_not_I (h ▸ hi)
    have h1 := hr0 i (Finset.mem_insert_of_mem hi)
    simp only [m, a, hne, ↓reduceIte] at h1
    exact (hr_modEq_r0.of_dvd (hP_dvd_M i hi)).trans h1
  let X : ℕ := r + M - ((2 * t ^ 2) % M)
  have hmod_lt : (2 * t ^ 2) % M < M := Nat.mod_lt _ hM_pos
  have hX_add : X + (2 * t ^ 2) % M = r + M := by
    dsimp only [X]
    omega
  have hcop_X_M : Nat.Coprime X M := by
    apply Nat.Coprime.mul_right
    · -- Coprime X 2
      have h2m : ((2 * t ^ 2) % M) % 2 = 0 := by
        have hEq : Nat.ModEq 2 ((2 * t ^ 2) % M) (2 * t ^ 2) :=
          (Nat.mod_modEq (2 * t ^ 2) M).of_dvd h2_dvd_M
        change ((2 * t ^ 2) % M) % 2 = (2 * t ^ 2) % 2 at hEq
        omega
      have hX_odd : X % 2 = 1 := by
        have hM2 : M % 2 = 0 := Nat.even_iff.mp hM_even
        have hr2 : r % 2 = 1 := Nat.odd_iff.mp hr_odd
        omega
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    · -- Coprime X Q
      apply Nat.Coprime.prod_right
      intro i hi
      rw [Nat.coprime_comm]
      apply ((hP_prime i).coprime_iff_not_dvd).mpr
      intro hdvd
      have hX0 : Nat.ModEq (P i) X 0 := Nat.modEq_zero_iff_dvd.mpr hdvd
      have hsum : Nat.ModEq (P i) (X + (2 * t ^ 2) % M) (0 + (2 * t ^ 2) % M) :=
        hX0.add_right ((2 * t ^ 2) % M)
      rw [hX_add, zero_add] at hsum
      have hM0 : Nat.ModEq (P i) M 0 := Nat.modEq_zero_iff_dvd.mpr (hP_dvd_M i hi)
      have hrM : Nat.ModEq (P i) (r + M) (2 * i ^ 2) := by
        have h1 := (hr_modP i hi).add hM0
        simpa using h1
      have h2t : Nat.ModEq (P i) ((2 * t ^ 2) % M) (2 * t ^ 2) :=
        (Nat.mod_modEq (2 * t ^ 2) M).of_dvd (hP_dvd_M i hi)
      have heq_sq : Nat.ModEq (P i) (2 * i ^ 2) (2 * t ^ 2) :=
        hrM.symm.trans (hsum.trans h2t)
      have hi_le : i ≤ K := by
        have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
        omega
      have hi_ne_t : i ≠ t := Finset.ne_of_mem_erase hi
      have hPi_big : 2 * K ^ 2 + 2 < P i := hP_gt i
      rcases lt_or_gt_of_ne hi_ne_t with hlt | hgt
      · have hsq_lt : 2 * i ^ 2 < 2 * t ^ 2 := by nlinarith
        have hd : P i ∣ 2 * t ^ 2 - 2 * i ^ 2 :=
          GoldbachOtherForceWindow.dvd_sub_of_modEq (le_of_lt hsq_lt) heq_sq.symm
        have hpos : 0 < 2 * t ^ 2 - 2 * i ^ 2 := by omega
        have hle := Nat.le_of_dvd hpos hd
        have hbound : 2 * t ^ 2 ≤ 2 * K ^ 2 := by nlinarith
        omega
      · have hsq_lt : 2 * t ^ 2 < 2 * i ^ 2 := by nlinarith
        have hd : P i ∣ 2 * i ^ 2 - 2 * t ^ 2 :=
          GoldbachOtherForceWindow.dvd_sub_of_modEq (le_of_lt hsq_lt) heq_sq
        have hpos : 0 < 2 * i ^ 2 - 2 * t ^ 2 := by omega
        have hle := Nat.le_of_dvd hpos hd
        have hbound : 2 * i ^ 2 ≤ 2 * K ^ 2 := by nlinarith
        omega
  let B : ℕ := 2 * K ^ 2 + P K + 1
  refine ⟨M, r, B, hM_pos, hM_even, hr_lt, hr_odd, hcop_X_M, ?_⟩
  intro n hnB hnr
  constructor
  · -- Odd n ∧ 1 < n ∧ ¬ Nat.Prime n
    have hn_odd : Odd n := by
      rw [Nat.odd_iff]
      exact (hnr.of_dvd h2_dvd_M).trans hr_mod2
    have hn_gt1 : 1 < n := by
      have h0 := hP_gt K
      dsimp only [B] at hnB
      omega
    have hn_not_prime : ¬ Nat.Prime n := by
      have hP0_dvd : P 0 ∣ n := by
        have h1 : Nat.ModEq (P 0) n (2 * 0 ^ 2) :=
          (hnr.of_dvd (hP_dvd_M 0 h0I)).trans (hr_modP 0 h0I)
        simpa [Nat.modEq_zero_iff_dvd] using h1
      have hP0_gt1 : 1 < P 0 := (hP_prime 0).one_lt
      have hP0_le_PK : P 0 ≤ P K := hP_mono.monotone (Nat.zero_le K)
      have hP0_lt_n : P 0 < n := by
        dsimp only [B] at hnB
        omega
      exact GoldbachOtherForceWindow.not_prime_of_proper_dvd hP0_gt1 hP0_lt_n hP0_dvd
    exact ⟨hn_odd, hn_gt1, hn_not_prime⟩
  · -- ∀ i, 1 ≤ i → i ≤ K → i ≠ t → 1 < n - 2 * i ^ 2 ∧ ¬ Nat.Prime (n - 2 * i ^ 2)
    intro i hi1 hiK hit
    have hiI : i ∈ I := Finset.mem_erase.mpr ⟨hit, Finset.mem_range.mpr (by omega)⟩
    have hPi_le_PK : P i ≤ P K := hP_mono.monotone hiK
    have h2i2_le : 2 * i ^ 2 ≤ 2 * K ^ 2 := by nlinarith
    have hsub_gt_Pi : P i < n - 2 * i ^ 2 := by
      dsimp only [B] at hnB
      omega
    have hPi_gt1 : 1 < P i := (hP_prime i).one_lt
    have hsub_gt1 : 1 < n - 2 * i ^ 2 := by omega
    have hmod_i : Nat.ModEq (P i) n (2 * i ^ 2) :=
      (hnr.of_dvd (hP_dvd_M i hiI)).trans (hr_modP i hiI)
    have hPi_dvd : P i ∣ n - 2 * i ^ 2 :=
      GoldbachOtherForceWindow.dvd_sub_of_modEq (by dsimp only [B] at hnB; omega) hmod_i
    exact ⟨hsub_gt1, GoldbachOtherForceWindow.not_prime_of_proper_dvd hPi_gt1 hsub_gt_Pi hPi_dvd⟩
