import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.HarmanSieveCore
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds

/-!
# Box Prime and Rough-Smooth Sequences

This module defines the rectangular box sequences for `a^2 + b^4`:
- `boxK X = Nat.sqrt X / 4` (even `a = 2 * k` with `1 <= k <= boxK X`, so `a^2 <= X / 4`),
- `boxP1 X = floor(X^(1/4)) / 4`, `boxP2 X = floor(X^(1/4)) / 2` (so `b^4 <= X / 16`),
- `boxPrimeCount X n`: count of `(k, p)` in `[1, boxK X] x boxPrimes X` with `(2k)^2 + p^4 = n`,
- `boxRoughCount X z0 n`: count of `(k, b)` in `[1, boxK X] x boxRoughs X z0` with `(2k)^2 + b^4 = n`,
- `boxRoughSeq X z0 n`: rescaled smooth sequence sharing the exact Type I main term `boxMainTerm X`.

We prove:
1. Every box pair satisfies `(2k)^2 + b^4 <= X`.
2. `boxPrimeCount X r <= 1` on primes `r`, hence `S(boxPrimeCount X, sqrt X + 1) <= |primeA2PlusP4Set X|`.
3. `boxPrimeCount_typeI_error_sum_bound`: sharp Type I remainder sum over `oddSqfModuli D`:
   `<= D * (log D + 1) * |boxPrimes X| + D * (log D + 1)^2 + 3 * boxK X * (log D + 1)^3`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section BoxDefinitions

/-- Half-width of the even `a = 2 * k` box: `1 <= k <= boxK X` implies `(2 * k)^2 <= X / 4`. -/
def boxK (X : ℕ) : ℕ :=
  Nat.sqrt X / 4

/-- Lower endpoint of the `b` box: `floor(X^(1/4)) / 4`. -/
noncomputable def boxP1 (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4

/-- Upper endpoint of the `b` box: `floor(X^(1/4)) / 2`. -/
noncomputable def boxP2 (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2

/-- Primes in `[boxP1 X, boxP2 X]`. -/
noncomputable def boxPrimes (X : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc (boxP1 X) (boxP2 X)).filter Nat.Prime

/-- `z0`-rough integers in `[boxP1 X, boxP2 X]` (no prime factor strictly less than `z0`). -/
noncomputable def boxRoughs (X z₀ : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc (boxP1 X) (boxP2 X)).filter
    (fun b => ∀ q : ℕ, Nat.Prime q → q < z₀ → ¬ q ∣ b)

lemma mem_boxPrimes_iff {X p : ℕ} :
    p ∈ boxPrimes X ↔ p ∈ Finset.Icc (boxP1 X) (boxP2 X) ∧ Nat.Prime p := by
  unfold boxPrimes; simp only [Finset.mem_filter]

lemma mem_boxRoughs_iff {X z₀ b : ℕ} :
    b ∈ boxRoughs X z₀ ↔
      b ∈ Finset.Icc (boxP1 X) (boxP2 X) ∧ ∀ q : ℕ, Nat.Prime q → q < z₀ → ¬ q ∣ b := by
  unfold boxRoughs; simp only [Finset.mem_filter]

/-- Count of box pairs `(k, p)` with `1 <= k <= boxK X`, `p in boxPrimes X`, and `(2k)^2 + p^4 = n`. -/
noncomputable def boxPrimeCount (X n : ℕ) : ℕ :=
  ((Finset.Icc 1 (boxK X) ×ˢ boxPrimes X).filter
    (fun kp => (2 * kp.1) ^ 2 + kp.2 ^ 4 = n)).card

/-- Count of box pairs `(k, b)` with `1 <= k <= boxK X`, `b in boxRoughs X z0`, and `(2k)^2 + b^4 = n`. -/
noncomputable def boxRoughCount (X z₀ n : ℕ) : ℕ :=
  ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
    (fun kb => (2 * kb.1) ^ 2 + kb.2 ^ 4 = n)).card

/-- Shared Type I main term mass for `boxPrimeCount X` and `boxRoughSeq X z0`. -/
noncomputable def boxMainTerm (X : ℕ) : ℝ :=
  (boxK X : ℝ) * ((boxPrimes X).card : ℝ)

/-- Rescaled `z0`-rough smooth sequence with the exact same Type I main term as `boxPrimeCount X`. -/
noncomputable def boxRoughSeq (X z₀ n : ℕ) : ℝ :=
  if (boxRoughs X z₀).card = 0 then 0
  else (((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)) * (boxRoughCount X z₀ n : ℝ)

lemma boxRoughSeq_nonneg (X z₀ n : ℕ) : 0 ≤ boxRoughSeq X z₀ n := by
  unfold boxRoughSeq
  split_ifs
  · exact le_rfl
  · positivity

end BoxDefinitions

section BoxBasicBounds

lemma boxP2_pow_four_le (X : ℕ) : (boxP2 X) ^ 4 ≤ X := by
  by_cases hX0 : X = 0
  · subst hX0; simp [boxP2]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hX0)
  have hfl_le : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
    Nat.floor_le (by positivity)
  have hdiv_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : boxP2 X ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := Nat.div_le_self _ 2
    exact (by exact_mod_cast h1 : (boxP2 X : ℝ) ≤ _).trans hfl_le
  have h4 : (boxP2 X : ℝ) ^ (4 : ℕ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 4
  have hrhs : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (X : ℝ) := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hX_pos.le]; norm_num
  rw [hrhs] at h4
  exact_mod_cast h4

lemma box_sum_le {X k b : ℕ} (hk : k ≤ boxK X) (hb : b ≤ boxP2 X) :
    (2 * k) ^ 2 + b ^ 4 ≤ X := by
  have ha_sq : (2 * k) ^ 2 ≤ X / 4 := by
    have hk1 : 2 * k ≤ Nat.sqrt X / 2 := by unfold boxK at hk; omega
    have h2 : (2 * k) ^ 2 * 4 ≤ (Nat.sqrt X) ^ 2 := by
      have : 2 * (2 * k) ≤ Nat.sqrt X := by omega
      nlinarith
    have hsq : (Nat.sqrt X) ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
    omega
  have hb4 : b ^ 4 ≤ X / 16 := by
    by_cases hX0 : X = 0
    · subst hX0; simp [boxP2] at hb; subst hb; simp
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hX0)
    have hfl_le : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have h2b : (2 * b : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : 2 * b ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
        unfold boxP2 at hb; omega
      exact (by exact_mod_cast h1 : (2 * b : ℝ) ≤ _).trans hfl_le
    have h4 : (2 * b : ℝ) ^ (4 : ℕ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h2b 4
    have hrhs : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hX_pos.le]; norm_num
    rw [hrhs] at h4
    have h16 : (16 * b ^ 4 : ℝ) ≤ (X : ℝ) := by
      linarith [show (2 * b : ℝ) ^ (4 : ℕ) = 16 * (b : ℝ) ^ 4 by ring]
    have h16n : 16 * b ^ 4 ≤ X := by exact_mod_cast h16
    omega
  omega

lemma box_params_ge {X : ℕ} (hX : 100000 ≤ X) :
    4 ≤ boxP1 X ∧ boxP1 X ≤ boxP2 X ∧ 1 ≤ boxK X := by
  have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h164 : (16 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have : (16 : ℝ) ^ (4 : ℕ) = 65536 := by norm_num
      rw [this]; exact_mod_cast (by omega : 65536 ≤ X)
    calc (16 : ℝ) = ((16 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h164 (by norm_num)
  have hfl16 : 16 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := Nat.le_floor h16
  have hsq : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold boxP1; omega
  · unfold boxP1 boxP2; omega
  · unfold boxK; omega

lemma boxPrimeCount_eq_zero_of_even {X n : ℕ} (hX : 100000 ≤ X) (hn : 2 ∣ n) :
    boxPrimeCount X n = 0 := by
  unfold boxPrimeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kp hkp heq
  rcases Finset.mem_product.mp hkp with ⟨_, hp⟩
  have hp' := mem_boxPrimes_iff.mp hp
  have hp1 := (box_params_ge hX).1
  have hp_ge4 : 4 ≤ kp.2 := le_trans hp1 (Finset.mem_Icc.mp hp'.1).1
  have hp_odd : kp.2 % 2 = 1 := by
    rcases hp'.2.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hpow_odd : kp.2 ^ 4 % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd]
  have heven_sum : ((2 * kp.1) ^ 2 + kp.2 ^ 4) % 2 = 1 := by
    have h1 : (2 * kp.1) ^ 2 % 2 = 0 := by
      have : (2 * kp.1) ^ 2 = 2 * (2 * kp.1 ^ 2) := by ring
      rw [this]; omega
    omega
  rw [heq] at heven_sum
  rcases hn with ⟨m, rfl⟩
  omega

lemma boxRoughCount_eq_zero_of_even {X z₀ n : ℕ} (hz₀ : 3 ≤ z₀) (hn : 2 ∣ n) :
    boxRoughCount X z₀ n = 0 := by
  unfold boxRoughCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro kb hkb heq
  rcases Finset.mem_product.mp hkb with ⟨_, hb⟩
  have hb' := mem_boxRoughs_iff.mp hb
  have h2not : ¬ 2 ∣ kb.2 := hb'.2 2 Nat.prime_two (by omega)
  have hb_odd : kb.2 % 2 = 1 := by omega
  have hpow_odd : kb.2 ^ 4 % 2 = 1 := by
    rw [Nat.pow_mod, hb_odd]
  have heven_sum : ((2 * kb.1) ^ 2 + kb.2 ^ 4) % 2 = 1 := by
    have h1 : (2 * kb.1) ^ 2 % 2 = 0 := by
      have : (2 * kb.1) ^ 2 = 2 * (2 * kb.1 ^ 2) := by ring
      rw [this]; omega
    omega
  rw [heq] at heven_sum
  rcases hn with ⟨m, rfl⟩
  omega

lemma boxRoughSeq_eq_zero_of_even {X z₀ n : ℕ} (hz₀ : 3 ≤ z₀) (hn : 2 ∣ n) :
    boxRoughSeq X z₀ n = 0 := by
  unfold boxRoughSeq
  rw [boxRoughCount_eq_zero_of_even hz₀ hn]
  simp

/-- On any prime `r`, `boxPrimeCount X r <= 1` by uniqueness of representation `a^2 + p^4 = r`. -/
lemma boxPrimeCount_le_one_of_prime {X r : ℕ} (hX : 100000 ≤ X) (hr : Nat.Prime r) :
    boxPrimeCount X r ≤ 1 := by
  unfold boxPrimeCount
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
  have hx_pr := mem_boxPrimes_iff.mp hx.1.2
  have hy_pr := mem_boxPrimes_iff.mp hy.1.2
  have hp1 := (box_params_ge hX).1
  have hxp_ge4 : 4 ≤ x.2 := le_trans hp1 (Finset.mem_Icc.mp hx_pr.1).1
  have hyp_ge4 : 4 ≤ y.2 := le_trans hp1 (Finset.mem_Icc.mp hy_pr.1).1
  have huniq := prime_odd_a2_plus_p4_unique hr
    (a₁ := 2 * x.1) (p₁ := x.2) (a₂ := 2 * y.1) (p₂ := y.2)
    ⟨x.1, by ring⟩ hy_pr.2 (by omega) hx.2 hy.2
  exact Prod.ext (by omega) huniq.2

/-- Every prime `r <= X` with `boxPrimeCount X r >= 1` belongs to `primeA2PlusP4Set X`. -/
lemma mem_primeA2PlusP4Set_of_boxPrimeCount_pos {X r : ℕ} (hr : Nat.Prime r) (hrX : r ≤ X)
    (hpos : 0 < boxPrimeCount X r) : r ∈ primeA2PlusP4Set X := by
  unfold boxPrimeCount at hpos
  rcases Finset.card_pos.mp hpos with ⟨kp, hkp⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hkp
  have hpr := (mem_boxPrimes_iff.mp hkp.1.2).2
  unfold primeA2PlusP4Set
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hr.two_le, hrX⟩, hr, 2 * kp.1, kp.2, by omega, hpr, hkp.2⟩

/-- Sifting `boxPrimeCount X` up to `Nat.sqrt X + 1` gives a lower bound on `(primeA2PlusP4Set X).card`. -/
theorem boxPrimeCount_sift_le_primeA2PlusP4Set {X : ℕ} (hX : 100000 ≤ X) :
    (∑ r ∈ siftSet X (Nat.sqrt X + 1), (boxPrimeCount X r : ℝ)) ≤
      ((primeA2PlusP4Set X).card : ℝ) := by
  have hmem_sift : ∀ r, r ∈ siftSet X (Nat.sqrt X + 1) ↔
      r ∈ Finset.Icc 2 X ∧ ∀ q : ℕ, Nat.Prime q → q < Nat.sqrt X + 1 → ¬ q ∣ r := by
    intro r; unfold siftSet; simp only [Finset.mem_filter]
  have hsift_prime : ∀ r ∈ siftSet X (Nat.sqrt X + 1), Nat.Prime r := by
    intro r hr
    rcases (hmem_sift r).mp hr with ⟨hrIcc, hno⟩
    have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hrIcc).1
    have hrX : r ≤ X := (Finset.mem_Icc.mp hrIcc).2
    by_contra hnot
    have hmf_pr : Nat.Prime r.minFac := Nat.minFac_prime (by omega)
    have hmf_sq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnot
    have hmf_le : r.minFac ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by nlinarith)
    exact hno r.minFac hmf_pr (by omega) (Nat.minFac_dvd r)
  calc (∑ r ∈ siftSet X (Nat.sqrt X + 1), (boxPrimeCount X r : ℝ))
      = ∑ r ∈ (siftSet X (Nat.sqrt X + 1)).filter (fun r => 0 < boxPrimeCount X r),
          (boxPrimeCount X r : ℝ) := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro r hr hnot
            simp only [Finset.mem_filter] at hnot
            have hnotpos : ¬ (0 < boxPrimeCount X r) := fun hp => hnot ⟨hr, hp⟩
            have h0 : boxPrimeCount X r = 0 := by omega
            simp [h0]
    _ ≤ ∑ _r ∈ (siftSet X (Nat.sqrt X + 1)).filter (fun r => 0 < boxPrimeCount X r), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro r hr
            have hr_sift := (Finset.mem_filter.mp hr).1
            exact_mod_cast boxPrimeCount_le_one_of_prime hX (hsift_prime r hr_sift)
    _ = (((siftSet X (Nat.sqrt X + 1)).filter (fun r => 0 < boxPrimeCount X r)).card : ℝ) := by
            simp
    _ ≤ ((primeA2PlusP4Set X).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun r hr => by
              rcases Finset.mem_filter.mp hr with ⟨hrs, hpos⟩
              have hrX := (Finset.mem_Icc.mp ((hmem_sift r).mp hrs).1).2
              exact mem_primeA2PlusP4Set_of_boxPrimeCount_pos (hsift_prime r hrs) hrX hpos)

end BoxBasicBounds

section BoxPrimeTypeI

/-- Fiber decomposition of the divisibility sum of `boxPrimeCount X` over `p in boxPrimes X`. -/
lemma sum_boxPrimeCount_dvd_eq (X d : ℕ) (hX : 100000 ≤ X) :
    (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n) =
      ∑ p ∈ boxPrimes X, countEvenCong (p ^ 2) d (boxK X) := by
  have hlhs : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n) =
      ((Finset.Icc 1 (boxK X) ×ˢ boxPrimes X).filter (fun kp => d ∣ (2 * kp.1) ^ 2 + kp.2 ^ 4)).card := by
    unfold boxPrimeCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext kp
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨n, ⟨⟨_, _⟩, hdn⟩, ⟨hkp, heq⟩⟩
        exact ⟨hkp, heq ▸ hdn⟩
      · rintro ⟨⟨⟨hk1, hkK⟩, hp⟩, hdn⟩
        have hp' := mem_boxPrimes_iff.mp hp
        have hp_le : kp.2 ≤ boxP2 X := (Finset.mem_Icc.mp hp'.1).2
        have hsum_le : (2 * kp.1) ^ 2 + kp.2 ^ 4 ≤ X := box_sum_le hkK hp_le
        have h2k_sq : 4 ≤ (2 * kp.1) ^ 2 := by nlinarith
        have hsum_ge2 : 2 ≤ (2 * kp.1) ^ 2 + kp.2 ^ 4 := by omega
        exact ⟨(2 * kp.1) ^ 2 + kp.2 ^ 4, ⟨⟨hsum_ge2, hsum_le⟩, hdn⟩, ⟨⟨⟨hk1, hkK⟩, hp⟩, rfl⟩⟩
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro kp h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hlhs]
  have hrhs : ((Finset.Icc 1 (boxK X) ×ˢ boxPrimes X).filter
        (fun kp => d ∣ (2 * kp.1) ^ 2 + kp.2 ^ 4)).card =
      ((boxPrimes X).sigma (fun p =>
        (Finset.Icc 1 (boxK X)).filter (fun k => d ∣ (2 * k) ^ 2 + p ^ 4))).card := by
    apply Finset.card_bij (fun kp _ => (⟨kp.2, kp.1⟩ : Σ _ : ℕ, ℕ))
    · intro kp hkp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hkp ⊢
      exact ⟨hkp.1.2, hkp.1.1, hkp.2⟩
    · intro a _ b _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
    · intro s hs
      rcases s with ⟨p, k⟩
      simp only [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(k, p), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
  rw [hrhs, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  unfold countEvenCong
  congr 1
  ext k
  simp only [Finset.mem_filter]
  have hpow : (p ^ 2) ^ 2 = p ^ 4 := by ring
  rw [hpow]

/-- When an odd prime `p` divides a squarefree modulus `d`, every solution `k` of
`d | (2k)^2 + p^4` is divisible by `p`, reducing `countEvenCong (p^2) d M` to
`countEvenCong p (d / p) (M / p)`. -/
lemma countEvenCong_sq_eq_div_of_prime_dvd {p d M : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hsqf : Squarefree d) (hpd : p ∣ d) :
    countEvenCong (p ^ 2) d M = countEvenCong p (d / p) (M / p) := by
  unfold countEvenCong
  have hp_pos : 0 < p := hp.pos
  have hdp_cop : Nat.Coprime p (d / p) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    have hp2_dvd : p * p ∣ d := by
      rcases hpd with ⟨m, rfl⟩
      rw [Nat.mul_div_right m hp_pos] at hdiv
      rcases hdiv with ⟨r, rfl⟩
      exact ⟨r, by ring⟩
    exact hp.not_isUnit (hsqf p hp2_dvd)
  apply Finset.card_bij (fun k _ => k / p)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    have hpow : (p ^ 2) ^ 2 = p ^ 4 := by ring
    rw [hpow] at hk
    have hp_dvd_sum : p ∣ (2 * k) ^ 2 + p ^ 4 := hpd.trans hk.2
    have hp_dvd_p4 : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
    have hp_dvd_2k2 : p ∣ (2 * k) ^ 2 := (Nat.dvd_add_left hp_dvd_p4).mp hp_dvd_sum
    have hp_dvd_2k : p ∣ 2 * k := hp.dvd_of_dvd_pow hp_dvd_2k2
    have hp_dvd_k : p ∣ k := by
      rcases hp.dvd_mul.mp hp_dvd_2k with h2 | hk'
      · have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        have := hp.two_le; omega
      · exact hk'
    have hk_eq : p * (k / p) = k := Nat.mul_div_cancel' hp_dvd_k
    have h1 : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd_k) hp_pos
    have h2 : k / p ≤ M / p := Nat.div_le_div_right hk.1.2
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hfactor : (2 * k) ^ 2 + p ^ 4 = p * (p * ((2 * (k / p)) ^ 2 + p ^ 2)) := by
      calc (2 * k) ^ 2 + p ^ 4 = (2 * (p * (k / p))) ^ 2 + p ^ 4 := by rw [hk_eq]
        _ = p * (p * ((2 * (k / p)) ^ 2 + p ^ 2)) := by ring
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
    rw [hfactor, ← hd_eq] at hk
    have hcancel : (d / p) ∣ p * ((2 * (k / p)) ^ 2 + p ^ 2) :=
      (Nat.mul_dvd_mul_iff_left hp_pos).mp hk.2
    exact hdp_cop.symm.dvd_of_dvd_mul_left hcancel
  · intro k₁ hk₁ k₂ hk₂ hdiv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
    have hget : ∀ k, d ∣ (2 * k) ^ 2 + (p ^ 2) ^ 2 → p ∣ k := by
      intro k hk'
      have hpow : (p ^ 2) ^ 2 = p ^ 4 := by ring
      rw [hpow] at hk'
      have h1 : p ∣ (2 * k) ^ 2 := (Nat.dvd_add_left (dvd_pow_self p (by norm_num))).mp (hpd.trans hk')
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h1) with h2 | hk''
      · have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
        have := hp.two_le; omega
      · exact hk''
    rw [← Nat.mul_div_cancel' (hget k₁ hk₁.2), ← Nat.mul_div_cancel' (hget k₂ hk₂.2), hdiv]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨p * m, ?_, Nat.mul_div_right m hp_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hpm1 : 1 ≤ p * m := by nlinarith
    have hpmM : p * m ≤ M := (Nat.le_div_iff_mul_le hp_pos).mp hm.1.2 |> fun h => by linarith
    refine ⟨⟨hpm1, hpmM⟩, ?_⟩
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
    rw [← hd_eq]
    have hfactor : (2 * (p * m)) ^ 2 + (p ^ 2) ^ 2 = p * (p * ((2 * m) ^ 2 + p ^ 2)) := by ring
    rw [hfactor]
    exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right hm.2 p)

/-- Single-modulus sharp Type I error bound for `boxPrimeCount X`. -/
lemma abs_sum_boxPrimeCount_dvd_sub_main_le {X d : ℕ} (hX : 100000 ≤ X)
    (hd : 0 < d) (hodd : Odd d) (hsqf : Squarefree d) :
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X| ≤
      (rho d : ℝ) * ((boxPrimes X).card : ℝ) +
        ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
  rw [sum_boxPrimeCount_dvd_eq X d hX, Nat.cast_sum]
  unfold boxMainTerm
  have hmain : ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxPrimes X).card : ℝ)) =
      ∑ _p ∈ boxPrimes X, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  have hp1_ge4 := (box_params_ge hX).1
  calc |∑ p ∈ boxPrimes X, ((countEvenCong (p ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))|
      ≤ ∑ p ∈ boxPrimes X, |(countEvenCong (p ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ boxPrimes X, ((rho d : ℝ) +
          if p ∣ d then
            (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
              (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
          else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := mem_boxPrimes_iff.mp hp
          have hp_pr := hp'.2
          have hp_ge4 : 4 ≤ p := le_trans hp1_ge4 (Finset.mem_Icc.mp hp'.1).1
          by_cases hpd : p ∣ d
          · rw [ite_eq_left_iff.mpr (fun h => absurd hpd h)]
            rw [countEvenCong_sq_eq_div_of_prime_dvd hp_pr (by omega) hsqf hpd]
            have hdp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp_pr.pos
            have hdp_odd : Odd (d / p) := by
              rcases hpd with ⟨m, rfl⟩
              rw [Nat.mul_div_right m hp_pr.pos]
              exact (Nat.odd_mul.mp hodd).2
            have hdp_cop : Nat.Coprime p (d / p) := by
              rw [hp_pr.coprime_iff_not_dvd]
              intro hdiv
              have hp2_dvd : p * p ∣ d := by
                rcases hpd with ⟨m, rfl⟩
                rw [Nat.mul_div_right m hp_pr.pos] at hdiv
                rcases hdiv with ⟨r, rfl⟩
                exact ⟨r, by ring⟩
              exact hp_pr.not_isUnit (hsqf p hp2_dvd)
            have happrox := abs_countEvenCong_sub_main_le (c := p) (d := d / p) (M := boxK X / p)
              hdp_pos hdp_odd hdp_cop
            have hcnt_le : (countEvenCong p (d / p) (boxK X / p) : ℝ) ≤
                ((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) + (rho (d / p) : ℝ) := by
              linarith [(abs_le.mp happrox).2]
            have hcnt_nn : (0 : ℝ) ≤ (countEvenCong p (d / p) (boxK X / p) : ℝ) := Nat.cast_nonneg _
            have hmain_nn : (0 : ℝ) ≤ (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := by positivity
            have hrho_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
            rw [abs_le]; constructor <;> linarith
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hpd), add_zero]
            have hcop : Nat.Coprime (p ^ 2) d := (hp_pr.coprime_iff_not_dvd.mpr hpd).pow_left 2
            exact abs_countEvenCong_sub_main_le hd hodd hcop
    _ = (rho d : ℝ) * ((boxPrimes X).card : ℝ) +
        ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
          ring

/-- Sharp summed Type I error bound for `boxPrimeCount X` over `oddSqfModuli D`:
error is at most `D * (log D + 1) * |boxPrimes X| + D * (log D + 1)^2 + 3 * boxK X * (log D + 1)^3`. -/
theorem boxPrimeCount_typeI_error_sum_bound {X D : ℕ} (hX : 100000 ≤ X) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxPrimes X).card : ℝ) +
        (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
        3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    linarith
  have h1 : (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      ∑ d ∈ oddSqfModuli D,
        ((rho d : ℝ) * ((boxPrimes X).card : ℝ) +
          ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
            (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
              (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) := by
    apply Finset.sum_le_sum
    intro d hd
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
    exact abs_sum_boxPrimeCount_dvd_sub_main_le hX (by omega) hd.2.1 hd.2.2
  rw [Finset.sum_add_distrib] at h1
  have hterm1 : (∑ d ∈ oddSqfModuli D, (rho d : ℝ) * ((boxPrimes X).card : ℝ)) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxPrimes X).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_rho_oddSqf_le hD) (Nat.cast_nonneg _)
  -- Swap the second double sum to sum over p in boxPrimes X with p <= D
  have hswap : (∑ d ∈ oddSqfModuli D,
        ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
      ∑ p ∈ (boxPrimes X).filter (fun p => p ≤ D),
        ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    have hstep1 : (∑ d ∈ oddSqfModuli D,
          ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
            (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
              (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
        ∑ p ∈ boxPrimes X,
          ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
            (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
              (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      trans (∑ d ∈ oddSqfModuli D, ∑ p ∈ boxPrimes X,
        if p ∣ d then (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
          (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) else 0)
      · apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
    rw [hstep1]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [Finset.mem_filter] at hnot
    have hpD : ¬ p ≤ D := fun hle => hnot ⟨hp, hle⟩
    have hempty : (oddSqfModuli D).filter (fun d => p ∣ d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hpd
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
      have := Nat.le_of_dvd (by omega) hpd; omega
    rw [hempty, Finset.sum_empty]
  -- Bound the inner sum for each p in boxPrimes X with p <= D
  have hinner : ∀ p ∈ (boxPrimes X).filter (fun p => p ≤ D),
      (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
        (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
          (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
        ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    have hp_pr := (mem_boxPrimes_iff.mp hp.1).2
    have hp_pos : 0 < p := hp_pr.pos
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hDp_ge1 : 1 ≤ D / p := Nat.div_pos hp.2 hp_pos
    -- Map d |-> d / p injects (oddSqfModuli D).filter (p | .) into oddSqfModuli (D / p)
    have himg_sub : ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆
        oddSqfModuli (D / p) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
      simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) hp_pos, Nat.div_le_div_right hd.1.1.2⟩,
        ?_, ?_⟩
      · rcases hd.2 with ⟨r, rfl⟩
        rw [Nat.mul_div_right r hp_pos]
        exact (Nat.odd_mul.mp hd.1.2.1).2
      · rcases hd.2 with ⟨r, rfl⟩
        rw [Nat.mul_div_right r hp_pos]
        exact hd.1.2.2.squarefree_of_dvd (dvd_mul_left r p)
    have hinj : Set.InjOn (fun d : ℕ => d / p)
        (((oddSqfModuli D).filter (fun d => p ∣ d) : Finset ℕ) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    have hlogDp_le : Real.log ((D / p : ℕ) : ℝ) + 1 ≤ Real.log (D : ℝ) + 1 := by
      have h1' : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D p
      have h2' : Real.log ((D / p : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hDp_ge1) h1'
      linarith
    have hDp_le : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos_r]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D p)
    have hKp_le : ((boxK X / p : ℕ) : ℝ) ≤ (boxK X : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos_r]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (boxK X) p)
    -- Term A: sum rho(d/p) / (d/p) <= (log D + 1)^2
    have hsum_A : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 := by
      set F : ℕ → ℝ := fun m => (rho m : ℝ) / (m : ℝ)
      have hre : ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), F (d / p) =
          ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), F m :=
        (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      rw [show (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
            (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) =
            ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), F (d / p) from rfl, hre]
      have hsub_le : ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), F m ≤
          ∑ m ∈ oddSqfModuli (D / p), F m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun m _ _ => by dsimp only [F]; positivity)
      have hbound := sum_rho_div_oddSqf_le hDp_ge1
      have hsq_le : (Real.log ((D / p : ℕ) : ℝ) + 1) ^ 2 ≤ (Real.log (D : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by
          have : 0 ≤ Real.log ((D / p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hDp_ge1)
          linarith) hlogDp_le 2
      exact hsub_le.trans (hbound.trans hsq_le)
    -- Term B: sum rho(d/p) <= (D / p) * (log D + 1)
    have hsum_B : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) ≤
        (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) := by
      set F : ℕ → ℝ := fun m => (rho m : ℝ)
      have hre : ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), F (d / p) =
          ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), F m :=
        (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      rw [show (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) =
            ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), F (d / p) from rfl, hre]
      have hsub_le : ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), F m ≤
          ∑ m ∈ oddSqfModuli (D / p), F m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun m _ _ => by dsimp only [F]; exact Nat.cast_nonneg _)
      have hbound := sum_rho_oddSqf_le hDp_ge1
      have hmul : ((D / p : ℕ) : ℝ) * (Real.log ((D / p : ℕ) : ℝ) + 1) ≤
          ((D : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) :=
        mul_le_mul hDp_le hlogDp_le (by
          have : 0 ≤ Real.log ((D / p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hDp_ge1)
          linarith) (by positivity)
      calc ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), F m
          ≤ ∑ m ∈ oddSqfModuli (D / p), F m := hsub_le
        _ ≤ ((D / p : ℕ) : ℝ) * (Real.log ((D / p : ℕ) : ℝ) + 1) := hbound
        _ ≤ ((D : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) := hmul
        _ = (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) := by ring
    -- Term C: sum rho(d) / d <= (2 / p) * (log D + 1)^2
    have hsum_C : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho d : ℝ) / (d : ℝ)) ≤ (2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
      sum_rho_div_oddSqf_mul_prime_le hD hp_pr
    -- Combine A, B, C
    have hsplit : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
        ((boxK X / p : ℕ) : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
            (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
        (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) +
        (boxK X : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
            (rho d : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1
      · apply Finset.sum_congr rfl; intro d _; ring
      · apply Finset.sum_congr rfl; intro d _; ring
    rw [hsplit]
    have hA_bound : ((boxK X / p : ℕ) : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤
        ((boxK X : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
      mul_le_mul hKp_le hsum_A (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    have hC_bound : (boxK X : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho d : ℝ) / (d : ℝ)) ≤
        (boxK X : ℝ) * ((2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_C (Nat.cast_nonneg _)
    linarith [show ((boxK X : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 +
        (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) +
        (boxK X : ℝ) * ((2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2) =
        ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
          ((1 : ℝ) / (p : ℝ)) by ring]
  -- Sum over p in boxPrimes X with p <= D using harmonic_sum_le_log_add_one
  have hsub_p : (boxPrimes X).filter (fun p => p ≤ D) ⊆ Finset.Icc 1 D := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp_pr := (mem_boxPrimes_iff.mp hp.1).2
    exact ⟨hp_pr.one_le, hp.2⟩
  have hhar_p : (∑ p ∈ (boxPrimes X).filter (fun p => p ≤ D), (1 : ℝ) / (p : ℝ)) ≤
      Real.log (D : ℝ) + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_p (fun _ _ _ => by positivity)).trans
      (harmonic_sum_le_log_add_one hD)
  have hterm2 : (∑ d ∈ oddSqfModuli D,
        ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
          (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by
    rw [hswap]
    calc (∑ p ∈ (boxPrimes X).filter (fun p => p ≤ D),
            ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
              (((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) +
                (rho (d / p) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)))
        ≤ ∑ p ∈ (boxPrimes X).filter (fun p => p ≤ D),
            ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
              ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hinner
      _ = ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            ∑ p ∈ (boxPrimes X).filter (fun p => p ≤ D), (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
      _ ≤ ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            (Real.log (D : ℝ) + 1) := mul_le_mul_of_nonneg_left hhar_p (by positivity)
      _ = (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 := by
            ring
  linarith

end BoxPrimeTypeI

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
