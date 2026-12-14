import Mathlib

namespace GoldbachOtherUniqueWindow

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
  | empty => exact ⟨0, by simp⟩
  | @insert k s hk ih =>
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) := fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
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
    · exact (z.property.2.of_dvd (Finset.dvd_prod_of_mem m his)).trans (hy i his)

private lemma not_prime_of_proper_dvd {p n : ℕ} (hp : 1 < p) (hpn : p < n) (hd : p ∣ n) :
    ¬ Nat.Prime n := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hd with h1 | h2 <;> omega

private lemma dvd_sub_of_modEq {d a b : ℕ} (hba : b ≤ a) (h : Nat.ModEq d a b) :
    d ∣ a - b :=
  (Nat.modEq_iff_dvd' hba).mp h.symm

private lemma force_window (K t : ℕ) (ht1 : 1 ≤ t) (htK : t ≤ K) :
    ∃ M r B : ℕ, 0 < M ∧ Even M ∧ r < M ∧ Odd r ∧
      Nat.Coprime (r + M - ((2 * t ^ 2) % M)) M ∧
      ∀ n : ℕ, B < n → Nat.ModEq M n r → (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ K → i ≠ t →
          1 < n - 2 * i ^ 2 ∧ ¬ Nat.Prime (n - 2 * i ^ 2) := by
  classical
  let P := primeSeq (2 * K ^ 2 + 2)
  have hP_prime : ∀ i, (P i).Prime := primeSeq_prime _
  have hP_gt : ∀ i, 2 * K ^ 2 + 2 < P i := primeSeq_gt _
  have hP_mono : StrictMono P := primeSeq_strictMono _
  let I : Finset ℕ := (Finset.range (K + 1)).erase t
  have h0I : 0 ∈ I := by simp [I]; omega
  have hK1_not_I : K + 1 ∉ I := by simp [I]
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
  obtain ⟨r0, hr0⟩ := crt_finset S m a hcop_S
  let r : ℕ := r0 % M
  have hr_lt : r < M := Nat.mod_lt r0 hM_pos
  have hr_modEq_r0 : Nat.ModEq M r r0 := Nat.mod_modEq r0 M
  have hr_mod2 : Nat.ModEq 2 r 1 := by
    have h1 := hr0 (K + 1) (Finset.mem_insert_self (K + 1) I)
    simp only [m, a, ↓reduceIte] at h1
    exact (hr_modEq_r0.of_dvd h2_dvd_M).trans h1
  have hr_odd : Odd r := by rw [Nat.odd_iff]; exact hr_mod2
  have hr_modP : ∀ i ∈ I, Nat.ModEq (P i) r (2 * i ^ 2) := by
    intro i hi
    have hne : i ≠ K + 1 := fun h => hK1_not_I (h ▸ hi)
    have h1 := hr0 i (Finset.mem_insert_of_mem hi)
    simp only [m, a, hne, ↓reduceIte] at h1
    exact (hr_modEq_r0.of_dvd (hP_dvd_M i hi)).trans h1
  let X : ℕ := r + M - ((2 * t ^ 2) % M)
  have hmod_lt : (2 * t ^ 2) % M < M := Nat.mod_lt _ hM_pos
  have hX_add : X + (2 * t ^ 2) % M = r + M := by dsimp only [X]; omega
  have hcop_X_M : Nat.Coprime X M := by
    apply Nat.Coprime.mul_right
    · have h2m : ((2 * t ^ 2) % M) % 2 = 0 := by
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
    · apply Nat.Coprime.prod_right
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
        simpa using (hr_modP i hi).add hM0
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
          dvd_sub_of_modEq (le_of_lt hsq_lt) heq_sq.symm
        have hle := Nat.le_of_dvd (by omega) hd
        have hbound : 2 * t ^ 2 ≤ 2 * K ^ 2 := by nlinarith
        omega
      · have hsq_lt : 2 * t ^ 2 < 2 * i ^ 2 := by nlinarith
        have hd : P i ∣ 2 * i ^ 2 - 2 * t ^ 2 :=
          dvd_sub_of_modEq (le_of_lt hsq_lt) heq_sq
        have hle := Nat.le_of_dvd (by omega) hd
        have hbound : 2 * i ^ 2 ≤ 2 * K ^ 2 := by nlinarith
        omega
  let B : ℕ := 2 * K ^ 2 + P K + 1
  refine ⟨M, r, B, hM_pos, hM_even, hr_lt, hr_odd, hcop_X_M, ?_⟩
  intro n hnB hnr
  constructor
  · have hn_odd : Odd n := by rw [Nat.odd_iff]; exact (hnr.of_dvd h2_dvd_M).trans hr_mod2
    have hn_gt1 : 1 < n := by have := hP_gt K; dsimp only [B] at hnB; omega
    have hn_not_prime : ¬ Nat.Prime n := by
      have hP0_dvd : P 0 ∣ n := by
        have h1 : Nat.ModEq (P 0) n (2 * 0 ^ 2) :=
          (hnr.of_dvd (hP_dvd_M 0 h0I)).trans (hr_modP 0 h0I)
        simpa [Nat.modEq_zero_iff_dvd] using h1
      have hP0_le_PK : P 0 ≤ P K := hP_mono.monotone (Nat.zero_le K)
      exact not_prime_of_proper_dvd (hP_prime 0).one_lt (by dsimp only [B] at hnB; omega) hP0_dvd
    exact ⟨hn_odd, hn_gt1, hn_not_prime⟩
  · intro i hi1 hiK hit
    have hiI : i ∈ I := Finset.mem_erase.mpr ⟨hit, Finset.mem_range.mpr (by omega)⟩
    have hPi_le_PK : P i ≤ P K := hP_mono.monotone hiK
    have h2i2_le : 2 * i ^ 2 ≤ 2 * K ^ 2 := by nlinarith
    have hsub_gt_Pi : P i < n - 2 * i ^ 2 := by dsimp only [B] at hnB; omega
    have hmod_i : Nat.ModEq (P i) n (2 * i ^ 2) :=
      (hnr.of_dvd (hP_dvd_M i hiI)).trans (hr_modP i hiI)
    have hPi_dvd : P i ∣ n - 2 * i ^ 2 :=
      dvd_sub_of_modEq (by dsimp only [B] at hnB; omega) hmod_i
    exact ⟨by have := (hP_prime i).one_lt; omega,
      not_prime_of_proper_dvd (hP_prime i).one_lt hsub_gt_Pi hPi_dvd⟩

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

end GoldbachOtherUniqueWindow

theorem Conjectures.GoldbachOther.UniqueWindow : (by
  classical
  exact ∀ K t : ℕ, 1 ≤ t → t ≤ K →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) / Real.log X ≤
        (((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          2 * K ^ 2 + 3 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
          (Nat.Prime (n - 2 * i ^ 2) ↔ i = t))).card : ℝ)) := by
  classical
  intro K t ht1 htK
  obtain ⟨M, r, B, hM_pos, _, _, _, hcop, hFW⟩ :=
    GoldbachOtherUniqueWindow.force_window K t ht1 htK
  let a : ℕ := r + M - ((2 * t ^ 2) % M)
  have hNeZ : NeZero M := ⟨by omega⟩
  have hphi_pos : 0 < Nat.totient M := Nat.totient_pos.mpr hM_pos
  have hphi_rpos : (0 : ℝ) < (Nat.totient M : ℝ) := by exact_mod_cast hphi_pos
  let c : ℝ := 1 / (8 * (Nat.totient M : ℝ))
  have hc_pos : 0 < c := by positivity
  let D : ℕ := max B (2 * K ^ 2 + 3) + 2 * t ^ 2
  have hPNT := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := M) (a := a) hcop
  have hhalf : (1 / (2 * (Nat.totient M : ℝ))) < (Nat.totient M : ℝ)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by positivity) hphi_rpos]
    linarith
  have hev_real : ∀ᶠ x : ℝ in Filter.atTop,
      (1 / (2 * (Nat.totient M : ℝ))) ≤
        (((Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) *
          Real.log x / x :=
    (hPNT.eventually (eventually_ge_nhds hhalf))
  rw [Filter.eventually_atTop] at hev_real
  obtain ⟨R0, hR0⟩ := hev_real
  let R1 : ℕ := Nat.ceil (max R0 4)
  let N_sqrt : ℕ := 16 * Nat.totient M * (D + 1) + 2
  let X0 : ℕ := max (R1 + 2 * t ^ 2 + 4) (max (4 * t ^ 2 + 4) (N_sqrt ^ 2))
  refine ⟨c, hc_pos, X0, ?_⟩
  intro X hX
  let Y : ℕ := X - 2 * t ^ 2
  have hY_ge_R1 : R1 ≤ Y := by dsimp only [Y, X0] at *; omega
  have hY_real_ge : R0 ≤ (Y : ℝ) := by
    have h1 : R0 ≤ max R0 4 := le_max_left _ _
    have h2 : max R0 4 ≤ (R1 : ℝ) := Nat.le_ceil _
    have h3 : (R1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge_R1
    linarith
  have hY_ge4 : 4 ≤ Y := by
    have h1 : (4 : ℝ) ≤ max R0 4 := le_max_right _ _
    have h2 : max R0 4 ≤ (R1 : ℝ) := Nat.le_ceil _
    have h3 : 4 ≤ R1 := by exact_mod_cast (le_trans h1 h2)
    omega
  have hX_ge4 : 4 ≤ X := by dsimp only [X0] at hX; omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_le : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hY_pos (by exact_mod_cast (by dsimp only [Y]; omega : Y ≤ X))
  have hboundY := hR0 (Y : ℝ) hY_real_ge
  rw [Nat.floor_natCast] at hboundY
  have hcnt_Y :
      (Y : ℝ) / (2 * (Nat.totient M : ℝ) * Real.log (Y : ℝ)) ≤
        (((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) := by
    have h1 := (le_div_iff₀ hY_pos).mp hboundY
    have h2 : (1 / (2 * (Nat.totient M : ℝ))) * (Y : ℝ) / Real.log (Y : ℝ) ≤
        (((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) :=
      (div_le_iff₀ hlogY_pos).mpr (by linarith)
    have h3 : (1 / (2 * (Nat.totient M : ℝ))) * (Y : ℝ) / Real.log (Y : ℝ) =
        (Y : ℝ) / (2 * (Nat.totient M : ℝ) * Real.log (Y : ℝ)) := by ring
    rwa [h3] at h2
  have hY_half : (X : ℝ) / 2 ≤ (Y : ℝ) := by
    have h2t : 4 * t ^ 2 ≤ X := by dsimp only [X0] at hX; omega
    have hYX : X ≤ 2 * Y := by dsimp only [Y]; omega
    have hYX' : (X : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hYX
    linarith
  have hcnt_X :
      (X : ℝ) / (4 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) ≤
        (((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) := by
    have h1 : (X : ℝ) / (4 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) ≤
        (Y : ℝ) / (2 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpl : 0 < (Nat.totient M : ℝ) * Real.log (X : ℝ) := mul_pos hphi_rpos hlogX_pos
      nlinarith [hY_half, hpl]
    have h2 : (Y : ℝ) / (2 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) ≤
        (Y : ℝ) / (2 * (Nat.totient M : ℝ) * Real.log (Y : ℝ)) := by
      refine div_le_div_of_nonneg_left hY_pos.le (by positivity) ?_
      nlinarith [hlog_le, hphi_rpos]
    exact h1.trans (h2.trans hcnt_Y)
  have hD_small :
      (D : ℝ) ≤ (X : ℝ) / (8 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) := by
    have hN_le : (N_sqrt : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hsq : N_sqrt ^ 2 ≤ X := by
        have : N_sqrt ^ 2 ≤ X0 := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      have hsq' : (N_sqrt : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsq
      exact Real.le_sqrt_of_sq_le hsq'
    have hlog_sq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) :=
      GoldbachOtherUniqueWindow.log_le_two_sqrt hX_pos
    have hsq_mul : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt hX_pos.le
    have hN_ge : 16 * (Nat.totient M : ℝ) * (D : ℝ) ≤ (N_sqrt : ℝ) := by
      have : 16 * Nat.totient M * D ≤ N_sqrt := by dsimp only [N_sqrt]; nlinarith
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    have hstep1 : (D : ℝ) * (8 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) ≤
        (D : ℝ) * (8 * (Nat.totient M : ℝ) * (2 * Real.sqrt (X : ℝ))) := by
      have hnn : 0 ≤ (D : ℝ) * (8 * (Nat.totient M : ℝ)) := by positivity
      nlinarith
    have hstep2 : (D : ℝ) * (8 * (Nat.totient M : ℝ) * (2 * Real.sqrt (X : ℝ))) =
        (16 * (Nat.totient M : ℝ) * (D : ℝ)) * Real.sqrt (X : ℝ) := by ring
    have hstep3 : (16 * (Nat.totient M : ℝ) * (D : ℝ)) * Real.sqrt (X : ℝ) ≤
        Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by
      have hsqrt_nn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
      nlinarith
    linarith
  have hcard_split :
      ((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card ≤
        D + ((Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card := by
    have hsub :
        (Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a) ⊆
          Finset.Ioc 0 D ∪ (Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union] at hp ⊢
      by_cases hpd : p ≤ D
      · exact Or.inl ⟨hp.1.1, hpd⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    calc
      ((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card
        ≤ (Finset.Ioc 0 D ∪ (Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ioc 0 D).card +
            ((Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card :=
          Finset.card_union_le _ _
      _ = D + ((Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card := by
          simp
  have hcard_inj :
      ((Finset.Ioc D Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card ≤
        ((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          2 * K ^ 2 + 3 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
          (Nat.Prime (n - 2 * i ^ 2) ↔ i = t))).card := by
    refine Finset.card_le_card_of_injOn (fun p => p + 2 * t ^ 2) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨hpD, hpY⟩, hp_prime, hp_mod⟩
      have hmod_lt : (2 * t ^ 2) % M < M := Nat.mod_lt _ hM_pos
      have ha_add : a + (2 * t ^ 2) % M = r + M := by dsimp only [a]; omega
      have hn_mod : Nat.ModEq M (p + 2 * t ^ 2) r := by
        have h1 : Nat.ModEq M (p + 2 * t ^ 2) (a + 2 * t ^ 2) := hp_mod.add_right (2 * t ^ 2)
        have h2 : Nat.ModEq M (a + 2 * t ^ 2) (a + (2 * t ^ 2) % M) :=
          (Nat.mod_modEq (2 * t ^ 2) M).symm.add_left a
        have h3 : Nat.ModEq M (r + M) r := by
          simpa using (Nat.ModEq.refl r).add (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
        rw [ha_add] at h2
        exact h1.trans (h2.trans h3)
      have hnB : B < p + 2 * t ^ 2 := by
        have : B ≤ max B (2 * K ^ 2 + 3) := le_max_left _ _
        dsimp only [D] at hpD
        omega
      have hnK : 2 * K ^ 2 + 3 ≤ p + 2 * t ^ 2 := by
        have : 2 * K ^ 2 + 3 ≤ max B (2 * K ^ 2 + 3) := le_max_right _ _
        dsimp only [D] at hpD
        omega
      have hres := hFW (p + 2 * t ^ 2) hnB hn_mod
      refine ⟨⟨by omega, by dsimp only [Y] at hpY; omega⟩, hres.1, hnK, ?_⟩
      intro i hi1 hiK
      constructor
      · intro hpi
        by_contra hit
        exact (hres.2 i hi1 hiK hit).2 hpi
      · rintro rfl
        simp [hp_prime]
    · intro p1 _ p2 _ heq
      dsimp only at heq
      omega
  have hcard_total :
      (((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) - (D : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          2 * K ^ 2 + 3 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
          (Nat.Prime (n - 2 * i ^ 2) ↔ i = t))).card : ℝ) := by
    have hnat : ((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card ≤
        D + ((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          2 * K ^ 2 + 3 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
          (Nat.Prime (n - 2 * i ^ 2) ↔ i = t))).card :=
      hcard_split.trans (Nat.add_le_add_left hcard_inj D)
    have hreal : (((Finset.Ioc 0 Y).filter (fun p => p.Prime ∧ Nat.ModEq M p a)).card : ℝ) ≤
        (D : ℝ) + (((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
          2 * K ^ 2 + 3 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ K →
          (Nat.Prime (n - 2 * i ^ 2) ↔ i = t))).card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hc_eq : c * (X : ℝ) / Real.log (X : ℝ) =
      (X : ℝ) / (4 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) -
      (X : ℝ) / (8 * (Nat.totient M : ℝ) * Real.log (X : ℝ)) := by
    dsimp only [c]
    ring
  linarith
