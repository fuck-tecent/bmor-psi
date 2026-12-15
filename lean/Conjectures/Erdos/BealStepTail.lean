import Mathlib

private def fastPow2 (e : ℕ) : ℕ :=
  65536 ^ (e / 16) * 2 ^ (e - 16 * (e / 16))

private theorem fastPow2_eq (e : ℕ) : fastPow2 e = 2 ^ e := by
  unfold fastPow2
  have h16 : (65536 : ℕ) = 2 ^ 16 := by decide
  rw [h16, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

private def bealN (k j : ℕ) : ℕ := 6 * (25 * (j + 1)) ^ k
private def bealD (k : ℕ) : ℕ := 5 * Nat.factorial k * 288 ^ k

private def bealCheck (k lo hi : ℕ) (isRight : Bool) : Bool :=
  if isRight then
    decide ((bealN k hi) ^ 12 ≤ (bealD k) ^ 12 * fastPow2 lo)
  else
    decide (hi ≤ 959) && decide ((bealN k hi) ^ 8 ≤ fastPow2 (959 - hi) * (bealD k) ^ 8)

private theorem bealN_mono {k j1 j2 : ℕ} (h : j1 ≤ j2) : bealN k j1 ≤ bealN k j2 := by
  unfold bealN
  exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 25 (Nat.add_le_add_right h 1)) k)

private theorem beal_of_check {k j lo hi : ℕ} {isRight : Bool}
    (hlo : lo ≤ j) (hhi : j ≤ hi) (hc : bealCheck k lo hi isRight = true) :
    2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ 960 * (bealD k) ^ 8 ∨
      (bealN k j) ^ 12 ≤ (bealD k) ^ 12 * 2 ^ j := by
  cases isRight with
  | false =>
    left
    simp only [bealCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hhi959, hmain⟩
    rw [fastPow2_eq] at hmain
    have h1 : 2 ^ (j + 1) ≤ 2 ^ (hi + 1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hhi 1)
    have h2 : (bealN k j) ^ 8 ≤ (bealN k hi) ^ 8 := Nat.pow_le_pow_left (bealN_mono hhi) 8
    have h3 : 2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ (hi + 1) * (bealN k hi) ^ 8 := Nat.mul_le_mul h1 h2
    have h4 : 2 ^ (hi + 1) * (bealN k hi) ^ 8 ≤ 2 ^ (hi + 1) * (2 ^ (959 - hi) * (bealD k) ^ 8) :=
      Nat.mul_le_mul_left _ hmain
    have h5 : 2 ^ (hi + 1) * 2 ^ (959 - hi) = 2 ^ 960 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [← Nat.mul_assoc, h5] at h4
    exact Nat.le_trans h3 h4
  | true =>
    right
    simp only [bealCheck, ↓reduceIte, decide_eq_true_eq] at hc
    rw [fastPow2_eq] at hc
    have h1 : (bealN k j) ^ 12 ≤ (bealN k hi) ^ 12 := Nat.pow_le_pow_left (bealN_mono hhi) 12
    have h2 : (bealD k) ^ 12 * 2 ^ lo ≤ (bealD k) ^ 12 * 2 ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlo)
    exact Nat.le_trans h1 (Nat.le_trans hc h2)

private def coverCheck (k : ℕ) : ℕ → List (ℕ × Bool) → Bool
  | cur, [] => decide (960 ≤ cur)
  | cur, (hi, isRight) :: rest =>
    decide (cur ≤ hi) && bealCheck k cur hi isRight && coverCheck k (hi + 1) rest

private theorem beal_of_cover {k j cur : ℕ} {L : List (ℕ × Bool)}
    (hlo : cur ≤ j) (hhi : j ≤ 959) (hc : coverCheck k cur L = true) :
    2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ 960 * (bealD k) ^ 8 ∨
      (bealN k j) ^ 12 ≤ (bealD k) ^ 12 * 2 ^ j := by
  induction L generalizing cur with
  | nil =>
    simp only [coverCheck, decide_eq_true_eq] at hc
    omega
  | cons hd tl ih =>
    rcases hd with ⟨hi, isRight⟩
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨_, hchk⟩, hrest⟩
    by_cases hj : j ≤ hi
    · exact beal_of_check hlo hj hchk
    · exact ih (by omega) hrest

private def bealTable : List (List (ℕ × Bool)) := [
  [(956, false), (959, true)],
  [(906, false), (959, true)],
  [(865, false), (959, true)],
  [(829, false), (959, true)],
  [(797, false), (959, true)],
  [(769, false), (959, true)],
  [(744, false), (959, true)],
  [(720, false), (959, true)],
  [(699, false), (959, true)],
  [(680, false), (959, true)],
  [(663, false), (959, true)],
  [(647, false), (959, true)],
  [(632, false), (959, true)],
  [(619, false), (959, true)],
  [(606, false), (840, true), (959, true)],
  [(595, false), (724, true), (959, true)],
  [(585, false), (641, true), (785, true), (959, true)],
  [(575, false), (578, true), (583, true), (593, true), (614, true), (660, true), (771, true), (959, true)],
  [(614, true), (618, true), (626, true), (643, true), (679, true), (762, true), (959, true)],
  [(673, true), (701, true), (763, true), (922, true), (959, true)],
  [(733, true), (788, true), (924, true), (959, true)],
  [(794, true), (881, true), (959, true)],
  [(855, true), (959, true)],
  [(916, true), (959, true)],
  [(959, true)],
  [(959, true)]
]

private def allCheckAux : ℕ → List (List (ℕ × Bool)) → Bool
  | _, [] => true
  | k, L :: rest => coverCheck k (48 * k - 251) L && allCheckAux (k + 1) rest

private theorem allCheckAux_get {k0 : ℕ} {T : List (List (ℕ × Bool))}
    (h : allCheckAux k0 T = true) {i : ℕ} (hi : i < T.length) :
    coverCheck (k0 + i) (48 * (k0 + i) - 251) (T[i]) = true := by
  induction T generalizing k0 i with
  | nil => cases hi
  | cons hd tl ih =>
    simp only [allCheckAux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hlt : i < tl.length := Nat.lt_of_succ_lt_succ hi
      have := ih h.2 hlt
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem bealTable_ok : allCheckAux 0 bealTable = true := by decide

private theorem bealBakerDyadic : ((∀ k j : ℕ, k ≤ 25 → 48*k ≤ j+251 → j ≤ 959 → let N := 6*(25*(j+1))^k; let D := 5*Nat.factorial k*288^k; 2^(j+1)*N^8 ≤ 2^960*D^8 ∨ N^12 ≤ D^12*2^j)) := by
  intro k j hk hkj hj
  have hlen : k < bealTable.length := by
    have : bealTable.length = 26 := rfl
    omega
  have hcov := allCheckAux_get bealTable_ok hlen
  simp only [Nat.zero_add] at hcov
  exact beal_of_cover (by omega) hj hcov

private theorem pow_card_primeFactors_mul_prod_le (M R : ℕ) (hR : 0 < R) :
    M ^ R.primeFactors.card * (∏ p ∈ (Finset.range M).filter Nat.Prime, p) ≤
      R * M ^ ((Finset.range M).filter Nat.Prime).card := by
  set S : Finset ℕ := (Finset.range M).filter Nat.Prime
  set P : Finset ℕ := R.primeFactors
  set A : Finset ℕ := P ∩ S
  set B : Finset ℕ := P \ S
  have hP_eq : A ∪ B = P := by
    ext x
    by_cases hx : x ∈ S <;> simp [A, B, hx]
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun _ hxA hxB => (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxA).2
  have hS_eq : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hAS : Disjoint A (S \ A) := Finset.disjoint_sdiff
  have hP_card : P.card = A.card + B.card := by
    rw [← hP_eq, Finset.card_union_of_disjoint hAB]
  have hS_card : S.card = A.card + (S \ A).card := by
    conv_lhs => rw [← hS_eq]
    exact Finset.card_union_of_disjoint hAS
  have hP_prod : ∏ p ∈ P, p = (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
    rw [← hP_eq, Finset.prod_union hAB]
  have hS_prod : ∏ p ∈ S, p = (∏ p ∈ A, p) * (∏ p ∈ S \ A, p) := by
    conv_lhs => rw [← hS_eq]
    exact Finset.prod_union hAS
  have hB_le : M ^ B.card ≤ ∏ p ∈ B, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    by_contra hlt
    exact hpS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
  have hSA_le : ∏ p ∈ S \ A, p ≤ M ^ (S \ A).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    exact Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hpS).1)
  have hprod_le_R : ∏ p ∈ P, p ≤ R :=
    Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
  calc
    M ^ P.card * (∏ p ∈ S, p)
      = M ^ (A.card + B.card) * ((∏ p ∈ A, p) * (∏ p ∈ S \ A, p)) := by
        rw [hP_card, hS_prod]
    _ = ((∏ p ∈ A, p) * M ^ B.card) * (M ^ A.card * (∏ p ∈ S \ A, p)) := by
        rw [Nat.pow_add]; ring
    _ ≤ ((∏ p ∈ A, p) * (∏ p ∈ B, p)) * (M ^ A.card * M ^ (S \ A).card) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hB_le) (Nat.mul_le_mul_left _ hSA_le)
    _ = (∏ p ∈ P, p) * M ^ S.card := by
        rw [hP_prod, ← Nat.pow_add, ← hS_card]
    _ ≤ R * M ^ S.card := Nat.mul_le_mul_right _ hprod_le_R

private theorem card_primes_lt_64 : ((Finset.range 64).filter Nat.Prime).card = 18 := by decide
private theorem prod_primes_lt_64 : (∏ p ∈ (Finset.range 64).filter Nat.Prime, p) = 117288381359406970983270 := by decide
private theorem card_primes_lt_81 : ((Finset.range 81).filter Nat.Prime).card = 22 := by decide
private theorem prod_primes_lt_81 : (∏ p ∈ (Finset.range 81).filter Nat.Prime, p) = 3217644767340672907899084554130 := by decide

private theorem cert_large_R :
    6 ^ 12 * (81 ^ 22) ^ 3 ≤ 5 ^ 12 * 3217644767340672907899084554130 ^ 3 * fastPow2 120 := by decide

private theorem cert_small_R :
    (64 ^ 18) ^ 8 ≤ fastPow2 251 * 117288381359406970983270 ^ 8 := by decide

private theorem log_two_le_25_div_36 : Real.log 2 ≤ 25 / 36 := by
  linarith [Real.log_two_lt_d9]

private theorem bealBakerRatio : ((let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ H R : ℕ, 0 < R → 2^120 ≤ H → (H : ℝ) < B R → H^3 < R^5)) := by
  intro B H R hR hH hlt
  set k : ℕ := R.primeFactors.card
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR_ge1
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := lt_of_lt_of_le (by positivity) hH
    exact Nat.cast_pos.mpr this
  suffices h12 : H ^ 12 < R ^ 20 by
    by_contra hge
    have hge' : R ^ 5 ≤ H ^ 3 := Nat.le_of_not_lt hge
    have hpow : (R ^ 5) ^ 4 ≤ (H ^ 3) ^ 4 := Nat.pow_le_pow_left hge' 4
    have hpow' : R ^ 20 ≤ H ^ 12 := by
      simpa only [← Nat.pow_mul] using hpow
    exact Nat.not_le_of_gt h12 hpow'
  by_cases hRbig : 2 ^ 120 ≤ R
  · have hexp : ((Real.log (R : ℝ) / 3) ^ k) / (Nat.factorial k : ℝ) ≤ Real.exp (Real.log (R : ℝ) / 3) :=
      Real.pow_div_factorial_le_exp (Real.log (R : ℝ) / 3) (by linarith) k
    have h3 : ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 ≤ (27 : ℝ) ^ k * (R : ℝ) := by
      have hnonneg : 0 ≤ (Real.log (R : ℝ) / 3) ^ k / (Nat.factorial k : ℝ) := by positivity
      have hpow3 := pow_le_pow_left₀ hnonneg hexp 3
      rw [← Real.exp_nat_mul] at hpow3
      have hmul3 : (3 : ℕ) * (Real.log (R : ℝ) / 3) = Real.log (R : ℝ) := by push_cast; ring
      rw [hmul3, Real.exp_log hR_pos] at hpow3
      have hrewrite : ((Real.log (R : ℝ) / 3) ^ k / (Nat.factorial k : ℝ)) ^ 3 =
          ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 / (27 : ℝ) ^ k := by
        rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
        have h27 : (27 : ℝ) ^ k = (3 : ℝ) ^ (k * 3) := by
          rw [mul_comm, pow_mul]; norm_num
        rw [h27]
        ring
      rw [hrewrite, div_le_iff₀ (by positivity)] at hpow3
      linarith
    have h12_log : ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 12 ≤
        ((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 4 := by
      have hnonneg : 0 ≤ ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 := by positivity
      have hpow4 := pow_le_pow_left₀ hnonneg h3 4
      rw [← pow_mul] at hpow4
      have h81 : ((27 : ℝ) ^ k * (R : ℝ)) ^ 4 = ((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have : (27 : ℝ) ^ (k * 4) = (81 : ℝ) ^ (k * 3) := by
          have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
          have h81 : (81 : ℝ) = 3 ^ 4 := by norm_num
          rw [h27, h81, ← pow_mul, ← pow_mul]
          congr 1; ring
        rw [this]
      simpa [h81] using hpow4
    have hB12 : (B R) ^ 12 ≤ (6 / 5 : ℝ) ^ 12 * ((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 16 := by
      have hBeq : B R = (6 / 5 : ℝ) * (R : ℝ) * ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
        dsimp [B]; ring
      rw [hBeq, mul_pow, mul_pow]
      have hmul := mul_le_mul_of_nonneg_left h12_log (by positivity : (0 : ℝ) ≤ (6 / 5 : ℝ) ^ 12 * (R : ℝ) ^ 12)
      linarith [show (6 / 5 : ℝ) ^ 12 * (R : ℝ) ^ 12 * (((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 4) =
          (6 / 5 : ℝ) ^ 12 * ((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 16 by ring]
    have h81_nat : 81 ^ k * 3217644767340672907899084554130 ≤ R * 81 ^ 22 := by
      have := pow_card_primeFactors_mul_prod_le 81 R hR
      rwa [prod_primes_lt_81, card_primes_lt_81] at this
    have h81_real : (81 : ℝ) ^ k * (3217644767340672907899084554130 : ℝ) ≤ (R : ℝ) * (81 : ℝ) ^ 22 := by
      exact_mod_cast h81_nat
    have h81_cube : ((81 : ℝ) ^ k) ^ 3 * (3217644767340672907899084554130 : ℝ) ^ 3 ≤ (R : ℝ) ^ 3 * ((81 : ℝ) ^ 22) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) h81_real 3
      simpa [mul_pow] using this
    have hH12_real : (H : ℝ) ^ 12 < (B R) ^ 12 := pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hposP : (0 : ℝ) < (5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3 := by positivity
    have hstep1 : (H : ℝ) ^ 12 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) <
        (6 : ℝ) ^ 12 * ((81 : ℝ) ^ 22) ^ 3 * (R : ℝ) ^ 19 := by
      have hlt2 : (H : ℝ) ^ 12 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) <
          (B R) ^ 12 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) :=
        mul_lt_mul_of_pos_right hH12_real hposP
      have hle2 : (B R) ^ 12 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) ≤
          (6 : ℝ) ^ 12 * (((81 : ℝ) ^ k) ^ 3 * (3217644767340672907899084554130 : ℝ) ^ 3) * (R : ℝ) ^ 16 := by
        have hm := mul_le_mul_of_nonneg_right hB12 (le_of_lt hposP)
        have h65 : (6 / 5 : ℝ) ^ 12 * ((81 : ℝ) ^ k) ^ 3 * (R : ℝ) ^ 16 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) =
            (6 : ℝ) ^ 12 * (((81 : ℝ) ^ k) ^ 3 * (3217644767340672907899084554130 : ℝ) ^ 3) * (R : ℝ) ^ 16 := by
          rw [div_pow]; field_simp
        linarith
      have hle3 : (6 : ℝ) ^ 12 * (((81 : ℝ) ^ k) ^ 3 * (3217644767340672907899084554130 : ℝ) ^ 3) * (R : ℝ) ^ 16 ≤
          (6 : ℝ) ^ 12 * ((R : ℝ) ^ 3 * ((81 : ℝ) ^ 22) ^ 3) * (R : ℝ) ^ 16 := by
        have hm := mul_le_mul_of_nonneg_left h81_cube (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ 12)
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      have heq3 : (6 : ℝ) ^ 12 * ((R : ℝ) ^ 3 * ((81 : ℝ) ^ 22) ^ 3) * (R : ℝ) ^ 16 =
          (6 : ℝ) ^ 12 * ((81 : ℝ) ^ 22) ^ 3 * (R : ℝ) ^ 19 := by ring
      exact lt_of_lt_of_le hlt2 (le_trans hle2 (heq3 ▸ hle3))
    have hcert_nat : 6 ^ 12 * (81 ^ 22) ^ 3 ≤ 5 ^ 12 * 3217644767340672907899084554130 ^ 3 * 2 ^ 120 := by
      have := cert_large_R
      rwa [fastPow2_eq] at this
    have hcert_real : (6 : ℝ) ^ 12 * ((81 : ℝ) ^ 22) ^ 3 ≤
        ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) * (R : ℝ) := by
      have h1 : (6 : ℝ) ^ 12 * ((81 : ℝ) ^ 22) ^ 3 ≤
          ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) * ((2 : ℝ) ^ 120) := by exact_mod_cast hcert_nat
      have h2 : (2 : ℝ) ^ 120 ≤ (R : ℝ) := by exact_mod_cast hRbig
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hposP))
    have hstep2 : (6 : ℝ) ^ 12 * ((81 : ℝ) ^ 22) ^ 3 * (R : ℝ) ^ 19 ≤
        (R : ℝ) ^ 20 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) := by
      have hm := mul_le_mul_of_nonneg_right hcert_real (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 19)
      have heq : ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) * (R : ℝ) * (R : ℝ) ^ 19 =
          (R : ℝ) ^ 20 * ((5 : ℝ) ^ 12 * (3217644767340672907899084554130 : ℝ) ^ 3) := by ring
      exact heq ▸ hm
    have hfinal_real : (H : ℝ) ^ 12 < (R : ℝ) ^ 20 :=
      lt_of_mul_lt_mul_right (lt_of_lt_of_le hstep1 hstep2) (le_of_lt hposP)
    exact_mod_cast hfinal_real
  · have hRlt : R < 2 ^ 120 := Nat.lt_of_not_ge hRbig
    have hR8_pos : R ^ 8 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hR)
    have hR8_lt : R ^ 8 < 2 ^ 960 := by
      have := Nat.pow_lt_pow_left hRlt (by decide : 8 ≠ 0)
      rwa [← Nat.pow_mul] at this
    set j : ℕ := Nat.log 2 (R ^ 8)
    have hj_lo : 2 ^ j ≤ R ^ 8 := Nat.pow_log_le_self 2 hR8_pos
    have hj_hi : R ^ 8 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (R ^ 8)
    have hj_le : j ≤ 959 := by
      by_contra hgt
      have hgt' : 960 ≤ j := by omega
      have h1 : 2 ^ 960 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt'
      omega
    have h64_nat : 64 ^ k * 117288381359406970983270 ≤ R * 64 ^ 18 := by
      have := pow_card_primeFactors_mul_prod_le 64 R hR
      rwa [prod_primes_lt_64, card_primes_lt_64] at this
    have h64_pow8 : (64 ^ k) ^ 8 * 117288381359406970983270 ^ 8 ≤ R ^ 8 * (64 ^ 18) ^ 8 := by
      have := Nat.pow_le_pow_left h64_nat 8
      simpa [Nat.mul_pow] using this
    have hcert64 : (64 ^ 18) ^ 8 ≤ 2 ^ 251 * 117288381359406970983270 ^ 8 := by
      have := cert_small_R
      rwa [fastPow2_eq] at this
    have h48k_lt : 2 ^ (48 * k) < 2 ^ (j + 252) := by
      have h1 : 2 ^ (48 * k) = (64 ^ k) ^ 8 := by
        have h64 : (64 : ℕ) = 2 ^ 6 := by decide
        rw [h64, ← Nat.pow_mul, ← Nat.pow_mul]
        congr 1; ring
      have h2 : 2 ^ (48 * k) * 117288381359406970983270 ^ 8 < 2 ^ (j + 252) * 117288381359406970983270 ^ 8 := by
        calc
          2 ^ (48 * k) * 117288381359406970983270 ^ 8
            = (64 ^ k) ^ 8 * 117288381359406970983270 ^ 8 := by rw [h1]
          _ ≤ R ^ 8 * (64 ^ 18) ^ 8 := h64_pow8
          _ ≤ R ^ 8 * (2 ^ 251 * 117288381359406970983270 ^ 8) := Nat.mul_le_mul_left _ hcert64
          _ < 2 ^ (j + 1) * (2 ^ 251 * 117288381359406970983270 ^ 8) :=
              Nat.mul_lt_mul_of_pos_right hj_hi (by positivity)
          _ = 2 ^ (j + 252) * 117288381359406970983270 ^ 8 := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]
      exact Nat.lt_of_mul_lt_mul_right h2
    have h48k : 48 * k ≤ j + 251 := by
      have hlt_exp : 48 * k < j + 252 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h48k_lt
      omega
    have hk_le : k ≤ 25 := by omega
    have hlogR_le : Real.log (R : ℝ) ≤ (25 * ((j + 1 : ℕ) : ℝ)) / 288 := by
      have hR8_real : ((R : ℝ) ^ 8) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hj_hi
      have hlog_lt : Real.log ((R : ℝ) ^ 8) < Real.log ((2 : ℝ) ^ (j + 1)) :=
        Real.log_lt_log (by positivity) hR8_real
      rw [Real.log_pow, Real.log_pow] at hlog_lt
      have hlog2 := log_two_le_25_div_36
      have hj1_nonneg : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
      have hprod : ((j + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((j + 1 : ℕ) : ℝ) * (25 / 36) :=
        mul_le_mul_of_nonneg_left hlog2 hj1_nonneg
      have h8 : (8 : ℝ) * Real.log (R : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (25 / 36) :=
        le_trans (le_of_lt (by simpa using hlog_lt)) hprod
      linarith
    set N : ℕ := 6 * (25 * (j + 1)) ^ k
    set D : ℕ := 5 * Nat.factorial k * 288 ^ k
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hHD_lt_RN : (H : ℝ) * (D : ℝ) < (R : ℝ) * (N : ℝ) := by
      have hlog_pow : (Real.log (R : ℝ)) ^ k ≤ ((25 * ((j + 1 : ℕ) : ℝ)) / 288) ^ k :=
        pow_le_pow_left₀ hlogR_nonneg hlogR_le k
      have hB_le : B R ≤ (R : ℝ) * (N : ℝ) / (D : ℝ) := by
        have hBeq : B R = (6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ) := rfl
        rw [hBeq]
        have h1 : (6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
            (6 / 5 : ℝ) * (R : ℝ) * ((25 * ((j + 1 : ℕ) : ℝ)) / 288) ^ k / (Nat.factorial k : ℝ) := by
          gcongr
        have h2 : (6 / 5 : ℝ) * (R : ℝ) * ((25 * ((j + 1 : ℕ) : ℝ)) / 288) ^ k / (Nat.factorial k : ℝ) =
            (R : ℝ) * (N : ℝ) / (D : ℝ) := by
          simp only [N, D]
          push_cast
          rw [div_pow]
          field_simp
        linarith
      have hlt_frac : (H : ℝ) < (R : ℝ) * (N : ℝ) / (D : ℝ) := lt_of_lt_of_le hlt hB_le
      exact (lt_div_iff₀ hD_pos).mp hlt_frac
    rcases bealBakerDyadic k j hk_le h48k hj_le with hL | hR_cert
    · exfalso
      have hHD8 : ((H : ℝ) * (D : ℝ)) ^ 8 < ((R : ℝ) * (N : ℝ)) ^ 8 :=
        pow_lt_pow_left₀ hHD_lt_RN (by positivity) (by decide)
      have hRN8_le : (R : ℝ) ^ 8 * (N : ℝ) ^ 8 ≤ (2 : ℝ) ^ 960 * (D : ℝ) ^ 8 := by
        have h1 : (R : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast le_of_lt hj_hi
        have h2 : (2 : ℝ) ^ (j + 1) * (N : ℝ) ^ 8 ≤ (2 : ℝ) ^ 960 * (D : ℝ) ^ 8 := by exact_mod_cast hL
        have h3 : (R : ℝ) ^ 8 * (N : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 1) * (N : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        exact le_trans h3 h2
      have hH_ge : (2 : ℝ) ^ 960 * (D : ℝ) ^ 8 ≤ ((H : ℝ) * (D : ℝ)) ^ 8 := by
        have h1 : (2 : ℝ) ^ 120 ≤ (H : ℝ) := by exact_mod_cast hH
        have h2 : ((2 : ℝ) ^ 120) ^ 8 ≤ (H : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
        rw [← pow_mul] at h2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [mul_pow] at hHD8
      exact not_lt_of_ge (le_trans hRN8_le hH_ge) (by simpa [mul_pow] using hHD8)
    · have hHD12 : ((H : ℝ) * (D : ℝ)) ^ 12 < ((R : ℝ) * (N : ℝ)) ^ 12 :=
        pow_lt_pow_left₀ hHD_lt_RN (by positivity) (by decide)
      have hRN12_le : (R : ℝ) ^ 12 * (N : ℝ) ^ 12 ≤ (R : ℝ) ^ 20 * (D : ℝ) ^ 12 := by
        have h1 : (N : ℝ) ^ 12 ≤ (D : ℝ) ^ 12 * (2 : ℝ) ^ j := by exact_mod_cast hR_cert
        have h2 : (2 : ℝ) ^ j ≤ (R : ℝ) ^ 8 := by exact_mod_cast hj_lo
        have h3 : (N : ℝ) ^ 12 ≤ (D : ℝ) ^ 12 * (R : ℝ) ^ 8 :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (R : ℝ) ^ 12)
        have heq : (R : ℝ) ^ 12 * ((D : ℝ) ^ 12 * (R : ℝ) ^ 8) = (R : ℝ) ^ 20 * (D : ℝ) ^ 12 := by ring
        exact heq ▸ h4
      rw [mul_pow, mul_pow] at hHD12
      have hH12_real : (H : ℝ) ^ 12 < (R : ℝ) ^ 20 :=
        lt_of_mul_lt_mul_right (lt_of_lt_of_le hHD12 hRN12_le) (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ 12)
      exact_mod_cast hH12_real

private theorem bealStepLarge : ((let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → Nat.gcd (Nat.gcd x y) z = 1 → 2^120 ≤ z^c → (z : ℝ)^c < B (∏ p ∈ (x*y*z).primeFactors, p) → 3*(a*b*c) < 5*(b*c+a*c+a*b))) := by
  intro B x y z a b c hx hy hz ha hb hc heq _ hbig hlt
  set H : ℕ := z ^ c
  set R : ℕ := ∏ p ∈ (x * y * z).primeFactors, p
  have hxyz_pos : 0 < x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  have hR_pos : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR_le : R ≤ x * y * z := Nat.le_of_dvd hxyz_pos (Nat.prod_primeFactors_dvd (x * y * z))
  have hH_lt : (H : ℝ) < B R := by
    have : ((z ^ c : ℕ) : ℝ) = (z : ℝ) ^ c := by push_cast; rfl
    rwa [this]
  have hH3_lt_R5 : H ^ 3 < R ^ 5 := bealBakerRatio H R hR_pos hbig hH_lt
  have hxH : x ^ a ≤ H := by omega
  have hyH : y ^ b ≤ H := by omega
  have hzH : z ^ c ≤ H := le_rfl
  have h1 : (x ^ a) ^ (b * c) ≤ H ^ (b * c) := Nat.pow_le_pow_left hxH (b * c)
  have h2 : (y ^ b) ^ (a * c) ≤ H ^ (a * c) := Nat.pow_le_pow_left hyH (a * c)
  have h3 : (z ^ c) ^ (a * b) ≤ H ^ (a * b) := Nat.pow_le_pow_left hzH (a * b)
  have hmul : (x * y * z) ^ (a * b * c) ≤ H ^ (b * c + a * c + a * b) := by
    have hlhs : (x * y * z) ^ (a * b * c) = (x ^ a) ^ (b * c) * (y ^ b) ^ (a * c) * (z ^ c) ^ (a * b) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hrhs : H ^ (b * c) * H ^ (a * c) * H ^ (a * b) = H ^ (b * c + a * c + a * b) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hlhs, ← hrhs]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hR_pow : R ^ (a * b * c) ≤ H ^ (b * c + a * c + a * b) :=
    Nat.le_trans (Nat.pow_le_pow_left hR_le (a * b * c)) hmul
  have habc : 0 < a * b * c := by positivity
  have hH_gt1 : 1 < H := by
    have : 1 < 2 ^ 120 := by decide
    omega
  have h1' : (H ^ 3) ^ (a * b * c) < (R ^ 5) ^ (a * b * c) :=
    Nat.pow_lt_pow_left hH3_lt_R5 (Nat.ne_of_gt habc)
  have h2' : (R ^ (a * b * c)) ^ 5 ≤ (H ^ (b * c + a * c + a * b)) ^ 5 :=
    Nat.pow_le_pow_left hR_pow 5
  have hR_eq : (R ^ 5) ^ (a * b * c) = (R ^ (a * b * c)) ^ 5 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have hH_lt_pow : H ^ (3 * (a * b * c)) < H ^ (5 * (b * c + a * c + a * b)) := by
    rw [Nat.pow_mul]
    calc
      (H ^ 3) ^ (a * b * c) < (R ^ 5) ^ (a * b * c) := h1'
      _ = (R ^ (a * b * c)) ^ 5 := hR_eq
      _ ≤ (H ^ (b * c + a * c + a * b)) ^ 5 := h2'
      _ = H ^ (5 * (b * c + a * c + a * b)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  exact (Nat.pow_lt_pow_iff_right hH_gt1).mp hH_lt_pow


private theorem bealStepBands : ((∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → (3*(a*b*c) < 5*(b*c+a*c+a*b) ↔ (a=3 ∧ (b=3 ∨ (b=4 ∧ c≤59) ∨ (b=5 ∧ c≤14) ∨ (b=6 ∧ c≤9) ∨ (b=7 ∧ c≤8))) ∨ (a=4 ∧ ((b=4 ∧ c≤9) ∨ (b=5 ∧ c≤6)))))) := by
  intro a b c ha hab hbc
  constructor
  · intro hlt
    have ha4 : a ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ a := by omega
      have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
      have h2 : a * b ≤ b * c := Nat.mul_le_mul hab hbc
      have h3 : 5 * (b * c) ≤ a * (b * c) := Nat.mul_le_mul_right (b * c) h5
      have h4 : a * b * c = a * (b * c) := Nat.mul_assoc a b c
      omega
    have hcase : a = 3 ∨ a = 4 := by omega
    rcases hcase with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hb7 : b ≤ 7 := by
        by_contra hgt
        have h8 : 8 ≤ b := by omega
        have h1 : 8 * c ≤ b * c := Nat.mul_le_mul_right c h8
        have h2 : b ≤ c := hbc
        nlinarith
      have hbcases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
      rcases hbcases with rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; exact ⟨rfl, by omega⟩
      · right; right; left; exact ⟨rfl, by omega⟩
      · right; right; right; left; exact ⟨rfl, by omega⟩
      · right; right; right; right; exact ⟨rfl, by omega⟩
    · right; refine ⟨rfl, ?_⟩
      have hb5 : b ≤ 5 := by
        by_contra hgt
        have h6 : 6 ≤ b := by omega
        have h1 : 6 * c ≤ b * c := Nat.mul_le_mul_right c h6
        have h2 : b ≤ c := hbc
        nlinarith
      have hbcases : b = 4 ∨ b = 5 := by omega
      rcases hbcases with rfl | rfl
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨rfl, by omega⟩
  · intro h
    rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rcases hb with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> nlinarith
    · rcases hb with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> nlinarith

private theorem tail_from_ordered {p q r : ℕ} (hp3 : 3 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hineq : 3 * (p * q * r) < 5 * (q * r + p * r + p * q)) (hr15 : 15 ≤ r) :
    ∃ n : ℕ, 15 ≤ n ∧ (({p, q, r} : Multiset ℕ) = {3, 3, n} ∨ ({p, q, r} : Multiset ℕ) = {3, 4, n} ∧ n ≤ 59) := by
  have hcl := (bealStepBands p q r hp3 hpq hqr).mp hineq
  rcases hcl with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · rcases hb with rfl | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact ⟨r, hr15, Or.inl rfl⟩
    · exact ⟨r, hr15, Or.inr ⟨rfl, hc⟩⟩
    · omega
    · omega
    · omega
  · rcases hb with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> omega

theorem Conjectures.Erdos.BealStepTail : ((let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → Nat.gcd (Nat.gcd x y) z = 1 → 2^120 ≤ z^c → (z : ℝ)^c < B (∏ p ∈ (x*y*z).primeFactors, p) → 15 ≤ max a (max b c) → ∃ n : ℕ, 15 ≤ n ∧ (({a,b,c} : Multiset ℕ) = {3,3,n} ∨ ({a,b,c} : Multiset ℕ) = {3,4,n} ∧ n ≤ 59))) := by
  intro B x y z a b c hx hy hz ha hb hc heq hgcd hbig hlt hmax
  have hineq : 3 * (a * b * c) < 5 * (b * c + a * c + a * b) :=
    bealStepLarge x y z a b c hx hy hz ha hb hc heq hgcd hbig hlt
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact tail_from_ordered ha hab hbc hineq (by omega)
    · by_cases hac : a ≤ c
      · have hm : ({a, b, c} : Multiset ℕ) = {a, c, b} := by
          change a ::ₘ b ::ₘ c ::ₘ 0 = a ::ₘ c ::ₘ b ::ₘ 0
          rw [Multiset.cons_swap b c]
        rw [hm]
        exact tail_from_ordered ha hac (by omega) (by nlinarith) (by omega)
      · have hm : ({a, b, c} : Multiset ℕ) = {c, a, b} := by
          change a ::ₘ b ::ₘ c ::ₘ 0 = c ::ₘ a ::ₘ b ::ₘ 0
          rw [Multiset.cons_swap b c, Multiset.cons_swap a c]
        rw [hm]
        exact tail_from_ordered hc (by omega) hab (by nlinarith) (by omega)
  · by_cases hac : a ≤ c
    · have hm : ({a, b, c} : Multiset ℕ) = {b, a, c} := by
        change a ::ₘ b ::ₘ c ::ₘ 0 = b ::ₘ a ::ₘ c ::ₘ 0
        rw [Multiset.cons_swap a b]
      rw [hm]
      exact tail_from_ordered hb (by omega) hac (by nlinarith) (by omega)
    · by_cases hbc : b ≤ c
      · have hm : ({a, b, c} : Multiset ℕ) = {b, c, a} := by
          change a ::ₘ b ::ₘ c ::ₘ 0 = b ::ₘ c ::ₘ a ::ₘ 0
          rw [Multiset.cons_swap a b, Multiset.cons_swap a c]
        rw [hm]
        exact tail_from_ordered hb hbc (by omega) (by nlinarith) (by omega)
      · have hm : ({a, b, c} : Multiset ℕ) = {c, b, a} := by
          change a ::ₘ b ::ₘ c ::ₘ 0 = c ::ₘ b ::ₘ a ::ₘ 0
          rw [Multiset.cons_swap a b, Multiset.cons_swap a c, Multiset.cons_swap b c]
        rw [hm]
        exact tail_from_ordered hc (by omega) (by omega) (by nlinarith) (by omega)
