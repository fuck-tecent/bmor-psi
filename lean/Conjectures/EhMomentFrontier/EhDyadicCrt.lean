import Mathlib

/- The pointwise identity from our proof of M5.2. -/
private lemma dyadicSigned : by
  classical
  exact ∀ (T : Finset ℕ) (a b : ℕ → ℕ),
    let C := fun (q r a b h j : ℕ) =>
      if e : a + h ≡ b [MOD Nat.gcd q r] then
        if j ≡ (Nat.chineseRemainder' e).val [MOD Nat.lcm q r] then (1 : ℝ) else 0
      else 0
    let W := fun i : ℕ => ∑ q ∈ T,
      ((if i % q = a q % q then (1 : ℝ) else 0) - (if i % q = b q % q then (1 : ℝ) else 0))
    let A := fun (i j : ℕ) => ∑ q ∈ T, ∑ r ∈ T,
      (C q r (a q) (a r) (j-i) j - C q r (a q) (b r) (j-i) j -
       C q r (b q) (a r) (j-i) j + C q r (b q) (b r) (j-i) j)
    ∀ i j : ℕ, i ≤ j → A i j = W i * W j := by
  classical
  intro T a b C W A i j hij
  have crt (q r u v : ℕ) : C q r u v (j-i) j =
      (if i % q = u % q then (1:ℝ) else 0) * (if j % r = v % r then (1:ℝ) else 0) := by
    have comp (hi : i ≡ u [MOD q]) (hj : j ≡ v [MOD r]) :
        u + (j-i) ≡ v [MOD Nat.gcd q r] := by
      have h := hi.add_right (j-i)
      rw [Nat.add_sub_of_le hij] at h
      exact (h.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (hj.of_dvd (Nat.gcd_dvd_right _ _))
    unfold C
    split
    next e =>
      have eqv : j ≡ (Nat.chineseRemainder' e).val [MOD Nat.lcm q r] ↔
          i % q = u % q ∧ j % r = v % r := by
        obtain ⟨hq,hr⟩ := (Nat.chineseRemainder' e).property
        constructor
        · intro h
          refine ⟨?_, (h.of_dvd (Nat.dvd_lcm_right q r)).trans hr⟩
          apply Nat.ModEq.add_right_cancel' (j-i)
          rw [Nat.add_sub_of_le hij]
          exact (h.of_dvd (Nat.dvd_lcm_left q r)).trans hq
        · rintro ⟨hi,hj⟩
          have h := Nat.ModEq.add_right (j-i) (show i ≡ u [MOD q] from hi)
          rw [Nat.add_sub_of_le hij] at h
          exact Nat.mod_lcm (h.trans hq.symm) (Nat.ModEq.trans hj hr.symm)
      rw [if_congr eqv rfl rfl]
      by_cases hi : i % q = u % q <;> simp [hi]
    next e =>
      by_cases hi : i % q = u % q
      · have hj : j % r ≠ v % r := fun hj => e (comp hi hj)
        simp [hj]
      · simp [hi]
  unfold A W
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [crt,crt,crt,crt]
  ring

theorem Conjectures.EhMomentFrontier.EhDyadicCrt : (by
  classical
  exact ∀ (T : Finset ℕ) (a b : ℕ → ℕ),
    let C := fun (q r a b h j : ℕ) =>
      if e : a + h ≡ b [MOD Nat.gcd q r] then
        if j ≡ (Nat.chineseRemainder' e).val [MOD Nat.lcm q r] then (1 : ℝ) else 0
      else 0
    let W := fun i : ℕ => ∑ q ∈ T,
      ((if i % q = a q % q then (1 : ℝ) else 0) - (if i % q = b q % q then (1 : ℝ) else 0))
    let A := fun (i j : ℕ) => ∑ q ∈ T, ∑ r ∈ T,
      (C q r (a q) (a r) (j-i) j - C q r (a q) (b r) (j-i) j -
       C q r (b q) (a r) (j-i) j + C q r (b q) (b r) (j-i) j)
    ∀ (S : Finset ℕ) (D K : ℕ) (c : ℕ → ℝ) (B : ℝ),
    let V := fun (L R : ℕ) (f : ℕ → ℕ → ℝ) =>
      ∑ i ∈ S, ∑ j ∈ S, if i+L < j ∧ j ≤ i+R then f i j else 0
    (∀ s < K, V (D*2^s) (D*2^(s+1)) (fun i j => c i * c j * A i j) ≤ B) →
    V D (D*2^K) (fun i j => (c i * W i) * (c j * W j)) ≤ (K:ℝ)*B) := by
  classical
  intro T a b C W A S D K c B V h
  let f := fun i j => c i * c j * A i j
  have hsplit (s : ℕ) : V D (D*2^(s+1)) f =
      V D (D*2^s) f + V (D*2^s) (D*2^(s+1)) f := by
    have h1 : D ≤ D*2^s := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : D*2^s ≤ D*2^(s+1) := by rw [pow_succ, ← mul_assoc]; omega
    unfold V
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> first | omega | simp
  have htotal (k : ℕ) (hk : k ≤ K) : V D (D*2^k) f ≤ (k:ℝ)*B := by
    induction k with
    | zero =>
      have hn (i j : ℕ) : ¬ (i+D < j ∧ j ≤ i+D) := by omega
      simp [V, hn]
    | succ k ih =>
      rw [hsplit, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) (h k hk)
  refine le_trans (le_of_eq ?_) (htotal K le_rfl)
  unfold V
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · next hwin =>
      have hA : A i j = W i * W j := dyadicSigned T a b i j (by omega)
      unfold f
      rw [hA]
      ring
  · rfl
