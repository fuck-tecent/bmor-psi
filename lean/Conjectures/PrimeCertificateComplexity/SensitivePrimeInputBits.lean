import Mathlib

private def matchingBits (b n : ℕ) (pattern : ℕ → Bool) : Finset ℕ :=
  (Finset.range b).filter fun i => n.testBit i = pattern i

private theorem matches_injective {b x y : ℕ} (hx : x < 2^b) (hy : y < 2^b)
    (pattern : ℕ → Bool) (h : matchingBits b x pattern = matchingBits b y pattern) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have he : (x.testBit i = pattern i) ↔ (y.testBit i = pattern i) := by
      simpa [matchingBits, hi] using (Finset.ext_iff.mp h i)
    cases hx' : x.testBit i <;> cases hy' : y.testBit i <;> cases ht : pattern i <;>
      simp_all
  · have hl : 2^b ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hl), Nat.testBit_lt_two_pow (hy.trans_le hl)]

private theorem few_matches (b : ℕ) (pattern : ℕ → Bool) :
    (((Finset.range (2^b)).filter fun n => (matchingBits b n pattern).card ≤ b/4+2).card : ℝ)
      ≤ 4 * (9/5 : ℝ)^b := by
  classical
  let small := (Finset.range (2^b)).filter fun n => (matchingBits b n pattern).card ≤ b/4+2
  let sets := small.image fun n => matchingBits b n pattern
  have hc : sets.card = small.card := Finset.card_image_of_injOn fun x hx y hy h =>
    matches_injective (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) pattern h
  have hs : sets ⊆ (Finset.range b).powerset := by
    intro v hv
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hm : (sets.card : ℝ) ≤ (2:ℝ)^(b/4+2) * (3/2:ℝ)^b := by
    calc
      (sets.card : ℝ) = ∑ v ∈ sets, (1:ℝ) := by simp
      _ ≤ ∑ v ∈ sets, (2:ℝ)^(b/4+2) * (1/2:ℝ)^v.card := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
        have hle := (Finset.mem_filter.mp hn).2
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ (by norm_num) hle
      _ ≤ (2:ℝ)^(b/4+2) * ∑ v ∈ (Finset.range b).powerset, (1/2:ℝ)^v.card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
      _ = _ := by
        congr 1
        have he := Finset.sum_pow_mul_eq_add_pow (1/2:ℝ) 1 (Finset.range b)
        norm_num only [one_pow, mul_one, Finset.card_range, show (1/2:ℝ)+1=3/2 by norm_num] at he
        exact he
  have hp : (2:ℝ)^(b/4) ≤ (6/5:ℝ)^b := calc
    _ ≤ ((6/5:ℝ)^4)^(b/4) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (6/5:ℝ)^(4*(b/4)) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  change (small.card : ℝ) ≤ _
  rw [← hc]
  calc
    _ ≤ _ := hm
    _ = 4 * ((2:ℝ)^(b/4) * (3/2:ℝ)^b) := by rw [pow_add]; ring
    _ ≤ 4 * ((6/5:ℝ)^b * (3/2:ℝ)^b) := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

private theorem natMod_eq (x y : ℕ) : Nat.mod x y = HMod.hMod x y := rfl

private theorem toggle_value (n i : ℕ) :
    (n ^^^ 2^i) + (if n.testBit i then 2^i else 0) =
      n + (if n.testBit i then 0 else 2^i) := by
  have hd : (n ^^^ 2^i) / 2^i = (n / 2^i) ^^^ 1 := by simp [Nat.xor_div_two_pow]
  have hr : Nat.mod (n ^^^ 2^i) (2^i) = Nat.mod n (2^i) := by simp [natMod_eq, Nat.xor_mod_two_pow]
  have he := Nat.mod_add_div n (2^i)
  have hf := Nat.mod_add_div (n ^^^ 2^i) (2^i)
  simp only [natMod_eq] at hr
  rw [hr, hd] at hf
  cases hb : n.testBit i with
  | false =>
    have h : Even (n/2^i) := by
      rw [Nat.even_iff]; simp [Nat.testBit_eq_decide_div_mod_eq] at hb; omega
    rw [Nat.xor_one_of_even h, Nat.mul_add, Nat.mul_one] at hf
    simp; omega
  | true =>
    have h : Odd (n/2^i) := by
      rw [Nat.odd_iff]; simpa [Nat.testBit_eq_decide_div_mod_eq] using hb
    have hpos : 1 ≤ n/2^i := by obtain ⟨u, hu⟩ := h; omega
    rw [Nat.xor_one_of_odd h] at hf
    have hsplit := congrArg (fun x => 2^i*x) (Nat.sub_add_cancel hpos)
    simp only [Nat.mul_add, Nat.mul_one] at hsplit
    simp; omega

private theorem toggle_size {p b i : ℕ} (hp : p.size = b+1) (hi : i < b) :
    (p ^^^ 2^i).size = b+1 := by
  have h1 : 2^b ≤ p := Nat.lt_size.mp (by omega)
  have h2 : p < 2^(b+1) := Nat.size_le.mp hp.le
  have hbit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
  have htop : (p ^^^ 2^i).testBit b = true := by
    simp [Nat.testBit_xor, hi.ne, hbit]
  have hlo : 2^b ≤ p ^^^ 2^i := by
    by_contra! h
    simp [Nat.testBit_lt_two_pow h] at htop
  have hu := Nat.size_le.mpr (Nat.xor_lt_two_pow h2 (Nat.pow_lt_pow_right (by decide) (by omega : i < b+1)))
  have hl := Nat.lt_size.mpr hlo
  omega

open Filter in
private theorem dyadic_pnt :
    ∀ᶠ k : ℕ in atTop,
      |(Nat.primeCounting (2^k) : ℝ) * ((k : ℝ)*Real.log 2) - (2:ℝ)^k| ≤ (2:ℝ)^k / 10 := by
  have he := Nat.isEquivalent_primeCounting.isLittleO.bound (by norm_num : (0:ℝ) < 1/10)
  have ht : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually he, eventually_ge_atTop 1] with k hk hk1
  change ‖(Nat.primeCounting ⌊(2:ℝ)^k⌋₊ : ℝ) - 2^k / Real.log (2^k)‖ ≤
    (1/10:ℝ) * ‖2^k / Real.log (2^k)‖ at hk
  have hfloor : ⌊(2:ℝ)^k⌋₊ = (2:ℕ)^k := by exact_mod_cast Nat.floor_natCast ((2:ℕ)^k)
  rw [hfloor, Real.log_pow] at hk
  have hl : 0 < (k : ℝ)*Real.log 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k / (k*Real.log 2))] at hk
  have hh := mul_le_mul_of_nonneg_right hk hl.le
  rw [← abs_of_pos hl, ← abs_mul] at hh
  rw [abs_of_pos hl] at hh
  field_simp [hl.ne'] at hh ⊢
  simpa [sub_mul, hl.ne'] using hh

private def primeBlock (k : ℕ) : Finset ℕ :=
  ((Finset.range (2^(k+1)+1)).filter Nat.Prime) \ ((Finset.range (2^k+1)).filter Nat.Prime)

open Filter in
private theorem many_primes : ∀ᶠ k : ℕ in atTop,
    8 * (9/5 : ℝ)^(k+1) < ((primeBlock k).card : ℝ) := by
  have hdec : Tendsto (fun k : ℕ => ((k:ℝ)+1)*(9/10:ℝ)^k) atTop (nhds 0) := by
    simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10)
      (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num))
  filter_upwards [dyadic_pnt, (tendsto_add_atTop_nat 1).eventually dyadic_pnt,
    hdec.eventually_lt_const (by norm_num : (0:ℝ) < 1/100), eventually_ge_atTop 10] with k h0 h1 hd hk
  change |(Nat.primeCounting (2^(k+1)) : ℝ) * (((k+1:ℕ):ℝ)*Real.log 2) - 2^(k+1)| ≤ 2^(k+1)/10 at h1
  push_cast at h1
  rw [pow_succ (2:ℝ)] at h1
  have hsub : ((Finset.range (2^k+1)).filter Nat.Prime) ⊆
      ((Finset.range (2^(k+1)+1)).filter Nat.Prime) := by
    apply Finset.filter_subset_filter
    apply Finset.range_mono
    have : 2^k ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcard : (primeBlock k).card + Nat.primeCounting (2^k) = Nat.primeCounting (2^(k+1)) := by
    simpa [primeBlock, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      using Finset.card_sdiff_add_card_eq_card hsub
  have hc : ((primeBlock k).card:ℝ) + Nat.primeCounting (2^k) = Nat.primeCounting (2^(k+1)) := by exact_mod_cast hcard
  let P : ℝ := Nat.primeCounting (2^k)
  let D : ℝ := (primeBlock k).card
  let X : ℝ := (2:ℝ)^k
  let L := Real.log 2
  have hupper : P * ((k:ℝ)*L) ≤ 11/10 * X := by
    have := (abs_le.mp h0).2
    dsimp [P, X, L]; linarith
  have hlower : 18/10 * X ≤ (D+P) * (((k:ℝ)+1)*L) := by
    rw [show D+P = _ from hc]
    have := (abs_le.mp h1).1
    dsimp [X, L]; linarith
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hL1 : L ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hsmall : P*L ≤ 11/100*X := by
    have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hk' (mul_nonneg hP hL.le)]
  have hgap : X/2 ≤ D * (((k:ℝ)+1)*L) := by linarith only [hlower, hupper, hsmall, show 0 ≤ X by positivity]
  have hdec' : ((k:ℝ)+1) * (9/5:ℝ)^k < X/100 := by
    change ((k:ℝ)+1) * (9/10:ℝ)^k < 1/100 at hd
    have h := mul_lt_mul_of_pos_right hd (show 0 < X by positivity)
    dsimp [X] at *
    rwa [mul_assoc, ← mul_pow, show (9/10:ℝ)*2=9/5 by norm_num, show (1/100:ℝ)*2^k=2^k/100 by ring] at h
  by_contra! h
  change D ≤ _ at h
  rw [pow_succ] at h
  have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ ((k:ℝ)+1)*L by positivity)
  have hh := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ (9/5:ℝ)^k*((k:ℝ)+1) by positivity)
  nlinarith only [hu, hh, hgap, hdec', show 0 < X by positivity]

private def residuePattern (r i : ℕ) : Bool := decide (Nat.mod (2^i) 3 = r)

private theorem toggle_dvd_three {p i : ℕ} (hne : Nat.mod p 3 ≠ 0)
    (hm : p.testBit i = residuePattern (Nat.mod p 3) i) : 3 ∣ (p ^^^ 2^i) := by
  have hpow : Nat.mod (2^i) 3 ≠ 0 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    norm_num at this
  have ht := toggle_value p i
  by_cases h : Nat.mod (2^i) 3 = Nat.mod p 3
  · have hb : p.testBit i = true := by simpa [residuePattern, h] using hm
    simp [hb] at ht
    have hh := congrArg (fun n : ℕ => Nat.mod n 3) ht
    change Nat.mod ((p ^^^ 2^i) + 2^i) 3 = Nat.mod p 3 at hh
    simp only [natMod_eq] at hh h hne hpow
    rw [Nat.add_mod] at hh
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have hb : p.testBit i = false := by simpa [residuePattern, h] using hm
    simp [hb] at ht
    rw [ht]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod]
    simp only [natMod_eq] at h hpow hne
    omega

theorem Conjectures.PrimeCertificateComplexity.SensitivePrimeInputBits : (by
  classical
  exact
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ p : ℕ, p.Prime ∧ p.size=b ∧
     let flip := fun (i : ℕ) => p ^^^ (2^i)
     let S := (Finset.range b).filter (fun i => 0 < i ∧ i+1 < b ∧
       3 < flip i ∧ 3 ∣ flip i)
     b/4 ≤ S.card ∧
     ∀ (verify : ℕ → List Bool → Bool) (c : List Bool) (Q : Finset ℕ),
       (∀ n w, verify n w = true → n.Prime) → verify p c = true →
       (∀ n : ℕ, n.size=b → (∀ i ∈ Q, n.testBit i=p.testBit i) → verify n c=true) →
       S ⊆ Q) := by
  classical
  obtain ⟨k₀, hmany⟩ := Filter.eventually_atTop.mp many_primes
  refine ⟨max k₀ 4 + 1, ?_⟩
  intro b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hcount := hmany k (by omega)
  let bad := fun r : ℕ => (Finset.range (2^(k+1))).filter fun n =>
    (matchingBits (k+1) n (residuePattern r)).card ≤ (k+1)/4 + 2
  have hbound (r : ℕ) : ((bad r).card : ℝ) ≤ 4 * (9/5:ℝ)^(k+1) :=
    few_matches _ _
  have hnot : ¬ primeBlock k ⊆ bad 1 ∪ bad 2 := by
    intro h
    have hle : ((primeBlock k).card : ℝ) ≤ (bad 1).card + (bad 2).card := by
      exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
    linarith [hbound 1, hbound 2]
  obtain ⟨p, hpB, hpbad⟩ := Finset.not_subset.mp hnot
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hpB
  obtain ⟨hpU, hprime⟩ := Finset.mem_filter.mp hu
  have hpL : 2^k < p := by
    by_contra! h
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
  have hpLt : p < 2^(k+1) := by
    have hu' := Finset.mem_range.mp hpU
    have hn := Nat.Prime.not_prime_pow (x := 2) (show 2 ≤ k+1 by omega)
    exact lt_of_le_of_ne (by omega) (fun he => hn (he ▸ hprime))
  have hs : p.size = k+1 := by
    have := Nat.size_le.mpr hpLt
    have := Nat.lt_size.mpr hpL.le
    omega
  refine ⟨p, hprime, hs, ?_⟩
  let flip := fun i : ℕ => p ^^^ 2^i
  let S := (Finset.range (k+1)).filter fun i => 0 < i ∧ i+1 < k+1 ∧ 3 < flip i ∧ 3 ∣ flip i
  change (k+1)/4 ≤ S.card ∧ _
  have h4 : 4 ≤ (2:ℕ)^k := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
  have hn3 : Nat.mod p 3 ≠ 0 := by
    intro h
    have hh := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  constructor
  · let M := matchingBits (k+1) p (residuePattern (Nat.mod p 3))
    have hm : (k+1)/4 + 2 < M.card := by
      by_contra! h
      have hh : p ∈ bad (Nat.mod p 3) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpLt, h⟩
      rcases (by simp only [natMod_eq] at hn3 ⊢; omega : Nat.mod p 3 = 1 ∨ Nat.mod p 3 = 2) with h1 | h2
      · exact hpbad (Finset.mem_union_left _ (h1 ▸ hh))
      · exact hpbad (Finset.mem_union_right _ (h2 ▸ hh))
    have hsub : M ⊆ insert 0 (insert k S) := by
      intro i hi
      obtain ⟨hiR, hiM⟩ := Finset.mem_filter.mp hi
      have hir := Finset.mem_range.mp hiR
      by_cases hz : i = 0
      · simp [hz]
      by_cases hk : i = k
      · simp [hk]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      have hfs := toggle_size hs (by omega : i < k)
      have hbase : 2^k ≤ flip i := Nat.lt_size.mp (by dsimp [flip]; omega)
      exact Finset.mem_filter.mpr ⟨hiR, by omega, by omega, by omega, toggle_dvd_three hn3 hiM⟩
    have hc := Finset.card_le_card hsub
    have hc0 := Finset.card_insert_le 0 (insert k S)
    have hck := Finset.card_insert_le k S
    omega
  · intro verify c Q sound _haccept hpath i hi
    by_contra hmiss
    obtain ⟨_, _, hik, hbig, hdvd⟩ := Finset.mem_filter.mp hi
    change 3 < flip i at hbig
    change 3 ∣ flip i at hdvd
    have hfs := toggle_size hs (by omega : i < k)
    have hh := hpath (flip i) hfs (by
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact hmiss hj
      simp [flip, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hij])
    have hh' := (Nat.dvd_prime (sound _ _ hh)).mp hdvd
    omega
