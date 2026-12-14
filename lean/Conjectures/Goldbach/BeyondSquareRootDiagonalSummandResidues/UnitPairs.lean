import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RawDefs
import Mathlib.Data.Nat.ModEq

/-!
Second moment bound for unit sum pairs modulo the primorial `gtW w`, via CRT multiplicativity
and an elementary inductive upper bound on the Euler product.
-/

namespace GBDiag

noncomputable section
open Finset GreenTao Filter

private def unitPairsMod (n s : ℕ) : Finset (ℕ × ℕ) :=
  ((unitsOf n) ×ˢ (unitsOf n)).filter (fun z => (z.1 + z.2) % n = s % n)

private def unitPairsSqSum (n : ℕ) : ℕ :=
  ∑ s ∈ range n, (unitPairsMod n s).card ^ 2

private lemma coprime_mod_left_iff {a m : ℕ} : Nat.Coprime (a % m) m ↔ Nat.Coprime a m := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma unitPairsMod_mod (n s : ℕ) : unitPairsMod n (s % n) = unitPairsMod n s := by
  simp [unitPairsMod]

private lemma mod_eq_of_lt_two_mul {a p : ℕ} (h : a < 2 * p) :
    a % p = if a < p then a else a - p := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma card_unitPairsMod_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (s : ℕ) :
    (unitPairsMod (m * n) s).card = (unitPairsMod m s).card * (unitPairsMod n s).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun z _ => ((z.1 % m, z.2 % m), (z.1 % n, z.2 % n))) ?_ ?_ ?_
  · intro z hz
    simp only [unitPairsMod, unitsOf, mem_filter, mem_product, mem_range] at hz ⊢
    rcases hz with ⟨⟨⟨_, h1c⟩, ⟨_, h2c⟩⟩, hsum⟩
    refine ⟨⟨⟨⟨Nat.mod_lt _ hm, coprime_mod_left_iff.mpr (h1c.coprime_dvd_right (dvd_mul_right m n))⟩,
      ⟨Nat.mod_lt _ hm, coprime_mod_left_iff.mpr (h2c.coprime_dvd_right (dvd_mul_right m n))⟩⟩, ?_⟩,
      ⟨⟨⟨Nat.mod_lt _ hn, coprime_mod_left_iff.mpr (h1c.coprime_dvd_right (dvd_mul_left n m))⟩,
      ⟨Nat.mod_lt _ hn, coprime_mod_left_iff.mpr (h2c.coprime_dvd_right (dvd_mul_left n m))⟩⟩, ?_⟩⟩
    · calc
        (z.1 % m + z.2 % m) % m = (z.1 + z.2) % m := by rw [Nat.add_mod_mod, Nat.mod_add_mod]
        _ = (z.1 + z.2) % (m * n) % m := (Nat.mod_mul_right_mod (z.1 + z.2) m n).symm
        _ = s % (m * n) % m := by rw [hsum]
        _ = s % m := Nat.mod_mul_right_mod s m n
    · calc
        (z.1 % n + z.2 % n) % n = (z.1 + z.2) % n := by rw [Nat.add_mod_mod, Nat.mod_add_mod]
        _ = (z.1 + z.2) % (m * n) % n := (Nat.mod_mul_left_mod (z.1 + z.2) m n).symm
        _ = s % (m * n) % n := by rw [hsum]
        _ = s % n := Nat.mod_mul_left_mod s m n
  · intro z₁ hz₁ z₂ hz₂ hEq
    simp only [unitPairsMod, unitsOf, mem_filter, mem_product, mem_range] at hz₁ hz₂
    have hx1 : z₁.1 % m = z₂.1 % m := congrArg (fun p => p.1.1) hEq
    have hx2 : z₁.1 % n = z₂.1 % n := congrArg (fun p => p.2.1) hEq
    have hy1 : z₁.2 % m = z₂.2 % m := congrArg (fun p => p.1.2) hEq
    have hy2 : z₁.2 % n = z₂.2 % n := congrArg (fun p => p.2.2) hEq
    have hxm : z₁.1 ≡ z₂.1 [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hx1, hx2⟩
    have hym : z₁.2 ≡ z₂.2 [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hy1, hy2⟩
    apply Prod.ext
    · rw [← Nat.mod_eq_of_lt hz₁.1.1.1, ← Nat.mod_eq_of_lt hz₂.1.1.1]
      exact hxm
    · rw [← Nat.mod_eq_of_lt hz₁.1.2.1, ← Nat.mod_eq_of_lt hz₂.1.2.1]
      exact hym
  · intro p hp
    rcases p with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    simp only [unitPairsMod, unitsOf, mem_filter, mem_product, mem_range] at hp
    rcases hp with ⟨⟨⟨⟨hx1lt, hx1c⟩, ⟨hy1lt, hy1c⟩⟩, hsum1⟩, ⟨⟨⟨hx2lt, hx2c⟩, ⟨hy2lt, hy2c⟩⟩, hsum2⟩⟩
    let rx := Nat.chineseRemainder hcop x₁ x₂
    let ry := Nat.chineseRemainder hcop y₁ y₂
    have hxm : rx.1 % m = x₁ := by
      have h : rx.1 % m = x₁ % m := rx.2.1
      rwa [Nat.mod_eq_of_lt hx1lt] at h
    have hxn : rx.1 % n = x₂ := by
      have h : rx.1 % n = x₂ % n := rx.2.2
      rwa [Nat.mod_eq_of_lt hx2lt] at h
    have hym : ry.1 % m = y₁ := by
      have h : ry.1 % m = y₁ % m := ry.2.1
      rwa [Nat.mod_eq_of_lt hy1lt] at h
    have hyn : ry.1 % n = y₂ := by
      have h : ry.1 % n = y₂ % n := ry.2.2
      rwa [Nat.mod_eq_of_lt hy2lt] at h
    refine ⟨(rx.1, ry.1), ?_, ?_⟩
    · simp only [unitPairsMod, unitsOf, mem_filter, mem_product, mem_range]
      refine ⟨⟨⟨Nat.chineseRemainder_lt_mul hcop x₁ x₂ hm.ne' hn.ne',
          Nat.Coprime.mul_right (coprime_mod_left_iff.mp (by rw [hxm]; exact hx1c))
            (coprime_mod_left_iff.mp (by rw [hxn]; exact hx2c))⟩,
        ⟨Nat.chineseRemainder_lt_mul hcop y₁ y₂ hm.ne' hn.ne',
          Nat.Coprime.mul_right (coprime_mod_left_iff.mp (by rw [hym]; exact hy1c))
            (coprime_mod_left_iff.mp (by rw [hyn]; exact hy2c))⟩⟩, ?_⟩
      have hsm : rx.1 + ry.1 ≡ s [MOD m] := by
        change (rx.1 + ry.1) % m = s % m
        rw [Nat.add_mod, hxm, hym, hsum1]
      have hsn : rx.1 + ry.1 ≡ s [MOD n] := by
        change (rx.1 + ry.1) % n = s % n
        rw [Nat.add_mod, hxn, hyn, hsum2]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hsm, hsn⟩
    · simp [hxm, hxn, hym, hyn]

private lemma unitPairsSqSum_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    unitPairsSqSum (m * n) = unitPairsSqSum m * unitPairsSqSum n := by
  unfold unitPairsSqSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s % m, s % n)) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt s hm), mem_range.mpr (Nat.mod_lt s hn)⟩
  · intro s₁ hs₁ s₂ hs₂ hEq
    have hmEq : s₁ % m = s₂ % m := congrArg Prod.fst hEq
    have hnEq : s₁ % n = s₂ % n := congrArg Prod.snd hEq
    have hmn : s₁ ≡ s₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmEq, hnEq⟩
    rw [← Nat.mod_eq_of_lt (mem_range.mp hs₁), ← Nat.mod_eq_of_lt (mem_range.mp hs₂)]
    exact hmn
  · intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have hlt1 : p.1 < m := mem_range.mp hp1
    have hlt2 : p.2 < n := mem_range.mp hp2
    let r := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨r.1, mem_range.mpr (Nat.chineseRemainder_lt_mul hcop p.1 p.2 hm.ne' hn.ne'), ?_⟩
    apply Prod.ext
    · have h : r.1 % m = p.1 % m := r.2.1
      rwa [Nat.mod_eq_of_lt hlt1] at h
    · have h : r.1 % n = p.2 % n := r.2.2
      rwa [Nat.mod_eq_of_lt hlt2] at h
  · intro s _
    rw [card_unitPairsMod_mul hm hn hcop s, mul_pow, unitPairsMod_mod m s, unitPairsMod_mod n s]

private lemma unitPairsSqSum_one : unitPairsSqSum 1 = 1 := by
  simp [unitPairsSqSum, unitPairsMod, unitsOf, Finset.filter_singleton]

private lemma unitsOf_prime {p : ℕ} (hp : p.Prime) : unitsOf p = (range p).erase 0 := by
  ext b
  simp only [unitsOf, mem_filter, mem_range, mem_erase]
  constructor
  · rintro ⟨hbp, hcop⟩
    refine ⟨?_, hbp⟩
    intro hb0
    subst hb0
    simp [Nat.Coprime] at hcop
    exact hp.ne_one hcop
  · rintro ⟨hb0, hbp⟩
    refine ⟨hbp, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro hdvd
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hdvd) (not_le_of_gt hbp)

private lemma card_unitPairsMod_prime_zero {p : ℕ} (hp : p.Prime) :
    (unitPairsMod p 0).card = p - 1 := by
  have hcard : (unitPairsMod p 0).card = (unitsOf p).card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      exact (mem_product.mp (mem_filter.mp hz).1).1
    · intro z₁ hz₁ z₂ hz₂ hEq
      have h1 := mem_filter.mp hz₁
      have h2 := mem_filter.mp hz₂
      have hu1 := mem_product.mp h1.1
      have hu2 := mem_product.mp h2.1
      rw [unitsOf_prime hp] at hu1 hu2
      have h11 := mem_erase.mp hu1.1
      have h12 := mem_erase.mp hu1.2
      have h22 := mem_erase.mp hu2.2
      have h11lt : z₁.1 < p := mem_range.mp h11.2
      have h12lt : z₁.2 < p := mem_range.mp h12.2
      have h22lt : z₂.2 < p := mem_range.mp h22.2
      have hs1 : (z₁.1 + z₁.2) % p = 0 := by simpa using h1.2
      have hs2 : (z₂.1 + z₂.2) % p = 0 := by simpa using h2.2
      rw [mod_eq_of_lt_two_mul (by omega)] at hs1 hs2
      apply Prod.ext hEq
      split_ifs at hs1 hs2 <;> omega
    · intro b hb
      have hb' := hb
      rw [unitsOf_prime hp] at hb'
      have hb0 : b ≠ 0 := (mem_erase.mp hb').1
      have hblt : b < p := mem_range.mp (mem_erase.mp hb').2
      refine ⟨(b, p - b), ?_, rfl⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hb, ?_⟩, ?_⟩
      · rw [unitsOf_prime hp]
        exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      · simp [Nat.add_sub_of_le (le_of_lt hblt)]
  rw [hcard, unitsOf_prime hp, Finset.card_erase_of_mem (mem_range.mpr hp.pos), Finset.card_range]

private lemma card_unitPairsMod_prime_ne_zero {p s : ℕ} (hp : p.Prime)
    (hs0 : s ≠ 0) (hsp : s < p) :
    (unitPairsMod p s).card = p - 2 := by
  have hcard : (unitPairsMod p s).card = ((unitsOf p).erase s).card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      have h := mem_filter.mp hz
      have hu := mem_product.mp h.1
      refine mem_erase.mpr ⟨?_, hu.1⟩
      intro hzs
      rw [unitsOf_prime hp] at hu
      have h2 := mem_erase.mp hu.2
      have h2lt : z.2 < p := mem_range.mp h2.2
      have hs : (z.1 + z.2) % p = s := by
        simpa [Nat.mod_eq_of_lt hsp] using h.2
      rw [hzs, mod_eq_of_lt_two_mul (by omega)] at hs
      split_ifs at hs <;> omega
    · intro z₁ hz₁ z₂ hz₂ hEq
      have h1 := mem_filter.mp hz₁
      have h2 := mem_filter.mp hz₂
      have hu1 := mem_product.mp h1.1
      have hu2 := mem_product.mp h2.1
      rw [unitsOf_prime hp] at hu1 hu2
      have h11lt : z₁.1 < p := mem_range.mp (mem_erase.mp hu1.1).2
      have h12lt : z₁.2 < p := mem_range.mp (mem_erase.mp hu1.2).2
      have h22lt : z₂.2 < p := mem_range.mp (mem_erase.mp hu2.2).2
      have hs1 : (z₁.1 + z₁.2) % p = s := by simpa [Nat.mod_eq_of_lt hsp] using h1.2
      have hs2 : (z₂.1 + z₂.2) % p = s := by simpa [Nat.mod_eq_of_lt hsp] using h2.2
      rw [mod_eq_of_lt_two_mul (by omega)] at hs1 hs2
      apply Prod.ext hEq
      split_ifs at hs1 hs2 <;> omega
    · intro b hb
      have hbne : b ≠ s := (mem_erase.mp hb).1
      have hbu : b ∈ unitsOf p := (mem_erase.mp hb).2
      have hb' := hbu
      rw [unitsOf_prime hp] at hb'
      have hb0 : b ≠ 0 := (mem_erase.mp hb').1
      have hblt : b < p := mem_range.mp (mem_erase.mp hb').2
      let c : ℕ := if b < s then s - b else p + s - b
      refine ⟨(b, c), ?_, rfl⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hbu, ?_⟩, ?_⟩
      · rw [unitsOf_prime hp]
        refine mem_erase.mpr ⟨?_, mem_range.mpr ?_⟩
        · dsimp only [c]; split_ifs <;> omega
        · dsimp only [c]; split_ifs <;> omega
      · dsimp only [c]
        split_ifs with hbs
        · have hbc : b + (s - b) = s := by omega
          rw [hbc]
        · have hbc : b + (p + s - b) = p + s := by omega
          rw [hbc, Nat.add_mod_left]
  have hs_mem : s ∈ unitsOf p := by
    rw [unitsOf_prime hp]
    exact mem_erase.mpr ⟨hs0, mem_range.mpr hsp⟩
  rw [hcard, Finset.card_erase_of_mem hs_mem, unitsOf_prime hp,
    Finset.card_erase_of_mem (mem_range.mpr hp.pos), Finset.card_range]
  omega

private lemma unitPairsSqSum_prime {p : ℕ} (hp : p.Prime) :
    unitPairsSqSum p = (p - 1) ^ 2 + (p - 1) * (p - 2) ^ 2 := by
  unfold unitPairsSqSum
  have h0 : 0 ∈ range p := mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ _ h0, card_unitPairsMod_prime_zero hp]
  have hsum : ∑ s ∈ (range p).erase 0, (unitPairsMod p s).card ^ 2 =
      ∑ _s ∈ (range p).erase 0, (p - 2) ^ 2 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [card_unitPairsMod_prime_ne_zero hp (mem_erase.mp hs).1 (mem_range.mp (mem_erase.mp hs).2)]
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_range, smul_eq_mul]

private lemma mul_unitPairsSqSum_prime_real {p : ℕ} (hp : p.Prime) :
    (p : ℝ) * (unitPairsSqSum p : ℝ) =
      ((p - 1 : ℕ) : ℝ) ^ 4 * (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  rw [unitPairsSqSum_prime hp]
  push_cast [Nat.cast_sub hp1, Nat.cast_sub hp2]
  have hne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  field_simp
  ring

private lemma unitPairsSqSum_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    unitPairsSqSum (∏ p ∈ S, p) = ∏ p ∈ S, unitPairsSqSum p := by
  induction S using Finset.induction_on with
  | empty => simp [unitPairsSqSum_one]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hS' q hq)).mpr fun h => hpS (h ▸ hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      unitPairsSqSum_mul hp.pos hpos hcop, ih hS']

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hS' q hq)).mpr fun h => hpS (h ▸ hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Nat.totient_mul hcop, Nat.totient_prime hp, ih hS']

private lemma prod_one_add_inv_cube_le (N : ℕ) (hN : 1 ≤ N) :
    (∏ k ∈ Icc 2 N, (1 + 1 / (k : ℝ) ^ 3)) ≤ 3 / 2 - 1 / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one]
    have hemp : Icc 2 1 = ∅ := by ext k; simp
    rw [hemp, Finset.prod_empty]
    norm_num
  | succ n hn ih =>
    have hIcc : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : n + 1 ∉ Icc 2 n := by
      simp only [mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot]
    have hfac_nn : 0 ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ) ^ 3 := by positivity
    have hstep : (1 + 1 / ((n + 1 : ℕ) : ℝ) ^ 3) * (3 / 2 - 1 / (2 * (n : ℝ))) ≤
        3 / 2 - 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      push_cast
      have hdiff : (3 / 2 - 1 / (2 * ((n : ℝ) + 1))) -
          (1 + 1 / ((n : ℝ) + 1) ^ 3) * (3 / 2 - 1 / (2 * (n : ℝ))) =
          ((n : ℝ) ^ 2 - (n : ℝ) + 2) / (2 * (n : ℝ) * ((n : ℝ) + 1) ^ 3) := by
        field_simp
        ring
      have hnum : (0 : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) + 2 := by nlinarith
      have hnn : 0 ≤ ((n : ℝ) ^ 2 - (n : ℝ) + 2) / (2 * (n : ℝ) * ((n : ℝ) + 1) ^ 3) :=
        div_nonneg hnum (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left ih hfac_nn).trans hstep

theorem sum_unitPairs_sq (w : ℕ) (hw : 2 ≤ w) :
    (∑ s ∈ range (gtW w), ((unitPairs w s).card : ℝ) ^ 2) ≤
      3 * (gtW w : ℝ) ^ 3 * delta (gtW w) ^ 4 := by
  let S : Finset ℕ := (Icc 2 w).filter Nat.Prime
  have hW : gtW w = ∏ p ∈ S, p := rfl
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hWpos : 0 < gtW w := TZPS.primorial_pos w
  have hWposR : (0 : ℝ) < (gtW w : ℝ) := Nat.cast_pos.mpr hWpos
  have hlhs : (∑ s ∈ range (gtW w), ((unitPairs w s).card : ℝ) ^ 2) =
      (unitPairsSqSum (gtW w) : ℝ) := by
    simp [unitPairsSqSum, unitPairsMod, unitPairs]
  have hrhs : 3 * (gtW w : ℝ) ^ 3 * delta (gtW w) ^ 4 =
      (3 * ((gtW w).totient : ℝ) ^ 4) / (gtW w : ℝ) := by
    unfold delta
    have hne : (gtW w : ℝ) ≠ 0 := hWposR.ne'
    field_simp
  rw [hlhs, hrhs, le_div_iff₀ hWposR, mul_comm]
  have hprod : (gtW w : ℝ) * (unitPairsSqSum (gtW w) : ℝ) =
      ((gtW w).totient : ℝ) ^ 4 * ∏ p ∈ S, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
    rw [hW, unitPairsSqSum_prod_primes S hS, totient_prod_primes S hS]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact mul_unitPairsSqSum_prime_real (hS p hp)
  have h2S : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hw⟩, Nat.prime_two⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (S.erase 2) := by
    intro a ha b hb hab
    have ha2 : 2 ≤ a := (hS a (mem_of_mem_erase ha)).two_le
    have hb2 : 2 ≤ b := (hS b (mem_of_mem_erase hb)).two_le
    dsimp only at hab
    omega
  have hsub : (S.erase 2).image (fun p => p - 1) ⊆ Icc 2 w := by
    intro k hk
    rcases mem_image.mp hk with ⟨p, hp, rfl⟩
    have hpne : p ≠ 2 := (mem_erase.mp hp).1
    have hpS := mem_filter.mp (mem_erase.mp hp).2
    have hpI := mem_Icc.mp hpS.1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod_erase : (∏ p ∈ S.erase 2, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3)) ≤ 3 / 2 := by
    let f : ℕ → ℝ := fun k => 1 + 1 / (k : ℝ) ^ 3
    have h1 : (∏ p ∈ S.erase 2, f (p - 1)) =
        ∏ k ∈ (S.erase 2).image (fun p : ℕ => p - 1), f k :=
      (Finset.prod_image (fun a ha b hb hab => hinj ha hb hab)).symm
    have h2 : (∏ k ∈ (S.erase 2).image (fun p : ℕ => p - 1), f k) ≤
        ∏ k ∈ Icc 2 w, f k :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun k _ => by dsimp only [f]; positivity)
        (fun k _ _ => by
          dsimp only [f]
          have hnn : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 3 := by positivity
          linarith)
    have h3 : (∏ k ∈ Icc 2 w, f k) ≤ 3 / 2 - 1 / (2 * (w : ℝ)) :=
      prod_one_add_inv_cube_le w (by omega)
    have h4 : (0 : ℝ) ≤ 1 / (2 * (w : ℝ)) := by positivity
    change (∏ p ∈ S.erase 2, f (p - 1)) ≤ 3 / 2
    linarith
  have hbound : (∏ p ∈ S, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3)) ≤ 3 := by
    rw [← Finset.mul_prod_erase _ _ h2S]
    have h2val : (1 : ℝ) + 1 / ((2 - 1 : ℕ) : ℝ) ^ 3 = 2 := by norm_num
    rw [h2val]
    linarith
  rw [hprod]
  have htot_nn : (0 : ℝ) ≤ ((gtW w).totient : ℝ) ^ 4 := by positivity
  nlinarith

end
end GBDiag
