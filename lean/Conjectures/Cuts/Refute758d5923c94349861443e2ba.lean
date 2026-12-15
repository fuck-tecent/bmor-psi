import Mathlib

namespace FastSieve19
open Finset

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he, hq, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    rw [step, Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i - p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    let c := composites b n
    if (composites 800 n).testBit (n + 2) then c else c ||| strike b (n + 2)

theorem composites_spec (b i n : ℕ) (hi : i < b) (hn : n ≤ 750) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n + 1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i b with
  | zero =>
    have hthree : (3 : ℕ) = 2 ^ 2 - 1 := by decide
    rw [composites, hthree, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p, hp, _, _, h⟩; omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih b i hi (by omega)]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p, hp, hw⟩
        exact ⟨p, by omega, hw⟩
      · rintro ⟨p, hp, hle, hd, hp2⟩
        rcases lt_or_eq_of_le hp with hp | rfl
        · exact ⟨p, by omega, hle, hd, hp2⟩
        obtain hbad | ⟨q, hq, hqle, hqd, hq2⟩ := (ih 800 (n + 2) (by omega) (by omega)).mp h
        · omega
        · exact ⟨q, hq, (hqle.trans (Nat.sqrt_le_self _)).trans hle, dvd_trans hqd hd, hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, ih b i hi (by omega), strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h | ⟨p, hp, h⟩) | ⟨hs, hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p, by omega, h⟩
        · exact Or.inr ⟨n + 2, le_rfl, hs, hd, by omega⟩
      · rintro (h | ⟨p, hp, hs, hd, hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp | rfl
        · exact Or.inl (Or.inr ⟨p, by omega, hs, hd, hp2⟩)
        · exact Or.inr ⟨hs, hd⟩

def bits : ℕ :=
  ((1 <<< 524288) - 1) ^^^ (HMod.hMod (composites 524288 730) (1 <<< 524288))

theorem is_prime (i : ℕ) (hi : i < 524288) : bits.testBit i = true ↔ Nat.Prime i := by
  simp only [bits, Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true']
  rw [← Bool.not_eq_true, composites_spec 524288 i 730 hi (by decide), Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt), ?_⟩
    intro m hm hmi hd
    have hs : i.sqrt < 730 := Nat.sqrt_lt.mpr (by omega)
    exact h (Or.inr ⟨m, by omega, hmi, hd, hm⟩)
  · rintro ⟨hi', h⟩ (hl | ⟨p, _, hle, hd, hp⟩)
    · omega
    · exact h p hp hle hd

def tile (w m d : ℕ) := (((1 <<< (w * m)) - 1) / ((1 <<< w) - 1)) * d

theorem tile_succ (w m d : ℕ) (hp : 0 < w) :
    tile w (m + 1) d = 2 ^ w * tile w m d + d := by
  have hp' : 1 < 2 ^ w := Nat.one_lt_two_pow hp.ne'
  unfold tile
  simp only [Nat.one_shiftLeft]
  have step : (2 ^ (w * (m + 1)) - 1) / (2 ^ w - 1) =
        2 ^ w * ((2 ^ (w * m) - 1) / (2 ^ w - 1)) + 1 := by
    obtain ⟨q, hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right w m)
    have hk : 2 ^ (w * m) = (2 ^ w - 1) * q + 1 := by
      rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
    have he : 2 ^ (w * (m + 1)) - 1 = (2 ^ w - 1) * (2 ^ w * q + 1) := by
      rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
      ring
    have hpos : 0 < 2 ^ w - 1 := by omega
    rw [he, hq, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
  rw [step]
  ring

theorem tile_bit (w m d j i : ℕ) (hi : i < w) (hj : j < m) (hd : d < 2 ^ w) :
    (tile w m d).testBit (w * j + i) = d.testBit i := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [tile_succ _ _ _ (by omega), Nat.testBit_two_pow_mul_add _ hd]
    cases j with
    | zero => simp [hi]
    | succ j =>
      rw [Nat.mul_succ, ite_eq_right (by omega), show w * j + w + i - w = w * j + i by omega]
      exact ih j (by omega)

def rev : ℕ → ℕ
  | 0 => bits
  | k + 1 =>
    let s := 2 ^ k
    let low := tile (2 * s) (2 ^ (18 - k)) ((1 <<< s) - 1)
    let a := rev k
    ((a <<< s) ^^^ ((a <<< s) &&& low)) ||| ((a >>> s) &&& low)

theorem rev_bit (k j i : ℕ) (hk : k ≤ 19) (hj : j < 2 ^ (19 - k)) (hi : i < 2 ^ k) :
    (rev k).testBit (2 ^ k * j + i) = bits.testBit (2 ^ k * j + (2 ^ k - 1 - i)) := by
  induction k generalizing j i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rfl
  | succ k ih =>
    rw [show 19 - k = 18 - k + 1 by omega, pow_succ] at ih
    rw [show 19 - (k + 1) = 18 - k by omega] at hj
    rw [pow_succ'] at hi ⊢
    rw [Nat.mul_assoc]
    rw [rev]
    let s := 2 ^ k
    have hlt : 2 ^ s - 1 < 2 ^ (2 * s) := by
      have := Nat.two_pow_pos s
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 2 * s by omega)
      omega
    have he := tile_bit (2 * s) (2 ^ (18 - k)) (2 ^ s - 1) j i hi hj hlt
    rw [Nat.testBit_two_pow_sub_one, Nat.mul_assoc] at he
    dsimp [s] at he
    simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, he]
    by_cases hl : i < 2 ^ k
    · rw [decide_eq_true hl, Bool.and_true, Bool.xor_self, Bool.false_or,
          Bool.and_true, Nat.testBit_shiftRight]
      rw [show 2 ^ k + (2 * (2 ^ k * j) + i) = 2 ^ k * (2 * j + 1) + i by ring,
          ih (2 * j + 1) i (by omega) (by omega) hl, Nat.mul_add, Nat.mul_one, mul_left_comm]
      congr 1
      omega
    · rw [decide_eq_false hl, Bool.and_false, Bool.xor_false, Bool.and_false, Bool.or_false,
          Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      rw [show 2 * (2 ^ k * j) + i - 2 ^ k = 2 ^ k * (2 * j) + (i - 2 ^ k) by rw [mul_left_comm]; omega,
          ih (2 * j) (i - 2 ^ k) (by omega) (by omega) (by omega), mul_left_comm]
      congr 1
      omega

theorem rev19_bit (i : ℕ) (hi : i < 524288) :
    (rev 19).testBit i = bits.testBit (524287 - i) := by
  simpa using rev_bit 19 0 i (le_refl 19) (by decide) (by simpa using hi)

end FastSieve19

namespace Gn31ExclusiveNestedChambersRefute
open Finset FastSieve19

private def maskRange (hi : ℕ) : ℕ := ((1 <<< (hi + 1)) - 1) ^^^ ((1 <<< 5) - 1)

private def maskR0 : ℕ :=
  bits &&& (rev 19 >>> (524287 - 263340)) &&& maskRange 263335

private def maskR1 : ℕ :=
  bits &&& (rev 19 >>> (524287 - 263342)) &&& maskRange 263337

private def maskU : ℕ := maskR0 ||| maskR1
private def maskA : ℕ := maskR0 &&& (maskR0 ^^^ maskR1)
private def maskB : ℕ := maskR1 &&& (maskR0 ^^^ maskR1)

private def extractU : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, base, mU, mA, mB, acc =>
    if mU.testBit 0 then
      (base, if mA.testBit 0 then 1 else if mB.testBit 0 then 2 else 0) :: acc
    else acc
  | d + 1, base, mU, mA, mB, acc =>
    if mU = 0 then acc
    else
      let w := 2 ^ d
      let mask := (1 <<< w) - 1
      extractU d base (mU &&& mask) (mA &&& mask) (mB &&& mask)
        (extractU d (base + w) (mU >>> w) (mA >>> w) (mB >>> w) acc)

private def exactList (d base mU mA mB : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 ^ d)).filter (fun i => mU.testBit i)).map
    (fun i => (base + i, if mA.testBit i then 1 else if mB.testBit i then 2 else 0))

-- Structurally recursive on the list so kernel reduction is instant!
private def abbaStarts : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (x, lx) :: rest =>
    match rest with
    | (_, 2) :: (_, 2) :: (_, 1) :: _ =>
      if lx = 1 then x :: abbaStarts rest else abbaStarts rest
    | _ => abbaStarts rest

private theorem abba_len :
    (abbaStarts (extractU 19 0 maskU maskA maskB [])).length = 76 := by
  decide +kernel

private theorem testBit_maskRange {hi p : ℕ} (h5 : 5 ≤ hi) :
    (maskRange hi).testBit p = decide (5 ≤ p ∧ p ≤ hi) := by
  unfold maskRange
  simp only [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases h1 : p < hi + 1 <;> by_cases h2 : p < 5
  · simp [h1, h2, show ¬ (5 ≤ p ∧ p ≤ hi) by omega]
  · simp [h1, h2, show 5 ≤ p ∧ p ≤ hi by omega]
  · omega
  · simp [h1, h2, show ¬ (5 ≤ p ∧ p ≤ hi) by omega]

private theorem testBit_maskR0 {p : ℕ} :
    maskR0.testBit p = true ↔ 5 ≤ p ∧ p < 263340 ∧ Nat.Prime p ∧ 5 ≤ 263340 - p ∧ Nat.Prime (263340 - p) := by
  unfold maskR0
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_maskRange (show 5 ≤ 263335 by decide),
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hq⟩, h5, hle⟩
    have hp_lt : p < 524288 := by omega
    have hq_lt : 524287 - 263340 + p < 524288 := by omega
    rw [Nat.testBit_shiftRight, rev19_bit _ hq_lt] at hq
    have heq : 524287 - (524287 - 263340 + p) = 263340 - p := by omega
    rw [heq] at hq
    exact ⟨h5, by omega, (is_prime p hp_lt).mp hp, by omega, (is_prime (263340 - p) (by omega)).mp hq⟩
  · rintro ⟨h5, hlt, hp, h5', hq⟩
    have hp_lt : p < 524288 := by omega
    have hq_lt : 524287 - 263340 + p < 524288 := by omega
    refine ⟨⟨(is_prime p hp_lt).mpr hp, ?_⟩, h5, by omega⟩
    rw [Nat.testBit_shiftRight, rev19_bit _ hq_lt]
    have heq : 524287 - (524287 - 263340 + p) = 263340 - p := by omega
    rw [heq]
    exact (is_prime (263340 - p) (by omega)).mpr hq

private theorem testBit_maskR1 {p : ℕ} :
    maskR1.testBit p = true ↔ 5 ≤ p ∧ p < 263342 ∧ Nat.Prime p ∧ 5 ≤ 263342 - p ∧ Nat.Prime (263342 - p) := by
  unfold maskR1
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_maskRange (show 5 ≤ 263337 by decide),
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp, hq⟩, h5, hle⟩
    have hp_lt : p < 524288 := by omega
    have hq_lt : 524287 - 263342 + p < 524288 := by omega
    rw [Nat.testBit_shiftRight, rev19_bit _ hq_lt] at hq
    have heq : 524287 - (524287 - 263342 + p) = 263342 - p := by omega
    rw [heq] at hq
    exact ⟨h5, by omega, (is_prime p hp_lt).mp hp, by omega, (is_prime (263342 - p) (by omega)).mp hq⟩
  · rintro ⟨h5, hlt, hp, h5', hq⟩
    have hp_lt : p < 524288 := by omega
    have hq_lt : 524287 - 263342 + p < 524288 := by omega
    refine ⟨⟨(is_prime p hp_lt).mpr hp, ?_⟩, h5, by omega⟩
    rw [Nat.testBit_shiftRight, rev19_bit _ hq_lt]
    have heq : 524287 - (524287 - 263342 + p) = 263342 - p := by omega
    rw [heq]
    exact (is_prime (263342 - p) (by omega)).mpr hq

private theorem extractU_eq :
    ∀ (d base mU mA mB : ℕ) (acc : List (ℕ × ℕ)),
    extractU d base mU mA mB acc = exactList d base mU mA mB ++ acc
  | 0, base, mU, mA, mB, acc => by
    unfold extractU exactList
    cases h : mU.testBit 0 <;> simp [h]
  | d + 1, base, mU, mA, mB, acc => by
    unfold extractU
    split_ifs with h0
    · subst h0
      simp [exactList]
    · dsimp only
      rw [extractU_eq d (base + 2 ^ d), extractU_eq d base, ← List.append_assoc]
      congr 1
      unfold exactList
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [hpow, List.range_add, List.filter_append, List.map_append]
      congr 1
      · have hfilt : (List.range (2 ^ d)).filter (fun i => (mU &&& ((1 <<< 2 ^ d) - 1)).testBit i) =
            (List.range (2 ^ d)).filter (fun i => mU.testBit i) := by
          apply List.filter_congr
          intro i hi
          rw [List.mem_range] at hi
          simp [Nat.one_shiftLeft, hi]
        rw [hfilt]
        apply List.map_congr_left
        intro i hi
        have hir : i < 2 ^ d := List.mem_range.mp (List.mem_filter.mp hi).1
        simp [Nat.one_shiftLeft, hir]
      · rw [List.filter_map, List.map_map]
        have hfilt : (List.range (2 ^ d)).filter ((fun i => mU.testBit i) ∘ (2 ^ d + ·)) =
            (List.range (2 ^ d)).filter (fun i => (mU >>> 2 ^ d).testBit i) := by
          apply List.filter_congr
          intro i _
          simp [Function.comp, Nat.testBit_shiftRight]
        rw [hfilt]
        apply List.map_congr_left
        intro i _
        simp [Function.comp, Nat.testBit_shiftRight, Nat.add_assoc]

private theorem mem_abbaStarts_tail {x : ℕ × ℕ} {rest : List (ℕ × ℕ)} {a : ℕ}
    (h : a ∈ abbaStarts rest) : a ∈ abbaStarts (x :: rest) := by
  rcases x with ⟨u, lu⟩
  unfold abbaStarts
  split
  · split_ifs
    · exact List.mem_cons_of_mem u h
    · exact h
  · exact h

private theorem head_eq_of_next {a b : ℕ} {la lb : ℕ} {rest : List (ℕ × ℕ)}
    (hpw : ((a, la) :: rest).Pairwise (fun p q => p.1 < q.1))
    (hb : (b, lb) ∈ rest)
    (hgap : ∀ p ∈ rest, a < p.1 → b ≤ p.1) :
    ∃ tail, rest = (b, lb) :: tail := by
  cases rest with
  | nil => simp at hb
  | cons p tl =>
    rcases p with ⟨z, lz⟩
    have hpw' := List.pairwise_cons.mp hpw
    have haz : a < z := hpw'.1 (z, lz) (List.mem_cons_self ..)
    have hbz : b ≤ z := hgap (z, lz) (List.mem_cons_self ..) haz
    rcases List.mem_cons.mp hb with heq | hmem
    · exact ⟨tl, by rw [heq]⟩
    · have hpw2 := List.pairwise_cons.mp hpw'.2
      have hzb : z < b := hpw2.1 (b, lb) hmem
      omega

private theorem mem_abbaStarts_of_consecutive {a b c d : ℕ} :
    ∀ (L : List (ℕ × ℕ)),
    L.Pairwise (fun p q => p.1 < q.1) →
    (a, 1) ∈ L → (b, 2) ∈ L → (c, 2) ∈ L → (d, 1) ∈ L →
    a < b → b < c → c < d →
    (∀ p ∈ L, a < p.1 → b ≤ p.1) →
    (∀ p ∈ L, b < p.1 → c ≤ p.1) →
    (∀ p ∈ L, c < p.1 → d ≤ p.1) →
    a ∈ abbaStarts L
  | [], _, ha, _, _, _, _, _, _, _, _, _ => by simp at ha
  | (x, lx) :: rest, hpw, ha, hb, hc, hd, hab, hbc, hcd, gab, gbc, hgapcd => by
    have hpw' := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with heq | ha'
    · cases heq
      have hb' : (b, 2) ∈ rest := by
        rcases List.mem_cons.mp hb with h | h
        · cases h
        · exact h
      obtain ⟨t1, rfl⟩ := head_eq_of_next hpw hb' (fun p hp => gab p (List.mem_cons_of_mem _ hp))
      have hpw1 := hpw'.2
      have hpw1' := List.pairwise_cons.mp hpw1
      have hc' : (c, 2) ∈ t1 := by
        rcases List.mem_cons.mp hc with h | h
        · cases h
        · rcases List.mem_cons.mp h with h2 | h2
          · cases h2; omega
          · exact h2
      obtain ⟨t2, rfl⟩ := head_eq_of_next hpw1 hc'
        (fun p hp => gbc p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      have hpw2 := hpw1'.2
      have hd' : (d, 1) ∈ t2 := by
        rcases List.mem_cons.mp hd with h | h
        · cases h; omega
        · rcases List.mem_cons.mp h with h2 | h2
          · cases h2
          · rcases List.mem_cons.mp h2 with h3 | h3
            · cases h3
            · exact h3
      obtain ⟨t3, rfl⟩ := head_eq_of_next hpw2 hd'
        (fun p hp => hgapcd p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
      simp [abbaStarts]
    · apply mem_abbaStarts_tail
      have hxa : x < a := hpw'.1 (a, 1) ha'
      have hb' : (b, 2) ∈ rest := (List.mem_cons.mp hb).resolve_left (by rintro ⟨⟩; omega)
      have hc' : (c, 2) ∈ rest := (List.mem_cons.mp hc).resolve_left (by rintro ⟨⟩; omega)
      have hd' : (d, 1) ∈ rest := (List.mem_cons.mp hd).resolve_left (by rintro ⟨⟩; omega)
      exact mem_abbaStarts_of_consecutive rest hpw'.2 ha' hb' hc' hd' hab hbc hcd
        (fun p hp => gab p (List.mem_cons_of_mem _ hp))
        (fun p hp => gbc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hgapcd p (List.mem_cons_of_mem _ hp))

end Gn31ExclusiveNestedChambersRefute

theorem Conjectures.Cuts.Refute758d5923c94349861443e2ba : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let R := fun i : ℕ => (Finset.range (n+2*i)).filter
        (fun p => 5 ≤ p ∧ Nat.Prime p ∧ 5 ≤ n+2*i-p ∧ Nat.Prime (n+2*i-p))
      let U := R 0 ∪ R 1
      let C := fun x y : ℕ => x < y ∧ ∀ z ∈ U, x < z → y ≤ z
      ∃ m : ℕ, n ≤ 2*(Nat.log 2 k)*k^2*m ∧ ∃ a b c d : ℕ → ℕ,
        (∀ i : ℕ, i < m → a i ∈ R 0 ∧ a i ∉ R 1 ∧ b i ∈ R 1 ∧ b i ∉ R 0 ∧
          c i ∈ R 1 ∧ c i ∉ R 0 ∧ d i ∈ R 0 ∧ d i ∉ R 1 ∧
          C (a i) (b i) ∧ C (b i) (c i) ∧ C (c i) (d i)) ∧
        ∀ i : ℕ, i+1 < m → d i < a (i+1)) := by
  intro H
  have hlog1 : Nat.log 2 263340 = 18 := by decide +kernel
  have hlog2 : Nat.log 2 18 = 4 := by decide +kernel
  obtain ⟨m, hm, a, b, c, d, hquad, hsep⟩ := H 263340 (by decide) ⟨131670, rfl⟩
  rw [hlog1, hlog2] at hm
  set R0 : Finset ℕ := (Finset.range (263340 + 2 * 0)).filter
    (fun p => 5 ≤ p ∧ Nat.Prime p ∧ 5 ≤ 263340 + 2 * 0 - p ∧ Nat.Prime (263340 + 2 * 0 - p))
  set R1 : Finset ℕ := (Finset.range (263340 + 2 * 1)).filter
    (fun p => 5 ≤ p ∧ Nat.Prime p ∧ 5 ≤ 263340 + 2 * 1 - p ∧ Nat.Prime (263340 + 2 * 1 - p))
  have hR0 : ∀ p, p ∈ R0 ↔ Gn31ExclusiveNestedChambersRefute.maskR0.testBit p = true := by
    intro p
    simp only [R0, Finset.mem_filter, Finset.mem_range, Gn31ExclusiveNestedChambersRefute.testBit_maskR0,
      mul_zero, add_zero]
    tauto
  have hR1 : ∀ p, p ∈ R1 ↔ Gn31ExclusiveNestedChambersRefute.maskR1.testBit p = true := by
    intro p
    have h2 : 263340 + 2 * 1 = 263342 := rfl
    simp only [R1, h2, Finset.mem_filter, Finset.mem_range, Gn31ExclusiveNestedChambersRefute.testBit_maskR1]
    tauto
  have hU : ∀ p, p ∈ R0 ∪ R1 ↔ Gn31ExclusiveNestedChambersRefute.maskU.testBit p = true := by
    intro p
    simp only [Finset.mem_union, hR0, hR1, Gn31ExclusiveNestedChambersRefute.maskU,
      Nat.testBit_or, Bool.or_eq_true]
  set L : List (ℕ × ℕ) := Gn31ExclusiveNestedChambersRefute.exactList 19 0
    Gn31ExclusiveNestedChambersRefute.maskU
    Gn31ExclusiveNestedChambersRefute.maskA
    Gn31ExclusiveNestedChambersRefute.maskB
  have hL_eq : Gn31ExclusiveNestedChambersRefute.extractU 19 0
      Gn31ExclusiveNestedChambersRefute.maskU
      Gn31ExclusiveNestedChambersRefute.maskA
      Gn31ExclusiveNestedChambersRefute.maskB [] = L := by
    simpa [L] using Gn31ExclusiveNestedChambersRefute.extractU_eq 19 0
      Gn31ExclusiveNestedChambersRefute.maskU
      Gn31ExclusiveNestedChambersRefute.maskA
      Gn31ExclusiveNestedChambersRefute.maskB []
  have hL_pw : L.Pairwise (fun p q => p.1 < q.1) := by
    dsimp only [L, Gn31ExclusiveNestedChambersRefute.exactList]
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp (by intro u v huv; dsimp only; omega)
  have hmem_L_fst : ∀ p ∈ L, p.1 ∈ R0 ∪ R1 := by
    intro p hp
    dsimp only [L, Gn31ExclusiveNestedChambersRefute.exactList] at hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    simpa only [Nat.zero_add] using (hU i).mpr (by simpa using (List.mem_filter.mp hi).2)
  have hmem_A : ∀ x, x ∈ R0 → x ∉ R1 → (x, 1) ∈ L := by
    intro x hx0 hx1
    have h0 : Gn31ExclusiveNestedChambersRefute.maskR0.testBit x = true := (hR0 x).mp hx0
    have h1 : Gn31ExclusiveNestedChambersRefute.maskR1.testBit x = false := by
      cases h : Gn31ExclusiveNestedChambersRefute.maskR1.testBit x with
      | false => rfl
      | true => exact absurd ((hR1 x).mpr h) hx1
    have hxlt : x < 2 ^ 19 := by
      have := Gn31ExclusiveNestedChambersRefute.testBit_maskR0.mp h0; omega
    dsimp only [L, Gn31ExclusiveNestedChambersRefute.exactList]
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hxlt, ?_⟩, ?_⟩
    · simp [Gn31ExclusiveNestedChambersRefute.maskU, Nat.testBit_or, h0]
    · simp [Gn31ExclusiveNestedChambersRefute.maskA, Nat.testBit_and, Nat.testBit_xor, h0, h1]
  have hmem_B : ∀ x, x ∈ R1 → x ∉ R0 → (x, 2) ∈ L := by
    intro x hx1 hx0
    have h1 : Gn31ExclusiveNestedChambersRefute.maskR1.testBit x = true := (hR1 x).mp hx1
    have h0 : Gn31ExclusiveNestedChambersRefute.maskR0.testBit x = false := by
      cases h : Gn31ExclusiveNestedChambersRefute.maskR0.testBit x with
      | false => rfl
      | true => exact absurd ((hR0 x).mpr h) hx0
    have hxlt : x < 2 ^ 19 := by
      have := Gn31ExclusiveNestedChambersRefute.testBit_maskR1.mp h1; omega
    dsimp only [L, Gn31ExclusiveNestedChambersRefute.exactList]
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hxlt, ?_⟩, ?_⟩
    · simp [Gn31ExclusiveNestedChambersRefute.maskU, Nat.testBit_or, h1]
    · simp [Gn31ExclusiveNestedChambersRefute.maskA, Gn31ExclusiveNestedChambersRefute.maskB,
        Nat.testBit_and, Nat.testBit_xor, h0, h1]
  have ha_sub : ∀ i ∈ Finset.range m, a i ∈ (Gn31ExclusiveNestedChambersRefute.abbaStarts L).toFinset := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨ha0, ha1, hb1, hb0, hc1, hc0, hd0, hd1, ⟨hab, gab⟩, ⟨hbc, gbc⟩, ⟨hcd, hgapcd⟩⟩ := hquad i hi
    rw [List.mem_toFinset]
    exact Gn31ExclusiveNestedChambersRefute.mem_abbaStarts_of_consecutive L hL_pw
      (hmem_A (a i) ha0 ha1) (hmem_B (b i) hb1 hb0)
      (hmem_B (c i) hc1 hc0) (hmem_A (d i) hd0 hd1)
      hab hbc hcd
      (fun p hp => gab p.1 (hmem_L_fst p hp))
      (fun p hp => gbc p.1 (hmem_L_fst p hp))
      (fun p hp => hgapcd p.1 (hmem_L_fst p hp))
  have ha_mono : ∀ i j, i < j → j < m → a i < a j := by
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep : a j < a (j + 1) := by
        obtain ⟨_, _, _, _, _, _, _, _, ⟨hab, _⟩, ⟨hbc, _⟩, ⟨hcd, _⟩⟩ := hquad j (by omega)
        have hda := hsep j hjm
        omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
      · exact Nat.lt_trans (ih hlt (by omega)) hstep
      · exact hstep
  have hcard : m ≤ (Gn31ExclusiveNestedChambersRefute.abbaStarts L).length := by
    calc m = (Finset.range m).card := (Finset.card_range m).symm
      _ = ((Finset.range m).image a).card := (Finset.card_image_of_injOn (fun i hi j hj hij => by
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          rcases lt_trichotomy i j with h | rfl | h
          · exact absurd hij (ne_of_lt (ha_mono i j h hj))
          · rfl
          · exact absurd hij.symm (ne_of_lt (ha_mono j i h hi)))).symm
      _ ≤ (Gn31ExclusiveNestedChambersRefute.abbaStarts L).toFinset.card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr ha_sub)
      _ ≤ (Gn31ExclusiveNestedChambersRefute.abbaStarts L).length := List.toFinset_card_le _
  have hlen : (Gn31ExclusiveNestedChambersRefute.abbaStarts L).length = 76 := by
    rw [← hL_eq]
    exact Gn31ExclusiveNestedChambersRefute.abba_len
  omega
