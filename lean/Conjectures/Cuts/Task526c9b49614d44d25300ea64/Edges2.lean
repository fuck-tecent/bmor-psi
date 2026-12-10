import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges1

noncomputable section
namespace Ap2PowSparseScan
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowCheckLaw Ap2PowDensity Ap2PowEndpointRank

private def hit (q P a n : ℕ) : ℕ := if n % q = a ∧ n.Coprime P then 1 else 0
private def before (q P a n : ℕ) := ∑ i ∈ range n, hit q P a i

private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P + n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P + j) = hit q P a j := by
    have e : (P + j) % q = j % q := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    have c : (P + j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j, Nat.gcd_add_self_left]
    simp only [hit, e, c]
  simp only [before, sum_range_add, eq]

private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k * P + r) = k * before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k + 1) * P + r = P + (k * P + r) by ring, periodic q P a _ hd, ih]; ring

private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊ + 1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊ + 1)).filter (fun n => n % q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_, h⟩, c, r⟩; exact ⟨by omega, r, c⟩
      · rintro ⟨h, r, c⟩; exact ⟨⟨by omega, by omega⟩, c, r⟩
  simp only [count, points, eq, card_filter, before, hit]

abbrev M13 : ℕ := 15015
abbrev W48 : ℕ := 48

private theorem lane_and {w i x y : ℕ} : lane w i (x &&& y) = (lane w i x) &&& (lane w i y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hj : j < w <;> simp [hj]

def allOnes48 : ℕ := ones W48 M13
def hitMod (p r : ℕ) : ℕ := (ones (W48 * p) (M13 / p)) <<< (W48 * r)
def notDivMask (p r : ℕ) : ℕ := allOnes48 - hitMod p r

private theorem ones_lt_base {w m : ℕ} (hw : 0 < w) : ones w m < 2 ^ (w * m) := by
  rw [ones_eq w m hw, pow_mul]
  exact word_bound _ _ _ (Nat.two_pow_pos w) (fun _ _ => Nat.one_lt_two_pow hw.ne')

theorem allOnes48_eq : allOnes48 = packed W48 M13 (fun _ => 1) := ones_eq W48 M13 (by decide)

theorem notDivMask_eq {p r : ℕ} (hp : 0 < p) (hd : p ∣ M13) (hr : r < p) :
    notDivMask p r = packed W48 M13 (fun j => if j % p = r then 0 else 1) := by
  have hw0 : 0 < W48 * p := Nat.mul_pos (by decide) hp
  have hp1 : 1 < 2 ^ W48 := by norm_num [W48]
  have hm : M13 = p * (M13 / p) := (Nat.mul_div_cancel' hd).symm
  let f : ℕ → ℕ := fun j => if j % p = r then 1 else 0
  have hf_eq : hitMod p r = packed W48 M13 f := by
    unfold hitMod
    rw [ones_eq (W48 * p) (M13 / p) hw0, Nat.shiftLeft_eq, packed, word, packed, word]
    rw [Finset.sum_mul]
    have step : (∑ i ∈ range (M13 / p), 1 * (2 ^ (W48 * p)) ^ i * 2 ^ (W48 * r)) =
        ∑ j ∈ range M13, f j * (2 ^ W48) ^ j := by
      calc (∑ i ∈ range (M13 / p), 1 * (2 ^ (W48 * p)) ^ i * 2 ^ (W48 * r))
          = ∑ i ∈ range (M13 / p), (2 ^ W48) ^ (p * i + r) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [one_mul, ← pow_mul, ← pow_mul, ← pow_add]
            congr 1; ring
        _ = ∑ j ∈ (range M13).filter (fun j => j % p = r), (2 ^ W48) ^ j := by
            apply Finset.sum_bij (fun i _ => p * i + r)
            · intro i hi
              rw [Finset.mem_filter, Finset.mem_range]
              have him := Finset.mem_range.mp hi
              have hle : p * i + r < p * (M13 / p) := by nlinarith
              refine ⟨hm ▸ hle, ?_⟩
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            · intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_left hp (by omega)
            · intro j hj
              rw [Finset.mem_filter, Finset.mem_range] at hj
              have hm1 : j / p < M13 / p := (Nat.div_lt_iff_lt_mul hp).2 (by rw [mul_comm, ← hm]; exact hj.1)
              refine ⟨j / p, Finset.mem_range.mpr hm1, ?_⟩
              have hdiv := Nat.div_add_mod j p
              rw [hj.2] at hdiv
              exact hdiv
            · intro i _; rfl
        _ = ∑ j ∈ range M13, f j * (2 ^ W48) ^ j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [f]; split_ifs <;> simp
    exact step
  have hle : ∀ i < M13, f i ≤ 1 := fun i _ => by dsimp [f]; split_ifs <;> omega
  rw [notDivMask, allOnes48_eq, hf_eq, pack_sub W48 M13 (fun _ => 1) f hle]
  refine pack_congr _ _ fun i _ => ?_
  dsimp [f]; split_ifs <;> omega

private theorem pack_and_zero_one_aux {w n : ℕ} (wp : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i ≤ 1) (hg : ∀ i < n, g i ≤ 1) :
    packed w n f &&& packed w n g = packed w n (fun i => if f i = 1 ∧ g i = 1 then 1 else 0) := by
  have hp1 : 1 < 2 ^ w := Nat.one_lt_two_pow wp.ne'
  have ffit : Fits w n f := fun i hi => (hf i hi).trans_lt hp1
  have gfit : Fits w n g := fun i hi => (hg i hi).trans_lt hp1
  have hfit : Fits w n (fun i => if f i = 1 ∧ g i = 1 then 1 else 0) := fun i _ => by
    dsimp only; split_ifs; exact hp1; exact Nat.two_pow_pos w
  have b1 : packed w n f < (2 ^ w) ^ n := word_bound _ _ _ (Nat.two_pow_pos w) ffit
  have hlt : packed w n f &&& packed w n g < (2 ^ w) ^ n :=
    Nat.lt_of_le_of_lt Nat.and_le_left b1
  apply extWord wp hlt hfit
  intro i hi
  rw [lane_and, lane_word w n f ffit hi, lane_word w n g gfit hi]
  have f01 := hf i hi
  have g01 := hg i hi
  interval_cases hf_val : f i <;> interval_cases hg_val : g i <;> decide

private theorem pack_and_zero_one (f g : ℕ → ℕ) (hf : ∀ i < M13, f i ≤ 1) (hg : ∀ i < M13, g i ≤ 1) :
    packed W48 M13 f &&& packed W48 M13 g = packed W48 M13 (fun i => if f i = 1 ∧ g i = 1 then 1 else 0) :=
  pack_and_zero_one_aux (by decide : 0 < W48) f g hf hg

def badRem (q p a : ℕ) : ℕ :=
  ((p - (a % p)) * ((q % p) ^ (p - 2) % p)) % p

def deltaWord (q a : ℕ) : ℕ :=
  notDivMask 3 (badRem q 3 a) &&&
  notDivMask 5 (badRem q 5 a) &&&
  notDivMask 7 (badRem q 7 a) &&&
  notDivMask 11 (badRem q 11 a) &&&
  notDivMask 13 (badRem q 13 a)

private theorem dvd_prime_iff_rem {p q a j : ℕ} (hp : p.Prime) (hqp : ¬p ∣ q)
    (hmod : ((q % p) ^ (p - 2) % p * q) % p = 1 % p) :
    p ∣ (q * j + a) ↔ j % p = badRem q p a := by
  have hb : badRem q p a < p := Nat.mod_lt _ hp.pos
  have hcong : (q * badRem q p a + a) % p = 0 := by
    have hmul : (q * (((p - a % p) * ((q % p) ^ (p - 2) % p)) % p)) % p =
        (((q % p) ^ (p - 2) % p * q) % p * (p - a % p)) % p := by
      rw [Nat.mul_mod q (((p - a % p) * ((q % p) ^ (p - 2) % p)) % p), Nat.mod_mod, ← Nat.mul_mod]
      symm
      rw [Nat.mul_mod (((q % p) ^ (p - 2) % p * q) % p) (p - a % p), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; ring
    calc (q * badRem q p a + a) % p
        = ((q * badRem q p a) % p + a % p) % p := Nat.add_mod ..
      _ = ((1 % p * (p - a % p)) % p + a % p) % p := by rw [badRem, hmul, hmod]
      _ = ((p - a % p) + a % p) % p := by
          rw [Nat.mod_eq_of_lt hp.one_lt, one_mul, Nat.mod_add_mod]
      _ = 0 := by
          rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le, Nat.mod_self]
  constructor
  · intro ⟨k, hk⟩
    have h0 : (q * j + a) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨k, hk⟩
    have hsub : p ∣ q * j + a := ⟨k, hk⟩
    have hsub2 : p ∣ q * badRem q p a + a := Nat.dvd_of_mod_eq_zero hcong
    have hd : q * j ≡ q * badRem q p a [MOD p] := by
      have hdiff1 : (q * j + a) % p = (q * badRem q p a + a) % p := by rw [h0, hcong]
      change q * j + a ≡ q * badRem q p a + a [MOD p] at hdiff1
      exact Nat.ModEq.add_right_cancel' a hdiff1
    have hcop : q.Coprime p := (hp.coprime_iff_not_dvd.mpr hqp).symm
    have hm : j ≡ badRem q p a [MOD p] := hd.cancel_left_of_coprime hcop.symm
    exact hm.trans (Nat.mod_eq_of_lt hb)
  · intro hj
    apply Nat.dvd_of_mod_eq_zero
    calc (q * j + a) % p
        = (q * (j % p) + a) % p := by simp [Nat.add_mod, Nat.mul_mod]
      _ = (q * badRem q p a + a) % p := by rw [hj]
      _ = 0 := hcong

private theorem badRem_ok (q a : ℕ) (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (ha : a.Coprime q) (j : ℕ) :
    hit q (q * M13) (a % q) (q * j + a) =
      if j % 3 ≠ badRem q 3 a ∧ j % 5 ≠ badRem q 5 a ∧ j % 7 ≠ badRem q 7 a ∧
         j % 11 ≠ badRem q 11 a ∧ j % 13 ≠ badRem q 13 a then 1 else 0 := by
  have hmodq : (q * j + a) % q = a % q := by rw [Nat.mul_add_mod]
  have hodd : (q * j + a).Coprime q := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  have h2dvd : 2 ∣ q := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : (q * j + a).Coprime 2 := Nat.Coprime.of_dvd_right h2dvd hodd
  have hw_eq : (q * M13) = q * (3 * 5 * 7 * 11 * 13) := rfl
  have c3 : ¬(3 ∣ q) ∧ ((q % 3) ^ (3 - 2) % 3 * q) % 3 = 1 % 3 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have c5 : ¬(5 ∣ q) ∧ ((q % 5) ^ (5 - 2) % 5 * q) % 5 = 1 % 5 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have c7 : ¬(7 ∣ q) ∧ ((q % 7) ^ (7 - 2) % 7 * q) % 7 = 1 % 7 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have c11 : ¬(11 ∣ q) ∧ ((q % 11) ^ (11 - 2) % 11 * q) % 11 = 1 % 11 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have c13 : ¬(13 ∣ q) ∧ ((q % 13) ^ (13 - 2) % 13 * q) % 13 = 1 % 13 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have r3 := dvd_prime_iff_rem (by decide : Nat.Prime 3) c3.1 c3.2 (j := j) (a := a)
  have r5 := dvd_prime_iff_rem (by decide : Nat.Prime 5) c5.1 c5.2 (j := j) (a := a)
  have r7 := dvd_prime_iff_rem (by decide : Nat.Prime 7) c7.1 c7.2 (j := j) (a := a)
  have r11 := dvd_prime_iff_rem (by decide : Nat.Prime 11) c11.1 c11.2 (j := j) (a := a)
  have r13 := dvd_prime_iff_rem (by decide : Nat.Prime 13) c13.1 c13.2 (j := j) (a := a)
  have hcop : (q * j + a).Coprime (q * M13) ↔
      j % 3 ≠ badRem q 3 a ∧ j % 5 ≠ badRem q 5 a ∧ j % 7 ≠ badRem q 7 a ∧
      j % 11 ≠ badRem q 11 a ∧ j % 13 ≠ badRem q 13 a := by
    rw [hw_eq, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    have cp (p : ℕ) (hp : p.Prime) : (q * j + a).Coprime p ↔ ¬(p ∣ q * j + a) :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    rw [cp 3 (by decide), cp 5 (by decide), cp 7 (by decide), cp 11 (by decide), cp 13 (by decide)]
    rw [r3, r5, r7, r11, r13]
    simp only [ne_eq]
    exact ⟨fun ⟨_, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨hodd, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩⟩
  simp only [hit, hmodq, true_and, hcop]

theorem deltaWord_eq (q a : ℕ) (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (ha : a < q) (hc : a.Coprime q) :
    deltaWord q a = packed W48 M13 (fun j => if (q * j + a).Coprime (q * M13) then 1 else 0) := by
  have m3 := notDivMask_eq (by decide : 0 < 3) (by decide) (Nat.mod_lt _ (by decide : 0 < 3))
    (r := badRem q 3 a)
  have m5 := notDivMask_eq (by decide : 0 < 5) (by decide) (Nat.mod_lt _ (by decide : 0 < 5))
    (r := badRem q 5 a)
  have m7 := notDivMask_eq (by decide : 0 < 7) (by decide) (Nat.mod_lt _ (by decide : 0 < 7))
    (r := badRem q 7 a)
  have m11 := notDivMask_eq (by decide : 0 < 11) (by decide) (Nat.mod_lt _ (by decide : 0 < 11))
    (r := badRem q 11 a)
  have m13 := notDivMask_eq (by decide : 0 < 13) (by decide) (Nat.mod_lt _ (by decide : 0 < 13))
    (r := badRem q 13 a)
  have ble : ∀ (r p j : ℕ), (if j % p = r then 0 else 1) ≤ 1 := fun _ _ _ => by split_ifs <;> omega
  rw [deltaWord, m3, m5, m7, m11, m13]
  rw [pack_and_zero_one _ _ (fun j _ => ble _ 3 j) (fun j _ => ble _ 5 j)]
  rw [pack_and_zero_one _ _ (fun j _ => by split_ifs <;> omega) (fun j _ => ble _ 7 j)]
  rw [pack_and_zero_one _ _ (fun j _ => by split_ifs <;> omega) (fun j _ => ble _ 11 j)]
  rw [pack_and_zero_one _ _ (fun j _ => by split_ifs <;> omega) (fun j _ => ble _ 13 j)]
  refine pack_congr _ _ fun j _ => ?_
  have hbb := badRem_ok q a hq hc j
  simp only [hit, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, true_and, ne_eq] at hbb
  rw [hbb]
  by_cases h3 : j % 3 = badRem q 3 a <;>
    by_cases h5 : j % 5 = badRem q 5 a <;>
    by_cases h7 : j % 7 = badRem q 7 a <;>
    by_cases h11 : j % 11 = badRem q 11 a <;>
    by_cases h13 : j % 13 = badRem q 13 a <;>
    simp [h3, h5, h7, h11, h13]

def idx48 : ℕ := prefixW W48 M13 allOnes48 - allOnes48

def resScanOK (q T E a : ℕ) : Bool :=
  let P := q * M13
  let dw := deltaWord q a
  let v1 := prefixW W48 M13 dw
  let v0 := v1 - dw
  let linL := idx48 * (T * q)
  let pv0 := v0 * P
  let pv1 := v1 * P
  decide (lane W48 (M13 - 1) v1 = T) &&
  allLeW W48 M13 pv0 (linL + allOnes48 * E) &&
  allLeW W48 M13 (linL + allOnes48 * (T * a)) (pv0 + allOnes48 * E) &&
  allLeW W48 M13 pv1 (linL + allOnes48 * (T * a + E)) &&
  allLeW W48 M13 (linL + allOnes48 * (T * q)) (pv1 + allOnes48 * E)

def swarScanOK (q T E : ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) || resScanOK q T E a

theorem swarScan_sound {q T E : ℕ} (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (hT : T = 5760) (hE : E < 2 ^ 30) (ok : swarScanOK q T E = true) :
    ErrorBound q (q * M13) ((T : ℝ) / (q * M13)) ((E : ℝ) / (q * M13)) := by
  have hq1 : 1 < q := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have hq0 : 0 < q := by omega
  have hP1 : 1 < q * M13 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13]
  have hd : q ∣ q * M13 := dvd_mul_right _ _
  intro a ha hc t ht
  have chk := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || resScanOK q T E a) = true at chk
  have hrs := (Bool.or_eq_true_iff.mp chk).resolve_left (by simp [hc])
  simp only [resScanOK, Bool.and_eq_true, decide_eq_true_eq] at hrs
  obtain ⟨⟨⟨⟨hlast, h1⟩, h2⟩, h3⟩, h4⟩ := hrs
  let P := q * M13
  let g : ℕ → ℕ := fun j => if (q * j + a).Coprime P then 1 else 0
  have hg01 : ∀ j, g j ≤ 1 := fun j => by dsimp [g]; split_ifs <;> omega
  have hdw : deltaWord q a = packed W48 M13 g := deltaWord_eq q a hq ha hc
  have hM13_eq : M13 = 15015 := rfl
  have hW48_sub : 2 ^ W48 - 1 = 281474976710655 := by norm_num [W48]
  have hg_tot : total g M13 < 2 ^ W48 - 1 := by
    have := total_cap (fun j _ => hg01 j) (n := M13)
    omega
  have hv1 : prefixW W48 M13 (deltaWord q a) = packed W48 M13 (cumulative g) := by
    rw [hdw]; exact prefix_eq (by decide) g M13 hg_tot
  have hW47_eq : 2 ^ (W48 - 1) = 140737488355328 := by norm_num [W48]
  have hcf_lt : ∀ i < M13, cumulative g i < 2 ^ (W48 - 1) := fun i hi => by
    have := total_cap (fun j _ => hg01 j) (n := i + 1)
    dsimp [cumulative]; omega
  have hv0 : prefixW W48 M13 (deltaWord q a) - deltaWord q a = packed W48 M13 (total g) := by
    rw [hv1, hdw, pack_sub W48 M13 (cumulative g) g (fun i _ => by simp [cumulative, total, sum_range_succ])]
    refine pack_congr _ _ fun i _ => ?_
    simp [cumulative, total, sum_range_succ]
  have hone_tot : total (fun _ => 1) M13 < 2 ^ W48 - 1 := by
    have := @total_cap (fun _ => 1) M13 1 (fun _ _ => le_rfl)
    omega
  have hidx : idx48 = packed W48 M13 id := by
    rw [idx48, allOnes48_eq, prefix_eq (by decide) (fun _ => 1) M13 hone_tot,
      pack_sub W48 M13 (cumulative (fun _ => 1)) (fun _ => 1) (fun i _ => by simp [cumulative, total, sum_range_succ])]
    refine pack_congr _ _ fun i _ => ?_
    simp [cumulative, total]
  have hcum_fit : Fits W48 M13 (cumulative g) := fun i hi => (hcf_lt i hi).trans (by norm_num [W48])
  have hlast_val : cumulative g (M13 - 1) = T := by
    rw [hv1, lane_word W48 M13 (cumulative g) hcum_fit (by norm_num [M13])] at hlast
    exact hlast
  -- Link before q P a (q * j + r) with total g j / cumulative g j
  have hhit_block (j u : ℕ) (hu : u < q) :
      hit q P a (q * j + u) = if u = a then g j else 0 := by
    by_cases he : u = a
    · subst he; simp [hit, g, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    · simp only [hit, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, he, false_and, ↓reduceIte, if_neg he]
  have hblock (j : ℕ) : before q P a (q * (j + 1)) = before q P a (q * j) + g j := by
    rw [show q * (j + 1) = q * j + q by ring, before, sum_range_add]
    have hsum : (∑ u ∈ range q, hit q P a (q * j + u)) = g j := by
      calc (∑ u ∈ range q, hit q P a (q * j + u))
          = ∑ u ∈ range q, (if u = a then g j else 0) :=
            Finset.sum_congr rfl fun u hu => hhit_block j u (Finset.mem_range.mp hu)
        _ = g j := by simp [ha]
    exact congrArg (before q P a (q * j) + ·) hsum
  have hbefore_total (j : ℕ) : before q P a (q * j) = total g j := by
    induction j with
    | zero => simp [before, total]
    | succ j ih => rw [hblock, ih]; unfold total; rw [sum_range_succ]
  have hbefore_mid (j u : ℕ) (hu : u < q) :
      before q P a (q * j + u + 1) = if u < a then total g j else cumulative g j := by
    rw [before, Nat.add_assoc (q * j) u 1, sum_range_add]
    have hpref : (∑ x ∈ range (u + 1), hit q P a (q * j + x)) = if u < a then 0 else g j := by
      have hsub : ∀ x ∈ range (u + 1), hit q P a (q * j + x) = if x = a then g j else 0 :=
        fun x hx => hhit_block j x (by have := Finset.mem_range.mp hx; omega)
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
      by_cases hlt : u < a
      · have hnot : a ∉ range (u + 1) := by simp; omega
        simp [hlt, hnot]
      · have hin : a ∈ range (u + 1) := by simp; omega
        simp [hlt, hin]
    have hb_eq : (∑ i ∈ range (q * j), hit q P a i) = before q P a (q * j) := rfl
    rw [hb_eq, hbefore_total j, hpref]
    split_ifs <;> simp [cumulative, total, sum_range_succ]
  have hperiod : before q P a P = T := by
    have hm_eq : M13 = (M13 - 1) + 1 := by norm_num [M13]
    rw [show P = q * M13 from rfl, hbefore_total M13, hm_eq]
    exact hlast_val
  -- Unpack 4 allLeW bounds
  have P_le : P ≤ 960960 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13]
  have q_le : q ≤ 64 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
  have htq : ∀ j, total g j ≤ cumulative g j := fun j => by simp [cumulative, total, sum_range_succ]
  have hcm : ∀ i < M13, cumulative g i ≤ 15015 := fun i _ =>
    le_trans (total_cap (fun j _ => hg01 j) (n := i + 1)) (by norm_num [M13]; omega)
  have hE_lt : E < 1073741824 := lt_of_lt_of_le hE (by norm_num)
  have f0_small : ∀ i < M13, P * total g i < 2 ^ (W48 - 1) := fun i hi => by
    have h1 : total g i ≤ 15015 := le_trans (htq i) (hcm i hi)
    have : P * total g i ≤ 960960 * 15015 := Nat.mul_le_mul P_le h1
    omega
  have f1_small : ∀ i < M13, P * cumulative g i < 2 ^ (W48 - 1) := fun i hi => by
    have h1 : cumulative g i ≤ 15015 := hcm i hi
    have : P * cumulative g i ≤ 960960 * 15015 := Nat.mul_le_mul P_le h1
    omega
  have l0_small : ∀ i < M13, T * q * i + E < 2 ^ (W48 - 1) := fun i hi => by
    have : T * q * i ≤ 5760 * 64 * 15015 := by subst hT; nlinarith only [q_le, hi, hM13_eq]
    omega
  have l1_small : ∀ i < M13, T * q * i + T * a < 2 ^ (W48 - 1) := fun i hi => by
    have : T * q * i + T * a ≤ 5760 * 64 * 15015 + 5760 * 64 := by
      subst hT; nlinarith only [q_le, ha, hi, hM13_eq]
    omega
  have l2_small : ∀ i < M13, T * q * i + (T * a + E) < 2 ^ (W48 - 1) := fun i hi => by
    have : T * q * i + T * a ≤ 5760 * 64 * 15015 + 5760 * 64 := by
      subst hT; nlinarith only [q_le, ha, hi, hM13_eq]
    omega
  have l3_small : ∀ i < M13, T * q * i + T * q < 2 ^ (W48 - 1) := fun i hi => by
    have : T * q * i + T * q ≤ 5760 * 64 * 15015 + 5760 * 64 := by
      subst hT; nlinarith only [q_le, hi, hM13_eq]
    omega
  have r0_small : ∀ i < M13, P * total g i + E < 2 ^ (W48 - 1) := fun i hi => by
    have h1 : total g i ≤ 15015 := le_trans (htq i) (hcm i hi)
    have : P * total g i ≤ 960960 * 15015 := Nat.mul_le_mul P_le h1
    omega
  have r1_small : ∀ i < M13, P * cumulative g i + E < 2 ^ (W48 - 1) := fun i hi => by
    have h1 : cumulative g i ≤ 15015 := hcm i hi
    have : P * cumulative g i ≤ 960960 * 15015 := Nat.mul_le_mul P_le h1
    omega
  have hP_def : P = q * M13 := rfl
  rw [← hP_def] at h1 h2 h3 h4
  rw [hv0, hidx, allOnes48_eq] at h1 h2
  rw [hv1, hidx, allOnes48_eq] at h3 h4
  simp only [pack_scale, pack_add, one_mul] at h1 h2 h3 h4
  have f0_small' : ∀ j < M13, total g j * P < 2 ^ (W48 - 1) := fun j hj => by
    rw [Nat.mul_comm]; exact f0_small j hj
  have f1_small' : ∀ j < M13, cumulative g j * P < 2 ^ (W48 - 1) := fun j hj => by
    rw [Nat.mul_comm]; exact f1_small j hj
  have r0_small' : ∀ j < M13, total g j * P + E < 2 ^ (W48 - 1) := fun j hj => by
    rw [Nat.mul_comm]; exact r0_small j hj
  have r1_small' : ∀ j < M13, cumulative g j * P + E < 2 ^ (W48 - 1) := fun j hj => by
    rw [Nat.mul_comm]; exact r1_small j hj
  have b1 : ∀ i < M13, P * total g i ≤ T * q * i + E := by
    intro i hi
    have h := @of_allLeW W48 M13 (by decide) (fun j => total g j * P) (fun j => id j * (T * q) + E)
      f0_small' (fun j hj => by dsimp only [id]; rw [Nat.mul_comm j]; exact l0_small j hj) h1 i hi
    dsimp only [id] at h
    rw [Nat.mul_comm P, Nat.mul_comm (T * q) i]; exact h
  have b2 : ∀ i < M13, T * q * i + T * a ≤ P * total g i + E := by
    intro i hi
    have h := @of_allLeW W48 M13 (by decide) (fun j => id j * (T * q) + T * a) (fun j => total g j * P + E)
      (fun j hj => by dsimp only [id]; rw [Nat.mul_comm j]; exact l1_small j hj) r0_small' h2 i hi
    dsimp only [id] at h
    rw [Nat.mul_comm P, Nat.mul_comm (T * q) i]; exact h
  have b3 : ∀ i < M13, P * cumulative g i ≤ T * q * i + (T * a + E) := by
    intro i hi
    have h := @of_allLeW W48 M13 (by decide) (fun j => cumulative g j * P) (fun j => id j * (T * q) + (T * a + E))
      f1_small' (fun j hj => by dsimp only [id]; rw [Nat.mul_comm j]; exact l2_small j hj) h3 i hi
    dsimp only [id] at h
    rw [Nat.mul_comm P, Nat.mul_comm (T * q) i]; exact h
  have b4 : ∀ i < M13, T * q * i + T * q ≤ P * cumulative g i + E := by
    intro i hi
    have h := @of_allLeW W48 M13 (by decide) (fun j => id j * (T * q) + T * q) (fun j => cumulative g j * P + E)
      (fun j hj => by dsimp only [id]; rw [Nat.mul_comm j]; exact l3_small j hj) r1_small' h4 i hi
    dsimp only [id] at h
    rw [Nat.mul_comm P, Nat.mul_comm (T * q) i]; exact h
  let m := ⌊t⌋₊
  let k := m / P
  let r := m % P
  have hm : k * P + r = m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  let j := r / q
  let u := r % q
  have hju : q * j + u = r := Nat.div_add_mod r q
  have hu : u < q := Nat.mod_lt r hq0
  have hj : j < M13 := (Nat.div_lt_iff_lt_mul hq0).2 (by simpa [P, mul_comm q M13] using hr)
  have he : before q P a (m + 1) = k * T + before q P a (r + 1) := by
    rw [← hm, Nat.add_assoc, cycles _ _ _ _ _ hd, hperiod]
  have hmid : before q P a (r + 1) = if u < a then total g j else cumulative g j := by
    rw [← hju]; exact hbefore_mid j u hu
  have edges : P * before q P a (r + 1) ≤ T * r + E ∧ T * (r + 1) ≤ P * before q P a (r + 1) + E := by
    rw [hmid]
    by_cases hua : u < a
    · rw [ite_eq_left hua]
      have p1 := b1 j hj
      have p2 := b2 j hj
      constructor
      · have hTq : T * q * j ≤ T * r := by
          rw [← hju, Nat.mul_add, Nat.mul_assoc]; exact Nat.le_add_right _ _
        exact p1.trans (Nat.add_le_add_right hTq E)
      · have hr1 : r + 1 ≤ q * j + a := by omega
        have hmul := (Nat.mul_le_mul_left T hr1).trans_eq (by ring : T * (q * j + a) = T * q * j + T * a)
        exact hmul.trans p2
    · rw [ite_eq_right hua]
      have p3 := b3 j hj
      have p4 := b4 j hj
      constructor
      · have hTa : T * q * j + T * a ≤ T * r := by
          have : q * j + a ≤ r := by omega
          exact ((by ring : T * q * j + T * a = T * (q * j + a)) ▸ Nat.mul_le_mul_left T this)
        exact p3.trans (by omega)
      · have hr1 : r + 1 ≤ q * j + q := by omega
        have hmul := (Nat.mul_le_mul_left T hr1).trans_eq (by ring : T * (q * j + q) = T * q * j + T * q)
        exact hmul.trans p4
  have bb : P * before q P a (m + 1) ≤ T * m + E ∧ T * (m + 1) ≤ P * before q P a (m + 1) + E := by
    rw [he, ← hm]
    obtain ⟨low, high⟩ := edges
    constructor <;> nlinarith only [low, high]
  have hp : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have e1 : (P : ℝ) * (before q P a (m + 1) : ℝ) ≤ (T : ℝ) * m + E := by exact_mod_cast bb.1
  have e2 : (T : ℝ) * ((m : ℝ) + 1) ≤ (P : ℝ) * (before q P a (m + 1) : ℝ) + E := by exact_mod_cast bb.2
  have tm : (m : ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hPR : (q : ℝ) * (M13 : ℝ) = (P : ℝ) := by dsimp [P]; push_cast; rfl
  rw [count_eq _ _ _ hP1, hPR]
  change |(before q P a (m + 1) : ℝ) - _ * t| ≤ _
  rw [abs_le]
  constructor
  · field_simp [hp.ne']
    nlinarith only [e2, mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)]
  · field_simp [hp.ne']
    nlinarith only [e1, mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)]

end Ap2PowSparseScan

namespace Ap2PowShortMass
open Ap2PowBinTransfer Finset

def lo (R q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j),
    lowWeight R k i * (count q B bin k c i : ℝ)

def hi (R q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), highWeight R k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1 : ℝ) ^ m / (m + 1 : ℝ)

def bound (R : ℕ) (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range Ap2PowLogShort.terms, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi R q B bin (m + 1) c j else lo R q B bin (m + 1) c j)

theorem short_mass_bounds {R q B c x j : ℕ} (hR : 0 < R) (hB : 1 ≤ B) (hx : 0 < x)
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (jl : (j : ℝ) / R ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / R) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n => n % q = c % q), ∑ m ∈ range Ap2PowLogShort.terms,
      (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (Ap2PowLogShort.atoms B ^ (m + 1)) n
    bound R false q B bin c j ≤ mass ∧ mass ≤ bound R true q B bin c j := by
  dsimp only
  let f := (range (x + 1)).filter (fun n => n % q = c % q)
  let v := fun m => ∑ n ∈ f, Real.log n * (Ap2PowLogShort.atoms B ^ (m + 1)) n
  let sm := fun n : ℕ => ∑ m ∈ range Ap2PowLogShort.terms,
    (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (Ap2PowLogShort.atoms B ^ (m + 1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range Ap2PowLogShort.terms, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound R false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound R true q B bin c j
  rw [eq]
  have H (m : ℕ) (_hm : m ∈ range Ap2PowLogShort.terms) :
      lo R q B bin (m + 1) c j ≤ v m ∧ v m ≤ hi R q B bin (m + 1) c j :=
    weighted_power_bounds (q := q) (c := c) hR hB hx good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end Ap2PowShortMass

namespace Ap2PowNode
open Ap2PowLogShort Ap2PowWheelCertificate Ap2PowLong Ap2PowDensity
open Ap2PowBinTransfer (binGood)
open Ap2PowSharpLong (AtEndpoint)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem sharp_bounds {R q B x a j : ℕ} {ρ E E₀ D : ℝ} (hR : 0 < R) (hq : 0 < q)
    (hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 67 * E + 50 * E₀ ≤ 50 * D) (power : x ^ 33 ≤ B ^ 50) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 37 ^ (terms + 1))
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (jl : (j : ℝ) / R ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / R) :
    let center := ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs B x).card : ℝ) * (D * Real.log x)
    Ap2PowShortMass.bound R false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ Ap2PowShortMass.bound R true q B bin a j + center + err + 11 * Real.log x := by
  intro center err
  have hb := Ap2PowShortMass.short_mass_bounds (q := q) (c := a) hR hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := Ap2PowSharpLong.total hq hqc ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change Ap2PowShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ Ap2PowShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end Ap2PowNode

namespace Ap2PowShortInt
open Finset Ap2PowBoxes Ap2PowBinTransfer Ap2PowShortMass Ap2PowEdges

def row (R q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), i * count q B (logBin R) k a i : ℕ) : ℤ),
    ((∑ i ∈ range (j + 1), (i + k) * count q B (logBin R) k a i : ℕ) : ℤ)⟩

private theorem row_endpoints {R : ℕ} (hR : 0 < R) (q B k a j : ℕ) :
    ((row R q B k a j).lo : ℝ) = (R : ℝ) * lo R q B (logBin R) k a j ∧
    ((row R q B k a j).hi : ℝ) = (R : ℝ) * hi R q B (logBin R) k a j := by
  have hRn : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  constructor <;> simp only [row, lo, hi, lowWeight, highWeight, Int.cast_natCast, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_add, Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> field_simp [hRn]

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 840 | 1 => -420 | 2 => 280 | 3 => -210 | 4 => 168 | 5 => -140 | 6 => 120 | 7 => -105 | _ => 0

def shortBox (R q B a j : ℕ) := sum (range Ap2PowLogShort.terms) (fun m => times (coeff m) (row R q B (m + 1) a j))

private theorem signed_endpoints {R : ℕ} {b : Box} {l u : ℝ} (hl : (b.lo : ℝ) = (R : ℝ) * l)
    (hu : (b.hi : ℝ) = (R : ℝ) * u) {m : ℕ} (hm : m < Ap2PowLogShort.terms) :
    ((times (coeff m) b).lo : ℝ) = (840 * (R : ℝ)) * (shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi : ℝ) = (840 * (R : ℝ)) * (shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  change m < 8 at hm
  interval_cases m <;> norm_num [coeff, shortWeight, times, hl, hu] <;> constructor <;> ring

theorem endpoints {R : ℕ} (hR : 0 < R) (q B a j : ℕ) :
    ((shortBox R q B a j).lo : ℝ) = (840 * (R : ℝ)) * bound R false q B (logBin R) a j ∧
    ((shortBox R q B a j).hi : ℝ) = (840 * (R : ℝ)) * bound R true q B (logBin R) a j := by
  have pt (m : ℕ) (hm : m ∈ range Ap2PowLogShort.terms) :=
    signed_endpoints (R := R) (row_endpoints hR q B (m + 1) a j).1 (row_endpoints hR q B (m + 1) a j).2 (mem_range.mp hm)
  simp only [shortBox, sum, Int.cast_sum, bound, Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1), sum_congr rfl (fun m hm => (pt m hm).2)⟩

end Ap2PowShortInt

namespace Ap2PowCoarsePair
open Finset Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowEdges Ap2PowShortInt Ap2PowBoxes Ap2PowLogShort

def splitL {B p r : ℕ} (t : Tuple B (p + r)) : Tuple B p := fun i => t (Fin.castAdd r i)
def splitR {B p r : ℕ} (t : Tuple B (p + r)) : Tuple B r := fun j => t (Fin.natAdd p j)

private def mergeTuple {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) : Tuple B (p + r) :=
  Fin.append a b

private theorem splitL_merge {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitL (mergeTuple a b) = a := by
  funext i; simp [splitL, mergeTuple, Fin.append_left]

private theorem splitR_merge {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitR (mergeTuple a b) = b := by
  funext j; simp [splitR, mergeTuple, Fin.append_right]

private theorem merge_split {B p r : ℕ} (t : Tuple B (p + r)) :
    mergeTuple (splitL t) (splitR t) = t := by
  funext k
  by_cases h : k.val < p
  · simp [mergeTuple, splitL, Fin.append, Fin.addCases, h]
  · simp [mergeTuple, splitR, Fin.append, Fin.addCases, h]

private theorem product_split {B p r : ℕ} (t : Tuple B (p + r)) :
    product t = product (splitL t) * product (splitR t) := by
  simp only [product, splitL, splitR, Fin.prod_univ_add]

private theorem index_split {B p r : ℕ} (bin : ℕ → ℕ) (t : Tuple B (p + r)) :
    index bin t = index bin (splitL t) + index bin (splitR t) := by
  simp only [index, splitL, splitR, Fin.sum_univ_add]

def pairIndex (s : ℕ) (bin : ℕ → ℕ) {B p r : ℕ} (t : Tuple B (p + r)) : ℕ :=
  index bin (splitL t) / s + index bin (splitR t) / s

private theorem span {B p r s : ℕ} (hs : 0 < s) (b : ℕ → ℕ) (t : Tuple B (p + r)) :
    s * pairIndex s b t ≤ index b t ∧
      index b t + (p + r) ≤ s * pairIndex s b t + (2 * s - 2 + (p + r)) := by
  have hA := Nat.div_add_mod (index b (splitL t)) s
  have rA := Nat.mod_lt (index b (splitL t)) hs
  have hB := Nat.div_add_mod (index b (splitR t)) s
  have rB := Nat.mod_lt (index b (splitR t)) hs
  have hs1 : 1 ≤ s := hs
  rw [index_split, pairIndex, Nat.mul_add]
  omega

def lowerRaw (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) :=
  ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), i * count q B bin k a i
def upperRaw (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) :=
  ∑ i ∈ range (j + 1), (i + k) * count q B bin k a i

private theorem weights_raw (q B : ℕ) (bin : ℕ → ℕ) (k a : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ S, w i * count q B bin k a i =
      ∑ t : Tuple B k, if index bin t ∈ S ∧ product t % q = a % q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : product t % q = a % q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

def coarsenCount (q B : ℕ) (bin : ℕ → ℕ) (s k c b : ℕ) : ℕ :=
  ∑ m ∈ Ico (s * b) (s * b + s), count q B bin k c m

theorem coarsenCount_tuples {s : ℕ} (hs : 0 < s) (q B : ℕ) (bin : ℕ → ℕ) (k c b : ℕ) :
    coarsenCount q B bin s k c b =
      ∑ t : Tuple B k, if index bin t / s = b ∧ product t % q = c % q then 1 else 0 := by
  classical
  simp only [coarsenCount, count_tuples]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : product t % q = c % q
  · have hm : index bin t ∈ Ico (s * b) (s * b + s) ↔ index bin t / s = b := by
      rw [mem_Ico]
      constructor
      · intro ⟨lo, hi⟩
        have hd := Nat.div_add_mod (index bin t) s
        have hm := Nat.mod_lt (index bin t) hs
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : index bin t / s + 1 ≤ b := hlt
          have hmul := Nat.mul_le_mul_left s hlt'
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        · have hgt' : b + 1 ≤ index bin t / s := hgt
          have hmul := Nat.mul_le_mul_left s hgt'
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      · intro hd
        subst hd
        have := Nat.div_add_mod (index bin t) s
        have := Nat.mod_lt (index bin t) hs
        omega
    simp [hc, Finset.sum_ite_eq', hm]
  · simp [hc]

def pairConvCount (q B : ℕ) (bin : ℕ → ℕ) (s p r c i : ℕ) : ℕ :=
  ∑ i1 ∈ range (i + 1), ∑ c1 ∈ range q, ∑ c2 ∈ range q,
    if (c1 * c2) % q = c % q then
      coarsenCount q B bin s p c1 i1 * coarsenCount q B bin s r c2 (i - i1)
    else 0

theorem pairConvCount_tuples {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (B : ℕ) (bin : ℕ → ℕ) (p r c i : ℕ) :
    pairConvCount q B bin s p r c i =
      ∑ t : Tuple B (p + r), if pairIndex s bin t = i ∧ product t % q = c % q then 1 else 0 := by
  classical
  have splitEq : (∑ t : Tuple B (p + r), if pairIndex s bin t = i ∧ product t % q = c % q then 1 else 0) =
      ∑ a : Tuple B p, ∑ b : Tuple B r,
        if index bin a / s + index bin b / s = i ∧ (product a * product b) % q = c % q then 1 else 0 := by
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (⟨fun t => (splitL t, splitR t), fun ab => mergeTuple ab.1 ab.2,
      merge_split, fun ab => Prod.ext (splitL_merge ab.1 ab.2) (splitR_merge ab.1 ab.2)⟩)
    intro t
    dsimp only [Equiv.coe_fn_mk]
    simp only [pairIndex, product_split]
  rw [splitEq]
  simp only [pairConvCount, coarsenCount_tuples hs]
  have expand_inner : ∀ i1 c1 c2,
      (∑ a : Tuple B p, if index bin a / s = i1 ∧ product a % q = c1 % q then 1 else 0) *
      (∑ b : Tuple B r, if index bin b / s = i - i1 ∧ product b % q = c2 % q then 1 else 0) =
      ∑ a : Tuple B p, ∑ b : Tuple B r,
        if index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
           product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0 := by
    intro i1 c1 c2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp_all
  simp_rw [expand_inner]
  have lift1 : ∀ (P : Prop) [Decidable P] (f : Tuple B p → ℕ),
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := fun P _ f => by
    by_cases h : P <;> simp [h]
  have lift2 : ∀ (P : Prop) [Decidable P] (f : Tuple B r → ℕ),
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := fun P _ f => by
    by_cases h : P <;> simp [h]
  have swap1 : ∀ i1 c1, (∑ c2 ∈ range q, if (c1 * c2) % q = c % q then
      ∑ a : Tuple B p, ∑ b : Tuple B r,
        if index bin a / s = i1 ∧ index bin b / s = i - i1 ∧ product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0
      else 0) =
      ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ c2 ∈ range q,
        if (c1 * c2) % q = c % q ∧ index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
           product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0 := by
    intro i1 c1
    simp_rw [lift1, lift2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c2 _ => ?_
    by_cases h0 : (c1 * c2) % q = c % q <;> simp [h0]
  simp_rw [swap1]
  have swapA : ∀ i1, (∑ c1 ∈ range q, ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ c2 ∈ range q,
      if (c1 * c2) % q = c % q ∧ index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
         product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0) =
      ∑ a : Tuple B p, ∑ c1 ∈ range q, ∑ b : Tuple B r, ∑ c2 ∈ range q,
        if (c1 * c2) % q = c % q ∧ index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
           product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0 :=
    fun _ => Finset.sum_comm
  simp_rw [swapA]
  rw [Finset.sum_comm]
  calc _ = ∑ a : Tuple B p, ∑ i1 ∈ range (i + 1), ∑ b : Tuple B r, ∑ c1 ∈ range q, ∑ c2 ∈ range q,
        if (c1 * c2) % q = c % q ∧ index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
           product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
    _ = ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ i1 ∈ range (i + 1), ∑ c1 ∈ range q, ∑ c2 ∈ range q,
        if (c1 * c2) % q = c % q ∧ index bin a / s = i1 ∧ index bin b / s = i - i1 ∧
           product a % q = c1 % q ∧ product b % q = c2 % q then 1 else 0 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Tuple B p, ∑ b : Tuple B r,
        if index bin a / s + index bin b / s = i ∧ (product a * product b) % q = c % q then 1 else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hpa : product a % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
        have hpb : product b % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
        by_cases hsum : index bin a / s + index bin b / s = i
        · have hi1 : index bin a / s ∈ range (i + 1) :=
            mem_range.mpr (Nat.lt_succ_of_le (hsum ▸ Nat.le_add_right _ _))
          have he2 : index bin b / s = i - index bin a / s := by
            rw [← hsum, Nat.add_sub_cancel_left]
          by_cases hmod : (product a * product b) % q = c % q
          · have hcmod : ((product a % q) * (product b % q)) % q = c % q := by
              rw [← Nat.mul_mod, hmod]
            rw [ite_eq_left ⟨hsum, hmod⟩]
            rw [Finset.sum_eq_single (index bin a / s)
              (fun i1 _ hne => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ =>
                if_neg fun h => hne h.2.1.symm)
              (fun h => (h hi1).elim)]
            rw [Finset.sum_eq_single (product a % q)
              (fun c1 hc1 hne => Finset.sum_eq_zero fun c2 _ =>
                if_neg fun h => hne ((Nat.mod_eq_of_lt (mem_range.mp hc1)).symm.trans h.2.2.2.1.symm))
              (fun h => (h hpa).elim)]
            rw [Finset.sum_eq_single (product b % q)
              (fun c2 hc2 hne => if_neg fun h => hne ((Nat.mod_eq_of_lt (mem_range.mp hc2)).symm.trans h.2.2.2.2.symm))
              (fun h => (h hpb).elim)]
            simp [hcmod, he2]
          · rw [ite_eq_right (fun h => hmod h.2)]
            refine Finset.sum_eq_zero fun i1 _ => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => ?_
            refine if_neg ?_
            rintro ⟨hc12, _, _, r1, r2⟩
            apply hmod
            rw [Nat.mul_mod, r1, r2]
            rw [Nat.mul_mod] at hc12
            exact hc12
        · rw [ite_eq_right (fun h => hsum h.1)]
          refine Finset.sum_eq_zero fun i1 hi1 => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => ?_
          refine if_neg ?_
          rintro ⟨_, e1, e2, _, _⟩
          have hi1_le : i1 ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hi1)
          apply hsum; omega

private theorem pairWeights {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (B : ℕ) (bin : ℕ → ℕ)
    (p r a : ℕ) (S : Finset ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ S, w i * pairConvCount q B bin s p r a i =
      ∑ t : Tuple B (p + r),
        if pairIndex s bin t ∈ S ∧ product t % q = a % q then w (pairIndex s bin t) else 0 := by
  classical
  simp_rw [pairConvCount_tuples hs hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : product t % q = a % q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]

def lower (s sh q B p r a j : ℕ) : ℕ :=
  s * ∑ i ∈ (range (j / s + 1)).filter (fun i => s * i + sh ≤ j),
    i * pairConvCount q B (logBin 4194304) s p r a i
-- Note: we parameterize `R` cleanly below!

def lowerR (R s sh q B p r a j : ℕ) : ℕ :=
  s * ∑ i ∈ (range (j / s + 1)).filter (fun i => s * i + sh ≤ j),
    i * pairConvCount q B (logBin R) s p r a i

def upperR (R s sh q B p r a j : ℕ) : ℕ :=
  ∑ i ∈ range (j / s + 1),
    (s * i + sh) * pairConvCount q B (logBin R) s p r a i

theorem lower_bound {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (R B p r a j : ℕ) :
    lowerR R s (2 * s - 2 + (p + r)) q B p r a j ≤
      lowerRaw q B (logBin R) (p + r) a j := by
  classical
  let sh := 2 * s - 2 + (p + r)
  simp only [lowerR, lowerRaw, Finset.mul_sum, pairWeights hs hq, weights_raw]
  apply Finset.sum_le_sum
  intro t _
  obtain ⟨hl, hu⟩ := span hs (logBin R) t
  simp only [mem_filter, mem_range]
  split_ifs with h1 h2 h2
  · have hpi : pairIndex s (logBin R) t ≤ j / s := by omega
    have z : index (logBin R) t + (p + r) ≤ j := hu.trans (by omega)
    exact hl
  · exfalso; apply h2
    have hpi : pairIndex s (logBin R) t ≤ j / s := by omega
    have z : index (logBin R) t + (p + r) ≤ j := hu.trans (by omega)
    exact ⟨⟨by omega, z⟩, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

theorem upper_bound {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (R B p r a j : ℕ) :
    upperRaw q B (logBin R) (p + r) a j ≤
      upperR R s (2 * s - 2 + (p + r)) q B p r a j := by
  classical
  let sh := 2 * s - 2 + (p + r)
  simp only [upperR, upperRaw, pairWeights hs hq, weights_raw]
  apply Finset.sum_le_sum
  intro t _
  obtain ⟨hl, hu⟩ := span hs (logBin R) t
  simp only [mem_range]
  split_ifs with h1 h2 h2
  · exact hu
  · exfalso; apply h2
    have hlt : s * pairIndex s (logBin R) t ≤ j := hl.trans (Nat.le_of_lt_succ h1.1)
    have hdiv : pairIndex s (logBin R) t ≤ j / s :=
      (Nat.le_div_iff_mul_le hs).2 (by rw [Nat.mul_comm]; exact hlt)
    exact ⟨by omega, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

def rowPair (R s q B p r a j : ℕ) : Box :=
  ⟨(lowerR R s (2 * s - 2 + (p + r)) q B p r a j : ℤ),
   (upperR R s (2 * s - 2 + (p + r)) q B p r a j : ℤ)⟩

theorem enclosed {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (R B p r a j : ℕ) :
    (rowPair R s q B p r a j).lo ≤ (Ap2PowShortInt.row R q B (p + r) a j).lo ∧
    (Ap2PowShortInt.row R q B (p + r) a j).hi ≤ (rowPair R s q B p r a j).hi := by
  constructor
  · exact Int.ofNat_le.mpr (lower_bound hs hq R B p r a j)
  · exact Int.ofNat_le.mpr (upper_bound hs hq R B p r a j)

def scalarUpperR (R s sh B p r j : ℕ) : ℕ :=
  ∑ i ∈ range (j / s + 1),
    (s * i + sh) * pairConvCount 1 B (logBin R) s p r 0 i

def scalarRowPair (R s B p r j : ℕ) : Box :=
  ⟨0, (scalarUpperR R s (2 * s - 2 + (p + r)) B p r j : ℤ)⟩

theorem scalar_enclosed {s q : ℕ} (hs : 0 < s) (hq : 0 < q) (R B p r a j : ℕ) :
    (scalarRowPair R s B p r j).lo ≤ (Ap2PowShortInt.row R q B (p + r) a j).lo ∧
    (Ap2PowShortInt.row R q B (p + r) a j).hi ≤ (scalarRowPair R s B p r j).hi := by
  constructor
  · exact Int.natCast_nonneg _
  · have h1 := (enclosed hs hq R B p r a j).2
    have hcount (c1 c2 i1 i2 : ℕ) :
        coarsenCount q B (logBin R) s p c1 i1 ≤ coarsenCount 1 B (logBin R) s p 0 i1 := by
      classical
      rw [coarsenCount_tuples hs, coarsenCount_tuples hs]
      apply Finset.sum_le_sum fun t _ => by split_ifs <;> omega
    have hpc (i : ℕ) : pairConvCount q B (logBin R) s p r a i ≤
        pairConvCount 1 B (logBin R) s p r 0 i := by
      classical
      rw [pairConvCount_tuples hs hq, pairConvCount_tuples hs (by decide)]
      apply Finset.sum_le_sum fun t _ => by simp [Nat.mod_one]; split_ifs <;> omega
    have h2 : upperR R s (2 * s - 2 + (p + r)) q B p r a j ≤
        scalarUpperR R s (2 * s - 2 + (p + r)) B p r j := by
      unfold upperR scalarUpperR
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hpc i)
    exact h1.trans (by dsimp [scalarRowPair, rowPair]; exact_mod_cast h2)

end Ap2PowCoarsePair

namespace Ap2PowCenter
open Finset Ap2PowEdges Ap2PowBoxes Ap2PowLong
open scoped ArithmeticFunction.Moebius

abbrev F : ℕ := 281474976710656 -- 2^48

def invBox (D : Finset ℕ) := sum D (fun d => reciprocal ((F : ℤ) * μ d) d)
def logBox (D : Finset ℕ) := sum D (fun d => times (μ d) (logarithm d))
def total (D : Finset ℕ) : ℤ := ∑ d ∈ D, μ d

def center (Rmax B x : ℕ) : Box :=
  let D := divs B x
  let lx := sub (logarithm x) (point Rmax)
  let lb := sub (logarithm B) (point Rmax)
  sub (times x (posProd lx (invBox D)))
    (times ((B : ℤ) * F) (add (times (total D) lb) (logBox D)))

theorem regroup (B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d =
      (x : ℝ) * (Real.log x - 1) * (∑ d ∈ divs B x, (μ d : ℝ) / d) -
      B * ((∑ d ∈ divs B x, (μ d : ℝ)) * (Real.log B - 1) +
        ∑ d ∈ divs B x, (μ d : ℝ) * Real.log d) := by
  let D := divs B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x : ℝ) * (Real.log x - 1) * ((μ d : ℝ) / d) -
        B * ((μ d : ℝ) * (Real.log B - 1) + (μ d : ℝ) * Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [mainTerm, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem center_ok {B x : ℕ} (bp : 0 < B) (xp : 3 ≤ x) :
    Contains (center 4194304 B x) ((F : ℝ) * 4194304 * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d) := by
  let D := divs B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have invH : Contains (invBox D) ((F : ℝ) * ∑ d ∈ D, (μ d : ℝ) / d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F : ℤ) * μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox, Int.cast_mul, Int.cast_natCast, mul_div_assoc] using z
  have logH : Contains (logBox D) ((4194304 : ℝ) * ∑ d ∈ D, (μ d : ℝ) * Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok (positive d hd)))
    change Contains (logBox D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have x0 : 0 < x := by omega
  have lx := sub_ok (log_ok x0) (point_ok (4194304 : ℤ))
  have lb := sub_ok (log_ok bp) (point_ok (4194304 : ℤ))
  have ge : 1 ≤ Real.log (x : ℝ) := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr x0)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast xp))
  have xx := mul_ok (show 0 ≤ 4194304 * Real.log (x : ℝ) - ((4194304 : ℤ) : ℝ) by norm_num; linarith only [ge]) lx invH
  have z := sub_ok (times_ok (x : ℤ) xx)
    (times_ok ((B : ℤ) * F) (add_ok (times_ok (total D) lb) logH))
  change Contains (center 4194304 B x) _ at z
  rw [regroup B x bp]
  convert z using 1
  unfold total D
  push_cast
  ring

end Ap2PowCenter

namespace Ap2PowRegisters
open Finset Ap2PowEdges Ap2PowBoxes Ap2PowCenter Ap2PowLong Ap2PowLogShort
open scoped ArithmeticFunction.Moebius

structure Reg where
  il : ℤ
  iu : ℤ
  mass : ℤ
  ll : ℤ
  lu : ℤ
  nz : ℕ
deriving DecidableEq

def empty : Reg := ⟨0, 0, 0, 0, 0, 0⟩
def moeb (d : ℕ) : ℤ := if d.Coprime wheel then μ d else 0
def update (s : Reg) (m : ℤ) (j d : ℕ) : Reg :=
  let inv := reciprocal ((F : ℤ) * m) d
  let b := times m ⟨j, (j : ℤ) + 1⟩
  ⟨s.il + inv.lo, s.iu + inv.hi, s.mass + m, s.ll + b.lo, s.lu + b.hi, s.nz + (if m = 0 then 0 else 1)⟩

theorem no_change (s : Reg) (j d : ℕ) : update s 0 j d = s := by
  cases s; simp [update, reciprocal, times]

noncomputable def record : ℕ → Reg
  | 0 => empty
  | n + 1 => update (record n) (moeb (n + 1)) (logBinMax (n + 1)) (n + 1)

def dividers (n : ℕ) := (Icc 1 n).filter (fun d => d.Coprime wheel)

noncomputable def refState (D : Finset ℕ) : Reg :=
  ⟨(invBox D).lo, (invBox D).hi, total D, (logBox D).lo, (logBox D).hi, (D.filter fun d => μ d ≠ 0).card⟩

private theorem addTerm {d : ℕ} {D : Finset ℕ} (fresh : d ∉ D) :
    refState (insert d D) = update (refState D) (μ d) (logBinMax d) d := by
  have nz : d ∉ D.filter (fun e => μ e ≠ 0) := by simp [fresh]
  by_cases active : μ d = 0
  · simp [refState, update, logarithm, invBox, logBox, total, sum, fresh, filter_insert, active,
      reciprocal, times, add_comm]
  · simp [refState, update, logarithm, invBox, logBox, total, sum, fresh, filter_insert, active, nz, add_comm]

theorem record_eq (n : ℕ) : record n = refState (dividers n) := by
  induction n with
  | zero => simp [record, empty, refState, dividers, invBox, logBox, total, sum]
  | succ n ih =>
    have upto : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have fresh : n + 1 ∉ dividers n := by simp [dividers]
    rw [record, ih]
    by_cases cop : (n + 1).Coprime wheel
    · have changeD : dividers (n + 1) = insert (n + 1) (dividers n) := by
        simp [dividers, upto, filter_insert, cop]
      rw [changeD, addTerm fresh, moeb, ite_eq_left cop]
    · have changeD : dividers (n + 1) = dividers n := by simp [dividers, upto, filter_insert, cop]
      rw [changeD, moeb, ite_eq_right cop, no_change]

def centerUse (B x j jb : ℕ) (s : Reg) : Box :=
  let lx := sub ⟨j, (j : ℤ) + 1⟩ (point 4194304)
  let lb := sub ⟨jb, (jb : ℤ) + 1⟩ (point 4194304)
  sub (times x (posProd lx ⟨s.il, s.iu⟩))
    (times ((B : ℤ) * F) (add (times s.mass lb) ⟨s.ll, s.lu⟩))

theorem center_use (B x : ℕ) :
    centerUse B x (logBinMax x) (logBinMax B) (record (x / B)) = center 4194304 B x := by
  rw [record_eq]; rfl

theorem nz_use (B x : ℕ) : (record (x / B)).nz = (nonzeroDivs B x).card := by
  rw [record_eq]; rfl

end Ap2PowRegisters

namespace Ap2PowBinRows
open Finset Ap2PowEdges Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowLogShort

theorem row_count_of_edges (R q B c j lo hi : ℕ)
    (left : ∀ m, 0 < m → (lo ≤ m ↔ j ≤ logBin R m))
    (right : ∀ m, 0 < m → (hi ≤ m ↔ j + 1 ≤ logBin R m)) :
    count q B (logBin R) 1 c j =
      ((Ico lo hi).filter (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime wheel ∧ m % q = c % q)).card := by
  classical
  have edges : ∀ m, 0 < m → (logBin R m = j ↔ m ∈ Ico lo hi) := by
    intro m hm
    rw [mem_Ico, left m hm, ← not_le, right m hm]
    omega
  rw [count_tuples]
  simp only [index, product, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun t _ => value (t 0))
  · intro t ht
    obtain ⟨hj, hc⟩ := (mem_filter.mp ht).2
    have mx : value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    exact mem_filter.mpr ⟨(edges _ (value_pos (t 0))).mp hj, (t 0).prop.1, mx, (t 0).prop.2, hc⟩
  · intro t _ u _ he
    funext i
    have ez : i = 0 := Subsingleton.elim _ _
    subst i
    exact Subtype.ext (Fin.ext he)
  · intro m hm
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := mem_filter.mp hm
    let a : Atom B := ⟨⟨m, by omega⟩, hm1, hmw⟩
    exact ⟨fun _ => a, mem_filter.mpr ⟨mem_univ _, (edges m (by omega)).mpr inCell, hmc⟩, rfl⟩

end Ap2PowBinRows

namespace Ap2PowBinGood
open Ap2PowEdges Ap2PowAtomTuples Ap2PowBinTransfer

theorem bin_good (R B : ℕ) (hR : 0 < R) : binGood R B (logBin R) := by
  intro a
  obtain ⟨lo, hi⟩ := bin_le_log R hR (value_pos a)
  exact ⟨lo, hi.le⟩

end Ap2PowBinGood

namespace Ap2PowResolvedCoarse
open Ap2PowLogShort Ap2PowWheelCertificate Ap2PowLong Ap2PowDensity Ap2PowSharpLong
open Ap2PowBinTransfer Ap2PowNode Ap2PowBoxes Ap2PowEdges Ap2PowShortInt Ap2PowCenter
open Ap2PowCoarsePair Ap2PowEndpointRank Ap2PowSparseScan
open Finset
open scoped ArithmeticFunction.Moebius

abbrev capB : ℕ := 500000000
abbrev xMax : ℕ := 14000000000000
abbrev phiWheel : ℕ := 30656102400

def fac (q : ℕ) := F * wheel * q.totient
def den (q R : ℕ) := 840 * 4194304 * (R * fac q)
-- Wait! Since center uses R_max = 4194304 and short uses R = 4194304 / d_R:
-- Clear denominator cleanly using R_max directly:
-- (d_R * shortBox R) has scale 840 * (d_R * R) = 840 * 4194304!
-- So common denominator is simply 840 * 4194304 * fac q!

def boxScale (q : ℕ) := 840 * 4194304 * fac q

private theorem clear_den {f rd R₀ F₀ H ρ z d J L m l u sl su cl cu v : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840 * R₀ * f) (rcenter : rd * ρ = 840 * H * (F₀ * R₀))
    (hlog : R₀ * L ≤ J) (slo : sl = (840 * R₀) * l) (shi : su = (840 * R₀) * u)
    (clo : cl ≤ F₀ * R₀ * m) (chi : F₀ * R₀ * m ≤ cu)
    (vl : l + ρ * m - z * (d * L) ≤ v) (vu : v ≤ u + ρ * m + z * (d * L) + 11 * L) :
    f * sl + 840 * H * cl - 840 * f * z * d * J ≤ rd * v ∧
      rd * v ≤ f * su + 840 * H * cu + 840 * f * (z * d + 11) * J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840 * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840 * H by positivity)
  have cE : rd * (ρ * m) = 840 * H * (F₀ * R₀ * m) := by rw [← mul_assoc, rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * z * d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * (z * d + 11) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [slo, shi]
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [cL, cU, eL, eU, lv, uv]

def shortCoarse (R q B a j : ℕ) : Box :=
  add (add (row R q B 1 a j)
    (add (times (coeff 1) (row R q B 2 a j))
      (add (times (coeff 2) (row R q B 3 a j)) (times (coeff 3) (row R q B 4 a j)))))
    (add (add (times (coeff 4) (rowPair R 4 q B 4 1 a j))
      (add (times (coeff 5) (rowPair R 16 q B 4 2 a j)) (times (coeff 6) (rowPair R 64 q B 4 3 a j))))
      (times (coeff 7) (scalarRowPair R 256 B 4 4 j)))

-- Note: coeff 0 = 840, Wait! ShortCoarse must multiply row 1 by coeff 0 = 840!
def shortCoarseExact (R q B a j : ℕ) : Box :=
  add (add (times (coeff 0) (row R q B 1 a j))
    (add (times (coeff 1) (row R q B 2 a j))
      (add (times (coeff 2) (row R q B 3 a j)) (times (coeff 3) (row R q B 4 a j)))))
    (add (add (times (coeff 4) (rowPair R 4 q B 4 1 a j))
      (add (times (coeff 5) (rowPair R 16 q B 4 2 a j)) (times (coeff 6) (rowPair R 64 q B 4 3 a j))))
      (times (coeff 7) (scalarRowPair R 256 B 4 4 j)))

private theorem times_encloses (c : ℤ) {b z : Box} (h : b.lo ≤ z.lo ∧ z.hi ≤ b.hi) :
    (times c b).lo ≤ (times c z).lo ∧ (times c z).hi ≤ (times c b).hi := by
  unfold times
  split <;> rename_i hc
  · exact ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩
  · exact ⟨mul_le_mul_of_nonpos_left h.2 (le_of_not_ge hc),
      mul_le_mul_of_nonpos_left h.1 (le_of_not_ge hc)⟩

theorem shortCoarseExact_enclosed {q : ℕ} (hq : 0 < q) (R B a j : ℕ) :
    (shortCoarseExact R q B a j).lo ≤ (shortBox R q B a j).lo ∧
      (shortBox R q B a j).hi ≤ (shortCoarseExact R q B a j).hi := by
  have r5 := times_encloses (coeff 4) (Ap2PowCoarsePair.enclosed (by decide : 0 < 4) hq R B 4 1 a j)
  have r6 := times_encloses (coeff 5) (Ap2PowCoarsePair.enclosed (by decide : 0 < 16) hq R B 4 2 a j)
  have r7 := times_encloses (coeff 6) (Ap2PowCoarsePair.enclosed (by decide : 0 < 64) hq R B 4 3 a j)
  have r8 := times_encloses (coeff 7) (Ap2PowCoarsePair.scalar_enclosed (by decide : 0 < 256) hq R B 4 4 a j)
  have r1 : (times (coeff 0) (row R q B 1 a j)).lo ≤ (times (coeff 0) (row R q B 1 a j)).lo ∧
      (times (coeff 0) (row R q B 1 a j)).hi ≤ (times (coeff 0) (row R q B 1 a j)).hi := ⟨le_rfl, le_rfl⟩
  have hsum : shortBox R q B a j =
      ⟨∑ m ∈ range 8, (times (coeff m) (row R q B (m + 1) a j)).lo,
       ∑ m ∈ range 8, (times (coeff m) (row R q B (m + 1) a j)).hi⟩ := by
    simp [shortBox, Ap2PowBoxes.sum, Ap2PowLogShort.terms]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [shortCoarseExact, Ap2PowBoxes.add]
  constructor
  · linarith [r5.1, r6.1, r7.1, r8.1]
  · linarith [r5.2, r6.2, r7.2, r8.2]

def boxWith (w : Box) (q D x : ℕ) : Box :=
  let f := fac q
  let j := logBinMax x
  let nz := (nonzeroDivs capB x).card
  let c := center 4194304 capB x
  Box.mk ((f : ℤ) * w.lo + 840 * phiWheel * c.lo - 840 * (f : ℤ) * nz * D * (j + 1))
    ((f : ℤ) * w.hi + 840 * phiWheel * c.hi + 840 * (f : ℤ) * (nz * D + 11) * (j + 1))

theorem box_sound_of {q dR E E₀ D a x : ℕ} {w : Box}
    (hq2 : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (hdR : 0 < dR) (hdR_div : dR ∣ 4194304)
    (ha : a < q) (hc : a.Coprime q)
    (denW : ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) E)
    (epW : AtEndpoint q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) capB E₀)
    (hD : 67 * E + 50 * E₀ ≤ 50 * D)
    (hw : w.lo ≤ ((times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax x / dR))).lo) ∧
          ((times (dR : ℤ) (shortBox (4194304 / dR) q capB a (logBinMax x / dR))).hi) ≤ w.hi)
    (xlow : 3 ≤ x) (xhigh : x ≤ xMax) :
    Contains (boxWith w q D x) ((boxScale q : ℝ) * psi q a x) := by
  let R := 4194304 / dR
  have hq : 0 < q := by rcases hq2 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hR : 0 < R := Nat.div_pos (Nat.le_of_dvd (by norm_num) hdR_div) hdR
  have hqc : ∀ n : ℕ, n.Coprime wheel → n.Coprime q := fun n hn => coprime_pow2_of_wheel hq2 hn
  have hDR_mul : dR * R = 4194304 := Nat.mul_div_cancel' hdR_div
  have hlog_eq : logBin R x = logBinMax x / dR := logBin_div hdR hdR_div
  have binH := bin_le_log R hR (n := x) (by omega)
  have binMax := bin_le_log 4194304 (by norm_num) (n := x) (by omega)
  have power : x ^ 33 ≤ capB ^ 50 := (Nat.pow_le_pow_left xhigh 33).trans (by norm_num [xMax, capB])
  have hD_R : 67 * (E : ℝ) + 50 * (E₀ : ℝ) ≤ 50 * (D : ℝ) := by exact_mod_cast hD
  have th := Ap2PowNode.sharp_bounds (R := R) (q := q) (a := a) (B := capB) (x := x) (j := logBin R x)
    hR hq hqc ha hc denW (by norm_num [capB]) (by omega) (Nat.cast_nonneg _) epW (Nat.cast_nonneg _)
    hD_R power (xhigh.trans_lt (by norm_num [xMax, capB])) (xhigh.trans_lt (by norm_num [xMax, terms]))
    (Ap2PowBinGood.bin_good R capB hR) binH.1 binH.2
  have cc := center_ok (by norm_num [capB] : 0 < capB) (show 3 ≤ x by omega)
  have ss := endpoints hR q capB a (logBin R x)
  have s_scaled :
      (((times (dR : ℤ) (shortBox R q capB a (logBin R x))).lo : ℝ) = (840 * 4194304 : ℝ) *
        Ap2PowShortMass.bound R false q capB (logBin R) a (logBin R x)) ∧
      (((times (dR : ℤ) (shortBox R q capB a (logBin R x))).hi : ℝ) = (840 * 4194304 : ℝ) *
        Ap2PowShortMass.bound R true q capB (logBin R) a (logBin R x)) := by
    have hpos : (0 : ℤ) ≤ dR := Int.natCast_nonneg dR
    simp only [times, ite_eq_left hpos, Int.cast_mul, Int.cast_natCast, ss.1, ss.2]
    have hdR_eq : ((dR : ℝ) * (R : ℝ)) = 4194304 := by exact_mod_cast hDR_mul
    constructor <;> (rw [← mul_assoc, ← mul_assoc, mul_comm (dR : ℝ) 840, mul_assoc 840 (dR : ℝ) (R : ℝ), hdR_eq])
  have rden : (boxScale q : ℝ) = 840 * (4194304 : ℝ) * (fac q : ℝ) := by unfold boxScale; push_cast; ring
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have wpos : (0 : ℝ) < wheel := by norm_num [wheel]
  have rc : (boxScale q : ℝ) * ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) =
      840 * phiWheel * ((F : ℝ) * 4194304) := by
    rw [rden]; unfold fac; push_cast; field_simp
  have H := @clear_den (fac q : ℝ) (boxScale q : ℝ) 4194304 F phiWheel
    ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) ((nonzeroDivs capB x).card : ℝ) (D : ℝ)
    ((logBinMax x : ℝ) + 1) (Real.log (x : ℝ)) (∑ d ∈ divs capB x, (μ d : ℝ) * mainTerm capB x d)
    _ _ _ _ _ _ (psi q a x) (by norm_num) (Nat.cast_nonneg _) (by norm_num)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc
    (by dsimp [logBinMax]; linarith only [binMax.2]) s_scaled.1 s_scaled.2 cc.1 cc.2 th.1 th.2
  rw [← hlog_eq] at hw
  obtain ⟨lower, upper⟩ := hw
  have hl := mul_le_mul_of_nonneg_left (Int.cast_le.mpr lower : ((_ : ℤ) : ℝ) ≤ _)
    (Nat.cast_nonneg (fac q) : (0 : ℝ) ≤ _)
  have hu := mul_le_mul_of_nonneg_left (Int.cast_le.mpr upper : ((_ : ℤ) : ℝ) ≤ _)
    (Nat.cast_nonneg (fac q) : (0 : ℝ) ≤ _)
  simp only [boxWith, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at *
  exact ⟨by linarith only [H.1, hl], by linarith only [H.2, hu]⟩

end Ap2PowResolvedCoarse

namespace Ap2PowGrid
open Ap2PowBoxes Ap2PowEdges Ap2PowNode Ap2PowResolvedCoarse

theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l n hln
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro _ _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- Strict integer-verified slab condition connecting psi box endpoints at [l, u]
    directly to `theta_of_psi_strong` on `l ≤ n ≤ u`! -/
def cbrtApprox (u : ℕ) : ℕ :=
  if u ≤ 1728000000000 then 12000
  else if u ≤ 4096000000000 then 16000
  else if u ≤ 8000000000000 then 20000
  else 24000

theorem le_cbrtApprox_cube {u : ℕ} (hu : u ≤ 13824000000000) : u ≤ (cbrtApprox u) ^ 3 := by
  unfold cbrtApprox
  split_ifs <;> omega

theorem le_succ_sqrt (u : ℕ) : u ≤ (Nat.sqrt u + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt u
  nlinarith

def budFloor (l ju1 u : ℕ) : ℤ :=
  let su := Nat.sqrt u + 1
  let cu := cbrtApprox u
  (((4194304 * l) / (3360 * ju1) : ℕ) : ℤ) -
    (((243 * su + 99) / 100 + (2 * cu * ju1 + 4194303) / 4194304 : ℕ) : ℤ)

private theorem log4_plus_sub_le {n : ℝ} (hn : (10 ^ 12 : ℝ) ≤ n) :
    (Real.log 4 + 1.008) * Real.sqrt n + 1.04 * n ^ (1 / 3 : ℝ) +
      1.4 * n ^ (1 / 4 : ℝ) + 2 * n ^ (1 / 5 : ℝ) * Real.log n ≤ 2.43 * Real.sqrt n := by
  have hn_pos : 0 < n := by linarith
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h100 : (100 : ℝ) ≤ n ^ (1 / 6 : ℝ) := by
    calc (100 : ℝ) = ((100 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ n ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have h1000 : (1000 : ℝ) ≤ n ^ (1 / 4 : ℝ) := by
    calc (1000 : ℝ) = ((1000 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ n ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
  have hx6 : n ^ (1 / 3 : ℝ) = Real.sqrt n * (n ^ (1 / 6 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hx4 : n ^ (1 / 4 : ℝ) = Real.sqrt n * (n ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have p1 : n ^ (1 / 3 : ℝ) ≤ Real.sqrt n / 100 := by
    rw [hx6, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0 : ℝ) < 100) h100) hsq_pos.le
  have p2 : n ^ (1 / 4 : ℝ) ≤ Real.sqrt n / 1000 := by
    rw [hx4, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num : (0 : ℝ) < 1000) h1000) hsq_pos.le
  have hlog10_12 : Real.log (10 ^ 12 : ℝ) ≤ 28 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 : (27 / 10 : ℝ) ^ 28 ≤ Real.exp 28 := by
      rw [show (28 : ℝ) = (28 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 28
    have h2 : (10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 28 := by norm_num
    linarith
  have hlog_n : Real.log n ≤ (28 / 10 ^ (3 / 5 : ℝ)) * (n ^ (1 / 20 : ℝ)) := by
    have hr : (1 : ℝ) ≤ n / 10 ^ 12 := (one_le_div (by positivity)).mpr hn
    have hsp : Real.log n = Real.log (10 ^ 12) + Real.log (n / 10 ^ 12) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
    have hd : Real.log (n / 10 ^ 12) ≤ 20 * ((n / 10 ^ 12) ^ (1 / 20 : ℝ) - 1) := by
      have h20 : Real.log (n / 10 ^ 12) = 20 * Real.log ((n / 10 ^ 12) ^ (1 / 20 : ℝ)) := by
        rw [← Real.log_rpow (by positivity), ← Real.rpow_mul (by positivity)]; norm_num
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < n / 10 ^ 12) (1 / 20 : ℝ))]
    have hpow1 : (n / 10 ^ 12) ^ (1 / 20 : ℝ) = n ^ (1 / 20 : ℝ) / (10 ^ 12) ^ (1 / 20 : ℝ) :=
      Real.div_rpow hn_pos.le (by positivity) _
    have hge1 : (1 : ℝ) ≤ (n / 10 ^ 12) ^ (1 / 20 : ℝ) := Real.one_le_rpow hr (by norm_num)
    have h28 : 28 + 20 * ((n / 10 ^ 12) ^ (1 / 20 : ℝ) - 1) ≤ 28 * (n / 10 ^ 12) ^ (1 / 20 : ℝ) := by
      linarith only [hge1]
    have hcomb : Real.log n ≤ 28 * (n / 10 ^ 12) ^ (1 / 20 : ℝ) :=
      calc Real.log n
          = Real.log (10 ^ 12) + Real.log (n / 10 ^ 12) := hsp
        _ ≤ 28 + 20 * ((n / 10 ^ 12) ^ (1 / 20 : ℝ) - 1) := add_le_add hlog10_12 hd
        _ ≤ 28 * (n / 10 ^ 12) ^ (1 / 20 : ℝ) := h28
    rw [hpow1] at hcomb
    have hpow2 : (10 ^ 12 : ℝ) ^ (1 / 20 : ℝ) = (10 ^ (3 / 5 : ℝ)) := by
      rw [show (10 ^ 12 : ℝ) = (10 : ℝ) ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
    rw [hpow2] at hcomb
    linarith only [hcomb, show 28 * (n ^ (1 / 20 : ℝ) / (10 : ℝ) ^ (3 / 5 : ℝ)) =
      (28 / (10 : ℝ) ^ (3 / 5 : ℝ)) * n ^ (1 / 20 : ℝ) by ring]
  have h5 : 2 * n ^ (1 / 5 : ℝ) * Real.log n ≤ 0.0145 * Real.sqrt n := by
    have hexp2 : n ^ (1 / 5 : ℝ) * n ^ (1 / 20 : ℝ) = Real.sqrt n * (n ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have h10_35 : (3981 / 1000 : ℝ) ≤ (10 : ℝ) ^ (3 / 5 : ℝ) := by
      calc (3981 / 1000 : ℝ) = ((3981 / 1000 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((10 : ℝ) ^ (3 : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = (10 : ℝ) ^ (3 / 5 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hdiv : 28 / (10 : ℝ) ^ (3 / 5 : ℝ) ≤ 28 / (3981 / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h10_35
    have hprod1 : Real.log n ≤ (28 / (3981 / 1000 : ℝ)) * n ^ (1 / 20 : ℝ) :=
      hlog_n.trans (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hn_pos.le _))
    have hinv : (n ^ (1 / 4 : ℝ))⁻¹ ≤ 1 / 1000 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 1000) h1000
    calc 2 * n ^ (1 / 5 : ℝ) * Real.log n
        ≤ 2 * n ^ (1 / 5 : ℝ) * ((28 / (3981 / 1000 : ℝ)) * n ^ (1 / 20 : ℝ)) := by gcongr
      _ = (56 / (3981 / 1000 : ℝ)) * Real.sqrt n * (n ^ (1 / 4 : ℝ))⁻¹ := by
          calc 2 * n ^ (1 / 5 : ℝ) * ((28 / (3981 / 1000 : ℝ)) * n ^ (1 / 20 : ℝ))
              = (56 / (3981 / 1000 : ℝ)) * (n ^ (1 / 5 : ℝ) * n ^ (1 / 20 : ℝ)) := by ring
            _ = (56 / (3981 / 1000 : ℝ)) * (Real.sqrt n * (n ^ (1 / 4 : ℝ))⁻¹) := by rw [hexp2]
            _ = (56 / (3981 / 1000 : ℝ)) * Real.sqrt n * (n ^ (1 / 4 : ℝ))⁻¹ := by ring
      _ ≤ (56 / (3981 / 1000 : ℝ)) * Real.sqrt n * (1 / 1000) := by gcongr
      _ ≤ 0.0145 * Real.sqrt n := by nlinarith
  have hlog4 : Real.log 4 ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hp4 : (Real.log 4 + 1.008) * Real.sqrt n ≤ 2.3943 * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [hlog4] : Real.log 4 + 1.008 ≤ 2.3943) hsq_pos.le
    exact h
  have p1' : 1.04 * n ^ (1 / 3 : ℝ) ≤ 0.0104 * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left p1 (by norm_num : (0 : ℝ) ≤ 1.04)
    linarith only [h, show 1.04 * (Real.sqrt n / 100) = 0.0104 * Real.sqrt n by ring]
  have p2' : 1.4 * n ^ (1 / 4 : ℝ) ≤ 0.0014 * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left p2 (by norm_num : (0 : ℝ) ≤ 1.4)
    linarith only [h, show 1.4 * (Real.sqrt n / 1000) = 0.0014 * Real.sqrt n by ring]
  have hlast : (2.3943 + 0.0104 + 0.0014 + 0.0145) * Real.sqrt n ≤ 2.43 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (by norm_num) hsq_pos.le
  linarith only [hp4, p1', p2', h5, hlast]

private theorem nat_div_le_div_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem div_real_le_ceil_div_nat (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a + (b - 1)) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := Nat.lt_div_mul_add (a := a + (b - 1)) hb
  exact_mod_cast (by omega : a ≤ ((a + (b - 1)) / b) * b)

theorem budFloor_le {l n u ju1 : ℕ} (hl12 : 1000000000000 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (hu_cap : u ≤ 13824000000000) (hju : 0 < ju1) (hlog_u : (4194304 : ℝ) * Real.log (u : ℝ) ≤ (ju1 : ℝ)) :
    (budFloor l ju1 u : ℝ) ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
      ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
       1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
       1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
       2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
       2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hn12 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hl12.trans hln)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_nu : Real.log (n : ℝ) ≤ Real.log (u : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hnu)
  have hlog_u_le : Real.log (u : ℝ) ≤ (ju1 : ℝ) / 4194304 := by linarith only [hlog_u]
  have hlog_n_le : Real.log (n : ℝ) ≤ (ju1 : ℝ) / 4194304 := hlog_nu.trans hlog_u_le
  have hjuR : (0 : ℝ) < ju1 := by exact_mod_cast hju
  have hmain_lo : (((4194304 * l) / (3360 * ju1) : ℕ) : ℝ) ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) := by
    have h1 := nat_div_le_div_real (4194304 * l) (3360 * ju1) (by positivity)
    have h2 : ((4194304 * l : ℕ) : ℝ) / ((3360 * ju1 : ℕ) : ℝ) = (l : ℝ) / (3360 * ((ju1 : ℝ) / 4194304)) := by
      push_cast; ring
    have h3 : (l : ℝ) / (3360 * ((ju1 : ℝ) / 4194304)) ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) :=
      div_le_div₀ (by positivity) (by exact_mod_cast hln) (by positivity) (by nlinarith)
    linarith only [h1, h2, h3]
  have hsu : Real.sqrt (u : ℝ) ≤ (Nat.sqrt u + 1 : ℕ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast le_succ_sqrt u⟩
  have hcu : (u : ℝ) ^ (1 / 3 : ℝ) ≤ (cbrtApprox u : ℝ) := by
    calc (u : ℝ) ^ (1 / 3 : ℝ) ≤ (((cbrtApprox u : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ)) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          exact_mod_cast le_cbrtApprox_cube hu_cap
      _ = (cbrtApprox u : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have hsn : Real.sqrt (n : ℝ) ≤ Real.sqrt (u : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnu)
  have hcn : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (u : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnu) (by norm_num)
  have hs_ceil : 2.43 * Real.sqrt (n : ℝ) ≤ (((243 * (Nat.sqrt u + 1) + 99) / 100 : ℕ) : ℝ) := by
    have h1 := div_real_le_ceil_div_nat (243 * (Nat.sqrt u + 1)) 100 (by decide)
    push_cast at h1 hsu
    linarith only [hsn, hsu, h1]
  have hc_ceil : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤
      (((2 * cbrtApprox u * ju1 + 4194303) / 4194304 : ℕ) : ℝ) := by
    have h1 := div_real_le_ceil_div_nat (2 * cbrtApprox u * ju1) 4194304 (by norm_num)
    push_cast at h1
    have h2 : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ 2 * (cbrtApprox u : ℝ) * ((ju1 : ℝ) / 4194304) := by
      apply mul_le_mul (by linarith only [hcn, hcu]) hlog_n_le (Real.log_nonneg (by linarith)) (by positivity)
    linarith only [h1, h2]
  have hsub := log4_plus_sub_le hn12
  have hbud_eq : (budFloor l ju1 u : ℝ) =
      (((4194304 * l) / (3360 * ju1) : ℕ) : ℝ) -
        ((((243 * (Nat.sqrt u + 1) + 99) / 100 : ℕ) : ℝ) +
         (((2 * cbrtApprox u * ju1 + 4194303) / 4194304 : ℕ) : ℝ)) := by
    unfold budFloor; push_cast; rfl
  rw [hbud_eq]
  linarith only [hmain_lo, hs_ceil, hc_ceil, hsub]

abbrev uScale : ℕ := 840 * 4194304 * Ap2PowCenter.F * Ap2PowLogShort.wheel

def loLimit (q u : ℕ) (cLo bud : ℤ) : ℤ :=
  -((-((u : ℤ) * (uScale : ℤ) - cLo - bud * (boxScale q : ℤ))) / (fac q : ℤ))

def hiLimit (q l : ℕ) (cHi bud : ℤ) : ℤ :=
  ((l : ℤ) * (uScale : ℤ) + bud * (boxScale q : ℤ) - cHi) / (fac q : ℤ)

theorem slab_of_limits {q a l n u : ℕ} {cLo cHi wLo wHi bud : ℤ}
    (hq : 0 < q)
    (hpsi_l : ((fac q : ℤ) * wLo + cLo : ℝ) ≤ (boxScale q : ℝ) * psi q a l)
    (hpsi_u : (boxScale q : ℝ) * psi q a u ≤ ((fac q : ℤ) * wHi + cHi : ℝ))
    (hl12 : 1000000000000 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (hbud : (bud : ℝ) ≤ (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
      ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
       1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
       1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
       2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
       2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)))
    (hlo : loLimit q u cLo bud ≤ wLo)
    (hhi : wHi ≤ hiLimit q l cHi bud) :
    |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hfac_pos : (0 : ℤ) < (fac q : ℤ) := by
    unfold fac Ap2PowCenter.F Ap2PowLogShort.wheel
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by norm_num) (by norm_num)) (Nat.totient_pos.mpr hq)
  have hbox_pos : (0 : ℝ) < (boxScale q : ℝ) := by
    unfold boxScale
    have hfp : (0 : ℝ) < (fac q : ℝ) := by exact_mod_cast hfac_pos
    push_cast
    exact mul_pos (by norm_num : (0 : ℝ) < 3523215360) hfp
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hscale_eq : (boxScale q : ℝ) = (uScale : ℝ) * (q.totient : ℝ) := by
    unfold boxScale uScale fac; push_cast; ring
  have hloZ : (u : ℤ) * (uScale : ℤ) - cLo - bud * (boxScale q : ℤ) ≤ (fac q : ℤ) * wLo := by
    have h1 : -wLo ≤ (-((u : ℤ) * (uScale : ℤ) - cLo - bud * (boxScale q : ℤ))) / (fac q : ℤ) := by
      unfold loLimit at hlo; omega
    have h2 := (Int.le_ediv_iff_mul_le hfac_pos).mp h1
    linarith [show (-wLo) * (fac q : ℤ) = -((fac q : ℤ) * wLo) by ring]
  have hhiZ : (fac q : ℤ) * wHi ≤ (l : ℤ) * (uScale : ℤ) + bud * (boxScale q : ℤ) - cHi := by
    have h1 := (Int.le_ediv_iff_mul_le hfac_pos).mp hhi
    linarith [show wHi * (fac q : ℤ) = (fac q : ℤ) * wHi by ring]
  have hloR : (u : ℝ) * (uScale : ℝ) - (cLo : ℝ) - (bud : ℝ) * (boxScale q : ℝ) ≤ (fac q : ℝ) * (wLo : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hloZ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have hhiR : (fac q : ℝ) * (wHi : ℝ) ≤ (l : ℝ) * (uScale : ℝ) + (bud : ℝ) * (boxScale q : ℝ) - (cHi : ℝ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hhiZ
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
    exact h
  have hmono_l : psi q a l ≤ psi q a n := psi_mono q a hln
  have hmono_u : psi q a n ≤ psi q a u := psi_mono q a hnu
  have hlnR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnu
  have hb_lo : (u : ℝ) / (q.totient : ℝ) - (bud : ℝ) ≤ psi q a l := by
    have hu_eq : (u : ℝ) / (q.totient : ℝ) * (boxScale q : ℝ) = (u : ℝ) * (uScale : ℝ) := by
      rw [hscale_eq]; field_simp [hphi_pos.ne']
    have hsc : ((u : ℝ) / (q.totient : ℝ) - (bud : ℝ)) * (boxScale q : ℝ) ≤ ((fac q : ℝ) * (wLo : ℝ) + (cLo : ℝ)) := by
      rw [sub_mul, hu_eq]; linarith only [hloR]
    exact le_of_mul_le_mul_right (hsc.trans (hpsi_l.trans_eq (mul_comm _ _))) hbox_pos
  have hb_hi : psi q a u ≤ (l : ℝ) / (q.totient : ℝ) + (bud : ℝ) := by
    have hl_eq : (l : ℝ) / (q.totient : ℝ) * (boxScale q : ℝ) = (l : ℝ) * (uScale : ℝ) := by
      rw [hscale_eq]; field_simp [hphi_pos.ne']
    have hsc : ((fac q : ℝ) * (wHi : ℝ) + (cHi : ℝ)) ≤ ((l : ℝ) / (q.totient : ℝ) + (bud : ℝ)) * (boxScale q : ℝ) := by
      rw [add_mul, hl_eq]; linarith only [hhiR]
    exact le_of_mul_le_mul_right (((mul_comm _ _).trans_le hpsi_u).trans hsc) hbox_pos
  have hdiv_lo : (l : ℝ) / (q.totient : ℝ) ≤ (n : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hlnR hphi_pos.le
  have hdiv_hi : (n : ℝ) / (q.totient : ℝ) ≤ (u : ℝ) / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right hnuR hphi_pos.le
  have habs : |psi q a n - (n : ℝ) / (q.totient : ℝ)| ≤ (bud : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hb_lo, hb_hi, hmono_l, hmono_u, hdiv_lo, hdiv_hi]
  exact habs.trans hbud

end Ap2PowGrid

namespace Ap2PowWheelData
open Ap2PowDensity Ap2PowEndpointRank Ap2PowSparseScan Ap2PowSharpLong Ap2PowLogShort Ap2PowResolvedCoarse

def wheelRest : ℕ := 100280245065 -- 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31
def tailPrimes : ℕ := 6678671     -- 17 * 19 * 23 * 29 * 31

private theorem wheel_eq_pow2_mul (q : ℕ) (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64) (n : ℕ) :
    n.Coprime (q * wheelRest) ↔ n.Coprime wheel := by
  have hw : wheel = 2 * wheelRest := by norm_num [wheel, wheelRest]
  have hc2 : n.Coprime q ↔ n.Coprime 2 := by
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact show n.Coprime (2 ^ 2) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 3) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 4) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 5) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
    · exact show n.Coprime (2 ^ 6) ↔ n.Coprime 2 from Nat.coprime_pow_right_iff (by decide) _ _
  rw [hw, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, hc2]

private theorem wheel_eq_tail_mul (q : ℕ) (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64) (n : ℕ) :
    n.Coprime (q * M13 * tailPrimes) ↔ n.Coprime wheel := by
  have h1 : M13 * tailPrimes = wheelRest := by norm_num [M13, tailPrimes, wheelRest]
  rw [mul_assoc, h1]
  exact wheel_eq_pow2_mul q hq n

def mkRank (q z3 z5 z7 z11 z13 z17 z19 z23 z29 z31 : ℕ) :=
  step q 31 z31 (step q 29 z29 (step q 23 z23 (step q 19 z19 (step q 17 z17
    (step q 13 z13 (step q 11 z11 (step q 7 z7 (step q 5 z5 (step q 3 z3 (rank0 q))))))))))

private theorem mkRank_correct (q z3 z5 z7 z11 z13 z17 z19 z23 z29 z31 : ℕ)
    (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (hz3 : UnitInv q 3 z3) (hz5 : UnitInv q 5 z5) (hz7 : UnitInv q 7 z7)
    (hz11 : UnitInv q 11 z11) (hz13 : UnitInv q 13 z13) (hz17 : UnitInv q 17 z17)
    (hz19 : UnitInv q 19 z19) (hz23 : UnitInv q 23 z23) (hz29 : UnitInv q 29 z29)
    (hz31 : UnitInv q 31 z31) :
    RankCorrect q wheel (mkRank q z3 z5 z7 z11 z13 z17 z19 z23 z29 z31) := by
  have hq1 : 1 < q := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have hq0 : 0 < q := by omega
  have hcop : ∀ p, p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) → p.Coprime q := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have r0 := initial (q := q) hq1
  have r1 := extend hq0 (by norm_num) (hcop 3 (by simp)) (hcop 3 (by simp)) hz3 r0
  have r2 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 5 (by simp)) hz5 r1
  have r3 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 7 (by simp)) hz7 r2
  have r4 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 11 (by simp)) hz11 r3
  have r5 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 13 (by simp)) hz13 r4
  have r6 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 17 (by simp)) hz17 r5
  have r7 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 19 (by simp)) hz19 r6
  have r8 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 23 (by simp)) hz23 r7
  have r9 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 29 (by simp)) hz29 r8
  have r10 := extend hq0 (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num) (hcop 31 (by simp)) hz31 r9
  have hw : q * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 = q * wheelRest := by
    norm_num [wheelRest]; ring
  rw [hw] at r10
  exact rank_of_coprime_iff (wheel_eq_pow2_mul q hq) r10

-- End-point certificates at capB = 500000000
def rank64 := mkRank 64 43 13 55 35 5 49 27 39 53 31
def rank32 := mkRank 32 11 13 23 3 5 17 27 7 21 31
def rank16 := mkRank 16 11 13 7 3 5 1 11 7 5 15
def rank8  := mkRank 8 3 5 7 3 5 1 3 7 5 7
def rank4  := mkRank 4 3 1 3 3 1 1 3 3 1 3

theorem correct64 : RankCorrect 64 wheel rank64 :=
  mkRank_correct 64 43 13 55 35 5 49 27 39 53 31 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct32 : RankCorrect 32 wheel rank32 :=
  mkRank_correct 32 11 13 23 3 5 17 27 7 21 31 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct16 : RankCorrect 16 wheel rank16 :=
  mkRank_correct 16 11 13 7 3 5 1 11 7 5 15 (Or.inr (Or.inr (Or.inl rfl)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct8 : RankCorrect 8 wheel rank8 :=
  mkRank_correct 8 3 5 7 3 5 1 3 7 5 7 (Or.inr (Or.inl rfl))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct4 : RankCorrect 4 wheel rank4 :=
  mkRank_correct 4 3 1 3 3 1 1 3 3 1 3 (Or.inl rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem epTest64 : endpointOK 64 32 capB 10 rank64 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem epTest32 : endpointOK 32 16 capB 15 rank32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem epTest16 : endpointOK 16 8 capB 7 rank16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem epTest8 : endpointOK 8 4 capB 9 rank8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem epTest4 : endpointOK 4 2 capB 10 rank4 = true := by decide +kernel

private theorem totient_pow2 {q : ℕ} (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64) :
    q.totient = q / 2 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num
  · rw [show (8 : ℕ) = 2 ^ 3 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num
  · rw [show (16 : ℕ) = 2 ^ 4 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num
  · rw [show (32 : ℕ) = 2 ^ 5 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num
  · rw [show (64 : ℕ) = 2 ^ 6 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num

private theorem liftTail {q E₀ : ℕ} {E : ℝ}
    (hq : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64)
    (hscan : ErrorBound q (q * M13) ((5760 : ℝ) / (q * M13)) ((E₀ : ℝ) / (q * M13)))
    (hE : (32 : ℝ) * (E₀ : ℝ) / (q * M13) ≤ E) :
    ErrorBound q wheel ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) E := by
  have h1 := lift (p := 17) (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13])
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) hscan
  have h2 := lift (p := 19) (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13])
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) h1
  have h3 := lift (p := 23) (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13])
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) h2
  have h4 := lift (p := 29) (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13])
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) h3
  have h5 := lift (p := 31) (by norm_num) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [M13])
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) h4
  have hw : q * M13 * 17 * 19 * 23 * 29 * 31 = q * M13 * tailPrimes := by
    norm_num [tailPrimes]; ring
  rw [hw] at h5
  have h5' := errorBound_of_coprime_iff (wheel_eq_tail_mul q hq) h5
  have hρ : ((5760 : ℝ) / ((q : ℝ) * (M13 : ℝ)) * (1 - 1 / ((17 : ℕ) : ℝ)) * (1 - 1 / ((19 : ℕ) : ℝ)) *
      (1 - 1 / ((23 : ℕ) : ℝ)) * (1 - 1 / ((29 : ℕ) : ℝ)) * (1 - 1 / ((31 : ℕ) : ℝ))) =
      ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) := by
    rw [totient_pow2 hq]
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [phiWheel, wheel, M13]
  intro a ha hc t ht
  have hz := h5' a ha hc t ht
  rw [hρ] at hz
  have he2 : 2 * (2 * (2 * (2 * (2 * ((E₀ : ℝ) / (q * M13)))))) ≤ E := by
    rw [show 2 * (2 * (2 * (2 * (2 * ((E₀ : ℝ) / (q * M13)))))) = 32 * (E₀ : ℝ) / (q * M13) by ring]
    exact hE
  exact hz.trans he2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem wheel64 : ErrorBound 64 wheel ((phiWheel : ℝ) / ((wheel : ℝ) * Nat.totient 64)) 178 :=
  liftTail (E₀ := 5330880) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (swarScan_sound (E := 5330880) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rfl (by norm_num) (by decide +kernel))
    (by norm_num [M13])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem wheel32 : ErrorBound 32 wheel ((phiWheel : ℝ) / ((wheel : ℝ) * Nat.totient 32)) 178 :=
  liftTail (E₀ := 2665440) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (swarScan_sound (E := 2665440) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl (by norm_num) (by decide +kernel))
    (by norm_num [M13])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem wheel16 : ErrorBound 16 wheel ((phiWheel : ℝ) / ((wheel : ℝ) * Nat.totient 16)) 114 :=
  liftTail (E₀ := 852240) (Or.inr (Or.inr (Or.inl rfl)))
    (swarScan_sound (E := 852240) (Or.inr (Or.inr (Or.inl rfl))) rfl (by norm_num) (by decide +kernel))
    (by norm_num [M13])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem wheel8 : ErrorBound 8 wheel ((phiWheel : ℝ) / ((wheel : ℝ) * Nat.totient 8)) 114 :=
  liftTail (E₀ := 426120) (Or.inr (Or.inl rfl))
    (swarScan_sound (E := 426120) (Or.inr (Or.inl rfl)) rfl (by norm_num) (by decide +kernel))
    (by norm_num [M13])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem wheel4 : ErrorBound 4 wheel ((phiWheel : ℝ) / ((wheel : ℝ) * Nat.totient 4)) 114 :=
  liftTail (E₀ := 213060) (Or.inl rfl)
    (swarScan_sound (E := 213060) (Or.inl rfl) rfl (by norm_num) (by decide +kernel))
    (by norm_num [M13])

end Ap2PowWheelData


namespace Ap2PowSeeds
open Ap2PowEdges

def smallPacked : ℕ := 0x103ffea9588e34c5e5b7e4607acbd000103ffea9588e34c5e5b7e4605a8f1000103f7cab6b3ddadfee1f90f55ff94000103f7cab6b3ddadfee1f90f53ffe6000103efab18dccabea6ff984edac318000103efab18dccabea6ff984ed8c787000103e78bbc01a296e0e4cb5c293058000103e78bbc01a296e0e4cb5c2738a3000103df6ca0205d5f75bcb3c9eb9961000103df6ca0205d5f75bcb3c9e9a5d8000103d74dc536f3516d2b2f982b8d05000103d74dc536f3516d2b2f98299dda000103cf2f2b435cb60ccae77637fe7e000103cf2f2b435cb60ccae776361372000103c710d24391e6d7ab611409554a000103c710d24391e6d7ab6114076e17000103bef2ba358b4d8dcf1583028dbf000103bef2ba358b4d8dcf158300aaa7000103b6d4e31741642ba98ba5ef144f000103b6d4e31741642ba98ba5ed353e000103aeb74ce6acb4e99d76b01d156d000103aeb74ce6acb4e99d76b01b3abf000103a699f7a1c5da3b7ad8b3735414000103a699f7a1c5da3b7ad8b3717d7f0001039e7ce346857ecffd293d628a5b0001039e7ce346857ecffd293d60b7a300010396600fd2e45d90498002918cd700010396600fd2e45d904980028fbe870001038e437d44db419f6cc39923d7640001038e437d44db419f6cc399220ced00010386272b9a630659d9dc417a169c00010386272b9a630659d9dc417850870001037e0b1ad1749754e7eabd4c2b110001037e0b1ad1749754e7eabd4a691500010375ef4ae808f05e508334fc4c1d00010375ef4ae808f05e508334fa8e360001036dd3bbdc191d7badec2b02a1b00001036dd3bbdc191d7badec2b00e7e100010365b86dab9e3ae9f9617d512a7b00010365b86dab9e3ae9f9617d4f74ad0001035d9d605491751d095b748f63a70001035d9d605491751d095b748db1f1000103558293d4ec08bf0fd9e10d1c6a000103558293d4ec08bf0fd9e10b6eee0001034d68082aa742b018b3454c5b060001034d68082aa742b018b3454ab17d000103454dbd53bc800587e80e018dcf000103454dbd53bc800587e80dffe8920001033d33b34e252e0997f9d769dde80001033d33b34e252e0997f9d7683c250001033519ea17daca3ad846bfd716370001033519ea17daca3ad846bfd579320001032d0061aed6e24bab68c750ce180001032d0061aed6e24bab68c74f351900010324e71a11131421c5993c2a612800010324e71a11131421c5993c28cc690001031cce133c890dd5ab18346d3c470001031cce133c890dd5ab18346baabd00010314b54d2f328db22e9813f7478c00010314b54d2f328db22e9813f5bae20001030c9cc7e7096233efad1f2cd72b0001030c9cc7e7096233efad1f2b4e8e00010304848362076a08d9411a1de51300010304848362076a08d9411a1c6095000102fc6c7f9e26940fa00af3fe12e2000102fc6c7f9e26940fa00af3fc927c000102f454bc9960df57410a7ecf1ff0000102f454bc9960df57410a7ecda39e000102ec3d3a51b05b1e8008331d83b0000102ec3d3a51b05b1e8008331c0b78000102e425f8c50f26d36618ffaea8e3000102e425f8c50f26d36618ffad3478000102dc0ef7f1777212c02625007ada000102dc0ef7f1777212c02624ff0aa9000102d3f837d4e37ca79d791c79eeea000102d3f837d4e37ca79d791c7882ee000102cbe1b86d4d968ace4b8b2c2934000102cbe1b86d4d968ace4b8b2ac14e000102c3cb79b8b01fe2625b4003d620000102c3cb79b8b01fe2625b4002726d000102bbb57bb505890127823d4a6535000102bbb57bb505890127823d4905a0000102b39fbe604852662852cd56cec7000102b39fbe604852662852cd557322000102ab8a41b8730cbc2ab7a24d88d5000102ab8a41b8730cbc2ab7a24c3153000102a37505bb8058d92e9800cf5197000102a37505bb8058d92e9800cdfe390001029b600a676ae7bdec7ff57670cc0001029b600a676ae7bdec7ff5752187000102934b4fba2d7a95544c95022c3d000102934b4fba2d7a95544c9500e0eb0001028b36d5b1c2e2b40bdc471009d40001028b36d5b1c2e2b40bdc470ec2bb00010283229c4c260197edc31b42a4af00010283229c4c260197edc31b4161990001027b0ea38751c8e7880328b58a820001027b0ea38751c8e7880328b44b9400010272faeb61413a719ac8f79e1a3400010272faeb61413a719ac8f79cdeca0001026ae773d7ef682c972bf4f8d9250001026ae773d7ef682c972bf4f7a24700010262d43ce95774361df2f02303dd00010262d43ce95774361df2f021d1200001025ac146937490d27e5ca24011d60001025ac146937490d27e5ca23ee32600010252ae90d442006c34ec3f4ae31400010252ae90d442006c34ec3f49b8450001024a9c1ba9bb15936a3a10b20de50001024a9c1ba9bb15936a3a10b0e73b0001024289e711db32fd71c8195f74ef0001024289e711db32fd71c8195e525b0001023a77f30a9dcb8448dac30a67c50001023a77f30a9dcb8448dac309494700010232663f91fe6226155594b4369300010232663f91fe6226155594b31c4c0001022a54cca5f88a04a49bf22f1df70001022a54cca5f88a04a49bf22e07b600010222439a4487e664ea75e48eccf600010222439a4487e664ea75e48dbac50001021a32a86ba82aae7ff8eb62b41f0001021a32a86ba82aae7ff8eb61a5c50001021221f719551a6b2274d699a68b0001021221f719551a6b2274d6989c4e0001020a11864b8a89463264a8ee649b0001020a11864b8a89463264a8ed5e7f00010202015600445b0c326382bd187200010202015600445b0c326382bc1661000101f9f166357e83aa462595214c8c000101f9f166357e83aa462595204eab000101f1e1b6e935072db1751d3c2b54000101f1e1b6e935072db1751d3b3160000101e9d2481963f9c357336782b88c000101e9d2481963f9c357336781c2cd000101e1c319c4077fb7385ddaf3e270000101e1c319c4077fb7385ddaf2f09e000101d9b42be71bcd73f3170c160e03000101d9b42be71bcd73f3170c152033000101d1a57e809d278241b3d79be894000101d1a57e809d278241b3d79afef3000101c997118e87e28879cc84905a32000101c997118e87e28879cc848f74a5000101c188e50ed8634a0b51ede9383b000101c188e50ed8634a0b51ede856bd000101b97af8ff8b1ea6ffa6b3608a9c000101b97af8ff8b1ea6ffa6b35fad27000101b16d4d5e9c999b78bc71744372000101b16d4d5e9c999b78bc717369fc000101a95fe22a09693f3035006bfa3c000101a95fe22a09693f3035006b24e1000101a152b75fce32c4f687ba44b14f000101a152b75fce32c4f687ba43e0060001019945ccfde7ab7a322ac76245010001019945ccfde7ab7a322ac76177c7000101913923025298c65ec071e64f48000101913923025298c65ec071e58624000101892cb96b0bd02a8c487f8c6fc5000101892cb96b0bd02a8c487f8baa9f00010181209036103740de5591eb93f600010181209036103740de5591ead2da0001017914a7615cc3bc0b468cfc2fde0001017914a7615cc3bc0b468cfb72cc0001017108feeaee7b66db8403c31f130001017108feeaee7b66db8403c265e900010168fd96d0c27423a8c1ab011fea00010168fd96d0c27423a8c1ab006aec00010160f26f10d5d3ebdd43d1c6849900010160f26f10d5d3ebdd43d1c5d3b400010158e787a925d0cf7328dfcb1bcd00010158e787a925d0cf7328dfca6ee400010150dce097afb0f473b6d96a064900010150dce097afb0f473b6d9695d7900010148d279da70ca9676ace921615600010148d279da70ca9676ace920bc8100010140c8536f6684062198ee757b8e00010140c8536f6684062198ee74dacd00010138be6d548e53a8a731121798f100010138be6d548e53a8a7311216fbfc00010130b4c787e5bff746b15f2fe7c900010130b4c787e5bff746b15f2f4f2100010128ab62076a5f7ecb3d61aaa2a300010128ab62076a5f7ecb3d61aa0de800010120a23cd119d8df0b45c968359300010120a23cd119d8df0b45c967a4ed000101189957e2f1e2ca67f2123021bd000101189957e2f1e2ca67f2122f95340001011090b33af044054c8e3046978d0001011090b33af044054c8e30460f0600010108884ed712d365adfc4184a34500010108884ed712d365adfc41841eb000010100802ab55777d28a2a42d2bcdc00010100802ab55777d28a2a42d23c55000100f87846d3bc2843678bc9e58571000100f87846d3bc2843678bc9e508f0000100f070a3303eebbfd497c31cc760000100f070a3303eebbfd497c31c4ee9000100e8693fc8ddd95ee74a33645f14000100e8693fc8ddd95ee74a3363eaae000100e0621c9b971846bca9fdf7070c000100e0621c9b971846bca9fdf696b0000100d85b39a668dfabf852ade2f965000100d85b39a668dfabf852ade28d06000100d05496e75176d1440243302205000100d05496e75176d14402432fb9b6000100c84e345c4f3506cf2b0387e0a1000100c84e345c4f3506cf2b03877c5e000100c04812036081a9ce894e3e39b7000100c04812036081a9ce894e3dd972000100b8422fda83d423fbbd739c5ce1000100b8422fda83d423fbbd739c008f000100b03c8ddfb7b3eb14e98f4c5819000100b03c8ddfb7b3eb14e98f4bffe4000100a8372c10fab8805c5365c5fa69000100a8372c10fab8805c5365c5a639000100a0320a6c4b8970180a449cb727000100a0320a6c4b8970180a449c66f9000100982d28efa8de511190e58e7b2b000100982d28efa8de511190e58e2f0500010090288799117ec4158b543360f900010090288799117ec4158b543318cf000100882426668442737370d62e3635000100882426668442737370d62df216000100802005560011127d41d5bd9bf9000100802005560011127d41d5bd5bd6000100781c246583e25d0741ce8debc5000100781c246583e25d0741ce8dafa6000100701883930ebe16e7b53cab9625000100701883930ebe16e7b53cab5e10000100681522dc9fbc0b76a38d76029a000100681522dc9fbc0b76a38d75ce880001006012024036040d0d9d1272ed0c0001006012024036040d0d9d1272bcfc000100580f21bbd0cdf48784f5e21b42000100580f21bbd0cdf48784f5e1ef37000100500c814d6f61a0c05f30f168b2000100500c814d6f61a0c05f30f140a8000100480a20f31116f6152283711dca000100480a20f31116f615228370f9c0000100400800aab555dde38e6ce8830f000100400800aab555dde38e6ce86306000100380620725b96460a0526eaa0ba000100380620725b96460a0526ea84b6000100300480480360206769a08b3197000100300480480360206769a08b199400010028032029ac4b625b017ad3ace400010028032029ac4b625b017ad398e300010020020015560004445b06186d6300010020020015560004445b06185d61000100180120090036010337400dea86000100180120090036010337400dde8600010010008002aab5557777d27dfcff00010010008002aab5557777d27df4ff000100080020005556000111127d2c01000100080020005556000111127d28020001000000000000000000000000000000010000000000000000000000000000
def midPacked : ℕ := 0x7464597c359c8d8a19aaa719006550007464597c359c8d8a19aaa6a58cab50007296666462925efa6de54a9291e3a0007296666462925efa6de54a21cd02b00070cf9cbc825bf9affb34252744b6c00070cf9cbc825bf9affb3424b92079e0006f0fe017d49522bb3eb9592f008ae0006f0fe017d49522bb3eb958c3614300006d57147a69a33164b2b2782669a320006d57147a69a33164b2b277bd52c580006ba51e5762f3c082626165c320d9a0006ba51e5762f3c0826261655c8f6bc00069f9e28f3a2c79932718f3dcdadff00069f9e28f3a2c79932718f378b497a0006855466e0f306c7784090824747890006855466e0f306c77840907c29e50600066b72fa9fcdfd3f9720c0e024a4bd00066b72fa9fcdfd3f9720c0da2c5529000651f8461747792fbc92fd4f14e59f000651f8461747792fbc92fd4940a25e000638e2b199f7620260d7d860fd07ff000638e2b199f7620260d7d85b4d2e6900062030abcc7ebfe38d76963ff68b6900062030abcc7ebfe38d76963a6977f5000607e0a98c71e45f063d36f47df5df000607e0a98c71e45f063d36ef123bd90005eff125d7a622b7c773b9619cb2b60005eff125d7a622b7c773b95c53379f0005d860a1b3e18cd24fde1322f7164a0005d860a1b3e18cd24fde131dcd84950005c12da416eb2fab7e8026fa9292740005c12da416eb2fab7e8026f589c52e0005aa56b9cefa505dcceae4f20ec2dd0005aa56b9cefa505dcceae4ed253ce0000593da756b8330a6bfaa42a6bb1521000593da756b8330a6bfaa42a1f0231200057db76f265fe7b6e63a6b1bec7c1b00057db76f265fe7b6e63a6b173f8194000567ec44cd53e1d8103fdd876e70c8000567ec44cd53e1d8103fdd82de8db00005527799abe89f1fd2af71f049af2c0005527799abe89f1fd2af71ebd6851300053d581675a24ef86fc8291f249df300053d581675a24ef86fc8291acde74d0005288c69308aebc80979459810dd6d0005288c69308aebc809794593d54c8c000514134520127f660ee92dcc193c1e000514134520127f660ee92dc7f91c1a0004ffeb62b0433e6169ce09624012660004ffeb62b0433e6169ce095e38c4c10004ec137f61482d5764519db1812a6b0004ec137f61482d5764519dad9541520004d88a5db34508c3e826509f21e1f40004d88a5db34508c3e826509b4f0ba60004c54ec5127e2cc7e5ce59dfef9a940004c54ec5127e2cc7e5ce59dc35d7660004b25f81c3cf3f62b9235b24da5d2e0004b25f81c3cf3f62b9235b2136b6bc00049fbb64d16f64878deca3823e358100049fbb64d16f64878deca37eb407f000048d6143f801c8506b888e67e35cce00048d6143f801c8506b888e64703c3000047b4ff993f15055f6e4658f66185400047b4ff993f15055f6e4658c09ad5e00046986648f1649e5728cd8948e87a900046986648f1649e5728cd89148469600045803684ea4ef6e58af699933a37800045803684ea4ef6e58af699603096d000446c5eca163a40e6470bfef320b59000446c5eca163a40e6470bfec16acd4000435ccddae27c89e47dca21f75151d000435ccddae27c89e47dca21c6ddb98000425172be298120ae9a14571a114c6000425172be298120ae9a1456eae721b000414a3cbe2334d1f205ae744a8a12e000414a3cbe2334d1f205ae741ca17d400040471b6759a8028bdf049f774037a00040471b6759a8028bdf049f4a8e5ec0003f47fe87a1d5f19a0d2dac96caa090003f47fe87a1d5f19a0d2dac6b4c32e0003e4cd62d1880aeaae3c86f33655590003e4cd62d1880aeaae3c86f09111ad0003d5592a5231191b5214c9227074990003d5592a5231191b5214c91fdd139a0003c62247b746e42ca84a2d8804c0f90003c62247b746e42ca84a2d85833f1c0003b727c7915b29ec086e39b8c9e64b0003b727c7915b29ec086e39b659df300003a868ba372c00458e88f328da650c0003a868ba372c00458e88f3267b632e000399e433b6a92d2ca9b5a093192add000399e433b6a92d2ca9b5a090ca89dc00038b994bc634f1eeef8303b6adcbd200038b994bc634f1eeef8303b46faa0400037d871db61f5dfcaea9e08b90567700037d871db61f5dfcaea9e08961f7b100036facc8625b40db37e93e32baf63800036facc8625b40db37e93e309c422e000362096e246bd68ecb40764c8edbb5000362096e246bd68ecb40764a7e64370003549c34c58a4d55c3f3a4646f8dcf0003549c34c58a4d55c3f3a4626eb7de00034764457102470c378267b27b4a8400034764457102470c378267b0890cdf00033a60cca6c47bfefad513bf26ad9600033a60cca6c47bfefad513bd42952900032d90fa2e2ea8571c5d9b8bd3c0d200032d90fa2e2ea8571c5d9b89fd363c000320f4010907f09b8fe1b686d4ae19000320f4010907f09b8fe1b6850bcde7000314891766b0ed0e3e661d546a15ee000314891766b0ed0e3e661d52ae79000003084f7697868ee41eb6e86fb5ad230003084f7697868ee41eb6e86e0707de0002fc465b007715859cf678fd0c9c0a0002fc465b007715859cf678fb6ad3d80002f06d040ec84d259c4d477a8320380002f06d040ec84d259c4d4778eda27a0002e4c2b42c0e5311f75a0a1be862030002e4c2b42c0e5311f75a0a1a5ef5400002d946b0b2521f28c3a4b798eb601e0002d946b0b2521f28c3a4b7976d6d4d0002cdf841e06714d9f29e35e605955b0002cdf841e06714d9f29e35e4933c060002c2d6b2ce6ee10d6767aae53154810002c2d6b2ce6ee10d6767aae3ca548c0002b7e151628aed2a6abf71595f2d3d0002b7e151628aed2a6abf71580327560002ad176e45bab256bc54063a4ec7cc0002ad176e45bab256bc540638fdabb40002a2785cd8e63ad187f474dcb8b9380002a2785cd8e63ad187f474db71eeed00029803732a1422116a828a8423296500029803732a1422116a828a82e6d04500028db809e9ca6704a25bfd95f2926200028db809e9ca6704a25bfd94c010a8000283957c6099667faca3f0d45cfb30000283957c6099667faca3f0d33430cf0002799b2864d05689174064213e62980002799b2864d05689174064201f4d4500026fc86e505a9dc960a7d924549d8000026fc86e505a9dc960a7d9233ee1ac0002661cb0f6c564f38443feb01131180002661cb0f6c564f38443feaf0490c500025c97559b6cc27e75132ae8ee9a0d00025c97559b6cc27e75132ae7ead74f00025337c3e7cfe381708e2df6a1226500025337c3e7cfe381708e2df5a5fbbe000249fd65e20b96f4e9454fee9c919a000249fd65e20b96f4e9454feda9f38d000240e7a7e37aa2fff223a786b024af000240e7a7e37aa2fff223a785c5d125000237f5f88f7b4e56b7362ee6e3bd1b000237f5f88f7b4e56b7362ee6017d5f00022f27c8ca598a01d4fe81eb97d67400022f27c8ca598a01d4fe81eabd816e0002267c8bb05d2a3068f47996ee39d00002267c8bb05d2a3068f479961b851700021df3b68cfb9ef7a986addcfece9c00021df3b68cfb9ef7a986addc33973d0002158cc0d22ca01ad5b7b4445227ee0002158cc0d22ca01ad5b7b4438e404700020d47240fe141257fe503349c59c600020d47240fe141257fe50333df718a000205225beb9ce548bf481ccca32b41000205225beb9ce548bf481ccbed5ba50001fd1de6182f8c89d2c3b6d0fce7f20001fd1de6182f8c89d2c3b6d04df2020001f539424d90f5e6576d1cf51b005d0001f539424d90f5e6576d1cf4729ccf0001ed73f240dc141f8757b1c547704a0001ed73f240dc141f8757b1c4a591660001e5cd799c6a54e3224a85f576537b0001e5cd799c6a54e3224a85f4dab4d10001de455df80e3c05ca897b078f6f2d0001de455df80e3c05ca897b06f9ff4d0001d6db26d16cd677e38effa2f37a090001d6db26d16cd677e38effa263d0c50001cf8e5d84758a8b7ecd8e94a709d40001cf8e5d84758a8b7ecd8e941d76070001c85e8d43f7cd07ba28c206b3f9740001c85e8d43f7cd07ba28c2062fffe20001c14b4312564464432aa5140985250001c14b4312564464432aa5138b23790001ba540dba56e55e96f0139e85c70d0001ba540dba56e55e96f0139e0ce1760001b3787dc80f95ea2ecce1d75130db0001b3787dc80f95ea2ecce1d6dd8cb10001acb82581eee54531b7d93e5a7c0f0001acb82581eee54531b7d93debe9710001a61298e1e069bc972dfefafa5e220001a61298e1e069bc972dfefa90d30b00019f876d8e8c566505817ebdb15aef00019f876d8e8c566505817ebd4cb0bf000199163ad4b1dcc13718f7057082f1000199163ad4b1dcc13718f705109ba5000192be99a09beffb7337fcfa0df614000192be99a09beffb7337fcf9b2b87b00018c802477b000fdc24db40f0f397d00018c802477b000fdc24db40eb881680001865a7772164c5415dc21ba4884830001865a7772164c5415dc21b9f629c80001804d30347b545cbacb9bb74a18c30001804d30347b545cbacb9bb6fc0c9b00017a57ede9ea23de33fb5db710851a00017a57ede9ea23de33fb5db6c6a78c0001747a513dbef6a623478b65c75d910001747a513dbef6a623478b6581880400016eb3fc55b1e75b49d64cde07142200016eb3fc55b1e75b49d64cddc523b10001690492cbf9432cfdaf98107a1b9e0001690492cbf9432cfdaf98103c13350001636bb9a9832584d2730c7dee649a0001636bb9a9832584d2730c7db418f200015de9176045ff53b51324655493e900015de9176045ff53b51324651de99d0001587c53c5a7af02761d2780504a9b0001587c53c5a7af02761d27801d2c0a00015325180cfacf76ca2d9829b020db00015325180cfacf76ca2d9829806df100014de30ec211e6013b5223ecbe342800014de30ec211e6013b5223ec91df02000148b5e3c3e81866767bc3b6b5f32a000148b5e3c3e81866767bc3b68cd9ec0001439d443f5f158ee3a4d178e1eefd0001439d443f5f158ee3a4d178bc002700013e98deaa11dcbaa377bdc056ced700013e98deaa11dcbaa377bdc033f7b5000139a862bd3c1065f7469e730878a2000139a862bd3c1065f7469e72e89ef8000134cb8170b58352d4e0c48cca267b000134cb8170b58352d4e0c48cad33fa00013001ecf601af700bd5c89645cba000013001ecf601af700bd5c8962bad4e00012b4b58b372c795013767c0d4a28b00012b4b58b372c795013767c0bd4191000126a7793f601642b5d730c01598d9000126a7793f601642b5d730c000e05600012216045b6f5ccf9ced688390795300012216045b6f5ccf9ced68837e56d800011d96b0eff0e793d158f49a6df04700011d96b0eff0e793d158f49a5e52c00001192937074e0cd6893d18cdc2de7a0001192937074e0cd6893d18cdb5b0cf000114cd4fc989cd64555ea19c7519a8000114cd4fc989cd64555ea19c6a4a0f00011082b577d34ed7d5b1a019e7984d00011082b577d34ed7d5b1a019df13b300010c49236829e8bc292cfe63da48e800010c49236829e8bc292cfe63d3ff52000108205601127ec98e0bd083ae4bda000108205601127ec98e0bd083aa2b19000104080ab55de3917ab864b3ea50f8000104080ab55de3917ab864b3e848c90001000000000000000000000000000000010000000000000000000000000000
def largePacked : ℕ := 0x9b823857614764f43e20251db46e989c7ab4f2409b823857614764f43e201c007eff2f723c700b80150bba3796379a4fb6ad6c3d1d7f29c2391208c0150bba3796379a4fb6ad6b1686b8c1a7cd60085002d9264d2d4d6b94153be33729cd4bb4a555b4e002d9264d2d4d6b94153be3122486e403e06418000062adfed51d7edccde68e87012f96c426478a500062adfed51d7edccde68e82611f10c52e459200000d5ad6dce21affc0dd9a35f11897039b587d40000d5ad6dce21affc0dd9a355e3bb72ec078b5000001ceb088b68e80402189798b31b3c1059d72500001ceb088b68e8040218979791f81fb713c99c000003e9e441232817a615846a6d9ac50bd6696c000003e9e441232817a615846a4a607d396c460a00000087975e854001024911f8baf9f1aef3e5f500000087975e854001024911f8b6bcf47fc7352b0000001259ac48bf05d6ef81ba34926c7fb1a1390000001259ac48bf05d6ef81ba3411fea2328396000000027bc2ca9a6f9345d400b89623814cc022000000027bc2ca9a6f9345d400b8873d3c003f1800000000560a773e54157e7c1faa312a0c280bee00000000560a773e54157e7c1faa2f7be88608e6000000000ba4f53ea38636f85f0070601f3fe9aa000000000ba4f53ea38636f85f0070318892e62f0000000001936dc5690c08f37a9ae5229769e5530000000001936dc5690c08f37a9ae51ddd38856600000000003699205c4e74b0cf1ada78414bb85000000000003699205c4e74b0cf1ada77d412ccc900000000000763992e35376b730ce8ee8cd4d55a00000000000763992e35376b730ce8ee8570c8ad00000000000100000000000000000000000000000000000000010000000000000000000000000000

def small (i : ℕ) : ℕ × ℕ := ((smallPacked >>> (256 * i)) % (1 <<< 128), (smallPacked >>> (256 * i + 128)) % (1 <<< 128))
def mid (i : ℕ) : ℕ × ℕ := ((midPacked >>> (256 * i)) % (1 <<< 128), (midPacked >>> (256 * i + 128)) % (1 <<< 128))
def large (i : ℕ) : ℕ × ℕ := ((largePacked >>> (320 * i)) % (1 <<< 160), (largePacked >>> (320 * i + 160)) % (1 <<< 160))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallTest : (List.range 128).all (fun i => small i == atIndex (512 * i)) = true := by decide +kernel

theorem small_covers {i : ℕ} (hi : i < 128) : Covers (512 * i) (small i) := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp smallTest i (List.mem_range.mpr hi))
  rw [show small i = atIndex (512 * i) from eq]
  exact atIndex_covers _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem midTest : (List.range 128).all (fun i => mid i == atIndex (65536 * i)) = true := by decide +kernel

theorem mid_covers {i : ℕ} (hi : i < 128) : Covers (65536 * i) (mid i) := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp midTest i (List.mem_range.mpr hi))
  rw [show mid i = atIndex (65536 * i) from eq]
  exact atIndex_covers _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem largeTest : (List.range 16).all (fun i => large i == atIndex (8388608 * i)) = true := by decide +kernel

theorem large_covers {i : ℕ} (hi : i < 16) : Covers (8388608 * i) (large i) := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp largeTest i (List.mem_range.mpr hi))
  rw [show large i = atIndex (8388608 * i) from eq]
  exact atIndex_covers _

def seed (b : ℕ) : ℕ × ℕ :=
  bif Nat.blt b 262144 then mul (large (b / 16384)) (mul (mid ((b % 16384) / 128)) (small (b % 128)))
  else atIndex (512 * b)

theorem seed_covers (b : ℕ) : Covers (512 * b) (seed b) := by
  rw [seed]
  cases hb : Nat.blt b 262144
  · exact atIndex_covers _
  · have h : b < 262144 := Nat.blt_eq.mp hb
    have l := large_covers (i := b / 16384) (by omega)
    have m := mid_covers (i := (b % 16384) / 128) (by omega)
    have s := small_covers (i := b % 128) (Nat.mod_lt _ (by decide))
    have e := mul_covers l (mul_covers m s)
    rwa [show 8388608 * (b / 16384) + (65536 * ((b % 16384) / 128) + 512 * (b % 128)) = 512 * b by omega] at e

end Ap2PowSeeds
