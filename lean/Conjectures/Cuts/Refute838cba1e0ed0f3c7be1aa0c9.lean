import Mathlib

namespace CoinScanner24

-- Bit sieve and modular population count adapted from the local GNSimpson proof.

open Finset

def tile (d t a : ℕ) : ℕ := ((2^(d*t)-1) / (2^d-1)) * a

theorem tile_step (d t a : ℕ) (hd : 0 < d) :
    tile d (t+1) a = 2^d * tile d t a + a := by
  have h : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  have h1 : 0 < 2^d-1 := by omega
  have g (k : ℕ) : ∃ z : ℕ, 2^(d*k) = z * (2^d - 1) + 1 := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨2^d*z+1, ?_⟩
      rw [Nat.mul_succ, pow_add, hz, mul_comm _ (2^d), mul_add, mul_one,
          Nat.add_mul, one_mul, add_assoc, Nat.sub_add_cancel h.le, mul_assoc]
  obtain ⟨z,hz⟩ := g t
  unfold tile
  rw [Nat.mul_succ, pow_add, hz, Nat.add_sub_cancel, Nat.mul_div_cancel _ h1,
      mul_comm _ (2^d), mul_add, mul_one, Nat.add_sub_assoc h.le, ← mul_assoc,
      ← Nat.succ_mul, Nat.mul_div_cancel _ h1, Nat.succ_mul, mul_assoc]

theorem tile_bit {d t a i : ℕ} (hd : 0 < d) (ha : a < 2^d) (hi : i < d*t) :
    (tile d t a).testBit i = a.testBit (i % d) := by
  induction t generalizing i with
  | zero => simp at hi
  | succ t ih =>
    rw [tile_step d t a hd, Nat.testBit_two_pow_mul_add _ ha]
    rw [Nat.mul_succ] at hi
    split
    · rename_i h; rw [Nat.mod_eq_of_lt h]
    · rename_i h; rw [ih (by omega), Nat.mod_eq_sub_mod (show d ≤ i by omega) |>.symm]

def rep (d a : ℕ) := tile d (331778/d+1) a

theorem rep_bit {d a i : ℕ} (hd : 0 < d) (ha : a < 2^d) (hi : i < 331778) :
    (rep d a).testBit i = a.testBit (i % d) := by
  apply tile_bit hd ha
  rw [Nat.mul_succ]
  have := Nat.mod_add_div 331778 d
  have := Nat.mod_lt 331778 hd
  omega

def sieve (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve f k ||| f (k+2)

theorem sieve_bit (f : ℕ → ℕ) (i k : ℕ) :
    (sieve f k).testBit i = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ (f d).testBit i = true := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨d,h,e,b⟩|h)
      · exact ⟨d,h,by omega,b⟩
      · exact ⟨k+2,by omega,le_rfl,h⟩
    · rintro ⟨d,h,e,b⟩
      by_cases he : d = k+2
      · exact Or.inr (he ▸ b)
      · exact Or.inl ⟨d,h,by omega,b⟩

def fw (d : ℕ) := rep d 1 ^^^ (2^d)
def forward := (2^331778-1) ^^^ (sieve fw 575 % 2^331778)

theorem composite (x : ℕ) (h : 2 ≤ x) (u : x ≤ 331777) :
    ¬ x.Prime ↔ ∃ d, 2 ≤ d ∧ d ≤ 576 ∧ d ∣ x ∧ d ≠ x := by
  constructor
  · intro hn
    have hh := Nat.minFac_prime (show x ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < x by omega) hn
    exact ⟨_,hh.two_le,by nlinarith,Nat.minFac_dvd x,fun he => hn (he ▸ hh)⟩
  · rintro ⟨d,l,_,hd,ne⟩ hp
    have := hp.eq_one_or_self_of_dvd d hd
    omega

theorem forward_bit {i : ℕ} (lo : 2 ≤ i) (hi : i < 331778) :
    forward.testBit i = true ↔ i.Prime := by
  have hh : (sieve fw 575).testBit i = true ↔ ¬ i.Prime := by
    rw [sieve_bit, composite i lo (by omega)]
    refine exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
    rw [fw, Nat.testBit_xor, rep_bit (by omega : 0 < d)
      (one_lt_pow₀ (by decide) (by omega : d ≠ 0)) hi, Nat.testBit_two_pow,
      show (1:ℕ).testBit (i % d) = decide (0 = i % d) from Nat.testBit_two_pow (n := 0) (m := i % d), Nat.dvd_iff_mod_eq_zero]
    by_cases he : d = i
    · simp [he]
    · simp [he,eq_comm]
  simp [forward, Nat.testBit_xor, hi, ← Bool.not_eq_true, hh]

def acc (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => acc x i + ((x &&& rep 20 (2^i)) % 1048575) * 2^(20-i)
def pop (x : ℕ) := acc x 20 % 1048575

theorem bit_sum (x n : ℕ) : x % 2^n =
    ∑ i ∈ range n, if x.testBit i then 2^i else 0 := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ← ih, pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_add_div (x % (2^n*2)) (2^n)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    rw [← h]
    rcases Nat.mod_two_eq_zero_or_one (x / 2^n) with e|e <;> simp [e]

def Matches (S : Finset ℕ) (x : ℕ) : Prop :=
  x < 2^331778 ∧ ∀ i, i ∈ S ↔ x.testBit i = true

theorem matched_lt {S : Finset ℕ} {x i : ℕ} (h : Matches S x) (hi : i ∈ S) :
    i < 331778 := by
  by_contra! hn
  have e := Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by decide) hn))
  simp [(h.2 i).mp hi] at e

theorem lane {S : Finset ℕ} {x : ℕ} (h : Matches S x) (r : ℕ) (hr : r < 20) :
    (x &&& rep 20 (2^r)) = ∑ i ∈ S, if i % 20 = r then 2^i else 0 := by
  have e : x &&& rep 20 (2^r) < 2^331778 := lt_of_le_of_lt Nat.and_le_left h.1
  rw [← Nat.mod_eq_of_lt e, bit_sum]
  have hs : S ⊆ range 331778 := fun _ hi => mem_range.mpr (matched_lt h hi)
  have hf : (range 331778).filter (fun i => i ∈ S) = S := by
    ext i
    exact mem_filter.trans ⟨And.right,fun a => ⟨hs a,a⟩⟩
  conv_rhs => rw [← hf, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.testBit_and, rep_bit (by decide : 0 < 20)
    (Nat.pow_lt_pow_right (by decide) hr) (mem_range.mp hi), Nat.testBit_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← h.2, eq_comm (a := r), ite_and]

theorem pop_matches {S : Finset ℕ} {x : ℕ} (h : Matches S x) : pop x = S.card := by
  have hs : S ⊆ range 331778 := fun _ hi => mem_range.mpr (matched_lt h hi)
  have hc : S.card < 1048575 := by
    have := card_le_card hs
    rw [card_range] at this
    omega
  have ha (n : ℕ) : acc x n =
      ∑ r ∈ range n, ((x &&& rep 20 (2^r)) % 1048575) * 2^(20-r) := by
    induction n with
    | zero => simp [acc]
    | succ n ih => rw [acc, sum_range_succ, ih]
  have hm : acc x 20 ≡ S.card [MOD 1048575] := by
    rw [ha, card_eq_sum_ones, ← sum_fiberwise_of_maps_to (s := S) (t := range 20) (g := fun i : ℕ => i % 20)
      (fun i _ => mem_range.mpr (Nat.mod_lt i (by decide))) (fun _ => 1)]
    apply Nat.ModEq.sum
    intro r hr
    rw [lane h r (mem_range.mp hr), ← sum_filter (fun i : ℕ => i % 20 = r) (fun i => 2^i)]
    refine ((Nat.mod_modEq _ _).mul_right _).trans ?_
    rw [sum_mul]
    apply Nat.ModEq.sum
    intro i hi
    have hr' := (mem_filter.mp hi).2
    rw [← pow_add, show i + (20-r) = 20*(i/20+1) by
      rw [Nat.mul_succ]; have := Nat.mod_add_div i 20; omega, pow_mul]
    simpa only [one_pow] using (show 2^20 ≡ 1 [MOD 1048575] by decide +kernel).pow (i/20+1)
  exact Eq.trans (show acc x 20 % 1048575 = S.card % 1048575 from hm) (Nat.mod_eq_of_lt hc)

def mask (b n : ℕ) := (forward &&& ((2^n-1) ^^^ (2^b-1))) % 2^331778

theorem mask_bit {b n i : ℕ} (hb : 2 ≤ b) (h : b ≤ n) (hu : n ≤ 331778) :
    (mask b n).testBit i = true ↔ b ≤ i ∧ i < n ∧ i.Prime := by
  rw [mask, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < b
  · simp [hi,show i < n by omega,show ¬ b ≤ i by omega]
  by_cases hn : i < n
  · rw [Bool.and_eq_true, Bool.and_eq_true, forward_bit (by omega) (by omega)]
    simp [hn,hi,show b ≤ i by omega,show i < 331778 by omega]
  simp [hn,hi]

theorem prefix_count (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 331778) :
    Nat.count Nat.Prime n = pop (mask 2 n) := by
  rw [Nat.count_eq_card_filter_range]
  symm
  refine pop_matches ⟨Nat.mod_lt _ (by positivity),fun i => ?_⟩
  rw [mem_filter, mem_range, mask_bit le_rfl hl hu]
  exact ⟨fun h => ⟨h.2.two_le,h⟩,And.right⟩

theorem pool_count : ((Icc 5 (24^4)).filter Nat.Prime).card = 28544 := by
  have hh : Matches ((Icc 5 (24^4)).filter Nat.Prime) (mask 5 331777) := by
    refine ⟨Nat.mod_lt _ (by positivity),fun i => ?_⟩
    rw [mem_filter, mem_Icc, mask_bit (by decide) (by decide) (by decide)]
    rw [show 24^4 = (331776 : ℕ) by decide]
    simp only [Nat.lt_succ_iff, and_assoc]
  rw [← pop_matches hh]
  decide +kernel

theorem counts : Nat.count Nat.Prime 154799 = 14256 ∧
    Nat.count Nat.Prime 156152 = 14371 := by
  rw [prefix_count 154799 (by decide) (by decide), prefix_count 156152 (by decide) (by decide)]
  decide +kernel

-- Only 1353 candidate integers need the reflected sieve.
def reflDigit (a d : ℕ) := tile d (1353/d+1) (2^(a % d))
def reflected (a : ℕ) := (2^1353-1) ^^^ (sieve (reflDigit a) 4199 % 2^1353)
def hits (a : ℕ) := (forward >>> 154799) &&& reflected a

theorem refl_bit {a i : ℕ} (ha : 17454077 ≤ a) (hu : a ≤ 17454083) (hi : i < 1353) :
    (reflected a).testBit i = true ↔ (a-i).Prime := by
  have hh : (sieve (reflDigit a) 4199).testBit i = true ↔ ¬ (a-i).Prime := by
    rw [sieve_bit]
    have hh (d : ℕ) (hd : 2 ≤ d) : (reflDigit a d).testBit i = true ↔ d ∣ a-i := by
      have hd' : 0 < d := by omega
      have hlen : i < d*(1353/d+1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 1353 d
        have := Nat.mod_lt 1353 hd'
        omega
      rw [reflDigit, tile_bit hd' (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hd')) hlen,
        Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
      exact Nat.modEq_iff_dvd' (by omega : i ≤ a)
    constructor
    · rintro ⟨d,l,u,h⟩ hp
      have := hp.eq_one_or_self_of_dvd d ((hh d l).mp h)
      omega
    · intro hn
      have hp := Nat.minFac_prime (show a-i ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < a-i by omega) hn
      have bound : a-i ≤ 17454083 := by omega
      exact ⟨_,hp.two_le,by nlinarith, (hh _ hp.two_le).mpr (Nat.minFac_dvd _)⟩
  simp [reflected, Nat.testBit_xor, hi, ← Bool.not_eq_true, hh]

theorem hits_bit {a i : ℕ} (ha : 17454077 ≤ a) (hu : a ≤ 17454083) (hi : i < 1353) :
    (hits a).testBit i = true ↔ (154799+i).Prime ∧ (a-i).Prime := by
  rw [hits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    forward_bit (by omega) (by omega), refl_bit ha hu hi]

theorem hits0 : hits 17454077 = 1 := by decide +kernel
theorem hits1 : hits 17454083 = 0 := by decide +kernel

theorem start_hit : Nat.Prime (17608876 - Nat.nth Nat.Prime 14256) := by
  have hh := (hits_bit (a := 17454077) (i := 0) le_rfl (by decide) (by decide)).mp
    (by rw [hits0]; decide)
  have eq : Nat.nth Nat.Prime 14256 = 154799 := by
    rw [← counts.1]
    exact Nat.nth_count hh.1
  rw [eq]
  exact hh.2

theorem forbidden (r j : ℕ) (l : 14256 ≤ r) (u : r ≤ 14370)
    (hj : j = 0 ∧ 14256 < r ∨ j = 1) :
    ¬ Nat.Prime (17608876 + 6*j - Nat.nth Nat.Prime r) := by
  let p := Nat.nth Nat.Prime r
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hcount : Nat.count Nat.Prime p = r :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have hl : 154799 ≤ p :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (counts.1.trans_le l)
  have hu : p < 156152 := Nat.nth_lt_of_lt_count (by rw [counts.2]; omega)
  have hi : p-154799 < 1353 := by omega
  have hpp : (154799 + (p-154799)).Prime := by rwa [Nat.add_sub_of_le hl]
  change ¬ Nat.Prime (17608876 + 6*j - p)
  intro hf
  rcases hj with ⟨rfl,hr⟩|rfl
  · have ne : p ≠ 154799 := by
      intro he
      rw [he, counts.1] at hcount
      omega
    have ht := (hits_bit (a := 17454077) le_rfl (by decide) hi).mpr
      ⟨hpp,by rw [show 17454077-(p-154799) = 17608876+6*0-p by omega]; exact hf⟩
    rw [hits0, show (1:ℕ) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq] at ht
    omega
  · have ht := (hits_bit (a := 17454083) (by decide) le_rfl hi).mpr
      ⟨hpp,by rw [show 17454083-(p-154799) = 17608876+6*1-p by omega]; exact hf⟩
    simp [hits1] at ht

noncomputable def leftSet (j i : ℕ) :=
  (range 97).filter fun d => d ≤ i ∧ (17608876 + 6*j - Nat.nth Nat.Prime (i-d+2)).Prime

noncomputable def rightSet (j i : ℕ) :=
  (range 97).filter fun d => i+d < 28544 ∧ (17608876 + 6*j - Nat.nth Nat.Prime (i+d+2)).Prime

def Rules (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ j < 24, ∀ i < 28544,
    2*f j i =
      (if h : (leftSet j i).Nonempty then f (j+1) (i-(leftSet j i).min' h) else 0) +
      (if h : (rightSet j i).Nonempty then f (j+1) (i+(rightSet j i).min' h) else 0)

theorem bounded (f : ℕ → ℕ → ℝ) (last : ∀ i < 28544, f 24 i = 1)
    (rule : Rules f) (t j : ℕ) (ht : j+t = 24) (i : ℕ) (hi : i < 28544) :
    f j i ≤ 1 := by
  induction t generalizing j i with
  | zero =>
    have : j = 24 := by omega
    rw [this,last i hi]
  | succ t ih =>
    have h := rule j (by omega) i hi
    have next (a : ℕ) (ha : a < 28544) := ih (j+1) (by omega) a ha
    split at h
    · rename_i he
      have ha := next (i-(leftSet j i).min' he) (by omega)
      split at h
      · rename_i hr
        have hb := next _ (mem_filter.mp ((rightSet j i).min'_mem hr)).2.1
        linarith
      · linarith
    · split at h
      · rename_i hr
        have hb := next _ (mem_filter.mp ((rightSet j i).min'_mem hr)).2.1
        linarith
      · linarith

theorem noRight (j i : ℕ) (lo : 14254 ≤ i) (hi : i ≤ 14272)
    (hj : j = 0 ∧ i = 14272 ∨ j = 1) : ¬ (rightSet j i).Nonempty := by
  rintro ⟨d,hd⟩
  obtain ⟨hd,_,hp⟩ := mem_filter.mp hd
  have hu := mem_range.mp hd
  exact forbidden (i+d+2) j (by omega) (by omega) (by omega) hp

theorem contradiction24 (f : ℕ → ℕ → ℝ) (last : ∀ i < 28544, f 24 i = 1)
    (rule : Rules f) (success : 1 ≤ 2*f 0 14272) : False := by
  have h0 := rule 0 (by decide) 14272 (by decide)
  have ha : 18 ∈ leftSet 0 14272 :=
    mem_filter.mpr ⟨mem_range.mpr (by decide),by decide,start_hit⟩
  have hx : (leftSet 0 14272).Nonempty := ⟨18,ha⟩
  rw [dite_eq_left hx, dite_eq_right (noRight 0 14272 (by decide) le_rfl (by decide)), add_zero] at h0
  let i := 14272 - (leftSet 0 14272).min' hx
  have he := (leftSet 0 14272).min'_le 18 ha
  have lo : 14254 ≤ i := by unfold i; omega
  have hi : i ≤ 14272 := Nat.sub_le _ _
  change 2 * f 0 14272 = f 1 i at h0
  have h1 := rule 1 (by decide) i (by omega)
  rw [dite_eq_right (noRight 1 i lo hi (Or.inr rfl)), add_zero] at h1
  split at h1
  · rename_i hl
    have h2 := bounded f last rule 22 2 rfl (i-(leftSet 1 i).min' hl) (by omega)
    change 2 * f 1 i = f 2 _ at h1
    linarith
  · linarith

end CoinScanner24

open CoinScanner24

theorem Conjectures.Cuts.Refute838cba1e0ed0f3c7be1aa0c9 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (k^4)).filter Nat.Prime
        let hit := fun j p : ℕ => Nat.Prime (n+6*j-p)
        let m := P.card
        let D := Finset.range (k*Nat.log 2 k + 1)
        let ok := fun j i : ℕ => hit j (Nat.nth Nat.Prime (i+2))
        ∃ f : ℕ → ℕ → ℝ, (∀ i < m, f k i = 1) ∧
          (∀ j < k, ∀ i < m,
            let A := D.filter (fun d => d ≤ i ∧ ok j (i-d))
            let B := D.filter (fun d => i+d < m ∧ ok j (i+d))
            2*f j i = (if h : A.Nonempty then f (j+1) (i-A.min' h) else 0) +
              (if h : B.Nonempty then f (j+1) (i+B.min' h) else 0)) ∧
          1 ≤ 2*f 0 (m/2)) := by
  intro h
  have inst := h 24 (by decide) 17608876 (by decide) (by decide) ⟨8804438,rfl⟩
  dsimp only at inst
  rw [pool_count, show 24 * Nat.log 2 24 + 1 = 97 by decide +kernel] at inst
  obtain ⟨f,last,rule,success⟩ := inst
  exact contradiction24 f last rule success
