import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
namespace FastBitmaskSieve

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def bad (j : ℕ) : ℕ → ℕ
  | 0 =>
    let d := j+2
    let r := repMask d (Nat.log 2 (500000 / d) + 1)
    (r <<< (2*d)) ||| (r <<< (1101994 % d))
  | k+1 => bad j k ||| bad (j+2^k) k

def good := (bad 0 10 ||| bad 1024 5 ||| 3) ^^^ ((1 <<< 500000)-1)

def tile (w : ℕ) : ℕ → ℕ
  | 0 => w
  | k+1 => let v := tile w k; v ||| (v <<< (1064 * 2^k))

def guardCol (s : ℕ) := tile (((1 <<< 1064)-1) ^^^ ((1 <<< (2*s))-1)) 9

def hor (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => let w := hor v k; w ||| ((w <<< (2*2^k)) &&& guardCol (2^k))

def ver (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => let w := ver v k; w ||| (w <<< (1064*2^k))

def step (v : ℕ) := (v <<< 1064) ||| ((v <<< 2) &&& guardCol 1)

def reach : ℕ → ℕ
  | 0 => (1 <<< 500000)-1
  | k+1 => ver (hor (good &&& (if k = 0 then reach k else step (reach k))) 9) 9 &&& ((1 <<< 500000)-1)

def pos (i j : ℕ) := 1064*i + 2*j + 1

theorem rowB (d x : ℕ) (hd : 2 ≤ d) (hx : x < 500000) :
    let r := repMask d (Nat.log 2 (500000 / d) + 1)
    ((r <<< (2*d)) ||| (r <<< (1101994 % d))).testBit x = true ↔
      (2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1101994-x := by
  have bound := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mp
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (500000 / d))
  rw [Nat.mul_comm] at bound
  change 500000 < d * 2^(Nat.log 2 (500000 / d) + 1) at bound
  have he := Nat.div_add_mod 1101994 d
  have hm := Nat.mod_lt 1101994 (show 0 < d by omega)
  dsimp only
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, testBit_repMask d (by omega)]
  constructor
  · rintro (⟨h, h', _⟩ | ⟨h, ⟨q,hq⟩, _⟩)
    · exact Or.inl ⟨h, (Nat.dvd_sub_iff_left h (dvd_mul_left d 2)).mp h'⟩
    · right
      have hq' : q ≤ 1101994 / d := Nat.le_of_mul_le_mul_left (by omega : d*q ≤ d*(1101994/d)) (by omega)
      refine ⟨1101994 / d - q, ?_⟩
      rw [Nat.mul_sub]
      omega
  · rintro (⟨h,h'⟩ | ⟨q,hq⟩)
    · exact Or.inl ⟨h, (Nat.dvd_sub_iff_left h (dvd_mul_left d 2)).mpr h', by omega⟩
    · have hq' : q ≤ 1101994 / d := by
        by_contra! hh
        have h := Nat.mul_le_mul_left d (show 1101994/d+1 ≤ q by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        omega
      have h := Nat.mul_le_mul_left d hq'
      refine Or.inr ⟨by omega, ⟨1101994 / d - q, ?_⟩, by omega⟩
      rw [Nat.mul_sub]
      omega

theorem badB (x : ℕ) (hx : x < 500000) (k j : ℕ) :
    (bad j k).testBit x = true ↔
      ∃ d, j+2 ≤ d ∧ d < j+2+2^k ∧ ((2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1101994-x) := by
  induction k generalizing j with
  | zero =>
    rw [bad]
    refine Iff.trans (rowB (j+2) x (by omega) hx) ?_
    constructor
    · exact fun h => ⟨j+2, by omega, by simp, h⟩
    · rintro ⟨d,h,h',hd⟩
      rw [Nat.pow_zero] at h'
      rwa [show d = j+2 by omega] at hd
  | succ k ih =>
    rw [bad, Nat.testBit_or, Bool.or_eq_true, ih, ih, Nat.pow_succ]
    constructor
    · rintro (⟨d,h,h',hd⟩ | ⟨d,h,h',hd⟩) <;> exact ⟨d, by omega, by omega, hd⟩
    · rintro ⟨d,h,h',hd⟩
      by_cases c : d < j+2+2^k
      · exact Or.inl ⟨d,h,c,hd⟩
      · exact Or.inr ⟨d,by omega,by omega,hd⟩

theorem factorB (x : ℕ) (hx : 2 ≤ x) (h : x ≤ 1101994) (hp : ¬ Nat.Prime x) :
    ∃ d, 2 ≤ d ∧ d < 1058 ∧ 2*d ≤ x ∧ d ∣ x := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  rw [sq] at hs
  have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  refine ⟨_, hd, ?_, le_trans (Nat.mul_le_mul_right _ hd) hs, Nat.minFac_dvd _⟩
  by_contra! hh
  have := Nat.mul_le_mul hh hh
  omega

theorem onesB (n x : ℕ) : ((1 <<< n)-1 : ℕ).testBit x = decide (x < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem goodB (x : ℕ) (hx : x < 500000) :
    good.testBit x = true ↔ Nat.Prime x ∧ Nat.Prime (1101994-x) := by
  have h3 : (3 : ℕ).testBit x = decide (x < 2) := Nat.testBit_two_pow_sub_one 2 x
  rw [good, Nat.testBit_xor, onesB, decide_eq_true hx]
  simp only [Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.testBit_or,
    Bool.or_eq_true, h3, decide_eq_true_eq, badB x hx]
  constructor
  · intro h
    have ht : 2 ≤ x := by by_contra! h'; exact h (Or.inr h')
    have no : ∀ d : ℕ, 2 ≤ d → d < 1058 → ((2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1101994-x) → False := by
      intro d a b c
      apply h
      left
      by_cases u : d < 1026
      · exact Or.inl ⟨d,a,by change d < 1026; omega,c⟩
      · exact Or.inr ⟨d,by omega,b,c⟩
    constructor
    · by_contra hn
      obtain ⟨d,a,b,c,e⟩ := factorB x ht (by omega) hn
      exact no d a b (.inl ⟨c,e⟩)
    · by_contra hn
      obtain ⟨d,a,b,_,e⟩ := factorB (1101994-x) (by omega) (by omega) hn
      exact no d a b (.inr e)
  · rintro ⟨p,q⟩
    have ht := p.two_le
    have no : ∀ d : ℕ, 2 ≤ d → d < 1058 → ((2*d ≤ x ∧ d ∣ x) ∨ d ∣ 1101994-x) → False := by
      rintro d a b (⟨c,e⟩ | e)
      · exact Nat.not_prime_of_dvd_of_lt e a (by omega) p
      · exact Nat.not_prime_of_dvd_of_lt e a (by omega) q
    rintro ((⟨d,a,b,c⟩ | ⟨d,a,b,c⟩) | h)
    · change d < 1026 at b
      exact no d a (by omega) c
    · exact no d (by omega) b c
    · omega

def atB (v i j : ℕ) := v.testBit (pos i j) = true

theorem tileB (s j : ℕ) (hs : s ≤ 532) (hj : j < 465) (k i : ℕ) :
    atB (tile (((1 <<< 1064)-1) ^^^ ((1 <<< (2*s))-1)) k) i j ↔
      i < 2^k ∧ s ≤ j := by
  unfold atB
  induction k generalizing i with
  | zero =>
    rw [tile, Nat.testBit_xor, onesB, onesB, Nat.pow_zero]
    unfold pos
    by_cases a : i = 0
    · simp [a]; omega
    · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      simp [show ¬i < 1 by omega]
  | succ k ih =>
    rw [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, Nat.pow_succ]
    by_cases a : 2^k ≤ i
    · rw [show pos i j - 1064*2^k = pos (i-2^k) j by unfold pos; omega, ih]
      unfold pos
      omega
    · have hn : ¬pos i j ≥ 1064*2^k := by unfold pos; omega
      simp only [hn, false_and, or_false]
      omega

theorem leftB (v i j s : ℕ) (hi : i < 465) (hj : j < 465) (hs : s ≤ 532) :
    atB ((v <<< (2*s)) &&& guardCol s) i j ↔ s ≤ j ∧ atB v i (j-s) := by
  have h := tileB s j hs hj 9 i
  unfold atB at *
  rw [guardCol, Nat.testBit_and, Bool.and_eq_true, h, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq]
  have ha : i < 512 := by omega
  by_cases b : s ≤ j
  · rw [show pos i j - 2*s = pos i (j-s) by unfold pos; omega]
    simp [ha,b,show pos i j ≥ 2*s by unfold pos; omega]
  · simp [b]

theorem upB (v i j s : ℕ) (hj : j < 465) :
    atB (v <<< (1064*s)) i j ↔ s ≤ i ∧ atB v (i-s) j := by
  unfold atB
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  by_cases a : s ≤ i
  · rw [show pos i j - 1064*s = pos (i-s) j by unfold pos; omega]
    simp [a,show pos i j ≥ 1064*s by unfold pos; omega]
  · simp [a,show ¬pos i j ≥ 1064*s by unfold pos; omega]

theorem orB (u v i j : ℕ) : atB (u ||| v) i j ↔ atB u i j ∨ atB v i j := by
  simp only [atB, Nat.testBit_or, Bool.or_eq_true]

theorem horB (v i : ℕ) (hi : i < 465) (k : ℕ) (hk : k ≤ 9) (j : ℕ) (hj : j < 465) :
    atB (hor v k) i j ↔ ∃ b, b ≤ j ∧ j < b+2^k ∧ atB v i b := by
  induction k generalizing j with
  | zero =>
    rw [hor, Nat.pow_zero]
    constructor
    · exact fun h => ⟨j,le_rfl,by omega,h⟩
    · rintro ⟨b,a,c,h⟩
      rwa [show b = j by omega] at h
  | succ k ih =>
    have hs : 2^k ≤ 532 := le_trans (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : k ≤ 9)) (by decide)
    rw [hor, orB, leftB _ _ _ _ hi hj hs, ih (by omega) j hj, ih (by omega) (j-2^k) (lt_of_le_of_lt (Nat.sub_le _ _) hj), Nat.pow_succ]
    constructor
    · rintro (⟨b,a,c,h⟩ | ⟨_,b,a,c,h⟩) <;> exact ⟨b,by omega,by omega,h⟩
    · rintro ⟨b,a,c,h⟩
      by_cases t : j < b+2^k
      · exact Or.inl ⟨b,a,t,h⟩
      · exact Or.inr ⟨by omega,b,by omega,by omega,h⟩

theorem verB (v j : ℕ) (hj : j < 465) (k : ℕ) (hk : k ≤ 9) (i : ℕ) (hi : i < 465) :
    atB (ver v k) i j ↔ ∃ b, b ≤ i ∧ i < b+2^k ∧ atB v b j := by
  induction k generalizing i with
  | zero =>
    rw [ver, Nat.pow_zero]
    constructor
    · exact fun h => ⟨i,le_rfl,by omega,h⟩
    · rintro ⟨b,a,c,h⟩
      rwa [show b = i by omega] at h
  | succ k jh =>
    rw [ver, orB, upB _ _ _ _ hj, jh (by omega) i hi, jh (by omega) (i-2^k) (lt_of_le_of_lt (Nat.sub_le _ _) hi), Nat.pow_succ]
    constructor
    · rintro (⟨b,a,c,h⟩ | ⟨_,b,a,c,h⟩) <;> exact ⟨b,by omega,by omega,h⟩
    · rintro ⟨b,a,c,h⟩
      by_cases t : i < b+2^k
      · exact Or.inl ⟨b,a,t,h⟩
      · exact Or.inr ⟨by omega,b,by omega,by omega,h⟩

theorem expandB (v i j : ℕ) (hi : i < 465) (hj : j < 465) :
    atB (ver (hor v 9) 9) i j ↔ ∃ a ≤ i, ∃ b ≤ j, atB v a b := by
  rw [verB _ _ hj _ le_rfl _ hi]
  simp only [show (2:ℕ)^9 = 512 by rfl]
  constructor
  · rintro ⟨a,ha,_,h⟩
    obtain ⟨b,hb,_,e⟩ := (horB v a (by omega) 9 le_rfl j hj).mp h
    exact ⟨a,ha,b,hb,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    refine ⟨a,ha,by omega,(horB v a (by omega) 9 le_rfl j hj).mpr ⟨b,hb,?_,e⟩⟩
    change j < b+512
    omega

def pairB (i j : ℕ) := Nat.Prime (pos i j) ∧ Nat.Prime (1101994-pos i j)

open Classical in
noncomputable def score : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun i prev => Nat.rec 0 (fun j left =>
    max (prev (j+1)) left + if pairB i j then 1 else 0))

theorem zeroRow (j : ℕ) : score 0 j = 0 := rfl
theorem zeroCol (i : ℕ) : score i 0 = 0 := by cases i <;> rfl

noncomputable def beforeB (i j : ℕ) := max (score i (j+1)) (score (i+1) j)

open Classical in
theorem scoreB (i j : ℕ) :
    score (i+1) (j+1) = beforeB i j + if pairB i j then 1 else 0 := rfl

theorem levelB (k i j : ℕ) :
    k+1 ≤ score i j ↔ ∃ a < i, ∃ b < j, pairB a b ∧ k ≤ beforeB a b := by
  induction i generalizing j with
  | zero => simp [zeroRow]
  | succ i ih =>
    induction j with
    | zero => simp [zeroCol]
    | succ j jh =>
      have e : k+1 ≤ score (i+1) (j+1) ↔
          (k+1 ≤ score i (j+1) ∨ k+1 ≤ score (i+1) j) ∨
          pairB i j ∧ k ≤ beforeB i j := by
        rw [scoreB, beforeB]
        by_cases p : pairB i j <;> simp only [p, ite_true, ite_false, true_and, false_and, or_false] <;> omega
      rw [e, ih, jh]
      constructor
      · rintro ((⟨a,ha,b,hb,h⟩ | ⟨a,ha,b,hb,h⟩) | h)
        · exact ⟨a,by omega,b,hb,h⟩
        · exact ⟨a,ha,b,by omega,h⟩
        · exact ⟨i,by omega,j,by omega,h⟩
      · rintro ⟨a,ha,b,hb,h⟩
        by_cases x : a < i
        · exact .inl (.inl ⟨a,x,b,hb,h⟩)
        by_cases y : b < j
        · exact .inl (.inr ⟨a,ha,b,y,h⟩)
        rw [show a = i by omega, show b = j by omega] at h
        exact .inr h

def sourceB (k : ℕ) := if k = 0 then reach k else step (reach k)

theorem sourceSpec (k : ℕ)
    (ih : ∀ i j : ℕ, i < 465 → j < 465 → (atB (reach k) i j ↔ k ≤ score (i+1) (j+1)))
    (i j : ℕ) (hi : i < 465) (hj : j < 465) :
    atB (sourceB k) i j ↔ k ≤ beforeB i j := by
  by_cases h : k = 0
  · rw [sourceB, ite_eq_left h, ih _ _ hi hj, h]
    simp
  have hu : (1 ≤ i ∧ atB (reach k) (i-1) j) ↔ k ≤ score i (j+1) := by
    cases i with
    | zero => simp [zeroRow,h]
    | succ i => simp [ih i j (by omega) hj]
  have hl : (1 ≤ j ∧ atB (reach k) i (j-1)) ↔ k ≤ score (i+1) j := by
    cases j with
    | zero => simp [zeroCol,h]
    | succ j => simp [ih i j hi (by omega)]
  rw [sourceB, ite_eq_right h, step, orB, upB _ _ _ 1 hj, leftB _ _ _ 1 hi hj (by omega),
    hu, hl, beforeB, le_max_iff]

theorem andB (u v i j : ℕ) : atB (u &&& v) i j ↔ atB u i j ∧ atB v i j := by
  simp only [atB, Nat.testBit_and, Bool.and_eq_true]

theorem reachB (k i j : ℕ) (hi : i < 465) (hj : j < 465) :
    atB (reach k) i j ↔ k ≤ score (i+1) (j+1) := by
  have full : atB ((1 <<< 500000)-1) i j := by
    rw [atB, onesB, decide_eq_true_eq, pos]
    omega
  induction k generalizing i j with
  | zero => rw [reach]; exact iff_of_true full (Nat.zero_le _)
  | succ k ih =>
    rw [reach, andB, and_iff_left full, expandB _ _ _ hi hj, levelB]
    simp only [Nat.lt_succ_iff]
    have spec (a b : ℕ) (ha : a ≤ i) (hb : b ≤ j) :
        atB (good &&& sourceB k) a b ↔ pairB a b ∧ k ≤ beforeB a b := by
      have ha' : a < 465 := by omega
      have hb' : b < 465 := by omega
      rw [andB, sourceSpec k (by
        intro x y hx hy
        apply ih x y hx hy
        rw [atB, onesB, decide_eq_true_eq, pos]
        omega) a b ha' hb']
      exact and_congr (goodB (pos a b) (by unfold pos; omega)) Iff.rfl
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨a,ha,b,hb,(spec a b ha hb).mp h⟩
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨a,ha,b,hb,(spec a b ha hb).mpr h⟩
theorem calcB : ((reach 50).testBit (pos 65 464) && (reach 53).testBit (pos 464 65) &&
    !(reach 59).testBit (pos 265 265)) = true := by decide +kernel

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refute34ec68be064e872971333e3b : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let hit := fun i : ℕ => Nat.Prime (2*i+1) ∧ Nat.Prime (n-(2*i+1))
        let m := 2*(k^2/3)
        ∀ L : ℕ → ℕ → ℕ,
          (∀ j : ℕ, L 0 j = 0) → (∀ i : ℕ, L i 0 = 0) →
          (∀ i < 2*m, ∀ j < 2*m, L (i+1) (j+1) =
            max (L i (j+1)) (L (i+1) j) + (if hit (i*(2*m)+j) then 1 else 0)) →
          4*(L (m/4) (7*m/4) + L (7*m/4) (m/4)) < 7*L m m) := by
  intro h
  have g := h 20 le_rfl 1101994 (by change 1048576 ≤ 1101994; omega)
      (by change 1101994 < 2097152; omega) ⟨550997,rfl⟩
  dsimp only [Nat.reducePow, Nat.reduceMul, Nat.reduceDiv] at g
  have e : 4*(score 66 465 + score 465 66) < 7*score 266 266 := by
    refine g score zeroRow zeroCol ?_
    intro i _ j _
    change score (i+1) (j+1) = _
    rw [scoreB, beforeB, pairB, show pos i j = 2*(i*532+j)+1 by
      change pos i j = 2*(i*532+j)+1
      unfold pos
      omega]
    split <;> rename_i p <;> simp only [p, ite_true, ite_false]
  have c := calcB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
  have x : 50 ≤ score 66 465 := (reachB 50 65 464 (by omega) (by omega)).mp c.1.1
  have y : 53 ≤ score 465 66 := (reachB 53 464 65 (by omega) (by omega)).mp c.1.2
  have z : ¬ 59 ≤ score 266 266 := by
    intro hz
    have a := (reachB 59 265 265 (by omega) (by omega)).mpr hz
    unfold atB at a
    exact Bool.false_ne_true (c.2.symm.trans a)
  omega
