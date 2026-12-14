import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseLow1

namespace Low43
namespace CRTBase
open Finset Density Words HistLanes Rank
def mark (w V p : ℕ) : ℕ := ones (w * p) (V / p) <<< (w * (p - 1))
def multiple (p i : ℕ) : ℕ := if p ∣ i + 1 then 1 else 0
def flag (v i : ℕ) : ℕ := if (i + 1).Coprime v then 1 else 0
def prefixCount (v n : ℕ) : ℕ := total (flag v) n
private theorem mark_blocks (w p k : ℕ) (wp : 0 < w) (hp : 0 < p) :
    packed w (k * p) (multiple p) = packed (w * p) k (fun _ => 1) * (2 ^ w) ^ (p - 1) := by
  induction k with
  | zero => simp [packed, word]
  | succ k ih =>
    have tail : word (2 ^ w) p (fun j => multiple p (k * p + j)) = (2 ^ w) ^ (p - 1) := by
      unfold word
      rw [sum_eq_single_of_mem (p - 1) (mem_range.mpr (by omega) : p - 1 ∈ range p)]
      · have h : p ∣ k * p + (p - 1) + 1 := by
          rw [show k * p + (p - 1) + 1 = (k + 1) * p by rw [Nat.succ_mul]; omega]
          exact dvd_mul_left _ _
        simp [multiple, h]
      · intro i hi hne
        have lt := mem_range.mp hi
        have h : ¬ p ∣ k * p + i + 1 := by
          intro h
          rw [Nat.add_assoc] at h
          have hd : p ∣ i + 1 := (Nat.dvd_add_iff_right (dvd_mul_left p k)).mpr h
          have ge := Nat.le_of_dvd (Nat.succ_pos i) hd
          omega
        simp [multiple, h]
    rw [Nat.succ_mul]
    change word (2 ^ w) (k * p + p) (multiple p) = _
    rw [Words.split, tail]
    change packed w (k * p) (multiple p) + _ = _
    rw [ih]
    have add_one : packed (w * p) (k + 1) (fun _ => 1) =
        packed (w * p) k (fun _ => 1) + (2 ^ (w * p)) ^ k := by simp [packed, word, sum_range_succ]
    rw [add_one, Nat.add_mul, ← pow_mul, ← pow_mul, show w * (k * p) = (w * p) * k by ring]
    rw [pow_mul 2 (w * p) k]
theorem mark_eq {w V p : ℕ} (wp : 0 < w) (hp : 0 < p) (hd : p ∣ V) :
    mark w V p = packed w V (multiple p) := by
  rw [mark, ones_eq _ _ (Nat.mul_pos wp hp), Nat.shiftLeft_eq, pow_mul]
  rw [← mark_blocks w p (V / p) wp hp, Nat.div_mul_cancel hd]
def sieve (w V : ℕ) : List ℕ → ℕ
  | [] => ones w V
  | p :: ps => sieve w V ps &&& (ones w V - mark w V p)
theorem sieve_eq {w V : ℕ} (hw : 0 < w) (ps : List ℕ) (pr : ∀ p ∈ ps, Nat.Prime p)
    (divs : ∀ p ∈ ps, p ∣ V) : sieve w V ps = packed w V (flag ps.prod) := by
  have onefit : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  induction ps with
  | nil =>
    rw [sieve, ones_eq _ _ hw]
    exact same_pack fun i _ => by simp [flag]
  | cons p ps ih =>
    have hp := pr p List.mem_cons_self
    have hm (i : ℕ) (_ : i < V) : multiple p i ≤ 1 := by unfold multiple; split <;> decide
    rw [sieve, ih (fun t ht => pr t (List.mem_cons_of_mem _ ht))
        (fun t ht => divs t (List.mem_cons_of_mem _ ht)),
      ones_eq _ _ hw, mark_eq hw hp.pos (divs _ List.mem_cons_self), pack_sub _ _ _ _ hm]
    rw [word_and hw _ _ (fun i _ => by unfold flag; split <;> omega)
      (fun i _ => by have := Nat.sub_le 1 (multiple p i); omega)]
    apply same_pack
    intro i _
    have hcop : (i + 1).Coprime p ↔ ¬ p ∣ i + 1 := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ i + 1 <;> by_cases hc : (i + 1).Coprime ps.prod <;>
      simp [flag, multiple, hd, hc, hcop, Nat.coprime_mul_iff_right] <;> split <;> decide
def test (V ph A B : ℕ) (ps : List ℕ) : Bool :=
  let one := ones 48 V
  let x := sieve 48 V ps
  let p := V * prefixW 48 V x
  let k := ph * prefixW 48 V one
  let t := one * 2 ^ 47
  (Nat.mod x (2 ^ 48 - 1) == ph) &&
    (((t + (one * A + p) - k) &&& t) == t) &&
    (((t + (one * B + k) - p) &&& t) == t)
structure Bounds (V ph A B : ℕ) : Prop where
  full : prefixCount V V = ph
  lower : ∀ n, ph * n ≤ V * prefixCount V n + A
  upper : ∀ n, V * prefixCount V n ≤ ph * n + B
theorem prefix_le (v n : ℕ) : prefixCount v n ≤ n := by
  have h (i : ℕ) (_ : i < n) : flag v i ≤ 1 := by unfold flag; split <;> decide
  simpa [prefixCount] using total_cap h
theorem prefix_period (V n : ℕ) : prefixCount V (V + n) = prefixCount V V + prefixCount V n := by
  have shift (j : ℕ) : flag V (V + j) = flag V j := by
    have c : (V + j + 1).Coprime V ↔ (j + 1).Coprime V := by
      rw [show V + j + 1 = (j + 1) + V by omega]
      simp only [Nat.Coprime, Nat.gcd_add_self_left]
    simp only [flag, c]
  simp only [prefixCount, total, sum_range_add, shift]
theorem prefix_cycles (V k r : ℕ) :
    prefixCount V (k * V + r) = k * prefixCount V V + prefixCount V r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k + 1) * V + r = V + (k * V + r) by ring, prefix_period, ih]; ring
theorem test_sound {V ph A B : ℕ} {ps : List ℕ} (hV : 0 < V) (eqn : ps.prod = V)
    (primes : ∀ p ∈ ps, p.Prime) (divs : ∀ p ∈ ps, p ∣ V)
    (cap : V < 2 ^ 48 - 1) (smallA : V * V + A < 2 ^ 47) (smallB : V * V + B < 2 ^ 47)
    (ok : test V ph A B ps = true) : Bounds V ph A B := by
  have sx : sieve 48 V ps = packed 48 V (flag V) := by
    simpa only [eqn] using sieve_eq (by decide) ps primes divs
  have fit : total (flag V) V < 2 ^ 48 - 1 := (prefix_le V V).trans_lt cap
  have rs : Nat.mod (packed 48 V (flag V)) (2 ^ 48 - 1) = total (flag V) V :=
    (show Nat.mod _ _ = Nat.mod _ _ from word_mod 48 V (flag V)).trans (Nat.mod_eq_of_lt fit)
  simp only [test, Bool.and_eq_true_iff, beq_iff_eq, sx, rs] at ok
  have full : prefixCount V V = ph := ok.1.1
  have phV : ph ≤ V := full ▸ prefix_le V V
  have rank : V * prefixW 48 V (packed 48 V (flag V)) =
      packed 48 V (fun j => V * prefixCount V (j + 1)) := by
    rw [prefix_eq (by decide) _ _ fit, scale_pack]; rfl
  have indices : ph * prefixW 48 V (ones 48 V) = packed 48 V (fun j => ph * (j + 1)) := by
    rw [ones_eq _ _ (by decide), prefix_eq (by decide) _ _ (by simpa [total] using cap), scale_pack]
    simp [cumulative, total]
  have smallC (j : ℕ) (hj : j < V) : V * prefixCount V (j + 1) ≤ V * V :=
    Nat.mul_le_mul_left _ ((prefix_le V _).trans (by omega))
  have smallT (j : ℕ) (hj : j < V) : ph * (j + 1) ≤ V * V := Nat.mul_le_mul phV (by omega)
  have loc : ∀ n ≤ V, ph * n ≤ V * prefixCount V n + A ∧ V * prefixCount V n ≤ ph * n + B := by
    intro n hn
    cases n with
    | zero => simp [prefixCount, total]
    | succ i =>
      have hi : i < V := by omega
      have low := ok.1.2
      have up := ok.2
      rw [rank, indices, constant_eq 48 V A (by decide), pack_add] at low
      rw [rank, indices, constant_eq 48 V B (by decide), pack_add] at up
      have l := tagged_le (by decide : 0 < 48) (fun j => ph * (j + 1))
        (fun j => A + V * prefixCount V (j + 1))
        (fun j hj => (smallT j hj).trans_lt (by omega))
        (fun j hj => by have := smallC j hj; omega) low hi
      have u := tagged_le (by decide : 0 < 48) (fun j => V * prefixCount V (j + 1))
        (fun j => B + ph * (j + 1))
        (fun j hj => (smallC j hj).trans_lt (by omega))
        (fun j hj => by have := smallT j hj; omega) up hi
      exact ⟨by simpa [Nat.add_comm] using l, by simpa [Nat.add_comm] using u⟩
  have alln (n : ℕ) : ph * n ≤ V * prefixCount V n + A ∧ V * prefixCount V n ≤ ph * n + B := by
    let k := n / V
    let r := Nat.mod n V
    have base := loc r (Nat.mod_lt n hV).le
    have splitn : k * V + r = n := Nat.div_add_mod' n V
    have eqc : prefixCount V n = k * ph + prefixCount V r := by
      calc _ = prefixCount V (k * V + r) := congrArg _ splitn.symm
           _ = _ := by rw [prefix_cycles, full]
    rw [eqc]
    have w : ph * n = ph * (k * V + r) := congrArg (ph * ·) splitn.symm
    constructor <;> nlinarith only [base.1, base.2, w]
  exact ⟨full, fun n => (alln n).1, fun n => (alln n).2⟩
def mkMarks (w chunkLen : ℕ) (ps : List ℕ) : List (ℕ × ℕ) :=
  ps.map fun p => (p, ones (w * p) ((chunkLen + p - 1) / p))
def hitChunk (w start : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, m) :: rest =>
    let r := Nat.mod (p - Nat.mod (start + 1) p) p
    (m <<< (w * r)) ||| hitChunk w start rest
def sieveChunk (w start one : ℕ) (marks : List (ℕ × ℕ)) : ℕ :=
  one ^^^ (one &&& hitChunk w start marks)
def chunkStep (w V ph A B start len c0 one k t : ℕ) (marks : List (ℕ × ℕ)) : Option ℕ :=
  let base := min (ph * start) (V * c0)
  let lhsOff := ph * start - base
  let rhsOff := V * c0 - base
  let cap := 1 <<< (w - 1)
  if lhsOff + ph * len < cap && rhsOff + A + V * len < cap &&
     rhsOff + V * len < cap && lhsOff + B + ph * len < cap then
    let x := sieveChunk w start one marks
    let dc := Nat.mod x ((1 <<< w) - 1)
    let pref := ((dc <<< (w * len)) - x) / ((1 <<< w) - 1)
    let p := V * pref
    let loLHS := one * lhsOff + k
    let loRHS := one * (rhsOff + A) + p
    let hiLHS := one * rhsOff + p
    let hiRHS := one * (lhsOff + B) + k
    if (((t + loRHS - loLHS) &&& t) == t) && (((t + hiRHS - hiLHS) &&& t) == t) then
      some (c0 + dc)
    else
      none
  else
    none
def chunkLoop (w chunkLen V ph A B oneFull kFull tFull : ℕ) (marks : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c0 => some c0
  | n + 1, start, c0 =>
    match chunkStep w V ph A B start chunkLen c0 oneFull kFull tFull marks with
    | none => none
    | some c1 => chunkLoop w chunkLen V ph A B oneFull kFull tFull marks n (start + chunkLen) c1
def chunkTest (w chunkLen V ph A B : ℕ) (ps : List ℕ) : Bool :=
  let nFull := V / chunkLen
  let rem := Nat.mod V chunkLen
  let marks := mkMarks w chunkLen ps
  let oneFull := ones w chunkLen
  let kFull := ph * prefixW w chunkLen oneFull
  let tFull := oneFull * (1 <<< (w - 1))
  match chunkLoop w chunkLen V ph A B oneFull kFull tFull marks nFull 0 0 with
  | none => false
  | some cMid =>
    if rem == 0 then
      cMid == ph
    else
      let oneRem := ones w rem
      let kRem := ph * prefixW w rem oneRem
      let tRem := oneRem * (1 <<< (w - 1))
      match chunkStep w V ph A B (nFull * chunkLen) rem cMid oneRem kRem tRem marks with
      | none => false
      | some cEnd => cEnd == ph
private theorem markShift_testBit {w chunkLen start p j : ℕ}
    (hw : 0 < w) (hp : 0 < p) (hj : j < chunkLen) :
    let r := Nat.mod (p - Nat.mod (start + 1) p) p
    ((ones (w * p) ((chunkLen + p - 1) / p)) <<< (w * r)).testBit (w * j) =
      decide (p ∣ start + j + 1) := by
  intro r
  have hrlt : r < p := Nat.mod_lt _ hp
  have hdvd_shift : p ∣ start + 1 + r := by
    have ht : Nat.mod (start + 1) p < p := Nat.mod_lt _ hp
    have hdiv : p * ((start + 1) / p) + Nat.mod (start + 1) p = start + 1 := Nat.div_add_mod _ _
    by_cases hz : Nat.mod (start + 1) p = 0
    · have hr0 : r = 0 := by
        dsimp [r]; rw [hz, Nat.sub_zero]; exact Nat.mod_self p
      rw [hr0, Nat.add_zero]
      exact ⟨(start + 1) / p, by omega⟩
    · have hreq : r = p - Nat.mod (start + 1) p := Nat.mod_eq_of_lt (by omega)
      refine ⟨(start + 1) / p + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  rw [Nat.testBit_shiftLeft]
  by_cases hle : r ≤ j
  · have hwle : w * r ≤ w * j := Nat.mul_le_mul_left w hle
    have hsub : w * j - w * r = w * (j - r) := (Nat.mul_sub_left_distrib w j r).symm
    rw [decide_eq_true hwle, Bool.true_and, hsub, bit_ones (Nat.mul_pos hw hp)]
    have hq : (w * (j - r)) / (w * p) < (chunkLen + p - 1) / p := by
      rw [Nat.mul_div_mul_left _ _ hw]
      have h1 : (j - r) / p * p ≤ j - r := Nat.div_mul_le_self (j - r) p
      have h2 : ((j - r) / p + 1) * p ≤ chunkLen + p - 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : (j - r) / p + 1 ≤ (chunkLen + p - 1) / p := (Nat.le_div_iff_mul_le hp).mpr h2
      omega
    have hmod : (w * (j - r)) % (w * p) = 0 ↔ p ∣ start + j + 1 := by
      rw [Nat.mul_mod_mul_left]
      have h0 : w * ((j - r) % p) = 0 ↔ (j - r) % p = 0 := by
        constructor
        · intro h; exact (Nat.mul_eq_zero.mp h).resolve_left hw.ne'
        · intro h; rw [h, Nat.mul_zero]
      rw [h0, ← Nat.dvd_iff_mod_eq_zero]
      have hsplit : start + j + 1 = (start + 1 + r) + (j - r) := by omega
      rw [hsplit, Nat.dvd_add_right hdvd_shift]
    simp [hq, hmod]
  · have hnotle : ¬ w * r ≤ w * j := by
      intro h
      exact hle (Nat.le_of_mul_le_mul_left h hw)
    have hndvd : ¬ p ∣ start + j + 1 := by
      intro hd
      have hlt : j < r := by omega
      have hpos : 0 < r := by omega
      have hnz : Nat.mod (start + 1) p ≠ 0 := by
        intro hz
        have hr0 : r = 0 := by
          dsimp [r]; rw [hz, Nat.sub_zero]; exact Nat.mod_self p
        omega
      have ht : Nat.mod (start + 1) p < p := Nat.mod_lt _ hp
      have hreq : r = p - Nat.mod (start + 1) p := Nat.mod_eq_of_lt (by omega)
      have hdiv : p * ((start + 1) / p) + Nat.mod (start + 1) p = start + 1 := Nat.div_add_mod _ _
      have hsum : start + j + 1 = p * ((start + 1) / p) + (Nat.mod (start + 1) p + j) := by omega
      rw [hsum, Nat.dvd_add_right (dvd_mul_right p _)] at hd
      have hge := Nat.le_of_dvd (by omega) hd
      omega
    simp [hnotle, hndvd]
private theorem hitChunk_testBit {w chunkLen start j : ℕ} (hw : 0 < w) (hj : j < chunkLen)
    (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) :
    (hitChunk w start (mkMarks w chunkLen ps)).testBit (w * j) =
      decide (∃ p ∈ ps, p ∣ start + j + 1) := by
  induction ps with
  | nil => simp [mkMarks, hitChunk]
  | cons p ps ih =>
    have hp := primes p List.mem_cons_self
    have hrest := ih (fun q hq => primes q (List.mem_cons_of_mem _ hq))
    have hcons : mkMarks w chunkLen (p :: ps) =
        (p, ones (w * p) ((chunkLen + p - 1) / p)) :: mkMarks w chunkLen ps := rfl
    rw [hcons, hitChunk, Nat.testBit_or, hrest, markShift_testBit hw hp.pos hj]
    by_cases h1 : p ∣ start + j + 1 <;> by_cases h2 : ∃ q ∈ ps, q ∣ start + j + 1 <;>
      simp [h1, h2]
private theorem coprime_list_prod_iff (m : ℕ) (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) :
    m.Coprime ps.prod ↔ ¬ ∃ p ∈ ps, p ∣ m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := primes p List.mem_cons_self
    have hih := ih (fun q hq => primes q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons, Nat.coprime_mul_iff_right, hih,
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    simp [not_or]
theorem sieveChunk_eq {w chunkLen start len : ℕ} (hw : 0 < w) (hlen : len ≤ chunkLen)
    (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) :
    sieveChunk w start (ones w len) (mkMarks w chunkLen ps) =
      packed w len (fun j => flag ps.prod (start + j)) := by
  have fit : Fits w len (fun j => flag ps.prod (start + j)) := by
    intro j _
    dsimp only
    unfold flag
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr hw.ne'
    split <;> omega
  apply Nat.eq_of_testBit_eq
  intro b
  rw [sieveChunk, Nat.testBit_xor, Nat.testBit_and, bit_ones hw, bit_packed hw _ fit]
  by_cases hlive : b / w < len
  · by_cases hrem : b % w = 0
    · have hb : b = w * (b / w) := by
        have h := Nat.div_add_mod b w
        omega
      have hlt : b / w < chunkLen := lt_of_lt_of_le hlive hlen
      rw [decide_eq_true ⟨hlive, hrem⟩, decide_eq_true hlive, Bool.true_and, Bool.true_and, hrem]
      conv_lhs => rw [hb]
      rw [hitChunk_testBit hw hlt ps primes]
      have hcop := coprime_list_prod_iff (start + b / w + 1) ps primes
      unfold flag
      by_cases hex : ∃ p ∈ ps, p ∣ start + b / w + 1
      · have hnc : ¬ (start + b / w + 1).Coprime ps.prod := by rwa [hcop, not_not]
        simp only [hex, decide_true, Bool.not_true, eq_false hnc, ite_false]
        decide
      · have hc : (start + b / w + 1).Coprime ps.prod := hcop.mpr hex
        simp only [hex, decide_false, Bool.not_false, eq_true hc, ite_true]
        decide
    · have hf : decide (b / w < len ∧ b % w = 0) = false := decide_eq_false (by tauto)
      rw [hf, Bool.false_and, Bool.false_xor, decide_eq_true hlive, Bool.true_and]
      have hbit : (flag ps.prod (start + b / w)).testBit (b % w) = false := by
        unfold flag
        split
        · exact (Nat.testBit_lt_two_pow (by
            have hge : 1 ≤ b % w := by omega
            have hpow : 2 ^ 1 ≤ 2 ^ (b % w) := Nat.pow_le_pow_right (by decide) hge
            omega))
        · simp
      exact hbit.symm
  · have hf : decide (b / w < len ∧ b % w = 0) = false := decide_eq_false (by tauto)
    rw [hf, Bool.false_and, Bool.false_xor, decide_eq_false hlive, Bool.false_and]
private theorem prefixCount_shift (V start n : ℕ) :
    prefixCount V (start + n) = prefixCount V start + total (fun j => flag V (start + j)) n := by
  simp only [prefixCount, total, Finset.sum_range_add]
private theorem chunkStep_sound {w chunkLen V ph A B start len c0 c1 : ℕ} {ps : List ℕ}
    (hw : 1 < w) (hlen : len ≤ chunkLen) (hcap : len < 2 ^ w - 1)
    (eqn : ps.prod = V) (primes : ∀ p ∈ ps, p.Prime)
    (hc0 : c0 = prefixCount V start)
    (ok : chunkStep w V ph A B start len c0 (ones w len)
      (ph * prefixW w len (ones w len)) (ones w len * (1 <<< (w - 1)))
      (mkMarks w chunkLen ps) = some c1) :
    c1 = prefixCount V (start + len) ∧
    ∀ j < len,
      ph * (start + j + 1) ≤ V * prefixCount V (start + j + 1) + A ∧
      V * prefixCount V (start + j + 1) ≤ ph * (start + j + 1) + B := by
  have hw0 : 0 < w := by omega
  let base := min (ph * start) (V * c0)
  let lhsOff := ph * start - base
  let rhsOff := V * c0 - base
  let cap := 1 <<< (w - 1)
  unfold chunkStep at ok
  dsimp only at ok
  split_ifs at ok with hcond hok
  · simp only [Option.some.injEq] at ok
    have hfit1 : lhsOff + ph * len < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.1.1
    have hfit2 : rhsOff + A + V * len < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.1.2
    have hfit3 : rhsOff + V * len < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.2
    have hfit4 : lhsOff + B + ph * len < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.2
    let f := fun j => flag V (start + j)
    have hf1 (j : ℕ) (_ : j < len) : f j ≤ 1 := by unfold f flag; split <;> decide
    have htot : total f len < 2 ^ w - 1 := by
      have hle : total f len ≤ len := by simpa using total_cap hf1
      omega
    have hsx : sieveChunk w start (ones w len) (mkMarks w chunkLen ps) = packed w len f := by
      simpa only [eqn, f] using sieveChunk_eq hw0 hlen ps primes
    have hdc : Nat.mod (packed w len f) ((1 <<< w) - 1) = total f len := by
      rw [Nat.one_shiftLeft]
      exact (show Nat.mod _ _ = Nat.mod _ _ from word_mod w len f).trans (Nat.mod_eq_of_lt htot)
    have hc1 : c1 = prefixCount V (start + len) := by
      rw [← ok, hsx, hdc, hc0, prefixCount_shift]
    have hpref :
        ((Nat.mod (packed w len f) ((1 <<< w) - 1) <<< (w * len)) - packed w len f) /
          ((1 <<< w) - 1) = packed w len (cumulative f) :=
      prefix_eq hw0 f len htot
    have hrank : V * packed w len (cumulative f) = packed w len (fun j => V * cumulative f j) :=
      scale_pack w len (cumulative f) V
    have hind : ph * prefixW w len (ones w len) = packed w len (fun j => ph * (j + 1)) := by
      rw [ones_eq w len hw0, prefix_eq hw0 _ len (by simpa [total] using hcap), scale_pack]
      simp [cumulative, total]
    have hcum_le (j : ℕ) (hj : j < len) : cumulative f j ≤ len := by
      have hle : total f (j + 1) ≤ j + 1 := by
        have h1 (i : ℕ) (_ : i < j + 1) : f i ≤ 1 := by unfold f flag; split <;> decide
        simpa using total_cap h1
      exact hle.trans (by omega)
    have hok_parts := Bool.and_eq_true_iff.mp hok
    have hlow := beq_iff_eq.mp hok_parts.1
    have hup := beq_iff_eq.mp hok_parts.2
    rw [hsx, hpref, hrank, hind, Nat.one_shiftLeft,
      constant_eq w len lhsOff hw0, constant_eq w len (rhsOff + A) hw0, pack_add, pack_add] at hlow
    rw [hsx, hpref, hrank, hind, Nat.one_shiftLeft,
      constant_eq w len rhsOff hw0, constant_eq w len (lhsOff + B) hw0, pack_add, pack_add] at hup
    refine ⟨hc1, ?_⟩
    intro j hj
    have hlo_j := tagged_le hw0
      (fun i => lhsOff + ph * (i + 1))
      (fun i => rhsOff + A + V * cumulative f i)
      (fun i hi => by
        have hle : ph * (i + 1) ≤ ph * len := Nat.mul_le_mul_left ph (by omega)
        omega)
      (fun i hi => by
        have hle : V * cumulative f i ≤ V * len := Nat.mul_le_mul_left V (hcum_le i hi)
        omega)
      hlow hj
    have hhi_j := tagged_le hw0
      (fun i => rhsOff + V * cumulative f i)
      (fun i => lhsOff + B + ph * (i + 1))
      (fun i hi => by
        have hle : V * cumulative f i ≤ V * len := Nat.mul_le_mul_left V (hcum_le i hi)
        omega)
      (fun i hi => by
        have hle : ph * (i + 1) ≤ ph * len := Nat.mul_le_mul_left ph (by omega)
        omega)
      hup hj
    have hcnt : prefixCount V (start + j + 1) = c0 + cumulative f j := by
      rw [show start + j + 1 = start + (j + 1) by omega, prefixCount_shift, hc0]
      rfl
    have hbase1 : base ≤ ph * start := min_le_left _ _
    have hbase2 : base ≤ V * c0 := min_le_right _ _
    have hmul1 : ph * (start + j + 1) = ph * start + ph * (j + 1) := by ring
    have hmul2 : V * prefixCount V (start + j + 1) = V * c0 + V * cumulative f j := by
      rw [hcnt]; ring
    dsimp only [lhsOff, rhsOff] at hlo_j hhi_j
    constructor <;> omega
private theorem chunkLoop_sound {w chunkLen V ph A B : ℕ} {ps : List ℕ}
    (hw : 1 < w) (hcap : chunkLen < 2 ^ w - 1)
    (eqn : ps.prod = V) (primes : ∀ p ∈ ps, p.Prime) :
    ∀ n start c0 cEnd,
      c0 = prefixCount V start →
      (∀ m ≤ start, ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B) →
      chunkLoop w chunkLen V ph A B (ones w chunkLen)
        (ph * prefixW w chunkLen (ones w chunkLen))
        (ones w chunkLen * (1 <<< (w - 1)))
        (mkMarks w chunkLen ps) n start c0 = some cEnd →
      cEnd = prefixCount V (start + n * chunkLen) ∧
      ∀ m ≤ start + n * chunkLen,
        ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
  intro n
  induction n with
  | zero =>
    intro start c0 cEnd hc0 hprev hloop
    simp only [chunkLoop, Option.some.injEq] at hloop
    subst hloop
    simpa using ⟨hc0, hprev⟩
  | succ n ih =>
    intro start c0 cEnd hc0 hprev hloop
    unfold chunkLoop at hloop
    cases hstep : chunkStep w V ph A B start chunkLen c0 (ones w chunkLen)
        (ph * prefixW w chunkLen (ones w chunkLen))
        (ones w chunkLen * (1 <<< (w - 1))) (mkMarks w chunkLen ps) with
    | none => simp [hstep] at hloop
    | some c1 =>
      rw [hstep] at hloop
      obtain ⟨hc1, hchunk⟩ := chunkStep_sound hw le_rfl hcap eqn primes hc0 hstep
      have hprev1 : ∀ m ≤ start + chunkLen,
          ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
        intro m hm
        by_cases hle : m ≤ start
        · exact hprev m hle
        · have hj : m - start - 1 < chunkLen := by omega
          have heq : start + (m - start - 1) + 1 = m := by omega
          simpa only [heq] using hchunk (m - start - 1) hj
      have hres := ih (start + chunkLen) c1 cEnd hc1 hprev1 hloop
      have haddr : start + chunkLen + n * chunkLen = start + (n + 1) * chunkLen := by ring
      simpa only [haddr] using hres
theorem bounds_of_chunks {w chunkLen V ph A B : ℕ} {ps : List ℕ}
    (hw : 1 < w) (hchunk : 0 < chunkLen) (hcap : chunkLen < 2 ^ w - 1)
    (hV : 0 < V) (eqn : ps.prod = V) (primes : ∀ p ∈ ps, p.Prime)
    (ok : chunkTest w chunkLen V ph A B ps = true) : Bounds V ph A B := by
  unfold chunkTest at ok
  dsimp only at ok
  cases hloop : chunkLoop w chunkLen V ph A B (ones w chunkLen)
      (ph * prefixW w chunkLen (ones w chunkLen))
      (ones w chunkLen * (1 <<< (w - 1)))
      (mkMarks w chunkLen ps) (V / chunkLen) 0 0 with
  | none => simp [hloop] at ok
  | some cMid =>
    rw [hloop] at ok
    dsimp only at ok
    have hinit : ∀ m ≤ 0, ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [prefixCount, total]
    have hmid := chunkLoop_sound hw hcap eqn primes (V / chunkLen) 0 0 cMid
      (by simp [prefixCount, total]) hinit hloop
    simp only [Nat.zero_add] at hmid
    have hsplit : V / chunkLen * chunkLen + Nat.mod V chunkLen = V := Nat.div_add_mod' V chunkLen
    have hloc : prefixCount V V = ph ∧
        ∀ m ≤ V, ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
      by_cases hrem : Nat.mod V chunkLen = 0
      · have hVeq : V / chunkLen * chunkLen = V := by omega
        simp only [hrem, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at ok
        rw [hVeq] at hmid
        exact ⟨ok ▸ hmid.1.symm, hmid.2⟩
      · have hrem_beq : (Nat.mod V chunkLen == 0) = false := beq_false_of_ne hrem
        simp only [hrem_beq, Bool.false_eq_true, ↓reduceIte] at ok
        cases htail : chunkStep w V ph A B (V / chunkLen * chunkLen) (Nat.mod V chunkLen) cMid
            (ones w (Nat.mod V chunkLen))
            (ph * prefixW w (Nat.mod V chunkLen) (ones w (Nat.mod V chunkLen)))
            (ones w (Nat.mod V chunkLen) * (1 <<< (w - 1)))
            (mkMarks w chunkLen ps) with
        | none => simp [htail] at ok
        | some cEnd =>
          rw [htail] at ok
          have hcEnd : cEnd = ph := beq_iff_eq.mp ok
          have hrem_lt : Nat.mod V chunkLen < chunkLen := Nat.mod_lt V hchunk
          obtain ⟨hcEnd_eq, hchunk_tail⟩ := chunkStep_sound hw hrem_lt.le (hrem_lt.trans hcap)
            eqn primes hmid.1 htail
          rw [hsplit] at hcEnd_eq
          refine ⟨hcEnd ▸ hcEnd_eq.symm, ?_⟩
          intro m hm
          by_cases hle : m ≤ V / chunkLen * chunkLen
          · exact hmid.2 m hle
          · have hj : m - V / chunkLen * chunkLen - 1 < Nat.mod V chunkLen := by omega
            have heq : V / chunkLen * chunkLen + (m - V / chunkLen * chunkLen - 1) + 1 = m := by
              omega
            simpa only [heq] using hchunk_tail (m - V / chunkLen * chunkLen - 1) hj
    have alln (n : ℕ) : ph * n ≤ V * prefixCount V n + A ∧ V * prefixCount V n ≤ ph * n + B := by
      let k := n / V
      let r := Nat.mod n V
      have base := hloc.2 r (Nat.mod_lt n hV).le
      have splitn : k * V + r = n := Nat.div_add_mod' n V
      have eqc : prefixCount V n = k * ph + prefixCount V r := by
        calc _ = prefixCount V (k * V + r) := congrArg _ splitn.symm
             _ = _ := by rw [prefix_cycles, hloc.1]
      rw [eqc]
      have wmul : ph * n = ph * (k * V + r) := congrArg (ph * ·) splitn.symm
      constructor <;> nlinarith only [base.1, base.2, wmul]
    exact ⟨hloc.1, fun n => (alln n).1, fun n => (alln n).2⟩
def sieveChunkBase (w start base : ℕ) (marksVar : List (ℕ × ℕ)) : ℕ :=
  base ^^^ (base &&& hitChunk w start marksVar)
def wheelChunkStep (w V ph A B start len c0 one base k t : ℕ) (marksVar : List (ℕ × ℕ)) : Option ℕ :=
  let baseOff := min (ph * start) (V * c0)
  let lhsOff := ph * start - baseOff
  let rhsOff := V * c0 - baseOff
  let cap := 1 <<< (w - 1)
  if lhsOff + ph * len < cap && rhsOff + A + V * len < cap &&
     rhsOff + V * len < cap && lhsOff + B + ph * len < cap then
    let x := sieveChunkBase w start base marksVar
    let dc := Nat.mod x ((1 <<< w) - 1)
    let pref := ((dc <<< (w * len)) - x) / ((1 <<< w) - 1)
    let p := V * pref
    let loLHS := one * lhsOff + k
    let loRHS := one * (rhsOff + A) + p
    let hiLHS := one * rhsOff + p
    let hiRHS := one * (lhsOff + B) + k
    if (((t + loRHS - loLHS) &&& t) == t) && (((t + hiRHS - hiLHS) &&& t) == t) then
      some (c0 + dc)
    else
      none
  else
    none
def wheelChunkLoop (w chunkLen V ph A B oneFull baseFull kFull tFull : ℕ) (marksVar : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c0 => some c0
  | n + 1, start, c0 =>
    match wheelChunkStep w V ph A B start chunkLen c0 oneFull baseFull kFull tFull marksVar with
    | none => none
    | some c1 =>
      wheelChunkLoop w chunkLen V ph A B oneFull baseFull kFull tFull marksVar n (start + chunkLen) c1
def wheelChunkTest (w chunkLen V ph A B : ℕ) (psFixed psVar : List ℕ) : Bool :=
  if Nat.mod V chunkLen == 0 then
    let nFull := V / chunkLen
    let oneFull := ones w chunkLen
    let baseFull := sieve w chunkLen psFixed
    let marksVar := mkMarks w chunkLen psVar
    let kFull := ph * prefixW w chunkLen oneFull
    let tFull := oneFull * (1 <<< (w - 1))
    match wheelChunkLoop w chunkLen V ph A B oneFull baseFull kFull tFull marksVar nFull 0 0 with
    | none => false
    | some cEnd => cEnd == ph
  else
    false
private theorem flag_testBit_nonzero (v k r : ℕ) (hr : r ≠ 0) :
    (flag v k).testBit r = false := by
  unfold flag
  split
  · exact Nat.testBit_lt_two_pow (by
      have hge : 1 ≤ r := by omega
      have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
      omega)
  · simp
private theorem flag_testBit_zero (v k : ℕ) :
    (flag v k).testBit 0 = decide ((k + 1).Coprime v) := by
  unfold flag
  by_cases h : (k + 1).Coprime v
  · rw [ite_eq_left h, decide_eq_true h]; decide
  · rw [ite_eq_right h, decide_eq_false h]; decide
theorem sieveChunkBase_eq {w chunkLen start : ℕ} (hw : 0 < w) (hstart : chunkLen ∣ start)
    (psFixed psVar : List ℕ)
    (prFixed : ∀ p ∈ psFixed, p.Prime) (prVar : ∀ p ∈ psVar, p.Prime)
    (divFixed : ∀ p ∈ psFixed, p ∣ chunkLen) :
    sieveChunkBase w start (sieve w chunkLen psFixed) (mkMarks w chunkLen psVar) =
      packed w chunkLen (fun j => flag (psFixed.prod * psVar.prod) (start + j)) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr hw.ne'
  have fitF : Fits w chunkLen (flag psFixed.prod) := fun j _ => by
    unfold flag; split <;> omega
  have fitA : Fits w chunkLen (fun j => flag (psFixed.prod * psVar.prod) (start + j)) := fun j _ => by
    dsimp only; unfold flag; split <;> omega
  apply Nat.eq_of_testBit_eq
  intro b
  rw [sieveChunkBase, Nat.testBit_xor, Nat.testBit_and, sieve_eq hw psFixed prFixed divFixed,
    bit_packed hw _ fitF, bit_packed hw _ fitA]
  by_cases hlive : b / w < chunkLen
  · by_cases hrem : b % w = 0
    · have hb : b = w * (b / w) := by
        have h := Nat.div_add_mod b w
        omega
      rw [decide_eq_true hlive, Bool.true_and, Bool.true_and, hrem, flag_testBit_zero, flag_testBit_zero]
      have hhit : (hitChunk w start (mkMarks w chunkLen psVar)).testBit b =
          decide (∃ p ∈ psVar, p ∣ start + b / w + 1) := by
        conv_lhs => rw [hb]
        exact hitChunk_testBit hw hlive psVar prVar
      rw [hhit]
      have hcopShift : (start + b / w + 1).Coprime psFixed.prod ↔ (b / w + 1).Coprime psFixed.prod := by
        rw [coprime_list_prod_iff _ psFixed prFixed, coprime_list_prod_iff _ psFixed prFixed]
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨p, hp, hd⟩
          refine ⟨p, hp, ?_⟩
          have hps : p ∣ start := (divFixed p hp).trans hstart
          rw [Nat.add_assoc] at hd
          exact (Nat.dvd_add_iff_right hps).mpr hd
        · rintro ⟨p, hp, hd⟩
          refine ⟨p, hp, ?_⟩
          have hps : p ∣ start := (divFixed p hp).trans hstart
          rw [Nat.add_assoc]
          exact dvd_add hps hd
      have hcopVar := coprime_list_prod_iff (start + b / w + 1) psVar prVar
      have hcopAll : (start + b / w + 1).Coprime (psFixed.prod * psVar.prod) ↔
          (b / w + 1).Coprime psFixed.prod ∧ ¬ ∃ p ∈ psVar, p ∣ start + b / w + 1 := by
        rw [Nat.coprime_mul_iff_right, hcopShift, hcopVar]
      by_cases hF : (b / w + 1).Coprime psFixed.prod <;>
        by_cases hV : ∃ p ∈ psVar, p ∣ start + b / w + 1 <;>
        simp [hF, hV, hcopAll]
    · rw [decide_eq_true hlive, Bool.true_and, Bool.true_and,
        flag_testBit_nonzero _ _ _ hrem, flag_testBit_nonzero _ _ _ hrem]
      simp
  · rw [decide_eq_false hlive, Bool.false_and, Bool.false_and, Bool.false_xor]
    simp
private theorem wheelChunkStep_sound {w chunkLen V ph A B start c0 c1 : ℕ} {psFixed psVar : List ℕ}
    (hw : 1 < w) (hcap : chunkLen < 2 ^ w - 1) (hstart : chunkLen ∣ start)
    (eqn : (psFixed ++ psVar).prod = V)
    (prFixed : ∀ p ∈ psFixed, p.Prime) (prVar : ∀ p ∈ psVar, p.Prime)
    (divFixed : ∀ p ∈ psFixed, p ∣ chunkLen)
    (hc0 : c0 = prefixCount V start)
    (ok : wheelChunkStep w V ph A B start chunkLen c0 (ones w chunkLen)
      (sieve w chunkLen psFixed) (ph * prefixW w chunkLen (ones w chunkLen))
      (ones w chunkLen * (1 <<< (w - 1))) (mkMarks w chunkLen psVar) = some c1) :
    c1 = prefixCount V (start + chunkLen) ∧
    ∀ j < chunkLen,
      ph * (start + j + 1) ≤ V * prefixCount V (start + j + 1) + A ∧
      V * prefixCount V (start + j + 1) ≤ ph * (start + j + 1) + B := by
  have hw0 : 0 < w := by omega
  let baseOff := min (ph * start) (V * c0)
  let lhsOff := ph * start - baseOff
  let rhsOff := V * c0 - baseOff
  unfold wheelChunkStep at ok
  dsimp only at ok
  split_ifs at ok with hcond hok
  · simp only [Option.some.injEq] at ok
    have hfit1 : lhsOff + ph * chunkLen < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.1.1
    have hfit2 : rhsOff + A + V * chunkLen < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.1.2
    have hfit3 : rhsOff + V * chunkLen < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.1.2
    have hfit4 : lhsOff + B + ph * chunkLen < 2 ^ (w - 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.one_shiftLeft] at hcond
      exact hcond.2
    let f := fun j => flag V (start + j)
    have hf1 (j : ℕ) (_ : j < chunkLen) : f j ≤ 1 := by unfold f flag; split <;> decide
    have htot : total f chunkLen < 2 ^ w - 1 := by
      have hle : total f chunkLen ≤ chunkLen := by simpa using total_cap hf1
      omega
    have hprod : psFixed.prod * psVar.prod = V := by
      simpa only [List.prod_append] using eqn
    have hsx : sieveChunkBase w start (sieve w chunkLen psFixed) (mkMarks w chunkLen psVar) =
        packed w chunkLen f := by
      simpa only [hprod, f] using sieveChunkBase_eq hw0 hstart psFixed psVar prFixed prVar divFixed
    have hdc : Nat.mod (packed w chunkLen f) ((1 <<< w) - 1) = total f chunkLen := by
      rw [Nat.one_shiftLeft]
      exact (show Nat.mod _ _ = Nat.mod _ _ from word_mod w chunkLen f).trans (Nat.mod_eq_of_lt htot)
    have hc1 : c1 = prefixCount V (start + chunkLen) := by
      rw [← ok, hsx, hdc, hc0, prefixCount_shift]
    have hpref :
        ((Nat.mod (packed w chunkLen f) ((1 <<< w) - 1) <<< (w * chunkLen)) - packed w chunkLen f) /
          ((1 <<< w) - 1) = packed w chunkLen (cumulative f) :=
      prefix_eq hw0 f chunkLen htot
    have hrank : V * packed w chunkLen (cumulative f) = packed w chunkLen (fun j => V * cumulative f j) :=
      scale_pack w chunkLen (cumulative f) V
    have hind : ph * prefixW w chunkLen (ones w chunkLen) = packed w chunkLen (fun j => ph * (j + 1)) := by
      rw [ones_eq w chunkLen hw0, prefix_eq hw0 _ chunkLen (by simpa [total] using hcap), scale_pack]
      simp [cumulative, total]
    have hcum_le (j : ℕ) (hj : j < chunkLen) : cumulative f j ≤ chunkLen := by
      have hle : total f (j + 1) ≤ j + 1 := by
        have h1 (i : ℕ) (_ : i < j + 1) : f i ≤ 1 := by unfold f flag; split <;> decide
        simpa using total_cap h1
      exact hle.trans (by omega)
    have hok_parts := Bool.and_eq_true_iff.mp hok
    have hlow := beq_iff_eq.mp hok_parts.1
    have hup := beq_iff_eq.mp hok_parts.2
    rw [hsx, hpref, hrank, hind, Nat.one_shiftLeft,
      constant_eq w chunkLen lhsOff hw0, constant_eq w chunkLen (rhsOff + A) hw0, pack_add, pack_add] at hlow
    rw [hsx, hpref, hrank, hind, Nat.one_shiftLeft,
      constant_eq w chunkLen rhsOff hw0, constant_eq w chunkLen (lhsOff + B) hw0, pack_add, pack_add] at hup
    refine ⟨hc1, ?_⟩
    intro j hj
    have hlo_j := tagged_le hw0
      (fun i => lhsOff + ph * (i + 1))
      (fun i => rhsOff + A + V * cumulative f i)
      (fun i hi => by
        have hle : ph * (i + 1) ≤ ph * chunkLen := Nat.mul_le_mul_left ph (by omega)
        omega)
      (fun i hi => by
        have hle : V * cumulative f i ≤ V * chunkLen := Nat.mul_le_mul_left V (hcum_le i hi)
        omega)
      hlow hj
    have hhi_j := tagged_le hw0
      (fun i => rhsOff + V * cumulative f i)
      (fun i => lhsOff + B + ph * (i + 1))
      (fun i hi => by
        have hle : V * cumulative f i ≤ V * chunkLen := Nat.mul_le_mul_left V (hcum_le i hi)
        omega)
      (fun i hi => by
        have hle : ph * (i + 1) ≤ ph * chunkLen := Nat.mul_le_mul_left ph (by omega)
        omega)
      hup hj
    have hcnt : prefixCount V (start + j + 1) = c0 + cumulative f j := by
      rw [show start + j + 1 = start + (j + 1) by omega, prefixCount_shift, hc0]
      rfl
    have hbase1 : baseOff ≤ ph * start := min_le_left _ _
    have hbase2 : baseOff ≤ V * c0 := min_le_right _ _
    have hmul1 : ph * (start + j + 1) = ph * start + ph * (j + 1) := by ring
    have hmul2 : V * prefixCount V (start + j + 1) = V * c0 + V * cumulative f j := by
      rw [hcnt]; ring
    dsimp only [lhsOff, rhsOff] at hlo_j hhi_j
    constructor <;> omega
private theorem wheelChunkLoop_sound {w chunkLen V ph A B : ℕ} {psFixed psVar : List ℕ}
    (hw : 1 < w) (hcap : chunkLen < 2 ^ w - 1)
    (eqn : (psFixed ++ psVar).prod = V)
    (prFixed : ∀ p ∈ psFixed, p.Prime) (prVar : ∀ p ∈ psVar, p.Prime)
    (divFixed : ∀ p ∈ psFixed, p ∣ chunkLen) :
    ∀ n start c0 cEnd,
      chunkLen ∣ start →
      c0 = prefixCount V start →
      (∀ m ≤ start, ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B) →
      wheelChunkLoop w chunkLen V ph A B (ones w chunkLen)
        (sieve w chunkLen psFixed) (ph * prefixW w chunkLen (ones w chunkLen))
        (ones w chunkLen * (1 <<< (w - 1))) (mkMarks w chunkLen psVar) n start c0 = some cEnd →
      cEnd = prefixCount V (start + n * chunkLen) ∧
      ∀ m ≤ start + n * chunkLen,
        ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
  intro n
  induction n with
  | zero =>
    intro start c0 cEnd _ hc0 hprev hloop
    simp only [wheelChunkLoop, Option.some.injEq] at hloop
    subst hloop
    simpa using ⟨hc0, hprev⟩
  | succ n ih =>
    intro start c0 cEnd hstart hc0 hprev hloop
    unfold wheelChunkLoop at hloop
    cases hstep : wheelChunkStep w V ph A B start chunkLen c0 (ones w chunkLen)
        (sieve w chunkLen psFixed) (ph * prefixW w chunkLen (ones w chunkLen))
        (ones w chunkLen * (1 <<< (w - 1))) (mkMarks w chunkLen psVar) with
    | none => simp [hstep] at hloop
    | some c1 =>
      rw [hstep] at hloop
      obtain ⟨hc1, hchunk⟩ := wheelChunkStep_sound hw hcap hstart eqn prFixed prVar divFixed hc0 hstep
      have hprev1 : ∀ m ≤ start + chunkLen,
          ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
        intro m hm
        by_cases hle : m ≤ start
        · exact hprev m hle
        · have hj : m - start - 1 < chunkLen := by omega
          have heq : start + (m - start - 1) + 1 = m := by omega
          simpa only [heq] using hchunk (m - start - 1) hj
      have hres := ih (start + chunkLen) c1 cEnd (dvd_add hstart dvd_rfl) hc1 hprev1 hloop
      have haddr : start + chunkLen + n * chunkLen = start + (n + 1) * chunkLen := by ring
      simpa only [haddr] using hres
theorem bounds_of_wheelChunks {w chunkLen V ph A B : ℕ} {psFixed psVar : List ℕ}
    (hw : 1 < w) (hcap : chunkLen < 2 ^ w - 1)
    (hV : 0 < V) (eqn : (psFixed ++ psVar).prod = V)
    (prFixed : ∀ p ∈ psFixed, p.Prime) (prVar : ∀ p ∈ psVar, p.Prime)
    (divFixed : ∀ p ∈ psFixed, p ∣ chunkLen)
    (ok : wheelChunkTest w chunkLen V ph A B psFixed psVar = true) : Bounds V ph A B := by
  unfold wheelChunkTest at ok
  dsimp only at ok
  split_ifs at ok with hrem
  have hrem0 : Nat.mod V chunkLen = 0 := beq_iff_eq.mp hrem
  cases hloop : wheelChunkLoop w chunkLen V ph A B (ones w chunkLen)
      (sieve w chunkLen psFixed) (ph * prefixW w chunkLen (ones w chunkLen))
      (ones w chunkLen * (1 <<< (w - 1)))
      (mkMarks w chunkLen psVar) (V / chunkLen) 0 0 with
  | none => simp [hloop] at ok
  | some cEnd =>
    rw [hloop] at ok
    have hcEnd : cEnd = ph := beq_iff_eq.mp ok
    have hinit : ∀ m ≤ 0, ph * m ≤ V * prefixCount V m + A ∧ V * prefixCount V m ≤ ph * m + B := by
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp [prefixCount, total]
    have hmid := wheelChunkLoop_sound hw hcap eqn prFixed prVar divFixed (V / chunkLen) 0 0 cEnd
      (dvd_zero chunkLen) (by simp [prefixCount, total]) hinit hloop
    simp only [Nat.zero_add] at hmid
    have hsplit : V / chunkLen * chunkLen + Nat.mod V chunkLen = V := Nat.div_add_mod' V chunkLen
    have hVeq : V / chunkLen * chunkLen = V := by omega
    rw [hVeq] at hmid
    have hfull : prefixCount V V = ph := hcEnd ▸ hmid.1.symm
    have alln (n : ℕ) : ph * n ≤ V * prefixCount V n + A ∧ V * prefixCount V n ≤ ph * n + B := by
      let k := n / V
      let r := Nat.mod n V
      have base := hmid.2 r (Nat.mod_lt n hV).le
      have splitn : k * V + r = n := Nat.div_add_mod' n V
      have eqc : prefixCount V n = k * ph + prefixCount V r := by
        calc _ = prefixCount V (k * V + r) := congrArg _ splitn.symm
             _ = _ := by rw [prefix_cycles, hfull]
      rw [eqc]
      have wmul : ph * n = ph * (k * V + r) := congrArg (ph * ·) splitn.symm
      constructor <;> nlinarith only [base.1, base.2, wmul]
    exact ⟨hfull, fun n => (alln n).1, fun n => (alln n).2⟩
private theorem count_translate {q V a s : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (hqv : q.Coprime V) (hs : q * (s + 1) ≡ a [MOD V]) (n : ℕ) :
    count q (q * V) a n + prefixCount V s = prefixCount V (s + Rank.rank0 q a n) := by
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e : a = 0 := by omega
    subst a
    have : q = 1 := by simpa using hc
    omega
  have rem (i : ℕ) : Nat.mod (q * i + a) q = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
  have cop (i : ℕ) : (q * i + a).Coprime (q * V) ↔ (s + i + 1).Coprime V := by
    have he : q * i + a ≡ q * (s + i + 1) [MOD V] := by
      rw [show q * (s + i + 1) = q * i + q * (s + 1) by ring]
      exact hs.symm.add_left _
    have hq' : (q * i + a).Coprime q := by
      change Nat.gcd (q * i + a) q = 1
      have red : Nat.gcd (q * i + a) q = Nat.gcd (Nat.mod (q * i + a) q) q :=
        (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      rw [red, rem]
      exact hc
    have hV : (q * i + a).Coprime V ↔ (q * (s + i + 1)).Coprime V := by simp only [Nat.Coprime, he.gcd_eq]
    rw [Nat.coprime_mul_iff_right, and_iff_right hq', hV, Nat.coprime_mul_iff_left, and_iff_right hqv]
  let N := Rank.rank0 q a n
  let T := (range N).filter fun i => (s + i + 1).Coprime V
  have card : T.card = count q (q * V) a n := by
    change T.card = ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card
    rw [Nat.floor_natCast]
    apply card_bij (fun i _ => q * i + a)
    · intro i hi
      obtain ⟨ri, ci⟩ := mem_filter.mp hi
      have h := mem_range.mp ri
      have le := (Nat.le_div_iff_mul_le hq0).mp (show i + 1 ≤ (n + q - a) / q from h)
      rw [Nat.succ_mul, Nat.mul_comm i q] at le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (cop i).2 ci, rem i⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
    · intro m hm
      obtain ⟨⟨_, le⟩, cm, rm⟩ := (by simpa only [mem_filter, mem_Icc] using hm :
        (1 ≤ m ∧ m ≤ n) ∧ m.Coprime (q * V) ∧ Nat.mod m q = a)
      have em : q * (m / q) + a = m := by
        have eqn : q * (m / q) + Nat.mod m q = m := Nat.div_add_mod m q
        rwa [rm] at eqn
      have hc' : (q * (m / q) + a).Coprime (q * V) := by rw [em]; exact cm
      refine ⟨m / q, mem_filter.mpr ⟨mem_range.mpr ?_, (cop _).1 hc'⟩, em⟩
      change m / q + 1 ≤ (n + q - a) / q
      apply (Nat.le_div_iff_mul_le hq0).2
      rw [Nat.succ_mul, Nat.mul_comm (m / q) q]
      omega
  rw [← card, Nat.add_comm]
  simp only [prefixCount, total, sum_range_add, T, card_filter, flag, N]
private theorem scaled_bound {Q V p e s N a C cs cu t A B : ℝ}
    (hQ : 0 < Q) (hV : 0 < V) (hp : 0 ≤ p) (hc : C + cs = cu)
    (hl : p * (s + N) ≤ V * cu + A) (hu : V * cu ≤ p * (s + N) + B)
    (ltime : Q * N - t ≤ Q - a) (utime : t - Q * N ≤ a)
    (lshift : Q * (V * cs + A) + p * a ≤ e + Q * p * s)
    (ushift : Q * (B + p * s) + p * (Q - a) ≤ e + Q * V * cs) :
    |C - (p / (Q * V)) * t| ≤ e / (Q * V) := by
  have eqn : C - (p / (Q * V)) * t = ((Q * V) * C - p * t) / (Q * V) := by field_simp <;> ring
  rw [eqn, abs_div, abs_of_pos (mul_pos hQ hV)]
  apply div_le_div_of_nonneg_right _ (mul_pos hQ hV).le
  have he := congrArg (fun x : ℝ => Q * V * x) hc
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hQ.le, mul_le_mul_of_nonneg_left utime hp, lshift, he]
  · linarith only [mul_le_mul_of_nonneg_left hu hQ.le, mul_le_mul_of_nonneg_left ltime hp, ushift, he]
def OriginOK (q V ph A B e a s : ℕ) : Prop :=
  q * (V * prefixCount V s + A) + ph * a ≤ e + q * ph * s ∧
  q * (B + ph * s) + ph * (q - a) ≤ e + q * V * prefixCount V s
theorem base_of_bounds {q V ph A B e : ℕ} (hq : 1 < q) (hv : 0 < V) (hqv : q.Coprime V)
    (bounds : Bounds V ph A B) (origins : ∀ a < q, a.Coprime q →
      ∃ s, (q * (s + 1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s) :
    ErrorBound q (q * V) ((ph : ℝ) / ((q : ℝ) * V)) ((e : ℝ) / ((q : ℝ) * V)) := by
  intro a ha hc t ht
  obtain ⟨s, comp, low, high⟩ := origins a ha hc
  let n := ⌊t⌋₊
  let N := Rank.rank0 q a n
  have qpos : 0 < q := by omega
  have nlow : (n : ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n + q - a) q < q := Nat.mod_lt _ qpos
  have eqn : q * N + Nat.mod (n + q - a) q = n + q - a := Nat.div_add_mod _ _
  have lN : q * N + a ≤ n + q := by omega
  have uN : n + 1 ≤ q * N + a := by omega
  have same : count q (q * V) a t = count q (q * V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc hqv comp n
  rw [← same] at card
  have cardR : (count q (q * V) a t : ℝ) + prefixCount V s = prefixCount V (s + N) := by
    exact_mod_cast card
  have lNr : (q : ℝ) * N + a ≤ (n : ℝ) + q := by exact_mod_cast lN
  have uNr : (n : ℝ) + 1 ≤ (q : ℝ) * N + a := by exact_mod_cast uN
  have vR : (0 : ℝ) < V := by exact_mod_cast hv
  apply scaled_bound (s := (s : ℝ)) (N := (N : ℝ)) (a := (a : ℝ)) (A := (A : ℝ)) (B := (B : ℝ))
    (by exact_mod_cast qpos) vR (Nat.cast_nonneg _) cardR
  · exact_mod_cast bounds.lower (s + N)
  · exact_mod_cast bounds.upper (s + N)
  · linarith only [lNr, nlow]
  · linarith only [uNr, nhigh]
  · exact_mod_cast low
  · have qr : (q : ℝ) - a = ((q - a : ℕ) : ℝ) := (Nat.cast_sub ha.le).symm
    rw [qr]
    exact_mod_cast high
theorem prefix_rank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 2 V f) (n : ℕ) : prefixCount V n = f 1 n := by
  have hcnt := hf 1 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i + 1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T, card_filter, prefixCount, total, flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i + 1)
  · intro i hi
    obtain ⟨hi, cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    have odd : Odd (i + 1) := Nat.coprime_two_right.mp (cp.coprime_dvd_right ev)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, cp, Nat.odd_iff.mp odd⟩
  · intro i _ j _ eqn
    omega
  · intro a ha
    obtain ⟨⟨lo, up⟩, cp, _⟩ := (by simpa only [mem_filter, mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 2 = 1)
    have eqn : a - 1 + 1 = a := by omega
    exact ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), eqn ▸ cp⟩, eqn⟩
def phase (V z a : ℕ) : ℕ := Nat.mod (a * z + V - 1) V
def originCheck (q V ph A B e z : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    let s := phase V z a
    let c := f 1 s
    decide (Nat.mod (q * (s + 1)) V = Nat.mod a V ∧
      q * (V * c + A) + ph * a ≤ e + q * ph * s ∧ q * (B + ph * s) + ph * (q - a) ≤ e + q * V * c)
theorem origins_of_check {q V ph A B e z : ℕ} {f : ℕ → ℕ → ℕ}
    (ev : 2 ∣ V) (hf : RankCorrect 2 V f) (ok : originCheck q V ph A B e z f = true) :
    ∀ a < q, a.Coprime q → ∃ s, (q * (s + 1) ≡ a [MOD V]) ∧ OriginOK q V ph A B e a s := by
  intro a ha hc
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at check
  obtain ⟨hz, low, up⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  refine ⟨phase V z a, hz, ?_⟩
  unfold OriginOK
  rw [prefix_rank ev hf]
  exact ⟨low, up⟩
theorem wheel_transfer {q w k : ℕ} {ρ E : ℝ}
    (prev : ErrorBound q w ρ E) (dvd1 : w ∣ LogShort.wheel43) (dvd2 : LogShort.wheel43 ∣ w ^ k) :
    ErrorBound q LogShort.wheel43 ρ E := by
  intro a ha hc t ht
  have cop (n : ℕ) : n.Coprime LogShort.wheel43 ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right dvd1, fun h => (h.pow_right k).coprime_dvd_right dvd2⟩
  have sets : points q LogShort.wheel43 a t = points q w a t := by
    ext n; simp only [points, mem_filter, cop]
  have cnt := congrArg Finset.card sets
  exact (show count q LogShort.wheel43 a t = count q w a t from cnt) ▸ prev a ha hc t ht
end CRTBase
namespace Mesh
open Finset LogShort WheelCert Long Density
open BinTransfer (binGood)
open SharpLong (AtEndpoint)
open scoped ArithmeticFunction.Moebius
noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
    ArithmeticFunction.vonMangoldt k
theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l n hln
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg
theorem interpolate (C : ℝ) (hC : 0 < C) (q a l n u : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (lower : (u : ℝ) / q.totient - (l : ℝ) / (C * Real.log (u : ℝ)) ≤ psi q a l)
    (upper : psi q a u ≤ (l : ℝ) / q.totient + (l : ℝ) / (C * Real.log (u : ℝ))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
  have hn : 1 < n := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlnR : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ u := by exact_mod_cast hnu
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hden : 0 < C * Real.log (n : ℝ) := by positivity
  have hden' : C * Real.log (n : ℝ) ≤ C * Real.log (u : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hnR]) hnuR) hC.le
  have budget : (l : ℝ) / (C * Real.log (u : ℝ)) ≤ (n : ℝ) / (C * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain := div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  have highMain := div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower, psi_mono q a hln, highMain, budget]
  · linarith only [upper, psi_mono q a hnu, lowMain, budget]
theorem bracket (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k) (hl : g 0 ≤ n) (hu : n ≤ g k) :
    ∃ i < k, g i ≤ n ∧ n ≤ g (i + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i, hi, h₁, h₂⟩ := ih hp (by omega)
      exact ⟨i, by omega, h₁, h₂⟩
def CellBound (C : ℝ) (node : ℕ → ℕ) (q a i : ℕ) : Prop :=
  let l := node i
  let u := node (i + 1)
  let budget := (l : ℝ) / (C * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget ≤ psi q a l ∧
    psi q a u ≤ (l : ℝ) / q.totient + budget
theorem low_of_cells {C : ℝ} (hC : 0 < C) {node : ℕ → ℕ} {k q a n : ℕ} (hk : 0 < k)
    (hl : node 0 ≤ n) (hu : n ≤ node k)
    (cert : ∀ i < k, CellBound C node q a i) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
  obtain ⟨i, hi, lo, up⟩ := bracket node n k hk hl hu
  obtain ⟨h2, l, u⟩ := cert i hi
  exact interpolate C hC q a (node i) n (node (i + 1)) h2 lo up l u
theorem sharp_bounds {R : ℕ+} {q B x a j : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel43)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel43 ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel43 ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3)
    (hprod : x < (B + 1) * (B + 1)) (hcap : x < 47 ^ (terms + 1))
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (jl : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let center := ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs B x).card : ℝ) * (D * Real.log x)
    ShortMass.bound R false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ ShortMass.bound R true q B bin a j + center + err + 14 * Real.log x := by
  intro center err
  have hb := ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => Nat.mod n q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := SharpLong.total hq hdiv ha hc den hB hx hE ep he hD power
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [mod_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [mod_of_lt ha] at hb
  change ShortMass.bound R false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ ShortMass.bound R true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩
end Mesh
namespace Edges
open Finset
structure Spec where
  R : ℕ+
  scale : ℕ
  unitLo : ℕ
  scale_pos : 0 < scale
  unit_lo : (unitLo : ℝ) ≤ (scale : ℝ) * Real.exp (1 / ((R : ℕ) : ℝ))
  unit_hi : (scale : ℝ) * Real.exp (1 / ((R : ℕ) : ℝ)) ≤ ((unitLo + 1 : ℕ) : ℝ)
def one (S : Spec) : ℕ × ℕ := (S.scale, S.scale)
def unit (S : Spec) : ℕ × ℕ := (S.unitLo, S.unitLo + 1)
def mul (S : Spec) (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * r.1 / S.scale, (p.2 * r.2 + S.scale - 1) / S.scale)
def Covers (S : Spec) (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ℝ) ≤ (S.scale : ℝ) * Real.exp ((j : ℝ) / ((S.R : ℕ) : ℝ)) ∧
  (S.scale : ℝ) * Real.exp ((j : ℝ) / ((S.R : ℕ) : ℝ)) ≤ (p.2 : ℝ)
theorem one_covers (S : Spec) : Covers S 0 (one S) := by
  simp [Covers, one]
theorem unit_covers (S : Spec) : Covers S 1 (unit S) := by
  simpa [Covers, unit] using And.intro S.unit_lo S.unit_hi
theorem mul_covers (S : Spec) {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers S a p) (hr : Covers S b r) :
    Covers S (a + b) (mul S p r) := by
  have hs : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul S p r).1 : ℝ) * S.scale ≤ (p.1 : ℝ) * r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1 * r.1) S.scale
  have u : (p.2 : ℝ) * r.2 ≤ ((mul S p r).2 : ℝ) * S.scale := by
    have hsp := S.scale_pos
    have h : p.2 * r.2 ≤ ((p.2 * r.2 + S.scale - 1) / S.scale) * S.scale := by
      have hm := Nat.div_add_mod (p.2 * r.2 + S.scale - 1) S.scale
      have hr' := Nat.mod_lt (p.2 * r.2 + S.scale - 1) hsp
      rw [Nat.mul_comm] at hm
      omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add, add_div, Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)
def atIndex (S : Spec) (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one S else
    let t := atIndex S (j / 2)
    let s := mul S t t
    if j % 2 = 0 then s else mul S s (unit S)
termination_by j
decreasing_by omega
theorem atIndex_covers (S : Spec) (j : ℕ) : Covers S j (atIndex S j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers S
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers S h h
      rwa [show j / 2 + j / 2 = j by omega] at h2
    · have h := prev (j / 2) (by omega)
      have h2 := mul_covers S (mul_covers S h h) (unit_covers S)
      rwa [show j / 2 + j / 2 + 1 = j by omega] at h2
def up (S : Spec) (v : ℕ) : ℕ := (v + S.scale - 1) / S.scale
def exactEdge (S : Spec) (p : ℕ × ℕ) : Bool := up S p.1 == up S p.2
theorem up_le (S : Spec) (v n : ℕ) : up S v ≤ n ↔ v ≤ n * S.scale := by
  have hs := S.scale_pos
  unfold up
  constructor
  · intro h
    have h1 := Nat.mul_le_mul_right S.scale h
    have hm := Nat.div_add_mod (v + S.scale - 1) S.scale
    have hr := Nat.mod_lt (v + S.scale - 1) hs
    rw [Nat.mul_comm] at hm
    omega
  · intro h
    apply (Nat.div_le_iff_le_mul_add_pred hs).mpr
    rw [Nat.mul_comm S.scale n]
    omega
theorem boundary (S : Spec) {j : ℕ} {p : ℕ × ℕ} (h : Covers S j p)
    (eq : exactEdge S p = true) (n : ℕ) :
    up S p.1 ≤ n ↔ Real.exp ((j : ℝ) / ((S.R : ℕ) : ℝ)) ≤ n := by
  have hs : (0 : ℝ) < S.scale := by exact_mod_cast S.scale_pos
  have e : up S p.1 = up S p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n * S.scale := (up_le S _ _).mp (e ▸ le)
    have hu : (p.2 : ℝ) ≤ (n : ℝ) * S.scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (S.scale : ℝ) (n : ℝ)] using h.2.trans hu
  · intro le
    apply (up_le S _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (S.scale : ℝ) (n : ℝ)] using hl :
      (p.1 : ℝ) ≤ (n : ℝ) * S.scale)
theorem index_le (S : Spec) {j n : ℕ} {p : ℕ × ℕ} (hp : Covers S j p)
    (ep : exactEdge S p = true) (hn : 0 < n) :
    j ≤ BinTransfer.logBin S.R n ↔ up S p.1 ≤ n := by
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < (S.R : ℕ) := by exact_mod_cast S.R.2
  have nonneg : 0 ≤ ((S.R : ℕ) : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary S hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ hr, mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg
end Edges
namespace HistSwap
open HistLanes
theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2 ^ k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (x % (2 ^ (k + 1))) = x := Nat.div_add_mod x _
  have hr1 : (x % (2 ^ (k + 1))) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : ((x % (2 ^ (k + 1)))).testBit k = false := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : (x % (2 ^ (k + 1))) < 2 ^ k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2 ^ k + (x % (2 ^ (k + 1))) < 2 ^ (k + 1) := by have e := pow_succ 2 k; omega
  have ex : x + 2 ^ k = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (2 ^ k + (x % (2 ^ (k + 1)))) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k + 1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]
theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2 ^ k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + (x % (2 ^ (k + 1))) = x := Nat.div_add_mod x _
  have hr1 : (x % (2 ^ (k + 1))) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : ((x % (2 ^ (k + 1)))).testBit k = true := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : 2 ^ k ≤ (x % (2 ^ (k + 1))) := Nat.ge_two_pow_of_testBit hrk
  have hs : (x % (2 ^ (k + 1))) - 2 ^ k < 2 ^ k := by have e := pow_succ 2 k; omega
  have hs' : (x % (2 ^ (k + 1))) - 2 ^ k < 2 ^ (k + 1) := by have e := pow_succ 2 k; omega
  have ex : x - 2 ^ k = 2 ^ (k + 1) * (x / 2 ^ (k + 1)) + ((x % (2 ^ (k + 1))) - 2 ^ k) := by omega
  have er : (x % (2 ^ (k + 1))) = 2 ^ k + ((x % (2 ^ (k + 1))) - 2 ^ k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k + 1
  · simp only [hi, if_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, if_false]
    simp [show i ≠ k by omega]
theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2 ^ k ≤ (j % (2 ^ (k + 1)))) := by
  have hm : ((j % (2 ^ (k + 1)))).testBit k = j.testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← hm]
  by_cases h : 2 ^ k ≤ (j % (2 ^ (k + 1)))
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]
private theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
private theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega
def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i
def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2 ^ A - 2 ^ B) else j - (2 ^ A - 2 ^ B)
theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2 ^ B < 2 ^ A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [if_pos he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [if_neg he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by cases h : j.testBit A <;> simp_all
      rw [if_pos hb]
      have le : 2 ^ B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2 ^ A - 2 ^ B) = (j - 2 ^ B) + 2 ^ A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2 ^ B).testBit A = false := by rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by cases h : j.testBit A <;> simp_all
      rw [if_neg hb]
      have le : 2 ^ A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2 ^ A - 2 ^ B) = (j - 2 ^ A) + 2 ^ B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2 ^ A).testBit B = false := by rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
def rep : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => rep d (2 * w) (Nat.lor v (Nat.shiftLeft v w))
theorem rep_spec (d : ℕ) : ∀ (w v : ℕ), 0 < w → v < 2 ^ w →
    rep d w v < 2 ^ (w * 2 ^ d) ∧
      ∀ j, (rep d w v).testBit j = (decide (j < w * 2 ^ d) && v.testBit ((j % w))) := by
  induction d with
  | zero =>
    intro w v _ hv
    refine ⟨by simpa [rep] using hv, ?_⟩
    intro j
    simp only [rep, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  | succ d ih =>
    intro w v hw hv
    have hsh : Nat.shiftLeft v w < 2 ^ (2 * w) := by
      change v <<< w < _
      rw [Nat.shiftLeft_eq, two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos w)
    have hv2 : v < 2 ^ (2 * w) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hor : Nat.lor v (Nat.shiftLeft v w) < 2 ^ (2 * w) := Nat.or_lt_two_pow hv2 hsh
    obtain ⟨b1, b2⟩ := ih (2 * w) _ (by omega) hor
    have e : 2 * w * 2 ^ d = w * 2 ^ (d + 1) := by rw [pow_succ]; ring
    refine ⟨by simpa [rep, e] using b1, ?_⟩
    intro j
    change (rep d (2 * w) (Nat.lor v (Nat.shiftLeft v w))).testBit j = _
    rw [b2 j, e]
    congr 1
    have hk : (j % (2 * w)) < 2 * w := Nat.mod_lt _ (by omega)
    have hmod : (j % w) = (((j % (2 * w))) % w) :=
      (Nat.mod_mod_of_dvd j (Dvd.intro_left 2 rfl)).symm
    change (v ||| (v <<< w)).testBit ((j % (2 * w))) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmod]
    by_cases hlt : (j % (2 * w)) < w
    · rw [Nat.mod_eq_of_lt hlt]; simp [Nat.not_le.mpr hlt]
    · have hge : w ≤ (j % (2 * w)) := Nat.le_of_not_lt hlt
      have e2 : (((j % (2 * w))) % w) = (j % (2 * w)) - w := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [e2, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp [hge]
def swapMask (n A B : ℕ) : ℕ :=
  rep (n - A - 1) (2 ^ (A + 1)) (rep (A - B - 1) (2 ^ (B + 1))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2 ^ B)) 1) (2 ^ B)))
theorem swapMask_bit {n A B : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) :
    (swapMask n A B).testBit j = (decide (j < 2 ^ n) && !j.testBit A && j.testBit B) := by
  let v0 := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2 ^ B)) 1) (2 ^ B)
  have v0e : v0 = (2 ^ (2 ^ B) - 1) * 2 ^ (2 ^ B) := by
    change ((1 <<< 2 ^ B) - 1) <<< 2 ^ B = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have v0lt : v0 < 2 ^ (2 ^ (B + 1)) := by
    rw [v0e, pow_succ, pow_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  have v0bit (k : ℕ) (hk : k < 2 ^ (B + 1)) : v0.testBit k = decide (2 ^ B ≤ k) := by
    change ((((1 <<< 2 ^ B) - 1) <<< 2 ^ B)).testBit k = _
    rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 2 ^ B ≤ k
    · have : k - 2 ^ B < 2 ^ B := by rw [pow_succ] at hk; omega
      simp [h, this]
    · simp [h]
  obtain ⟨i1, i2⟩ := rep_spec (A - B - 1) (2 ^ (B + 1)) v0 (Nat.two_pow_pos _) v0lt
  have eA : 2 ^ (B + 1) * 2 ^ (A - B - 1) = 2 ^ A := by rw [← pow_add]; congr 1; omega
  rw [eA] at i1
  have i1' : rep (A - B - 1) (2 ^ (B + 1)) v0 < 2 ^ (2 ^ (A + 1)) :=
    i1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_, o2⟩ := rep_spec (n - A - 1) (2 ^ (A + 1)) _ (Nat.two_pow_pos _) i1'
  have eN : 2 ^ (A + 1) * 2 ^ (n - A - 1) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  change (rep (n - A - 1) (2 ^ (A + 1)) (rep (A - B - 1) (2 ^ (B + 1)) v0)).testBit j = _
  rw [o2, eN, i2, eA]
  have dv : 2 ^ (B + 1) ∣ 2 ^ (A + 1) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ dv, v0bit _ (Nat.mod_lt _ (Nat.two_pow_pos _)), bit_mod_iff j A, bit_mod_iff j B]
  by_cases hlt : (j % (2 ^ (A + 1))) < 2 ^ A
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]
def dswap (S M x : ℕ) : ℕ :=
  let t := Nat.land (Nat.xor (Nat.shiftRight x S) x) M
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)
theorem sw_ne {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2 ^ A - 2 ^ B) := by
  unfold sw; simp [ha, hb]
theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2 ^ A - 2 ^ B)).testBit A = true ∧ (k + (2 ^ A - 2 ^ B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, if_true, hBA.ne, if_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩
theorem dswap_bit {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2 ^ (2 ^ n)) (j : ℕ) :
    (dswap (2 ^ A - 2 ^ B) (swapMask n A B) x).testBit j = x.testBit (sw A B j) := by
  have p2 : 2 ^ B < 2 ^ A := Nat.pow_lt_pow_right (by decide) hBA
  have xb : ∀ k, 2 ^ n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2 ^ A - 2 ^ B ≤ k → (k - (2 ^ A - 2 ^ B)).testBit A = false →
      (k - (2 ^ A - 2 ^ B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  have Mb := swapMask_bit hBA hA
  have ex : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have ea : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have er : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have el : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [dswap, ex, ea, er, el, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  · have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^
        x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A &&
          (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  · rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^
        x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A &&
          (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z, Nat.add_comm (2 ^ A - 2 ^ B) j]
    by_cases hj : j < 2 ^ n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, Bool.xor_false]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2 ^ A - 2 ^ B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  · have le : 2 ^ A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2 ^ A - 2 ^ B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2 ^ A - 2 ^ B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, if_true, hBA.ne, if_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2 ^ A - 2 ^ B) < 2 ^ n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2 ^ A - 2 ^ B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  · have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2 ^ A - 2 ^ B) && ((x.testBit (2 ^ A - 2 ^ B + (j - (2 ^ A - 2 ^ B))) ^^
        x.testBit (j - (2 ^ A - 2 ^ B))) &&
        (decide (j - (2 ^ A - 2 ^ B) < 2 ^ n) && !(j - (2 ^ A - 2 ^ B)).testBit A &&
          (j - (2 ^ A - 2 ^ B)).testBit B))) = false := by
      by_cases hs : j ≥ 2 ^ A - 2 ^ B
      · cases h1 : (j - (2 ^ A - 2 ^ B)).testBit A <;> cases h2 : (j - (2 ^ A - 2 ^ B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp
def swapAB (n A B x : ℕ) : ℕ := dswap (2 ^ A - 2 ^ B) (swapMask n A B) x
theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2 ^ n ≤ j) : 2 ^ n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2 ^ n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega
theorem swapAB_spec {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2 ^ (2 ^ n)) :
    swapAB n A B x < 2 ^ (2 ^ n) ∧ ∀ j, (swapAB n A B x).testBit j = x.testBit (sw A B j) := by
  refine ⟨?_, dswap_bit hBA hA hx⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [swapAB, dswap_bit hBA hA hx]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))
def applySwaps (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: L, x => applySwaps n L (swapAB n p.1 p.2 x)
def perm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (perm L j)
def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)
def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n
theorem perm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (perm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [perm, rho]
    rw [sw_bit hp.1, ih hL']
theorem apply_spec (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (x : ℕ) (hx : x < 2 ^ (2 ^ n)) :
    applySwaps n L x < 2 ^ (2 ^ n) ∧ ∀ j, (applySwaps n L x).testBit j = x.testBit (perm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swapAB_spec hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    refine ⟨c1, fun j => ?_⟩
    simp only [applySwaps, perm]
    rw [c2, b2]
theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']
def tgt (rBits bBits i : ℕ) : ℕ :=
  if i < 3 then i else if i < 3 + rBits then i + bBits else i - rBits
theorem bits3 (u b r W k : ℕ) (hu : u < 8) (hb : b < 2 ^ W) :
    (2 ^ 3 * (b + 2 ^ W * r) + u).testBit k =
      if k < 3 then u.testBit k else if k - 3 < W then b.testBit (k - 3) else r.testBit (k - 3 - W) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases h1 : k < 3
  · simp [h1]
  · simp only [h1, if_false]
    rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]
theorem transpose_eq (rBits bBits : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (3 + rBits + bBits) L)
    (hr : ∀ i < 3 + rBits + bBits, rho L i = tgt rBits bBits i)
    (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 256) :
    applySwaps (3 + rBits + bBits) L
        (packed (2 ^ (3 + rBits)) (2 ^ bBits) (fun b => packed 8 (2 ^ rBits) (f b))) =
      packed (2 ^ (3 + bBits)) (2 ^ rBits) (fun r => packed 8 (2 ^ bBits) (fun b => f b r)) := by
  have f8 : ∀ b r, f b r < 2 ^ 8 := fun b r => hf b r
  have er : 8 * 2 ^ rBits = 2 ^ (3 + rBits) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have eb : 8 * 2 ^ bBits = 2 ^ (3 + bBits) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e1 : 2 ^ (3 + rBits) * 2 ^ bBits = 2 ^ (3 + rBits + bBits) := by rw [← pow_add]
  have e3 : 2 ^ (3 + bBits) * 2 ^ rBits = 2 ^ (3 + rBits + bBits) := by
    rw [← pow_add]; congr 1; omega
  have gfit : Fits (2 ^ (3 + rBits)) (2 ^ bBits) (fun b => packed 8 (2 ^ rBits) (f b)) := by
    intro b _; rw [← er]; exact packed_bound (f b) (fun r _ => f8 b r)
  have Ylt : packed (2 ^ (3 + rBits)) (2 ^ bBits) (fun b => packed 8 (2 ^ rBits) (f b)) <
      2 ^ (2 ^ (3 + rBits + bBits)) := by
    rw [← e1]; exact packed_bound _ gfit
  have rfit : Fits (2 ^ (3 + bBits)) (2 ^ rBits) (fun r => packed 8 (2 ^ bBits) (fun b => f b r)) := by
    intro r _; rw [← eb]; exact packed_bound _ (fun b _ => f8 b r)
  have Rlt : packed (2 ^ (3 + bBits)) (2 ^ rBits) (fun r => packed 8 (2 ^ bBits) (fun b => f b r)) <
      2 ^ (2 ^ (3 + rBits + bBits)) := by
    rw [← e3]; exact packed_bound _ rfit
  obtain ⟨Alt, Abit⟩ := apply_spec (3 + rBits + bBits) L hL _ Ylt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ (3 + rBits + bBits)
  · rw [Abit]
    have hpb : (0 : ℕ) < 2 ^ bBits := Nat.two_pow_pos _
    let u := (j % 8)
    let b := ((j / 8) % (2 ^ bBits))
    let r := j / 2 ^ (3 + bBits)
    have hu : u < 8 := Nat.mod_lt _ (by decide)
    have hb : b < 2 ^ bBits := Nat.mod_lt _ hpb
    have hrR : r < 2 ^ rBits := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm, e3]; exact hj
    have jdec : j = 2 ^ 3 * (b + 2 ^ bBits * r) + u := by
      have a1 := Nat.div_add_mod j 8
      have a2 := Nat.div_add_mod (j / 8) (2 ^ bBits)
      have a3 : j / 8 / 2 ^ bBits = r := by rw [Nat.div_div_eq_div_mul, eb]
      rw [a3] at a2
      change j = 8 * (((j / 8) % (2 ^ bBits)) + 2 ^ bBits * r) + (j % 8)
      omega
    have hperm : perm L j = 2 ^ 3 * (r + 2 ^ rBits * b) + u := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [perm_bit (3 + rBits + bBits) L hL, bits3 u r b rBits i hu hrR]
      conv_lhs => rw [jdec]
      by_cases hi : i < 3 + rBits + bBits
      · rw [hr i hi, bits3 u b r bBits _ hu hb]
        unfold tgt
        split_ifs <;> first | rfl | (congr 1 <;> omega) | omega
      · rw [rho_high (3 + rBits + bBits) L hL i (by omega), bits3 u b r bBits _ hu hb]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [Nat.testBit_lt_two_pow (hrR.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : 2 ^ 3 * (r + 2 ^ rBits * b) + u = 2 ^ (3 + rBits) * b + (8 * r + u) := by
      rw [← er]; ring
    have h8ru : 8 * r + u < 2 ^ (3 + rBits) := by
      rw [← er]
      have := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hrR)
      rw [Nat.mul_succ] at this; omega
    have h8bu : 8 * b + u < 2 ^ (3 + bBits) := by
      rw [← eb]
      have := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hb)
      rw [Nat.mul_succ] at this; omega
    rw [hperm, hT, bit_packed (Nat.two_pow_pos _) _ gfit]
    have q1 : (2 ^ (3 + rBits) * b + (8 * r + u)) / 2 ^ (3 + rBits) = b := by
      rw [Nat.mul_comm (2 ^ (3 + rBits)), Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h8ru, Nat.zero_add]
    have q2 : ((2 ^ (3 + rBits) * b + (8 * r + u)) % (2 ^ (3 + rBits))) = 8 * r + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h8ru]
    rw [q1, q2, bit_packed (by decide) _ (fun r _ => f8 b r)]
    have q3 : (8 * r + u) / 8 = r := by omega
    have q4 : ((8 * r + u) % 8) = u := by omega
    rw [q3, q4, bit_packed (Nat.two_pow_pos _) _ rfit]
    have q5 : j / 2 ^ (3 + bBits) = r := rfl
    have q6 : (j % (2 ^ (3 + bBits))) = 8 * b + u := by
      have hjb : j = (8 * b + u) + 2 ^ (3 + bBits) * r := by rw [jdec, ← eb]; ring
      rw [hjb, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h8bu]
    rw [q5, q6, bit_packed (by decide) _ (fun b _ => f8 b r)]
    have q7 : (8 * b + u) / 8 = b := by omega
    have q8 : ((8 * b + u) % 8) = u := by omega
    rw [q7, q8]
    simp [hrR, hb]
  · have hj' : 2 ^ (3 + rBits + bBits) ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hj')),
      Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hj'))]
end HistSwap
namespace HistTile
open Finset Words HistLanes LogShort
def strike (start size p : ℕ) : ℕ :=
  ones (8 * p) ((size + p - 1) / p) <<< (8 * ((p - (start % p)) % p))
def sieved (start size : ℕ) : ℕ :=
  let allBytes := ones 8 size
  let hit := ps43.foldl (fun acc p => acc ||| strike start size p) 0
  allBytes ^^^ (allBytes &&& hit)
theorem phase_iff {start p i : ℕ} (hp : 0 < p) :
    (let phase := ((p - (start % p)) % p)
     phase ≤ i ∧ ((i - phase) % p) = 0) ↔ ((start + i) % p) = 0 := by
  let s := (start % p)
  have hs : s < p := Nat.mod_lt _ hp
  have startmod : ((start + i) % p) = ((s + i) % p) := (Nat.mod_add_mod ..).symm
  rw [startmod]
  by_cases sz : s = 0
  · change (((p - s) % p) ≤ i ∧ ((i - ((p - s) % p)) % p) = 0) ↔ ((s + i) % p) = 0
    simp [sz]
  · have sp : p - s < p := by omega
    change (((p - s) % p) ≤ i ∧ ((i - ((p - s) % p)) % p) = 0) ↔ ((s + i) % p) = 0
    rw [Nat.mod_eq_of_lt sp]
    by_cases enough : p - s ≤ i
    · rw [and_iff_right enough, show s + i = (i - (p - s)) + p by omega, Nat.add_mod_right]
    · have sumlt : s + i < p := by omega
      rw [Nat.mod_eq_of_lt sumlt]; omega
theorem bit_strike {start size p i : ℕ} (hp : 0 < p) (hi : i < size) :
    (strike start size p).testBit (8 * i) = decide (((start + i) % p) = 0) := by
  let phase := ((p - (start % p)) % p)
  have small : (i - phase) / p < (size + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (size + p - 1) p
    have hr := Nat.mod_lt (size + p - 1) hp
    rw [Nat.mul_comm p] at h
    omega
  have equivalence := phase_iff (start := start) (i := i) hp
  simp only [strike, Nat.testBit_shiftLeft, bit_ones (by omega : 0 < 8 * p),
    ← Nat.mul_sub, Nat.mul_div_mul_left _ _ (by decide : 0 < 8), Nat.mul_mod_mul_left]
  change (decide (8 * phase ≤ 8 * i) &&
    decide ((i - phase) / p < (size + p - 1) / p ∧ 8 * ((i - phase) % p) = 0)) =
      decide (((start + i) % p) = 0)
  simp only [small, true_and, (show (8 * phase ≤ 8 * i) ↔ phase ≤ i by omega), Nat.mul_eq_zero,
    show (8 : ℕ) ≠ 0 by decide, false_or, ← Bool.decide_and]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using equivalence
private theorem folded_hit (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc start size i : ℕ) (hi : i < size) :
    (l.foldl (fun x p => x ||| strike start size p) acc).testBit (8 * i) =
      (acc.testBit (8 * i) || l.any (fun p => decide (((start + i) % p) = 0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.any_cons, ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or, bit_strike (good p List.mem_cons_self) hi, Bool.or_assoc]
private theorem cop_of_primes (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (m : ℕ) :
    m.Coprime l.prod ↔ ∀ p ∈ l, (m % p) ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := m) (m := p),
      (pr p List.mem_cons_self).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
      ih (fun r h => pr r (List.mem_cons_of_mem p h))]
    simp only [List.forall_mem_cons]
def countBit (start i : ℕ) : ℕ := if (start + i).Coprime wheel43 then 1 else 0
theorem sieved_eq (start size : ℕ) : sieved start size = packed 8 size (countBit start) := by
  have fit : Fits 8 size (countBit start) := fun i _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_packed (by decide) _ fit]
  unfold sieved
  rw [Nat.testBit_xor, Nat.testBit_and, bit_ones (by decide)]
  by_cases live : j / 8 < size
  · by_cases atBit : (j % 8) = 0
    · let i := j / 8
      have mul : 8 * i = j := by have h := Nat.div_add_mod j 8; omega
      have hit := folded_hit ps43 (fun p h => (ps43_primes p h).pos) 0 start size i live
      rw [mul] at hit
      have cop := (coprime_wheel43_iff_prim43 (start + i)).trans (cop_of_primes ps43 ps43_primes (start + i))
      have test : ps43.any (fun p => decide (((start + i) % p) = 0)) =
          !decide ((start + i).Coprime wheel43) := by
        cases val : ps43.any (fun p => decide (((start + i) % p) = 0)) <;>
          simp [List.any_eq_false, List.any_eq_true, cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp [live, atBit, hit, countBit, Nat.testBit_zero, i]
      split_ifs with hc <;> simp [hc] <;> assumption
    · have zero : (countBit start (j / 8)).testBit ((j % 8)) = false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j / 8) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr atBit)
      simp [live, atBit, zero]
  · simp [live]
theorem sieve_split (start l h : ℕ) :
    let s := sieved start (l + h)
    (s % (1 <<< (8 * l))) = sieved start l ∧
    s >>> (8 * l) = sieved (start + l) h := by
  have fit : Fits 8 l (countBit start) := fun i _ => by unfold countBit; split <;> decide
  have H := splitWord 8 l h _ fit
  have shift : (fun j => countBit start (l + j)) = countBit (start + l) := by
    funext j; simp only [countBit, Nat.add_assoc]
  simpa only [sieved_eq, shift] using H
def foldCell (q start z : ℕ) : ℕ :=
  ((z <<< (8 * (start % q))) % ((1 <<< (8 * q)) - 1))
def active (start size : ℕ) : Finset ℕ := (range size).filter fun i => (start + i).Coprime wheel43
def cellCount (q start size a : ℕ) : ℕ :=
  ((active start size).filter fun i => ((start + i) % q) = a).card
theorem count_cap_coprime {q M start size a : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hd : M ∣ wheel43) (hcop : q.Coprime M) :
    cellCount q start size a ≤ M.totient * ((size + M * q - 1) / (M * q)) := by
  let S := (active start size).filter (fun i => ((start + i) % q) = a)
  let Q := (size + M * q - 1) / (M * q)
  let R := (range M).filter (fun r => M.Coprime r)
  have hMq : 0 < M * q := Nat.mul_pos hM hq
  have hcardR : R.card = M.totient := by
    rw [Nat.totient_eq_card_coprime]
  have inside {i : ℕ} (hi : i ∈ S) : i < size ∧ (start + i).Coprime M ∧ ((start + i) % q) = a := by
    obtain ⟨ha, hm⟩ := mem_filter.mp hi
    obtain ⟨hr, hc⟩ := mem_filter.mp ha
    exact ⟨mem_range.mp hr, hc.coprime_dvd_right hd, hm⟩
  have hle : S.card ≤ (R ×ˢ range Q).card := by
    apply card_le_card_of_injOn (fun i => (((start + i) % M), i / (M * q)))
    · intro i hi
      obtain ⟨hsz, hcM, _⟩ := inside hi
      refine Finset.mem_product.mpr ⟨?_, mem_range.mpr ?_⟩
      · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
        change Nat.gcd M ((start + i) % M) = 1
        rw [Nat.gcd_comm, ← Nat.gcd_rec]
        exact hcM.symm
      · apply (Nat.div_lt_iff_lt_mul hMq).mpr
        have hdm := Nat.div_add_mod (size + M * q - 1) (M * q)
        have hrm := Nat.mod_lt (size + M * q - 1) hMq
        rw [Nat.mul_comm] at hdm
        dsimp [Q]
        omega
    · intro x hx y hy heq
      have hMmod : ((start + x) % M) = ((start + y) % M) := congrArg Prod.fst heq
      have hdiv : x / (M * q) = y / (M * q) := congrArg Prod.snd heq
      have hqmod : start + x ≡ start + y [MOD q] := (inside hx).2.2.trans (inside hy).2.2.symm
      have hxqy : x ≡ y [MOD q] := Nat.ModEq.add_left_cancel' start hqmod
      have hxMy : x ≡ y [MOD M] := Nat.ModEq.add_left_cancel' start hMmod
      have hxMqy : x ≡ y [MOD (M * q)] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨hxMy, hxqy⟩
      have xe := Nat.div_add_mod x (M * q)
      have ye := Nat.div_add_mod y (M * q)
      change (x % (M * q)) = (y % (M * q)) at hxMqy
      rw [hdiv, hxMqy] at xe
      exact xe.symm.trans ye
  rw [Finset.card_product, hcardR, Finset.card_range] at hle
  exact hle
theorem count_cap_odd {q start size a : ℕ} (hq : 0 < q) (hodd : q.Coprime 2) :
    cellCount q start size a ≤ (size + 2 * q - 1) / (2 * q) := by
  have h := count_cap_coprime (q := q) (M := 2) (start := start) (size := size) (a := a)
    hq (by decide) (by decide) hodd
  simpa only [show Nat.totient 2 = 1 by decide, one_mul] using h
theorem count_cap_coprime6 {q start size a : ℕ} (hq : 0 < q) (hcop6 : q.Coprime 6) :
    cellCount q start size a ≤ 2 * ((size + 6 * q - 1) / (6 * q)) := by
  have h := count_cap_coprime (q := q) (M := 6) (start := start) (size := size) (a := a)
    hq (by decide) (by decide) hcop6
  simpa only [show Nat.totient 6 = 2 by decide] using h
private theorem pow_wrap (q u : ℕ) : 256 ^ u ≡ 256 ^ ((u % q)) [MOD 256 ^ q - 1] := by
  have modbase : 256 ^ q ≡ 1 [MOD 256 ^ q - 1] :=
    Nat.modEq_sub (show 1 ≤ 256 ^ q from Nat.one_le_pow _ _ (by decide))
  have power := (modbase.pow (u / q)).mul_left (256 ^ ((u % q)))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at power
  exact power
theorem fold_eq {q start size : ℕ} (hq : 0 < q) (cap : ∀ a < q, cellCount q start size a ≤ 254) :
    foldCell q start (sieved start size) = packed 8 q (cellCount q start size) := by
  let modulus := 256 ^ q - 1
  let r := fun i => ((start + i) % q)
  let S := active start size
  have lift : (sieved start size) <<< (8 * (start % q)) =
      ∑ i ∈ S, (256 : ℕ) ^ (i + (start % q)) := by
    rw [sieved_eq, Nat.shiftLeft_eq, Nat.pow_mul]
    change (∑ i ∈ range size, countBit start i * 256 ^ i) * 256 ^ ((start % q)) = _
    rw [sum_mul]
    unfold S active
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (start + i).Coprime wheel43 <;> simp [countBit, h, pow_add]
  have per (i : ℕ) : ((i + (start % q)) % q) = r i := by
    unfold r
    rw [Nat.add_comm i, Nat.mod_add_mod]
  have reduce : (∑ i ∈ S, (256 : ℕ) ^ (i + (start % q))) ≡ ∑ i ∈ S, 256 ^ (r i) [MOD modulus] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap q (i + (start % q))
  have organize : (∑ i ∈ S, (256 : ℕ) ^ (r i)) = packed 8 q (cellCount q start size) := by
    rw [← sum_fiberwise_of_maps_to' (t := range q)
      (fun i (_ : i ∈ S) => mem_range.mpr (Nat.mod_lt (start + i) hq)) (fun j => (256 : ℕ) ^ j)]
    simp only [Finset.sum_const, smul_eq_mul]
    rfl
  have low : packed 8 q (cellCount q start size) < modulus := by
    let f := cellCount q start size
    have fit : Fits 8 q (fun a => f a + if a = 0 then 1 else 0) := by
      intro a ha
      have h := cap a ha
      change cellCount q start size a + _ < 256
      split <;> omega
    have upper := word_bound (2 ^ 8) q _ (by decide) fit
    change packed 8 q (fun a => f a + if a = 0 then 1 else 0) < (2 ^ 8) ^ q at upper
    rw [← pack_add 8 q f (fun a => if a = 0 then 1 else 0)] at upper
    have one : packed 8 q (fun a => if a = 0 then 1 else 0) = 1 := by
      simp [packed, word, ite_mul, mem_range.mpr hq]
    rw [one] at upper
    change packed 8 q f + 1 < 256 ^ q at upper
    change packed 8 q f < 256 ^ q - 1
    omega
  unfold foldCell
  rw [lift, Nat.one_shiftLeft, Nat.pow_mul]
  change ((∑ i ∈ S, 256 ^ (i + (start % q))) % modulus) = _
  rw [reduce, organize, Nat.mod_eq_of_lt low]
def halves (q cellWidth : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, _, z => foldCell q start z
  | d + 1, start, ends, z =>
    let n := 1 <<< d
    let upperEnds := ends >>> (96 * n)
    let mid := (upperEnds % (1 <<< 96)) + 1
    let bits := 8 * (mid - start)
    let lower := halves q cellWidth d start ((ends % (1 <<< (96 * n)))) ((z % (1 <<< bits)))
    let upper := halves q cellWidth d mid upperEnds (z >>> bits)
    lower + (upper <<< (cellWidth * n))
theorem halves_zero (q cellWidth d s e : ℕ) : halves q cellWidth d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => simp [halves, foldCell]
  | succ d ih =>
    simp only [halves, Nat.zero_mod, Nat.zero_shiftRight, ih, Nat.zero_shiftLeft, Nat.add_zero]
def blockRow (q : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  packed 8 q (cellCount q (a i + 1) (a (i + 1) - a i))
theorem halves_eq {q cellWidth : ℕ} (hq : 0 < q) (d : ℕ) (a : ℕ → ℕ)
    (fit : Fits 96 (2 ^ d) a)
    (mon : ∀ i j, i ≤ j → j ≤ 2 ^ d → a i ≤ a j)
    (cap : ∀ i < 2 ^ d, ∀ r < q, cellCount q (a i + 1) (a (i + 1) - a i) r ≤ 254) :
    halves q cellWidth d (a 0 + 1) (packed 96 (2 ^ d) a)
      (sieved (a 0 + 1) (a (2 ^ d) - a 0)) =
      packed cellWidth (2 ^ d) (blockRow q a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, halves, packed, word, Finset.sum_range_one, pow_zero, mul_one]
    exact fold_eq hq (cap 0 (by decide))
  | succ d ih =>
    let n := 2 ^ d
    have np : 0 < n := Nat.two_pow_pos d
    have dim : 2 ^ (d + 1) = n + n := by rw [pow_succ]; change n * 2 = n + n; omega
    let b := fun i => a (n + i)
    have fl : Fits 96 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 96 n b := fun i hi => fit (n + i) (by rw [dim]; omega)
    have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h k => mon i j h (by rw [dim]; omega)
    have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j :=
      fun i j h k => mon (n + i) (n + j) (by omega) (by rw [dim]; omega)
    have cl : ∀ i < n, ∀ r < q, cellCount q (a i + 1) (a (i + 1) - a i) r ≤ 254 :=
      fun i hi => cap i (by rw [dim]; omega)
    have cr : ∀ i < n, ∀ r < q, cellCount q (b i + 1) (b (i + 1) - b i) r ≤ 254 := fun i hi => by
      dsimp only [b]; rw [← Nat.add_assoc]; exact cap (n + i) (by rw [dim]; omega)
    have lower := ih a fl ml cl
    have upper := ih b fr mr cr
    let l := a n - a 0
    let h := a (n + n) - a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n + n) (by omega) (by rw [dim])
    have len : a (n + n) - a 0 = l + h := by dsimp only [l, h]; omega
    have start : a 0 + 1 + l = a n + 1 := by dsimp only [l]; omega
    have es := splitWord 96 n n a fl
    have ss := sieve_split (a 0 + 1) l h
    have one := firstLane b fr np
    have at0 : b 0 = a n := by simp [b]
    have atN : b n = a (n + n) := rfl
    rw [at0, atN] at upper
    rw [start] at ss
    simp only [halves, Nat.one_shiftLeft (n := d), dim]
    change halves q cellWidth d (a 0 + 1) _ _ +
      (halves q cellWidth d _ _ _ <<< (cellWidth * n)) = _
    rw [es.1, es.2, one, at0, len, show 8 * (a n + 1 - (a 0 + 1)) = 8 * l by dsimp [l]; omega,
      ss.1, ss.2, lower, upper]
    have shifted : blockRow q b = fun i => blockRow q a (n + i) := by
      funext i; simp only [blockRow, b, Nat.add_assoc]
    rw [shifted, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ cellWidth) ^ n)]
    exact (Words.split (2 ^ cellWidth) n n _).symm
theorem cellCount_eq_count {q B : ℕ} {bin : ℕ → ℕ} {eLo eHi a j : ℕ}
    (ha : a < q) (hLo : 1 ≤ eLo) (hHi : eHi ≤ B) (hord : eLo ≤ eHi)
    (hbin : ∀ m, 1 < m → m ≤ B → (bin m = j ↔ eLo < m ∧ m ≤ eHi)) :
    cellCount q (eLo + 1) (eHi - eLo) a = BinTransfer.count q B bin 1 a j := by
  rw [BinTransfer.count_one_eq_card]
  let S := (active (eLo + 1) (eHi - eLo)).filter (fun i => ((eLo + 1 + i) % q) = a)
  change S.card = _
  apply Finset.card_bij (fun i _ => eLo + 1 + i)
  · intro i hi
    obtain ⟨hact, hmod⟩ := mem_filter.mp hi
    obtain ⟨hr, hcop⟩ := mem_filter.mp hact
    have hilt : i < eHi - eLo := mem_range.mp hr
    have hgt1 : 1 < eLo + 1 + i := by omega
    have hleB : eLo + 1 + i ≤ B := by omega
    have hbj : bin (eLo + 1 + i) = j := (hbin _ hgt1 hleB).mpr ⟨by omega, by omega⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hleB⟩, hcop, hbj, hmod.trans (mod_of_lt ha).symm⟩
  · intro i1 _ i2 _ heq; omega
  · intro m hm
    obtain ⟨hI, hcop, hbj, hmod⟩ := mem_filter.mp hm
    obtain ⟨hm2, hmB⟩ := mem_Icc.mp hI
    obtain ⟨hgt, hle⟩ := (hbin m (by omega) hmB).mp hbj
    have heq : eLo + 1 + (m - (eLo + 1)) = m := by omega
    refine ⟨m - (eLo + 1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩, heq⟩
    · rwa [heq]
    · change m % q = a % q at hmod
      rw [heq, hmod, Nat.mod_eq_of_lt ha]
end HistTile
namespace CommonBands
open Finset Words HistLanes LogShort
def repeatBits (p n x : ℕ) : ℕ := ((x <<< (p * n)) - x) / ((1 <<< p) - 1)
private theorem geom_mul (p n : ℕ) (hp : 0 < p) :
    ones p n * ((1 <<< p) - 1) = (1 <<< (p * n)) - 1 := by
  rw [ones_eq _ _ hp, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]
  induction n with
  | zero => simp [packed, word]
  | succ k ih =>
    change (∑ i ∈ range (k + 1), 1 * (2 ^ p) ^ i) * (2 ^ p - 1) = _
    rw [sum_range_succ, Nat.add_mul, one_mul]
    change packed p k (fun _ => 1) * (2 ^ p - 1) + (2 ^ p) ^ k * (2 ^ p - 1) = _
    rw [ih, pow_succ, Nat.mul_sub, Nat.mul_one]
    have a : 0 < (2 ^ p) ^ k := Nat.pow_pos (Nat.two_pow_pos p)
    have b := Nat.le_mul_of_pos_right ((2 ^ p) ^ k) (Nat.two_pow_pos p)
    omega
theorem repeat_eq (p n x : ℕ) (hp : 0 < p) : repeatBits p n x = x * ones p n := by
  have den : 0 < (1 <<< p) - 1 := by
    rw [Nat.one_shiftLeft]; have := Nat.one_lt_two_pow_iff.mpr hp.ne'; omega
  rw [repeatBits,
    show (x <<< (p * n)) - x = x * ((1 <<< (p * n)) - 1) by
      rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, Nat.mul_sub, Nat.mul_one],
    ← geom_mul p n hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ den]
def offset (p b : ℕ) : ℕ := p - 1 - (b % p)
def fieldMark (p w b : ℕ) : ℕ := (2 ^ (offset p b)) * ones p (w / p)
private theorem offset_lt {p : ℕ} (hp : 0 < p) (b : ℕ) : offset p b < p := by unfold offset; omega
theorem mark_word {p : ℕ} (hp : 0 < p) (w b : ℕ) :
    fieldMark p w b = packed p (w / p) (fun _ => 2 ^ (offset p b)) := by
  rw [fieldMark, Nat.mul_comm, constant_eq _ _ _ hp]
theorem mark_fit {p : ℕ} (hp : 0 < p) (w b : ℕ) : fieldMark p w b < 2 ^ w := by
  rw [mark_word hp]
  exact (packed_bound (fun _ => 2 ^ (offset p b))
    (fun _ _ => Nat.pow_lt_pow_right (by decide) (offset_lt hp b))).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le w p))
private theorem cyclic_hit {p b k : ℕ} (hp : 0 < p) :
    (k % p) = offset p b ↔ p ∣ b + k + 1 := by
  let x := (b % p)
  let y := (k % p)
  have xb : x < p := Nat.mod_lt _ hp
  have yb : y < p := Nat.mod_lt _ hp
  have mod : x + y + 1 ≡ b + k + 1 [MOD p] := ((Nat.mod_modEq b p).add (Nat.mod_modEq k p)).add_right 1
  have equiv : p ∣ x + y + 1 ↔ p ∣ b + k + 1 := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => mod.symm.trans h, fun h => mod.trans h⟩
  rw [← equiv]
  change y = p - 1 - x ↔ _
  constructor
  · intro h
    have e : x + y + 1 = p := by omega
    rw [e]
  · intro hd
    have less : x + y + 1 < p + p := by omega
    obtain ⟨m, hm⟩ := hd
    have one : m = 1 := by
      by_contra! ne
      by_cases z : m = 0
      · rw [z, Nat.mul_zero] at hm; omega
      have lb := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
      omega
    rw [one, Nat.mul_one] at hm; omega
theorem mark_bit {p w k : ℕ} (hp : 0 < p) (b : ℕ) (hk : k < p * (w / p)) :
    (fieldMark p w b).testBit k = decide (p ∣ b + k + 1) := by
  have limit : k / p < w / p := (Nat.div_lt_iff_lt_mul hp).2 (by simpa only [Nat.mul_comm] using hk)
  have rem : (k % p) < p := Nat.mod_lt _ hp
  have cut : p * (k / p) + (k % p) = k := Nat.div_add_mod ..
  have e := word_testBit (fun _ => 2 ^ (offset p b)) (n := w / p)
    (fun _ _ => Nat.pow_lt_pow_right (by decide) (offset_lt hp b)) limit rem
  rw [cut] at e
  rw [mark_word hp w b]
  change (word (2 ^ p) (w / p) (fun _ => 2 ^ (offset p b))).testBit k = _
  rw [e, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr (eq_comm.trans (cyclic_hit hp))
def sieveTerm (g w op origin p m : ℕ) : ℕ :=
  let expo := op * (p - 1) - remainder p m op origin
  let one := reach 96 op expo (Nat.log2 p + 1) op
  let point := spreadStage g 96 w one g
  repeatBits p (w / p) point
structure PrimeStage (p m : ℕ) : Prop where
  prime : p.Prime
  cap : p ≤ 49
  down : 2 ^ 40 ≤ p * m
  up : p * m ≤ 2 ^ 40 + p
  bound : m ≤ 2 ^ 40
theorem sieveTerm_eq {p m w : ℕ} (h : PrimeStage p m) (hw : 96 ≤ w) (g : ℕ)
    (b : ℕ → ℕ) (hb : ∀ i < 2 ^ g, b i ≤ 1000000000) :
    sieveTerm g w (ones 96 (2 ^ g)) (packed 96 (2 ^ g) b) p m =
      packed w (2 ^ g) (fun i => fieldMark p w (b i)) := by
  have hp := h.prime.pos
  have small : 1000000000 * p < 2 ^ 40 :=
    (Nat.mul_le_mul_left 1000000000 h.cap).trans_lt (by decide)
  have off : ∀ i < 2 ^ g, offset p (b i) < 64 :=
    fun i _ => (offset_lt hp _).trans_le (by have := h.cap; omega)
  have ff : Fits 96 (2 ^ g) (fun i => 2 ^ (offset p (b i))) :=
    fun i hi => Nat.pow_lt_pow_right (by decide) ((off i hi).trans_le (by decide))
  rw [sieveTerm, remainder_eq hp h.down h.up small h.bound b hb, constant_eq _ _ _ (by decide : 0 < 96)]
  rw [pack_sub _ _ _ _ (fun i _ => show ((b i) % p) ≤ p - 1 by
    have v : ((b i) % p) < p := Nat.mod_lt (b i) hp
    omega)]
  let f := fun i => offset p (b i)
  have md (i : ℕ) : ((f i) % (2 ^ (Nat.log2 p + 1))) = f i :=
    Nat.mod_eq_of_lt ((offset_lt hp _).trans Nat.lt_log2_self)
  have fit : Fits 96 (2 ^ g) f := fun i hi => (off i hi).trans_le (by decide)
  have size : Nat.log2 p + 1 ≤ 96 := by have := Nat.log2_le_self p; have := h.cap; omega
  have H := reach_eq (by decide : 0 < 96) f fit (Nat.log2 p + 1) size (fun _ => 1)
    (fun i hi => by rw [md i, one_mul]; exact ff i hi)
  rw [← ones_eq 96 (2 ^ g) (by decide)] at H
  have box : reach 96 (ones 96 (2 ^ g)) (packed 96 (2 ^ g) f) (Nat.log2 p + 1) (ones 96 (2 ^ g)) =
      packed 96 (2 ^ g) (fun i => 2 ^ (f i)) := H.trans (same_pack fun i _ => by rw [md i, one_mul])
  change repeatBits p (w / p) (spreadStage g 96 w
    (reach 96 (ones 96 (2 ^ g)) (packed 96 (2 ^ g) f) (Nat.log2 p + 1) (ones 96 (2 ^ g))) g) = _
  rw [box, spreadStage_eq (by decide) hw _ _ ff, repeat_eq _ _ _ hp, pack_scale]
  rfl
structure Divisor where
  p : ℕ
  m : ℕ
  cert : PrimeStage p m
def divisors43 : List Divisor :=
  [⟨2, 549755813888, by constructor <;> decide⟩,
   ⟨3, 366503875926, by constructor <;> decide⟩,
   ⟨5, 219902325556, by constructor <;> decide⟩,
   ⟨7, 157073089683, by constructor <;> decide⟩,
   ⟨11, 99955602526, by constructor <;> decide⟩,
   ⟨13, 84577817522, by constructor <;> decide⟩,
   ⟨17, 64677154576, by constructor <;> decide⟩,
   ⟨19, 57869033041, by constructor <;> decide⟩,
   ⟨23, 47804853382, by constructor <;> decide⟩,
   ⟨29, 37914194062, by constructor <;> decide⟩,
   ⟨31, 35468117026, by constructor <;> decide⟩,
   ⟨37, 29716530481, by constructor <;> decide⟩,
   ⟨41, 26817356776, by constructor <;> decide⟩,
   ⟨43, 25570037856, by constructor <;> decide⟩]
def marks (w b : ℕ) : List Divisor → ℕ
  | [] => 0
  | t :: ts => fieldMark t.p w b ||| marks w b ts
def marksWord (g w op org : ℕ) : List Divisor → ℕ
  | [] => 0
  | t :: ts => sieveTerm g w op org t.p t.m ||| marksWord g w op org ts
theorem marks_fit (w b : ℕ) (ts : List Divisor) : marks w b ts < 2 ^ w := by
  induction ts with
  | nil => exact Nat.two_pow_pos _
  | cons t ts ih => exact Nat.or_lt_two_pow (mark_fit t.cert.prime.pos _ _) ih
theorem marksWord_eq {w : ℕ} (hw : 96 ≤ w) (g : ℕ) (b : ℕ → ℕ)
    (hb : ∀ i < 2 ^ g, b i ≤ 1000000000) (ts : List Divisor) :
    marksWord g w (ones 96 (2 ^ g)) (packed 96 (2 ^ g) b) ts =
      packed w (2 ^ g) (fun i => marks w (b i) ts) := by
  induction ts with
  | nil => simp [marksWord, marks, packed, word]
  | cons t ts ih =>
    rw [marksWord, sieveTerm_eq t.cert hw g b hb, ih,
      packed_or (by omega) (fun i _ => mark_fit t.cert.prime.pos w (b i))
        (fun i _ => marks_fit w (b i) ts)]
    rfl
theorem bad_bit (w b k : ℕ) (h : k + 49 ≤ w) (ts : List Divisor) :
    (marks w b ts).testBit k = decide (¬ (b + k + 1).Coprime (ts.map Divisor.p).prod) := by
  induction ts with
  | nil => simp [marks]
  | cons t ts ih =>
    have p := t.cert.prime
    have remainder : t.p * (w / t.p) + (w % t.p) = w := Nat.div_add_mod ..
    have rem : (w % t.p) < t.p := Nat.mod_lt _ p.pos
    have cap := t.cert.cap
    rw [marks, Nat.testBit_or, mark_bit p.pos b (by omega), ih]
    have cp : (b + k + 1).Coprime t.p ↔ ¬ t.p ∣ b + k + 1 := Nat.coprime_comm.trans p.coprime_iff_not_dvd
    simp only [List.map_cons, List.prod_cons, Nat.coprime_mul_iff_right, cp]
    by_cases u : t.p ∣ b + k + 1 <;>
      by_cases v : (b + k + 1).Coprime (List.map Divisor.p ts).prod <;> simp [u, v]
theorem actual_bad (w b k : ℕ) (h : k + 49 ≤ w) :
    (marks w b divisors43).testBit k = decide (¬ (b + k + 1).Coprime wheel43) := by
  rw [bad_bit w b k h]
  have eqn (z : ℕ) : z.Coprime (divisors43.map Divisor.p).prod ↔ z.Coprime wheel43 :=
    ⟨fun good => (good.pow_right 4).coprime_dvd_right (by decide),
     fun good => good.coprime_dvd_right (by decide)⟩
  exact decide_eq_decide.mpr (not_congr (eqn _))
def band (l u : ℕ) : ℕ := (2 ^ u - 1) ^^^ (2 ^ l - 1)
def payload (w b l u : ℕ) : ℕ := band l u ^^^ (band l u &&& marks w b divisors43)
theorem band_fit {w l u : ℕ} (lo : l ≤ w) (hi : u ≤ w) : band l u < 2 ^ w := by
  have small {k : ℕ} (h : k ≤ w) : 2 ^ k - 1 < 2 ^ w :=
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) h)
  exact Nat.xor_lt_two_pow (small hi) (small lo)
theorem payload_fit {w b l u : ℕ} (lo : l ≤ w) (hi : u ≤ w) : payload w b l u < 2 ^ w :=
  Nat.xor_lt_two_pow (band_fit lo hi) (Nat.and_lt_two_pow _ (marks_fit ..))
theorem payload_bit {w b l u : ℕ} (ord : l ≤ u) (cap : u + 49 ≤ w) (k : ℕ) :
    (payload w b l u).testBit k = decide (l ≤ k ∧ k < u ∧ (b + k + 1).Coprime wheel43) := by
  have test : (band l u).testBit k = decide (l ≤ k ∧ k < u) := by
    rw [band, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases le : l ≤ k <;> by_cases hi : k < u <;>
      simp [le, hi, show k < l ↔ ¬ l ≤ k by omega] <;> omega
  rw [payload, Nat.testBit_xor, Nat.testBit_and, test]
  by_cases a : l ≤ k <;> by_cases c : k < u
  · rw [actual_bad _ _ _ (by omega)]
    by_cases hit : (b + k + 1).Coprime wheel43 <;> simp [a, c, hit] <;> assumption
  all_goals simp [a, c]
theorem payload_lt {w s l u : ℕ} (lo : l ≤ u) (cap : u + 49 ≤ w) : payload w s l u < 2 ^ u := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  rw [payload_bit lo cap]
  simp [Nat.not_lt.mpr hk]
theorem payload_move {w p s u r : ℕ} (rs : r ≤ s) (cap : u + 49 ≤ w) (wide : r + u + 49 ≤ p) :
    payload w s 0 u <<< r = payload p (s - r) r (r + u) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftLeft, payload_bit (Nat.zero_le _) cap, payload_bit (Nat.le_add_right ..) wide]
  by_cases small : k < r
  · simp [Nat.not_le_of_gt small]
  · have ge : r ≤ k := by omega
    have eqn : s + (k - r) + 1 = (s - r) + k + 1 := by omega
    have h : k - r < u ↔ k < r + u := by omega
    simp [ge, eqn, h]
theorem payload_merge {w s l u : ℕ} (lc : l + 49 ≤ w) (uc : u + 49 ≤ w) :
    payload w s 0 l ||| (payload w (s + l) 0 u <<< l) = payload (2 * w) s 0 (l + u) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, payload_bit (Nat.zero_le _) lc,
    payload_bit (Nat.zero_le _) uc, payload_bit (Nat.zero_le _) (by omega)]
  by_cases small : k < l
  · have more : k < l + u := by omega
    simp [small, more, Nat.not_le_of_gt small]
  · have ge : l ≤ k := by omega
    have h : k - l < u ↔ k < l + u := by omega
    have e : s + l + (k - l) + 1 = s + k + 1 := by omega
    simp [ge, small, h, e]
structure Block (B g : ℕ) (f : ℕ → ℕ) where
  width : ℕ
  edges : ℕ
  last : ℕ
  data : ℕ
  minWidth : 96 ≤ width
  monotone : ∀ i < 2 ^ g, f i ≤ f (i + 1)
  bound : ∀ i ≤ 2 ^ g, f i ≤ B
  boundCap : B < 2 ^ 96
  span : ∀ i < 2 ^ g, f (i + 1) - f i + 49 ≤ width
  edges_eq : edges = packed 96 (2 ^ g) f
  last_eq : last = f (2 ^ g)
  data_eq : data = packed width (2 ^ g) (fun i => payload width (f i) 0 (f (i + 1) - f i))
private theorem pair_parts {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 * n) f) :
    slice (2 * w) n 0 w (packed w (2 * n) f) = packed (2 * w) n (fun i => f (2 * i)) ∧
    slice (2 * w) n w w (packed w (2 * n) f) = packed (2 * w) n (fun i => f (2 * i + 1)) := by
  let F := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have l (i : ℕ) (hi : i < n) := fit (2 * i) (by omega)
  have h (i : ℕ) (hi : i < n) := fit (2 * i + 1) (by omega)
  have both : Fits (2 * w) n F := fun i hi => pair_bound (le_refl w) (l i hi) (h i hi)
  rw [pairs w n f]
  change slice (2 * w) n 0 w (packed (2 * w) n F) = _ ∧ slice (2 * w) n w w (packed (2 * w) n F) = _
  rw [slice_eq (by omega) 0 w F both (by omega), slice_eq (by omega) w w F both (by omega)]
  constructor <;> apply same_pack <;> intro i hi <;> dsimp only [F, Nat.shiftRight_zero]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l i hi)]
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
      Nat.div_eq_of_lt (l i hi), Nat.zero_add, Nat.mod_eq_of_lt (h i hi)]
def evens (w g x : ℕ) : ℕ := compact g (2 * w) w (slice (2 * w) (1 <<< g) 0 w x)
theorem evens_eq {w : ℕ} (wp : 0 < w) (g : ℕ) (f : ℕ → ℕ) (fit : Fits w (2 ^ (g + 1)) f) :
    evens w g (packed w (2 ^ (g + 1)) f) = packed w (2 ^ g) (fun i => f (2 * i)) := by
  rw [pow_succ'] at fit ⊢
  rw [evens, Nat.one_shiftLeft, (pair_parts wp f fit).1, compact_eq g _ _ (by omega) (by omega) _]
  exact fun i hi => fit _ (by omega)
def pairData {B g : ℕ} {f : ℕ → ℕ} (a : Block B (g + 1) f) : ℕ :=
  let n := 1 <<< g
  let w := a.width
  let W := 2 * w
  let left := slice W n 0 w a.data
  let right := slice W n w w a.data
  let L := slice 192 n 0 96 a.edges
  let R := slice 192 n 96 96 a.edges
  let diff := spreadStage g 192 W (R - L) g
  left ||| reach W (ones W n) diff (Nat.log2 w + 1) right
noncomputable def coarsen {B g : ℕ} {f : ℕ → ℕ} (a : Block B (g + 1) f) :
    Block B g (fun i => f (2 * i)) := by
  let n := 2 ^ g
  let w := a.width
  let W := 2 * w
  have wp : 96 ≤ w := a.minWidth
  have pos : 0 < w := by omega
  have size : 2 ^ (g + 1) = 2 * n := pow_succ' ..
  have low (i : ℕ) (hi : i < n) : 2 * i < 2 ^ (g + 1) := by rw [size]; omega
  have high (i : ℕ) (hi : i < n) : 2 * i + 1 < 2 ^ (g + 1) := by rw [size]; omega
  let gap := fun i => f (2 * i + 1) - f (2 * i)
  let rightSpan := fun i => f (2 * i + 1 + 1) - f (2 * i + 1)
  have one (i : ℕ) (hi : i < n) : f (2 * i) + gap i = f (2 * i + 1) :=
    Nat.add_sub_of_le (a.monotone _ (low i hi))
  have two (i : ℕ) (hi : i < n) : f (2 * i + 1) + rightSpan i = f (2 * i + 1 + 1) :=
    Nat.add_sub_of_le (a.monotone _ (high i hi))
  have bounds (i : ℕ) (hi : i < n) : gap i + 49 ≤ w ∧ rightSpan i + 49 ≤ w :=
    ⟨a.span _ (low i hi), a.span _ (high i hi)⟩
  have whole (i : ℕ) (hi : i < n) : 2 * (i + 1) = 2 * i + 1 + 1 ∧
      f (2 * (i + 1)) - f (2 * i) = gap i + rightSpan i := by
    have eqn : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
    have v := one i hi; have u := two i hi
    exact ⟨eqn, by rw [eqn]; omega⟩
  let pay := fun i => payload w (f i) 0 (f (i + 1) - f i)
  have fit (i : ℕ) (hi : i < 2 ^ (g + 1)) : pay i < 2 ^ w :=
    payload_fit (Nat.zero_le _) (by have := a.span i hi; omega)
  have ef (i : ℕ) (hi : i < 2 ^ (g + 1)) : f i < 2 ^ 96 := (a.bound i hi.le).trans_lt a.boundCap
  refine ⟨W, evens 96 g a.edges, a.last, pairData a, by dsimp [W]; omega, ?_, ?_, a.boundCap, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e := (whole i hi).1
    rw [e]
    exact (a.monotone _ (low i hi)).trans (a.monotone _ (high i hi))
  · intro i hi; apply a.bound; rw [size]; omega
  · intro i hi
    rw [(whole i hi).2]
    have b := bounds i hi; dsimp only [W]; omega
  · rw [a.edges_eq, evens_eq (by decide) g f ef]
  · rw [a.last_eq, size]
  · have eb := pair_parts (by decide : 0 < 96) f (size ▸ ef)
    have hb := pair_parts pos pay (size ▸ fit)
    have gf : Fits 192 n gap := fun i hi =>
      (Nat.sub_le _ _).trans_lt ((ef _ (high i hi)).trans_le (by decide))
    have gr : Fits W n gap := fun i hi => (gf i hi).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [W]; omega))
    have data := a.data_eq
    change a.data = packed w (2 ^ (g + 1)) pay at data
    rw [size] at data
    have ee := a.edges_eq
    rw [size] at ee
    have val (i : ℕ) (hi : i < n) : ((gap i) % (2 ^ (Nat.log2 w + 1))) = gap i :=
      Nat.mod_eq_of_lt ((by have b := bounds i hi; omega : gap i < w).trans Nat.lt_log2_self)
    have rr : ∀ i < n, pay (2 * i + 1) * 2 ^ (((gap i) % (2 ^ (Nat.log2 w + 1)))) < 2 ^ W := by
      intro i hi
      rw [val i hi]
      have lt := payload_lt (s := f (2 * i + 1)) (Nat.zero_le _) (bounds i hi).2
      have top : rightSpan i + gap i ≤ W := by dsimp [W]; have b := bounds i hi; omega
      exact (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _)).trans_le
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) top)
    have reachOk := reach_eq (by dsimp [W]; omega : 0 < W) gap gr (Nat.log2 w + 1)
      (by have := Nat.log2_le_self w; dsimp [W]; omega) _ rr
    rw [pairData, Nat.one_shiftLeft, data, ee, eb.1, eb.2, hb.1, hb.2,
      pack_sub _ _ _ _ (fun i hi => a.monotone _ (low i hi)),
      spreadStage_eq (by decide : 0 < 192) (by dsimp [W]; omega : 192 ≤ W) g gap gf, reachOk,
      packed_or (by dsimp [W]; omega : 0 < W)
        (fun i hi => (fit _ (low i hi)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega : w ≤ W))) rr]
    apply same_pack
    intro i hi
    rw [val i hi, ← Nat.shiftLeft_eq, (whole i hi).2]
    change payload w (f (2 * i)) 0 (gap i) ||| (payload w (f (2 * i + 1)) 0 (rightSpan i) <<< gap i) = _
    rw [← one i hi]
    exact payload_merge (bounds i hi).1 (bounds i hi).2
structure Cache (x : ℕ) where
  val : ℕ
  eq : val = x
noncomputable def memo {B g : ℕ} {f : ℕ → ℕ} (a : Block B g f)
    (he : Cache a.edges) (hd : Cache a.data) : Block B g f where
  width := a.width
  edges := he.val
  last := a.last
  data := hd.val
  minWidth := a.minWidth
  monotone := a.monotone
  bound := a.bound
  boundCap := a.boundCap
  span := a.span
  edges_eq := he.eq.trans a.edges_eq
  last_eq := a.last_eq
  data_eq := hd.eq.trans a.data_eq
end CommonBands
end Low43
