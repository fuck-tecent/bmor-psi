import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv

-- ============================================================
-- 3. Stage 2: Split-Cyclic Dirichlet Convolution (w = 27)
-- ============================================================

def checkWordMask (mask : ℕ) (vs : List ℕ) : Bool :=
  Bmor10797aConv.forceN mask fun mask =>
  vs.all fun z => Nat.beq (Nat.land z mask) z

theorem checkWordMask_sound (W width len mask : ℕ) (hw1 : width ≤ W) (hw2 : 0 < width)
    (hm : mask = fastOnes W len * (2 ^ width - 1))
    (vs : List ℕ) (hok : checkWordMask mask vs = true) :
    ∀ i < vs.length, (vs.getD i 0 < 2 ^ (W * len)) ∧ ∀ r < len, lane W r (vs.getD i 0) < 2 ^ width := by
  intro i hi
  unfold checkWordMask at hok
  rw [Bmor10797aConv.forceN_eq] at hok
  have hall := List.all_eq_true.mp hok (vs[i]'hi) (List.getElem_mem hi)
  simp only [Nat.beq_eq] at hall
  have hget : vs[i]'hi = vs.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget, hm] at hall
  exact Bmor10797aCore.Stage3Bridge.lanes_lt_of_mask W width len (vs.getD i 0) hw1 (by omega) hall

def sumT1Vec (T1 : List ℕ) : ℕ := T1.foldl Nat.add 0

theorem sumT1Vec_eq_27 (q off lenB M : ℕ) (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true) (hh : 0 < h) (hq1 : 1 < q)
    (T1 : List ℕ) (hT1_len : T1.length = 2 * dims.prod * h)
    (hT1_eq : ∀ i < 2 * dims.prod * h,
      T1.getD i 0 = word (2 ^ 27) lenB (fun r => count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i % q) (off + r))) :
    sumT1Vec T1 = word (2 ^ 27) lenB (fun r => ∑ a ∈ unitsFinset q, count q wheel B0 (logBin M) 1 a (off + r)) := by
  have hbij := unitElem_bij q dims hv h hh genVals hchk
  have hacc : ∀ k ≤ T1.length,
      (T1.take k).foldl Nat.add 0 =
        word (2 ^ 27) lenB (fun r => ∑ i ∈ Finset.range k, count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i % q) (off + r)) := by
    intro k hk
    induction k with
    | zero => simp [word]
    | succ k ih =>
      have hk' : k < T1.length := by omega
      have hget : T1[k]'hk' = T1.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hget,
        ih (by omega), hT1_eq k (by omega)]
      rw [show ∀ x y : ℕ, Nat.add x y = x + y from fun _ _ => rfl, Bmor10797aConv.word_add (2 ^ 27) lenB]
      apply word_congr; intro r _
      rw [Finset.sum_range_succ]
  have hfull := hacc T1.length le_rfl
  rw [List.take_length, hT1_len] at hfull
  unfold sumT1Vec
  rw [hfull]
  apply word_congr; intro r _
  refine Finset.sum_bij (fun i _ => unitElem q dims h genVals i) ?_ ?_ ?_ ?_
  · intro i hi; exact hbij.1 i (Finset.mem_range.mp hi)
  · intro i hi j hj heq; exact hbij.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
  · intro i hi
    have hlt := (mem_unitsFinset_iff.mp (hbij.1 i (Finset.mem_range.mp hi))).1
    rw [Nat.mod_eq_of_lt hlt]

theorem allCoords_length (dims : List ℕ) : (allCoords dims).length = dims.prod := by
  induction dims with
  | nil => simp [allCoords]
  | cons d ds ih =>
    simp only [allCoords, List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.map_const', List.sum_replicate, List.length_range, List.prod_cons, smul_eq_mul, ih]

theorem convCoeff_lt_two_pow (vL vR : List ℕ) (dims : List ℕ) (h lenL lenR : ℕ)
    (hPhi : 2 * dims.prod * h ≤ 256) (hh : 0 < h)
    (hvL : ∀ i < vL.length, vL.getD i 0 < 2 ^ (27 * lenL))
    (hvR : ∀ j < vR.length, vR.getD j 0 < 2 ^ (27 * lenR))
    (z : List ℕ) (b k : ℕ) :
    convCoeff vL vR dims h z b k < 2 ^ (27 * (lenL + lenR) + 16) := by
  have hvL_all : ∀ i, vL.getD i 0 < 2 ^ (27 * lenL) := fun i => by
    by_cases hi : i < vL.length; exact hvL i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; positivity
  have hvR_all : ∀ j, vR.getD j 0 < 2 ^ (27 * lenR) := fun j => by
    by_cases hj : j < vR.length; exact hvR j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; positivity
  have hterm : ∀ i j, vL.getD i 0 * vR.getD j 0 + 1 ≤ 2 ^ (27 * (lenL + lenR)) := fun i j => by
    have h1 := hvL_all i
    have h2 := hvR_all j
    rw [Nat.mul_add, pow_add]
    nlinarith [Nat.one_le_two_pow (n := 27 * lenL), Nat.one_le_two_pow (n := 27 * lenR)]
  have hle_sum : convCoeff vL vR dims h z b k ≤ dims.prod * dims.prod * (4 * h * h) * (2 ^ (27 * (lenL + lenR)) - 1) := by
    unfold convCoeff
    have hinner : ∀ x y, (if cycAdd dims x y = z then
        ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
            vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
          else 0 else 0) ≤ (4 * h * h) * (2 ^ (27 * (lenL + lenR)) - 1) := fun x y => by
      split_ifs with hxy
      · calc (∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
              (if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
                vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
              else 0))
            ≤ (∑ _b0 ∈ Finset.range 2, ∑ _b1 ∈ Finset.range 2, ∑ _r ∈ Finset.range h, ∑ _s ∈ Finset.range h,
                (2 ^ (27 * (lenL + lenR)) - 1)) := by
              refine Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ =>
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
              split_ifs
              · have := hterm ((2 * linIdx dims x + b0) * h + r) ((2 * linIdx dims y + b1) * h + s)
                omega
              · exact Nat.zero_le _
          _ = (4 * h * h) * (2 ^ (27 * (lenL + lenR)) - 1) := by
              simp [Finset.sum_const, Finset.card_range]; try ring
      · exact Nat.zero_le _
    have hmap_sum : ∀ {α : Type} (l : List α) (f : α → ℕ) (B : ℕ), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
      intro α l f B hf
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        rw [add_comm (as.length * B) B]
        exact Nat.add_le_add (hf a List.mem_cons_self) (iha fun x hx => hf x (List.mem_cons_of_mem a hx))
    have houter := hmap_sum (α := List ℕ) (allCoords dims)
      (fun x => ((allCoords dims).map fun y =>
        if cycAdd dims x y = z then
          ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
            if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
              vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
            else 0
        else 0).sum)
      (dims.prod * ((4 * h * h) * (2 ^ (27 * (lenL + lenR)) - 1)))
      (fun x _ => by
        have h1 := hmap_sum (α := List ℕ) (allCoords dims)
          (fun y => if cycAdd dims x y = z then
            ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
              if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
                vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
              else 0 else 0)
          ((4 * h * h) * (2 ^ (27 * (lenL + lenR)) - 1))
          (fun y _ => hinner x y)
        rwa [allCoords_length] at h1)
    rw [allCoords_length] at houter
    exact houter.trans (le_of_eq (by ring))
  have hsq : dims.prod * dims.prod * (4 * h * h) ≤ 2 ^ 16 := by
    have : dims.prod * dims.prod * (4 * h * h) = (2 * dims.prod * h) * (2 * dims.prod * h) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul hPhi hPhi) (by decide)
  have hpow_pos : 1 ≤ 2 ^ (27 * (lenL + lenR)) := Nat.one_le_two_pow
  calc convCoeff vL vR dims h z b k
      ≤ 2 ^ 16 * (2 ^ (27 * (lenL + lenR)) - 1) := le_trans hle_sum (Nat.mul_le_mul_right _ hsq)
    _ < 2 ^ 16 * 2 ^ (27 * (lenL + lenR)) := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpow_pos (by decide)) (by decide)
    _ = 2 ^ (27 * (lenL + lenR) + 16) := by rw [← pow_add]; ring_nf

theorem word_mod_two_pow_prefix (w n l : ℕ) (f : ℕ → ℕ) (hl : l ≤ n)
    (hf : ∀ i < n, f i < 2 ^ w) :
    word (2 ^ w) n f % 2 ^ (w * l) = word (2 ^ w) l f := by
  rw [pow_mul]
  exact (word_mod_div (2 ^ w) l n f (Nat.two_pow_pos w) hf hl).1

theorem packedWord_eq_word (w n : ℕ) (p : Polynomial ℕ) :
    packedWord w n p = word (2 ^ w) n p.coeff := rfl

def mkWidenMasks (wIn wOut : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | d + 1 =>
    let half := Nat.shiftLeft 1 d
    let shIn := Nat.mul wIn half
    let shOut := Nat.mul wOut half
    (shOut, shIn, Nat.sub (Nat.shiftLeft 1 shIn) 1) :: mkWidenMasks wIn wOut d

def widenWord : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (shOut, shIn, mIn) :: rest, x =>
    if Nat.beq x 0 then 0
    else
      forceN (widenWord rest (Nat.land x mIn)) fun lo =>
      forceN (widenWord rest (Nat.shiftRight x shIn)) fun hi =>
      if Nat.beq hi 0 then lo else Nat.add lo (Nat.shiftLeft hi shOut)

theorem widenWord_zero : ∀ ms, widenWord ms 0 = 0
  | [] => rfl
  | (_, _, _) :: _ => by unfold widenWord; simp

theorem widenWord_eq (wIn wOut : ℕ) (hw : wIn ≤ wOut) :
    ∀ d len f, len ≤ 2 ^ d → (∀ r < len, f r < 2 ^ wIn) →
      widenWord (mkWidenMasks wIn wOut d) (word (2 ^ wIn) len f) = word (2 ^ wOut) len f := by
  intro d
  induction d with
  | zero =>
    intro len f hle hf
    unfold mkWidenMasks widenWord
    rcases (by omega : len = 0 ∨ len = 1) with rfl | rfl <;> simp [word]
  | succ d ih =>
    intro len f hle hf
    have hext : word (2 ^ wIn) len f = word (2 ^ wIn) (2 ^ (d + 1)) (fun r => if r < len then f r else 0) := by
      have h0 : word (2 ^ wIn) len f = word (2 ^ wIn) len (fun r => if r < len then f r else 0) :=
        word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm
      rw [h0]
      exact word_zero_tail (2 ^ wIn) len (2 ^ (d + 1)) (fun r => if r < len then f r else 0) hle
        (fun k hk _ => ite_eq_right (by omega))
    have hext_out : word (2 ^ wOut) len f = word (2 ^ wOut) (2 ^ (d + 1)) (fun r => if r < len then f r else 0) := by
      have h0 : word (2 ^ wOut) len f = word (2 ^ wOut) len (fun r => if r < len then f r else 0) :=
        word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm
      rw [h0]
      exact word_zero_tail (2 ^ wOut) len (2 ^ (d + 1)) (fun r => if r < len then f r else 0) hle
        (fun k hk _ => ite_eq_right (by omega))
    let g := fun r => if r < len then f r else 0
    have hg : ∀ r < 2 ^ (d + 1), g r < 2 ^ wIn := fun r _ => by
      dsimp [g]; split_ifs with h; exact hf r h; positivity
    rw [hext, hext_out]
    unfold mkWidenMasks widenWord
    by_cases hx0 : Nat.beq (word (2 ^ wIn) (2 ^ (d + 1)) g) 0 = true
    · rw [ite_eq_left hx0]
      have hw0 : word (2 ^ wIn) (2 ^ (d + 1)) g = 0 := Nat.beq_eq.mp hx0
      have hgz : ∀ r < 2 ^ (d + 1), g r = 0 := fun r hr => by
        have hlt := Bmor10797aConv.lane_word wIn (2 ^ (d + 1)) g hg hr
        rw [hw0] at hlt
        simpa [lane, Nat.zero_shiftRight, Nat.zero_mod] using hlt.symm
      symm; unfold word
      exact Finset.sum_eq_zero fun r hr => by
        have hz := hgz r (Finset.mem_range.mp hr)
        dsimp [g] at hz ⊢
        rw [hz, zero_mul]
    · rw [ite_eq_right hx0, forceN_eq, forceN_eq]
      have hhalf : Nat.shiftLeft 1 d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      have hpow_sp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ']; ring
      have hlo : Nat.land (word (2 ^ wIn) (2 ^ (d + 1)) g) (Nat.sub (Nat.shiftLeft 1 (Nat.mul wIn (Nat.shiftLeft 1 d))) 1) =
          word (2 ^ wIn) (2 ^ d) g := by
        rw [hhalf, hpow_sp]
        change (word (2 ^ wIn) (2 ^ d + 2 ^ d) g &&& ((1 <<< (wIn * 2 ^ d)) - 1)) = _
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact word_mod_two_pow_prefix wIn (2 ^ d + 2 ^ d) (2 ^ d) g (by omega)
          (fun r hr => hg r (by rw [hpow_sp]; exact hr))
      have hhi : Nat.shiftRight (word (2 ^ wIn) (2 ^ (d + 1)) g) (Nat.mul wIn (Nat.shiftLeft 1 d)) =
          word (2 ^ wIn) (2 ^ d) (fun r => g (2 ^ d + r)) := by
        rw [hhalf, hpow_sp]
        exact shiftRight_mul_word_split wIn (2 ^ d) (2 ^ d) g (fun r hr => hg r (by rw [hpow_sp]; exact hr))
      rw [hlo, hhi]
      rw [ih (2 ^ d) g le_rfl (fun r hr => hg r (by rw [Nat.pow_succ']; omega)),
        ih (2 ^ d) (fun r => g (2 ^ d + r)) le_rfl (fun r hr => hg (2 ^ d + r) (by rw [Nat.pow_succ']; omega))]
      have hcomb : (if Nat.beq (word (2 ^ wOut) (2 ^ d) fun r => g (2 ^ d + r)) 0 = true then word (2 ^ wOut) (2 ^ d) g
          else Nat.add (word (2 ^ wOut) (2 ^ d) g) (Nat.shiftLeft (word (2 ^ wOut) (2 ^ d) fun r => g (2 ^ d + r)) (Nat.mul wOut (Nat.shiftLeft 1 d)))) =
          word (2 ^ wOut) (2 ^ d) g + (word (2 ^ wOut) (2 ^ d) fun r => g (2 ^ d + r)) * 2 ^ (wOut * 2 ^ d) := by
        by_cases hhi0 : Nat.beq (word (2 ^ wOut) (2 ^ d) fun r => g (2 ^ d + r)) 0 = true
        · simp [hhi0, Nat.beq_eq.mp hhi0]
        · simp [hhi0, Nat.shiftLeft_eq, hhalf]
      rw [hcomb, hpow_sp, word_split (2 ^ wOut) (2 ^ d) (2 ^ d), ← pow_mul, mul_comm (2 ^ (wOut * 2 ^ d))]

def sMulStep80 (s1 s2 len1' len2' lenOut : ℕ) : ℕ :=
  let m1 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len1')) 1
  let m2 := Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len2')) 1
  let mOut := Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 lenOut)) 1
  Nat.land (Nat.mul (Nat.land s1 m1) (Nat.land s2 m2)) mOut

theorem sum_range_monomial_coeff (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.monomial j (f j)).coeff i = if i < n then f i else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Finsupp.single_apply]

theorem natDegree_lt_of_coeff_zero (p : Polynomial ℕ) (n : ℕ) (hn : 0 < n)
    (hz : ∀ i, n ≤ i → p.coeff i = 0) : p.natDegree < n := by
  by_cases hp : p = 0
  · subst hp; simpa using hn
  · by_contra hle
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (hz p.natDegree (Nat.le_of_not_lt hle))

theorem sMulStep80_sound_27 (len1 len2 lenOut S1 S2 : ℕ) (u1 u2 : ℕ → ℕ)
    (hlen1 : 0 < len1) (hlen2 : 0 < len2) (hlenOut : 0 < lenOut) (hlenOut_cap : lenOut ≤ 2097152)
    (hS1 : S1 = word (2 ^ 80) len1 u1) (hS2 : S2 = word (2 ^ 80) len2 u2)
    (hu1 : ∀ i < len1, u1 i < 2 ^ 27) (hu2 : ∀ j < len2, u2 j < 2 ^ 27)
    (S_out : ℕ) (hS_out : S_out = sMulStep80 S1 S2 (Nat.min len1 lenOut) (Nat.min len2 lenOut) lenOut)
    (hm : Nat.land S_out (fastOnes 80 lenOut * (2 ^ 27 - 1)) = S_out) :
    ∃ uOut : ℕ → ℕ,
      S_out = word (2 ^ 80) lenOut uOut ∧
      (∀ r < lenOut, uOut r = ∑ i ∈ Finset.range (r + 1),
        (if i < Nat.min len1 lenOut then u1 i else 0) *
        (if r - i < Nat.min len2 lenOut then u2 (r - i) else 0)) ∧
      (∀ r < lenOut, uOut r < 2 ^ 27) := by
  let len1' := Nat.min len1 lenOut
  let len2' := Nat.min len2 lenOut
  let P1 : Polynomial ℕ := ∑ i ∈ Finset.range len1', Polynomial.monomial i (u1 i)
  let P2 : Polynomial ℕ := ∑ j ∈ Finset.range len2', Polynomial.monomial j (u2 j)
  have hP1c : ∀ i, P1.coeff i = if i < len1' then u1 i else 0 := fun i => sum_range_monomial_coeff len1' u1 i
  have hP2c : ∀ j, P2.coeff j = if j < len2' then u2 j else 0 := fun j => sum_range_monomial_coeff len2' u2 j
  have hu1' : ∀ i < len1, u1 i < 2 ^ 80 := fun i hi => (hu1 i hi).trans (by decide)
  have hu2' : ∀ j < len2, u2 j < 2 ^ 80 := fun j hj => (hu2 j hj).trans (by decide)
  have hS1' : Nat.land S1 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len1')) 1) = packedWord 80 len1' P1 := by
    rw [hS1]
    change (word (2 ^ 80) len1 u1 &&& ((1 <<< (80 * len1')) - 1)) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      word_mod_two_pow_prefix 80 len1 len1' u1 (Nat.min_le_left _ _) hu1', packedWord_eq_word]
    apply word_congr; intro i hi; rw [hP1c, ite_eq_left hi]
  have hS2' : Nat.land S2 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len2')) 1) = packedWord 80 len2' P2 := by
    rw [hS2]
    change (word (2 ^ 80) len2 u2 &&& ((1 <<< (80 * len2')) - 1)) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      word_mod_two_pow_prefix 80 len2 len2' u2 (Nat.min_le_left _ _) hu2', packedWord_eq_word]
    apply word_congr; intro j hj; rw [hP2c, ite_eq_left hj]
  have hcap : ∀ r < lenOut, (P1 * P2).coeff r < 2 ^ 80 := by
    intro r hr
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P1.coeff x * P2.coeff y)]
    calc _ ≤ ∑ _i ∈ Finset.range (r + 1), (2 ^ 27 - 1) * (2 ^ 27 - 1) := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul ?_ ?_
          · rw [hP1c]; split_ifs with h1; exact Nat.le_pred_of_lt (hu1 i (lt_of_lt_of_le h1 (Nat.min_le_left _ _))); exact Nat.zero_le _
          · rw [hP2c]; split_ifs with h2; exact Nat.le_pred_of_lt (hu2 _ (lt_of_lt_of_le h2 (Nat.min_le_left _ _))); exact Nat.zero_le _
      _ = (r + 1) * ((2 ^ 27 - 1) * (2 ^ 27 - 1)) := by simp
      _ < lenOut * 2 ^ 54 := by
          have p1 : (2 ^ 27 - 1) * (2 ^ 27 - 1) < 2 ^ 54 := by decide
          nlinarith
      _ ≤ 2097152 * 2 ^ 54 := Nat.mul_le_mul_right _ hlenOut_cap
      _ < 2 ^ 80 := by decide
  have hp1 : lenOut ≤ len1' ∨ P1.natDegree < len1' := by
    by_cases h1 : lenOut ≤ len1'; left; exact h1
    right; exact natDegree_lt_of_coeff_zero P1 len1' (Nat.lt_min.mpr ⟨hlen1, hlenOut⟩)
      (fun i hi => by rw [hP1c, ite_eq_right (by omega)])
  have hp2 : lenOut ≤ len2' ∨ P2.natDegree < len2' := by
    by_cases h2 : lenOut ≤ len2'; left; exact h2
    right; exact natDegree_lt_of_coeff_zero P2 len2' (Nat.lt_min.mpr ⟨hlen2, hlenOut⟩)
      (fun j hj => by rw [hP2c, ite_eq_right (by omega)])
  have hmul := Bmor10797aConv.multiply (w := 80) (n := lenOut) hp1 hp2 hcap
  have hSout_eq : S_out = packedWord 80 lenOut (P1 * P2) := by
    rw [hS_out]; unfold sMulStep80
    change ((Nat.land S1 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len1')) 1) *
      Nat.land S2 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 80 len2')) 1)) &&& ((1 <<< (80 * lenOut)) - 1)) = _
    rw [hS1', hS2', Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, pow_mul, hmul]
  have hlt27 := (Bmor10797aCore.Stage3Bridge.lanes_lt_of_mask 80 27 lenOut S_out (by decide) (by decide) hm).2
  refine ⟨fun r => (P1 * P2).coeff r, by rwa [packedWord_eq_word] at hSout_eq, ?_, ?_⟩
  · intro r _
    dsimp only
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P1.coeff x * P2.coeff y)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP1c, hP2c]
  · intro r hr
    have hl := hlt27 r hr
    rw [hSout_eq, packedWord_eq_word] at hl
    rwa [Bmor10797aConv.lane_word 80 lenOut _ (fun j hj => hcap j hj) hr] at hl

noncomputable def totalCount (q M k m : ℕ) : ℕ :=
  ∑ c ∈ unitsFinset q, Bmor10797aCore.BinTransfer.count q wheel B0 (logBin M) k c m

theorem count_zero_of_ge_bb {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax bb : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (q a r : ℕ) (hr : bb < r) :
    count q wheel B0 (logBin M) 1 a r = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero
  intro t _
  have hval : value (t 0) ≤ B0 := Nat.lt_succ_iff.mp (t 0).val.isLt
  have hpos : 0 < value (t 0) := by have := (t 0).prop.1; unfold value at *; omega
  have hp_bb := hp ((bb + 1) / 256) hbb_rng.1 hbb_rng.2
  have hnot : ¬ (bb + 1 ≤ logBin M (value (t 0))) := fun hle => by
    have hle' := (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp_bb) hpos).mpr hle
    omega
  have hidx : index (logBin M) t ≤ bb := by
    simp only [index, Fin.sum_univ_one]
    omega
  rw [ite_eq_right (by intro h; omega)]

theorem count_zero_of_lt_off {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k c i : ℕ) (hi : i < k * off) :
    count q wheel B0 (logBin M) k c i = 0 := by
  have hp_off := hp (off / 256) hoff_rng.1 hoff_rng.2
  have hlog37 : off ≤ logBin M 37 :=
    (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp_off) (by decide : 0 < 37)).mp hoff_37
  refine Bmor10797aCore.BinTransfer.count_zero_of_lt_off q wheel B0 (logBin M) off (fun a => ?_) k c i hi
  have ha1 : 1 < value a := a.prop.1
  have ha37 : 37 ≤ value a := by
    by_contra hlt
    have hd : Nat.gcd (value a) wheel ≠ 1 := by
      have hge2 : 2 ≤ value a := by omega
      have hle36 : value a ≤ 36 := by omega
      have hmin : (value a).minFac ∣ wheel := by
        have hpm := Nat.minFac_prime (by omega : value a ≠ 1)
        have hml : (value a).minFac ≤ 36 := (Nat.minFac_le (by omega)).trans hle36
        have hmem : (value a).minFac ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] := by
          clear ha1 hle36 hp_off hlog37 hoff_37
          interval_cases p : (value a).minFac <;> simp_all <;> exact absurd hpm (by decide)
        have hdvd : (value a).minFac ∣ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod :=
          List.dvd_prod hmem
        simpa [wheel] using hdvd
      exact fun hc => by
        have := Nat.dvd_gcd (Nat.minFac_dvd (value a)) hmin
        rw [hc] at this
        exact Nat.Prime.ne_one (Nat.minFac_prime (by omega)) (Nat.dvd_one.mp this)
    exact hd a.prop.2
  exact hlog37.trans (logBin_mono M (by decide) ha37)

theorem conv_term_filter_eq {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 k2 a b len1 len2 r : ℕ)
    (h1 : k1 = 1 ∧ len1 = lenB ∨ r < len1)
    (h2 : k2 = 1 ∧ len2 = lenB ∨ r < len2) :
    (∑ x ∈ Finset.range (r + 1),
      (if x < len1 then count q wheel B0 (logBin M) k1 a (k1 * off + x) else 0) *
      (if r - x < len2 then count q wheel B0 (logBin M) k2 b (k2 * off + (r - x)) else 0)) =
    ∑ j ∈ Finset.range ((k1 + k2) * off + r + 1),
      count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b ((k1 + k2) * off + r - j) := by
  symm
  rw [show (k1 + k2) * off + r = k1 * off + k2 * off + r by ring,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (k1 * off + k2 * off + r + 1))
      (fun j => k1 * off ≤ j ∧ j ≤ k1 * off + r)]
  have hzero : (∑ j ∈ (Finset.range (k1 * off + k2 * off + r + 1)).filter
      (fun j => ¬ (k1 * off ≤ j ∧ j ≤ k1 * off + r)),
      count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (k1 * off + k2 * off + r - j)) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj2 := (Finset.mem_filter.mp hj).2
    by_cases hlt : j < k1 * off
    · rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q k1 a j hlt, zero_mul]
    · have hgt : k1 * off + r < j := by omega
      have hlt2 : k1 * off + k2 * off + r - j < k2 * off := by omega
      rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q k2 b _ hlt2, mul_zero]
  rw [hzero, add_zero]
  have hbij : (∑ j ∈ (Finset.range (k1 * off + k2 * off + r + 1)).filter (fun j => k1 * off ≤ j ∧ j ≤ k1 * off + r),
      count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (k1 * off + k2 * off + r - j)) =
      ∑ x ∈ Finset.range (r + 1),
        count q wheel B0 (logBin M) k1 a (k1 * off + x) * count q wheel B0 (logBin M) k2 b (k2 * off + (r - x)) := by
    refine Finset.sum_bij (fun j _ => j - k1 * off) ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
    · intro j1 hj1 j2 hj2 heq
      have h1' := (Finset.mem_filter.mp hj1).2
      have h2' := (Finset.mem_filter.mp hj2).2
      omega
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      exact ⟨k1 * off + x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      rw [show k1 * off + (j - k1 * off) = j by omega,
        show k1 * off + k2 * off + r - j = k2 * off + (r - (j - k1 * off)) by omega]
  rw [hbij]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  have t1 : (if x < len1 then count q wheel B0 (logBin M) k1 a (k1 * off + x) else 0) =
      count q wheel B0 (logBin M) k1 a (k1 * off + x) := by
    by_cases hxl : x < len1
    · rw [ite_eq_left hxl]
    · rcases h1 with ⟨rfl, rfl⟩ | hrl
      · rw [ite_eq_right hxl, one_mul]
        exact (count_zero_of_ge_bb hM hu hm b0 nMax bb hp hbb_rng hbb_gt q a (off + x) (by omega)).symm
      · omega
  have t2 : (if r - x < len2 then count q wheel B0 (logBin M) k2 b (k2 * off + (r - x)) else 0) =
      count q wheel B0 (logBin M) k2 b (k2 * off + (r - x)) := by
    by_cases hxr : r - x < len2
    · rw [ite_eq_left hxr]
    · rcases h2 with ⟨rfl, rfl⟩ | hrl
      · rw [ite_eq_right hxr, one_mul]
        exact (count_zero_of_ge_bb hM hu hm b0 nMax bb hp hbb_rng hbb_gt q b (off + (r - x)) (by omega)).symm
      · omega
  rw [t1, t2]

theorem totalCount_conv_le {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 k2 len1 len2 lenOut : ℕ) (hq : 1 < q)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (hlen2 : k2 = 1 ∧ len2 = lenB ∨ lenOut ≤ len2)
    (u1 u2 : ℕ → ℕ)
    (hu1 : ∀ r < Nat.min len1 lenOut, totalCount q M k1 (k1 * off + r) ≤ u1 r)
    (hu2 : ∀ s < Nat.min len2 lenOut, totalCount q M k2 (k2 * off + s) ≤ u2 s)
    (r : ℕ) (hr : r < lenOut) :
    totalCount q M (k1 + k2) ((k1 + k2) * off + r) ≤
      ∑ i ∈ Finset.range (r + 1),
        (if i < Nat.min len1 lenOut then u1 i else 0) *
        (if r - i < Nat.min len2 lenOut then u2 (r - i) else 0) := by
  let U := unitsFinset q
  let idx := (k1 + k2) * off + r
  have h1 : k1 = 1 ∧ len1 = lenB ∨ r < len1 := by
    rcases hlen1 with h | h; left; exact h; right; omega
  have h2 : k2 = 1 ∧ len2 = lenB ∨ r < len2 := by
    rcases hlen2 with h | h; left; exact h; right; omega
  have htot : totalCount q M (k1 + k2) idx =
      ∑ c ∈ U, ∑ a ∈ U, ∑ b ∈ U, if (a * b) % q = c then
        ∑ j ∈ Finset.range (idx + 1), count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (idx - j) else 0 := by
    unfold totalCount U
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' := mem_unitsFinset_iff.mp hc
    exact count_conv_step q wheel B0 hq (logBin M) k1 k2 c idx hc'.1 hc'.2
  have hswap : totalCount q M (k1 + k2) idx =
      ∑ a ∈ U, ∑ b ∈ U, (∑ j ∈ Finset.range (idx + 1),
        count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (idx - j)) *
        ∑ c ∈ U, (if (a * b) % q = c then 1 else 0) := by
    rw [htot, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  have hle_all : totalCount q M (k1 + k2) idx ≤
      ∑ i ∈ Finset.range (r + 1),
        (if i < Nat.min len1 lenOut then totalCount q M k1 (k1 * off + i) else 0) *
        (if r - i < Nat.min len2 lenOut then totalCount q M k2 (k2 * off + (r - i)) else 0) := by
    rw [hswap]
    have hmul_le : ∀ a ∈ U, ∀ b ∈ U,
        (∑ j ∈ Finset.range (idx + 1), count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (idx - j)) *
          (∑ c ∈ U, if (a * b) % q = c then 1 else 0) ≤
        ∑ j ∈ Finset.range (idx + 1), count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (idx - j) := by
      intro a _ b _
      have hc1 : (∑ c ∈ U, if (a * b) % q = c then 1 else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        exact Finset.card_le_one.mpr fun c1 hc1 c2 hc2 => by
          rw [Finset.mem_filter] at hc1 hc2; omega
      simpa using Nat.mul_le_mul_left _ hc1
    refine le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hmul_le a ha b hb) ?_
    have hconv_ab : ∀ a b,
        (∑ j ∈ Finset.range (idx + 1), count q wheel B0 (logBin M) k1 a j * count q wheel B0 (logBin M) k2 b (idx - j)) =
        ∑ i ∈ Finset.range (r + 1),
          (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
          (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0) := by
      intro a b
      dsimp only [idx]
      rw [← conv_term_filter_eq hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
        q k1 k2 a b len1 len2 r h1 h2]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hmin1 : i < Nat.min len1 lenOut ↔ i < len1 :=
        ⟨fun h => (Nat.lt_min.mp h).1, fun h => Nat.lt_min.mpr ⟨h, by omega⟩⟩
      have hmin2 : r - i < Nat.min len2 lenOut ↔ r - i < len2 :=
        ⟨fun h => (Nat.lt_min.mp h).1, fun h => Nat.lt_min.mpr ⟨h, by omega⟩⟩
      simp only [hmin1, hmin2]
    simp_rw [hconv_ab]
    have hswap1 : (∑ a ∈ U, ∑ b ∈ U, ∑ i ∈ Finset.range (r + 1),
        (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
        (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0)) =
        ∑ i ∈ Finset.range (r + 1), ∑ a ∈ U, ∑ b ∈ U,
        (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
        (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0) := by
      calc (∑ a ∈ U, ∑ b ∈ U, ∑ i ∈ Finset.range (r + 1),
          (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
          (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0))
          = ∑ a ∈ U, ∑ i ∈ Finset.range (r + 1), ∑ b ∈ U,
            (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
            (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i ∈ Finset.range (r + 1), ∑ a ∈ U, ∑ b ∈ U,
            (if i < Nat.min len1 lenOut then count q wheel B0 (logBin M) k1 a (k1 * off + i) else 0) *
            (if r - i < Nat.min len2 lenOut then count q wheel B0 (logBin M) k2 b (k2 * off + (r - i)) else 0) :=
              Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold totalCount U
    by_cases h1i : i < Nat.min len1 lenOut <;> by_cases h2i : r - i < Nat.min len2 lenOut
    · simp only [h1i, h2i, ↓reduceIte]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => by rw [Finset.mul_sum]
    · simp [h1i, h2i]
    · simp [h1i, h2i]
    · simp [h1i, h2i]
  refine hle_all.trans (Finset.sum_le_sum fun i hi => Nat.mul_le_mul ?_ ?_)
  · split_ifs with h1'; exact hu1 i h1'; exact Nat.zero_le _
  · split_ifs with h2'; exact hu2 (r - i) h2'; exact Nat.zero_le _

def runSq27 (dims : List ℕ) (h S lenOut : ℕ) (vL : List ℕ) : List ℕ :=
  runStepSq dims h S 27 lenOut vL

def runCyc27 (dims : List ℕ) (h S lenOut : ℕ) (vL vR : List ℕ) : List ℕ :=
  runStep dims h S 27 lenOut vL vR

noncomputable def shiftedTuplePoly (q M off k len a : ℕ) : Polynomial ℕ :=
  ∑ r ∈ Finset.range len, Polynomial.monomial r (count q wheel B0 (logBin M) k a (k * off + r))

theorem runCyc27_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 k2 len1 len2 lenOut : ℕ) (hq : 1 < q)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hh : 0 < h) (hchk : checkUnitTable q dims h genVals = true) (hPhi : 2 * dims.prod * h ≤ 256)
    (hlenOut_pos : 0 < lenOut) (hlenOut_le : lenOut ≤ len1 + len2)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (hlen2 : k2 = 1 ∧ len2 = lenB ∨ lenOut ≤ len2)
    (vL vR : List ℕ) (hvL_len : vL.length = 2 * dims.prod * h) (hvR_len : vR.length = 2 * dims.prod * h)
    (hvL_eq : ∀ i < 2 * dims.prod * h, vL.getD i 0 = word (2 ^ 27) len1
      (fun r => count q wheel B0 (logBin M) k1 (unitElem q dims h genVals i) (k1 * off + r)))
    (hvR_eq : ∀ j < 2 * dims.prod * h, vR.getD j 0 = word (2 ^ 27) len2
      (fun r => count q wheel B0 (logBin M) k2 (unitElem q dims h genVals j) (k2 * off + r)))
    (hL_lt : ∀ a ∈ unitsFinset q, ∀ r < len1, count q wheel B0 (logBin M) k1 a (k1 * off + r) < 2 ^ 27)
    (hR_lt : ∀ b ∈ unitsFinset q, ∀ r < len2, count q wheel B0 (logBin M) k2 b (k2 * off + r) < 2 ^ 27)
    (hOut_lt : ∀ c ∈ unitsFinset q, ∀ r < lenOut, count q wheel B0 (logBin M) (k1 + k2) c ((k1 + k2) * off + r) < 2 ^ 27)
    (vOut : List ℕ) (hvOut : vOut = runCyc27 dims h (27 * (len1 + len2) + 16) lenOut vL vR) :
    vOut.length = 2 * dims.prod * h ∧
    ∀ i < 2 * dims.prod * h,
      vOut.getD i 0 = word (2 ^ 27) lenOut
        (fun r => count q wheel B0 (logBin M) (k1 + k2) (unitElem q dims h genVals i) ((k1 + k2) * off + r)) := by
  have hbij := unitElem_bij q dims hv h hh genVals hchk
  have hmod : ∀ k len a b, a % q = b % q → shiftedTuplePoly q M off k len a = shiftedTuplePoly q M off k len b := by
    intro k len a b hab
    unfold shiftedTuplePoly
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    classical
    simp only [count_tuples, hab]
  have hvL_pw : ∀ i < 2 * dims.prod * h, vL.getD i 0 = packedWord 27 len1 (shiftedTuplePoly q M off k1 len1 (unitElem q dims h genVals i)) := by
    intro i hi
    rw [hvL_eq i hi, packedWord_eq_word]
    apply word_congr; intro r hr
    unfold shiftedTuplePoly
    rw [sum_range_monomial_coeff, ite_eq_left hr]
  have hvR_pw : ∀ j < 2 * dims.prod * h, vR.getD j 0 = packedWord 27 len2 (shiftedTuplePoly q M off k2 len2 (unitElem q dims h genVals j)) := by
    intro j hj
    rw [hvR_eq j hj, packedWord_eq_word]
    apply word_congr; intro r hr
    unfold shiftedTuplePoly
    rw [sum_range_monomial_coeff, ite_eq_left hr]
  have hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h,
      convCoeff vL vR dims h z b k < 2 ^ (27 * (len1 + len2) + 16) := fun z _ b _ k _ => by
    refine convCoeff_lt_two_pow vL vR dims h len1 len2 hPhi hh ?_ ?_ z b k
    · intro i hi
      rw [hvL_len] at hi
      rw [hvL_eq i hi]
      exact word_lt_two_pow 27 len1 _ (hL_lt _ (hbij.1 i hi))
    · intro j hj
      rw [hvR_len] at hj
      rw [hvR_eq j hj]
      exact word_lt_two_pow 27 len2 _ (hR_lt _ (hbij.1 j hj))
  have hlenB_pos : 0 < lenB := by
    have hB0_37 : 37 < B0 := by decide
    have h37 : off ≤ logBin M 37 :=
      (fastEdge_le_index hM hu hm (seedPow_covers hu)
        (by simpa [tileSize] using hp (off / 256) hoff_rng.1 hoff_rng.2) (by decide : 0 < 37)).mp hoff_37
    have hbb_le := fastEdge_le_index hM hu hm (seedPow_covers hu)
      (by simpa [tileSize] using hp ((bb + 1) / 256) hbb_rng.1 hbb_rng.2) (by decide : 0 < 37)
    have hnot : ¬ (bb + 1 ≤ off) := fun hle => by
      have h1 := hbb_le.mpr (hle.trans h37)
      omega
    omega
  have hpL : ∀ a ∈ unitsFinset q, lenOut ≤ len1 ∨ (shiftedTuplePoly q M off k1 len1 a).natDegree < len1 := by
    intro a _; rcases hlen1 with ⟨rfl, hlen1_eq⟩ | hle
    · right; rw [hlen1_eq]; refine natDegree_lt_of_coeff_zero _ lenB hlenB_pos fun r hr => ?_
      unfold shiftedTuplePoly; rw [sum_range_monomial_coeff, ite_eq_right (by omega)]
    · left; exact hle
  have hpR : ∀ b ∈ unitsFinset q, lenOut ≤ len2 ∨ (shiftedTuplePoly q M off k2 len2 b).natDegree < len2 := by
    intro b _; rcases hlen2 with ⟨rfl, hlen2_eq⟩ | hle
    · right; rw [hlen2_eq]; refine natDegree_lt_of_coeff_zero _ lenB hlenB_pos fun r hr => ?_
      unfold shiftedTuplePoly; rw [sum_range_monomial_coeff, ite_eq_right (by omega)]
    · left; exact hle
  have hcoeff_eq : ∀ c ∈ unitsFinset q, ∀ r < lenOut,
      (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
        if (a * b) % q = c % q then shiftedTuplePoly q M off k1 len1 a * shiftedTuplePoly q M off k2 len2 b else 0).coeff r =
      count q wheel B0 (logBin M) (k1 + k2) c ((k1 + k2) * off + r) := by
    intro c hc r hr
    have hc' := mem_unitsFinset_iff.mp hc
    have h1' : k1 = 1 ∧ len1 = lenB ∨ r < len1 := by rcases hlen1 with h | h; left; exact h; right; omega
    have h2' : k2 = 1 ∧ len2 = lenB ∨ r < len2 := by rcases hlen2 with h | h; left; exact h; right; omega
    rw [count_conv_step q wheel B0 hq (logBin M) k1 k2 c ((k1 + k2) * off + r) hc'.1 hc'.2]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mod_eq_of_lt hc'.1]
    split_ifs with hab
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        (shiftedTuplePoly q M off k1 len1 a).coeff x * (shiftedTuplePoly q M off k2 len2 b).coeff y)]
      simp only [shiftedTuplePoly, sum_range_monomial_coeff]
      exact conv_term_filter_eq hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
        q k1 k2 a b len1 len2 r h1' h2'
    · exact Polynomial.coeff_zero _
  refine ⟨by rw [hvOut]; unfold runCyc27; exact runStep_length dims hv h (27 * (len1 + len2) + 16) 27 lenOut (by omega) (by omega) vL vR hvL_len hvR_len, fun i hi => ?_⟩
  rw [hvOut]; unfold runCyc27
  have hi_mem := hbij.1 i hi
  have hi_lt := (mem_unitsFinset_iff.mp hi_mem).1
  have hdpw := dirichletConv_packedWord q dims hv h (27 * (len1 + len2) + 16) 27 len1 len2 lenOut hh
    (by omega) (by omega) genVals hchk (shiftedTuplePoly q M off k1 len1) (shiftedTuplePoly q M off k2 len2)
    (hmod k1 len1) (hmod k2 len2) vL vR hvL_len hvR_len hvL_pw hvR_pw hpL hpR hBound hi
    (fun r hr => by rw [hcoeff_eq _ hi_mem r hr]; exact hOut_lt _ hi_mem r hr)
  rw [hdpw, packedWord_eq_word]
  apply word_congr; intro r hr
  exact hcoeff_eq _ hi_mem r hr

theorem runSq27_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 len1 lenOut : ℕ) (hq : 1 < q)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hh : 0 < h) (hchk : checkUnitTable q dims h genVals = true) (hPhi : 2 * dims.prod * h ≤ 256)
    (hlenOut_pos : 0 < lenOut) (hlenOut_le : lenOut ≤ len1 + len1)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (vL : List ℕ) (hvL_len : vL.length = 2 * dims.prod * h)
    (hvL_eq : ∀ i < 2 * dims.prod * h, vL.getD i 0 = word (2 ^ 27) len1
      (fun r => count q wheel B0 (logBin M) k1 (unitElem q dims h genVals i) (k1 * off + r)))
    (hL_lt : ∀ a ∈ unitsFinset q, ∀ r < len1, count q wheel B0 (logBin M) k1 a (k1 * off + r) < 2 ^ 27)
    (hOut_lt : ∀ c ∈ unitsFinset q, ∀ r < lenOut, count q wheel B0 (logBin M) (k1 + k1) c ((k1 + k1) * off + r) < 2 ^ 27)
    (vOut : List ℕ) (hvOut : vOut = runSq27 dims h (27 * (len1 + len1) + 16) lenOut vL) :
    vOut.length = 2 * dims.prod * h ∧
    ∀ i < 2 * dims.prod * h,
      vOut.getD i 0 = word (2 ^ 27) lenOut
        (fun r => count q wheel B0 (logBin M) (k1 + k1) (unitElem q dims h genVals i) ((k1 + k1) * off + r)) := by
  have heq : runSq27 dims h (27 * (len1 + len1) + 16) lenOut vL =
      runCyc27 dims h (27 * (len1 + len1) + 16) lenOut vL vL := by
    unfold runSq27 runCyc27
    exact runStepSq_eq_runStep dims hv h (27 * (len1 + len1) + 16) 27 lenOut hh vL hvL_len
  rw [heq] at hvOut
  exact runCyc27_sound hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
    q k1 k1 len1 len1 lenOut hq dims hv h genVals hh hchk hPhi hlenOut_pos hlenOut_le hlen1 hlen1
    vL vL hvL_len hvL_len hvL_eq hvL_eq hL_lt hL_lt hOut_lt vOut hvOut



def truncVec27 (lenOut : ℕ) (xs : List ℕ) : List ℕ :=
  let m := Nat.sub (Nat.shiftLeft 1 (Nat.mul 27 lenOut)) 1
  Bmor10797aConv.forceN m fun m' =>
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih =>
    Bmor10797aConv.forceN (Nat.land x m') fun y => y :: ih) xs

private theorem truncVec27_eq_map (m : ℕ) :
    ∀ xs : List ℕ,
      @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih =>
        Bmor10797aConv.forceN (Nat.land x m) fun y => y :: ih) xs =
      xs.map (fun x => Nat.land x m)
  | [] => rfl
  | x :: xs => by
    change Bmor10797aConv.forceN (Nat.land x m) (fun y => y :: _) = _
    rw [Bmor10797aConv.forceN_eq]
    exact congrArg (Nat.land x m :: ·) (truncVec27_eq_map m xs)

theorem truncVec27_sound (lenIn lenOut : ℕ) (hle : lenOut ≤ lenIn)
    (v : List ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i < v.length, ∀ r < lenIn, f i r < 2 ^ 27)
    (hv : ∀ i < v.length, v.getD i 0 = word (2 ^ 27) lenIn (f i)) :
    (truncVec27 lenOut v).length = v.length ∧
    ∀ i < v.length, (truncVec27 lenOut v).getD i 0 = word (2 ^ 27) lenOut (f i) := by
  unfold truncVec27
  rw [Bmor10797aConv.forceN_eq, truncVec27_eq_map]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have hvi : v[i]'hi = v.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hvi, hv i hi]
  change (word (2 ^ 27) lenIn (f i) &&& ((1 <<< (27 * lenOut)) - 1)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact word_mod_two_pow_prefix 27 lenIn lenOut (f i) hle (hf i hi)

-- ============================================================
-- Direct w = 21 Convolution & Digit-Sum Carry Soundness
-- ============================================================

theorem sumT1Vec_eq_21 (q off lenB M : ℕ) (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hchk : checkUnitTable q dims h genVals = true) (hh : 0 < h) (_hq1 : 1 < q)
    (T1 : List ℕ) (hT1_len : T1.length = 2 * dims.prod * h)
    (hT1_eq : ∀ i < 2 * dims.prod * h,
      T1.getD i 0 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i % q) (off + r))) :
    sumT1Vec T1 = word (2 ^ 21) lenB (fun r => ∑ a ∈ unitsFinset q, count q wheel B0 (logBin M) 1 a (off + r)) := by
  have hbij := unitElem_bij q dims hv h hh genVals hchk
  have hacc : ∀ k ≤ T1.length,
      (T1.take k).foldl Nat.add 0 =
        word (2 ^ 21) lenB (fun r => ∑ i ∈ Finset.range k, count q wheel B0 (logBin M) 1 (unitElem q dims h genVals i % q) (off + r)) := by
    intro k hk
    induction k with
    | zero => simp [word]
    | succ k ih =>
      have hk' : k < T1.length := by omega
      have hget : T1[k]'hk' = T1.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hget,
        ih (by omega), hT1_eq k (by omega)]
      rw [show ∀ x y : ℕ, Nat.add x y = x + y from fun _ _ => rfl, Bmor10797aConv.word_add (2 ^ 21) lenB]
      apply word_congr; intro r _
      rw [Finset.sum_range_succ]
  have hfull := hacc T1.length le_rfl
  rw [List.take_length, hT1_len] at hfull
  unfold sumT1Vec
  rw [hfull]
  apply word_congr; intro r _
  refine Finset.sum_bij (fun i _ => unitElem q dims h genVals i) ?_ ?_ ?_ ?_
  · intro i hi; exact hbij.1 i (Finset.mem_range.mp hi)
  · intro i hi j hj heq; exact hbij.2.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
  · intro i hi
    have hlt := (mem_unitsFinset_iff.mp (hbij.1 i (Finset.mem_range.mp hi))).1
    rw [Nat.mod_eq_of_lt hlt]

theorem convCoeff_lt_two_pow_21 (vL vR : List ℕ) (dims : List ℕ) (h lenL lenR : ℕ)
    (hPhi : 2 * dims.prod * h ≤ 256) (hh : 0 < h)
    (hvL : ∀ i < vL.length, vL.getD i 0 < 2 ^ (21 * lenL))
    (hvR : ∀ j < vR.length, vR.getD j 0 < 2 ^ (21 * lenR))
    (z : List ℕ) (b k : ℕ) :
    convCoeff vL vR dims h z b k < 2 ^ (21 * (lenL + lenR) + 16) := by
  have hvL_all : ∀ i, vL.getD i 0 < 2 ^ (21 * lenL) := fun i => by
    by_cases hi : i < vL.length; exact hvL i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; positivity
  have hvR_all : ∀ j, vR.getD j 0 < 2 ^ (21 * lenR) := fun j => by
    by_cases hj : j < vR.length; exact hvR j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; positivity
  have hterm : ∀ i j, vL.getD i 0 * vR.getD j 0 + 1 ≤ 2 ^ (21 * (lenL + lenR)) := fun i j => by
    have h1 := hvL_all i
    have h2 := hvR_all j
    rw [Nat.mul_add, pow_add]
    nlinarith [Nat.one_le_two_pow (n := 21 * lenL), Nat.one_le_two_pow (n := 21 * lenR)]
  have hle_sum : convCoeff vL vR dims h z b k ≤ dims.prod * dims.prod * (4 * h * h) * (2 ^ (21 * (lenL + lenR)) - 1) := by
    unfold convCoeff
    have hinner : ∀ x y, (if cycAdd dims x y = z then
        ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
            vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
          else 0 else 0) ≤ (4 * h * h) * (2 ^ (21 * (lenL + lenR)) - 1) := fun x y => by
      split_ifs with hxy
      · calc (∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
              (if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
                vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
              else 0))
            ≤ (∑ _b0 ∈ Finset.range 2, ∑ _b1 ∈ Finset.range 2, ∑ _r ∈ Finset.range h, ∑ _s ∈ Finset.range h,
                (2 ^ (21 * (lenL + lenR)) - 1)) := by
              refine Finset.sum_le_sum fun b0 _ => Finset.sum_le_sum fun b1 _ =>
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
              split_ifs
              · have := hterm ((2 * linIdx dims x + b0) * h + r) ((2 * linIdx dims y + b1) * h + s)
                omega
              · exact Nat.zero_le _
          _ = (4 * h * h) * (2 ^ (21 * (lenL + lenR)) - 1) := by
              simp [Finset.sum_const, Finset.card_range]; try ring
      · exact Nat.zero_le _
    have hmap_sum : ∀ {α : Type} (l : List α) (f : α → ℕ) (B : ℕ), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
      intro α l f B hf
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        rw [add_comm (as.length * B) B]
        exact Nat.add_le_add (hf a List.mem_cons_self) (iha fun x hx => hf x (List.mem_cons_of_mem a hx))
    have houter := hmap_sum (α := List ℕ) (allCoords dims)
      (fun x => ((allCoords dims).map fun y =>
        if cycAdd dims x y = z then
          ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
            if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
              vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
            else 0
        else 0).sum)
      (dims.prod * ((4 * h * h) * (2 ^ (21 * (lenL + lenR)) - 1)))
      (fun x _ => by
        have h1 := hmap_sum (α := List ℕ) (allCoords dims)
          (fun y => if cycAdd dims x y = z then
            ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2, ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
              if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
                vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
              else 0 else 0)
          ((4 * h * h) * (2 ^ (21 * (lenL + lenR)) - 1))
          (fun y _ => hinner x y)
        rwa [allCoords_length] at h1)
    rw [allCoords_length] at houter
    exact houter.trans (le_of_eq (by ring))
  have hsq : dims.prod * dims.prod * (4 * h * h) ≤ 2 ^ 16 := by
    have : dims.prod * dims.prod * (4 * h * h) = (2 * dims.prod * h) * (2 * dims.prod * h) := by ring
    rw [this]; exact le_trans (Nat.mul_le_mul hPhi hPhi) (by decide)
  have hpow_pos : 1 ≤ 2 ^ (21 * (lenL + lenR)) := Nat.one_le_two_pow
  calc convCoeff vL vR dims h z b k
      ≤ 2 ^ 16 * (2 ^ (21 * (lenL + lenR)) - 1) := le_trans hle_sum (Nat.mul_le_mul_right _ hsq)
    _ < 2 ^ 16 * 2 ^ (21 * (lenL + lenR)) := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpow_pos (by decide)) (by decide)
    _ = 2 ^ (21 * (lenL + lenR) + 16) := by rw [← pow_add]; ring_nf

def truncVec21 (lenOut : ℕ) (xs : List ℕ) : List ℕ :=
  let m := Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenOut)) 1
  fBeq m fun m' =>
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih =>
    fBeq (Nat.land x m') fun y => y :: ih) xs

private theorem truncVec21_eq_map (m : ℕ) :
    ∀ xs : List ℕ,
      @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih =>
        fBeq (Nat.land x m) fun y => y :: ih) xs =
      xs.map (fun x => Nat.land x m)
  | [] => rfl
  | x :: xs => by
    change fBeq (Nat.land x m) (fun y => y :: _) = _
    rw [fBeq_eq]
    exact congrArg (Nat.land x m :: ·) (truncVec21_eq_map m xs)

theorem truncVec21_sound (lenIn lenOut : ℕ) (hle : lenOut ≤ lenIn)
    (v : List ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ i < v.length, ∀ r < lenIn, f i r < 2 ^ 21)
    (hv : ∀ i < v.length, v.getD i 0 = word (2 ^ 21) lenIn (f i)) :
    (truncVec21 lenOut v).length = v.length ∧
    ∀ i < v.length, (truncVec21 lenOut v).getD i 0 = word (2 ^ 21) lenOut (f i) := by
  unfold truncVec21
  rw [fBeq_eq, truncVec21_eq_map]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  have hvi : v[i]'hi = v.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hvi, hv i hi]
  change (word (2 ^ 21) lenIn (f i) &&& ((1 <<< (21 * lenOut)) - 1)) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact word_mod_two_pow_prefix 21 lenIn lenOut (f i) hle (hf i hi)

def runSq21 (dims : List ℕ) (h S lenOut : ℕ) (vL : List ℕ) : List ℕ :=
  runStepSq dims h S 21 lenOut vL

def runCyc21 (dims : List ℕ) (h S lenOut : ℕ) (vL vR : List ℕ) : List ℕ :=
  runStep dims h S 21 lenOut vL vR

theorem digit_sum_carry_le (B : ℕ) (hB : 2 ≤ B) :
    ∀ (N k : ℕ) (c : ℕ → ℕ),
      let X := k + ∑ r ∈ Finset.range N, c r * B ^ r
      let Y := X % B ^ N
      (∑ r ∈ Finset.range N, (Y / B ^ r) % B) ≤ k + ∑ r ∈ Finset.range N, c r ∧
      ((∑ r ∈ Finset.range N, (Y / B ^ r) % B) = k + ∑ r ∈ Finset.range N, c r →
        ∀ r < N, c r < B)
  | 0, k, c => by
    dsimp only
    simp only [pow_zero, Nat.mod_one, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    exact ⟨Nat.zero_le _, fun _ r hr => absurd hr (Nat.not_lt_zero r)⟩
  | N + 1, k, c => by
    dsimp only
    have hB_pos : 0 < B := by omega
    have hBN_pos : 0 < B ^ N := Nat.pow_pos hB_pos
    have hX_eq : k + ∑ r ∈ Finset.range (N + 1), c r * B ^ r =
        (k + c 0) + B * ∑ r ∈ Finset.range N, c (r + 1) * B ^ r := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm _ (c 0), ← Nat.add_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ']; ring
    set k1 := (k + c 0) / B
    set d0 := (k + c 0) % B
    have hdiv_mod : k + c 0 = B * k1 + d0 := (Nat.div_add_mod (k + c 0) B).symm
    have hd0_lt : d0 < B := Nat.mod_lt _ hB_pos
    let Z := k1 + ∑ r ∈ Finset.range N, c (r + 1) * B ^ r
    have hX_Z : k + ∑ r ∈ Finset.range (N + 1), c r * B ^ r = d0 + B * Z := by
      rw [hX_eq, hdiv_mod]; dsimp [Z]; ring
    have hY_eq : (k + ∑ r ∈ Finset.range (N + 1), c r * B ^ r) % B ^ (N + 1) =
        d0 + B * (Z % B ^ N) := by
      have hZ_lt : d0 + B * (Z % B ^ N) < B * B ^ N := by
        have : Z % B ^ N + 1 ≤ B ^ N := Nat.mod_lt Z hBN_pos
        nlinarith
      calc (k + ∑ r ∈ Finset.range (N + 1), c r * B ^ r) % B ^ (N + 1)
          = (d0 + B * Z) % (B * B ^ N) := by rw [hX_Z, pow_succ']
        _ = (d0 + B * (B ^ N * (Z / B ^ N) + Z % B ^ N)) % (B * B ^ N) := by rw [Nat.div_add_mod Z (B ^ N)]
        _ = ((d0 + B * (Z % B ^ N)) + (B * B ^ N) * (Z / B ^ N)) % (B * B ^ N) := by
            congr 1; ring
        _ = (d0 + B * (Z % B ^ N)) % (B * B ^ N) := Nat.add_mul_mod_self_left _ _ _
        _ = d0 + B * (Z % B ^ N) := Nat.mod_eq_of_lt hZ_lt
    have hsum_eq : (∑ r ∈ Finset.range (N + 1), (((k + ∑ r ∈ Finset.range (N + 1), c r * B ^ r) % B ^ (N + 1)) / B ^ r) % B) =
        d0 + ∑ r ∈ Finset.range N, ((Z % B ^ N) / B ^ r) % B := by
      rw [hY_eq, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0_lt]
      rw [add_comm]
      refine congrArg (d0 + ·) (Finset.sum_congr rfl fun r _ => ?_)
      have hr : B ^ (r + 1) = B * B ^ r := pow_succ' B r
      rw [hr, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB_pos, Nat.div_eq_of_lt hd0_lt, zero_add]
    have ih := digit_sum_carry_le B hB N k1 (fun r => c (r + 1))
    dsimp only at ih
    change (∑ r ∈ Finset.range N, (Z % B ^ N / B ^ r) % B) ≤ k1 + ∑ r ∈ Finset.range N, c (r + 1) ∧
      ((∑ r ∈ Finset.range N, (Z % B ^ N / B ^ r) % B) = k1 + ∑ r ∈ Finset.range N, c (r + 1) →
        ∀ r < N, c (r + 1) < B) at ih
    have hk1_le : k1 ≤ B * k1 := Nat.le_mul_of_pos_left k1 hB_pos
    have hsum_rhs : k + ∑ r ∈ Finset.range (N + 1), c r = (d0 + B * k1) + ∑ r ∈ Finset.range N, c (r + 1) := by
      rw [Finset.sum_range_succ', add_comm (∑ r ∈ Finset.range N, c (r + 1)) (c 0), ← Nat.add_assoc,
        hdiv_mod, add_comm (B * k1) d0, Nat.add_assoc]
    rw [hsum_eq, hsum_rhs]
    constructor
    · calc d0 + ∑ r ∈ Finset.range N, (Z % B ^ N / B ^ r) % B
          ≤ d0 + (k1 + ∑ r ∈ Finset.range N, c (r + 1)) := Nat.add_le_add_left ih.1 d0
        _ = (d0 + k1) + ∑ r ∈ Finset.range N, c (r + 1) := by ring
        _ ≤ (d0 + B * k1) + ∑ r ∈ Finset.range N, c (r + 1) := by omega
    · intro heq
      have hih_le := ih.1
      have hk1_0 : k1 = 0 := by
        by_contra hkn0
        have hk1_pos : 1 ≤ k1 := Nat.pos_of_ne_zero hkn0
        have hlt : k1 < B * k1 := by nlinarith
        omega
      have hih_eq : (∑ r ∈ Finset.range N, (Z % B ^ N / B ^ r) % B) = k1 + ∑ r ∈ Finset.range N, c (r + 1) := by
        omega
      have hrest := ih.2 hih_eq
      have hkc0_eq : k + c 0 = d0 := by rw [hdiv_mod, hk1_0, mul_zero, zero_add]
      have hc0 : c 0 < B := by omega
      intro r hr
      cases r with
      | zero => exact hc0
      | succ r' => exact hrest r' (by omega)

theorem poly_eval_mod_pow (P : Polynomial ℕ) (B N : ℕ) :
    P.eval B ≡ ∑ r ∈ Finset.range N, P.coeff r * B ^ r [MOD B ^ N] := by
  -- Rewrite via Polynomial.eval_eq_sum_range' and split at N
  rw [Polynomial.eval_eq_sum_range]
  by_cases hle : P.natDegree + 1 ≤ N
  · have hsplit : N = (P.natDegree + 1) + (N - (P.natDegree + 1)) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have hz : ∑ r ∈ Finset.range (N - (P.natDegree + 1)), P.coeff (P.natDegree + 1 + r) * B ^ (P.natDegree + 1 + r) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hz, add_zero]
  · have hlt : N ≤ P.natDegree + 1 := by omega
    have hsplit : P.natDegree + 1 = N + (P.natDegree + 1 - N) := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hdvd : B ^ N ∣ ∑ r ∈ Finset.range (P.natDegree + 1 - N), P.coeff (N + r) * B ^ (N + r) := by
      refine Finset.dvd_sum fun r _ => ?_
      rw [pow_add, mul_comm (B ^ N) (B ^ r), ← mul_assoc]
      exact dvd_mul_left _ _
    obtain ⟨m, hm⟩ := hdvd
    rw [Nat.ModEq, hm, mul_comm (B ^ N) m, Nat.add_mul_mod_self_right]

theorem runCyc21_raw {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 k2 len1 len2 lenOut : ℕ) (hq : 1 < q)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hh : 0 < h) (hchk : checkUnitTable q dims h genVals = true) (hPhi : 2 * dims.prod * h ≤ 256)
    (hlenOut_pos : 0 < lenOut) (hlenOut_le : lenOut ≤ len1 + len2)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (hlen2 : k2 = 1 ∧ len2 = lenB ∨ lenOut ≤ len2)
    (vL vR : List ℕ) (hvL_len : vL.length = 2 * dims.prod * h) (hvR_len : vR.length = 2 * dims.prod * h)
    (hvL_eq : ∀ i < 2 * dims.prod * h, vL.getD i 0 = word (2 ^ 21) len1
      (fun r => count q wheel B0 (logBin M) k1 (unitElem q dims h genVals i) (k1 * off + r)))
    (hvR_eq : ∀ j < 2 * dims.prod * h, vR.getD j 0 = word (2 ^ 21) len2
      (fun r => count q wheel B0 (logBin M) k2 (unitElem q dims h genVals j) (k2 * off + r)))
    (hL_lt : ∀ a ∈ unitsFinset q, ∀ r < len1, count q wheel B0 (logBin M) k1 a (k1 * off + r) < 2 ^ 21)
    (hR_lt : ∀ b ∈ unitsFinset q, ∀ r < len2, count q wheel B0 (logBin M) k2 b (k2 * off + r) < 2 ^ 21)
    (vOut : List ℕ) (hvOut : vOut = runCyc21 dims h (21 * (len1 + len2) + 16) lenOut vL vR) :
    vOut.length = 2 * dims.prod * h ∧
    ∀ i < 2 * dims.prod * h,
      vOut.getD i 0 =
        (∑ r ∈ Finset.range lenOut,
          count q wheel B0 (logBin M) (k1 + k2) (unitElem q dims h genVals i) ((k1 + k2) * off + r) * (2 ^ 21) ^ r) %
          (2 ^ 21) ^ lenOut := by
  have hbij := unitElem_bij q dims hv h hh genVals hchk
  have hvL_pw : ∀ i < 2 * dims.prod * h, vL.getD i 0 = packedWord 21 len1 (shiftedTuplePoly q M off k1 len1 (unitElem q dims h genVals i)) := by
    intro i hi
    rw [hvL_eq i hi, packedWord_eq_word]
    apply word_congr; intro r hr
    unfold shiftedTuplePoly
    rw [sum_range_monomial_coeff, ite_eq_left hr]
  have hvR_pw : ∀ j < 2 * dims.prod * h, vR.getD j 0 = packedWord 21 len2 (shiftedTuplePoly q M off k2 len2 (unitElem q dims h genVals j)) := by
    intro j hj
    rw [hvR_eq j hj, packedWord_eq_word]
    apply word_congr; intro r hr
    unfold shiftedTuplePoly
    rw [sum_range_monomial_coeff, ite_eq_left hr]
  have hBound : ∀ z ∈ allCoords dims, ∀ b < 2, ∀ k < h,
      convCoeff vL vR dims h z b k < 2 ^ (21 * (len1 + len2) + 16) := fun z _ b _ k _ => by
    refine convCoeff_lt_two_pow_21 vL vR dims h len1 len2 hPhi hh ?_ ?_ z b k
    · intro i hi
      rw [hvL_len] at hi; rw [hvL_eq i hi]
      exact word_lt_two_pow 21 len1 _ (hL_lt _ (hbij.1 i hi))
    · intro j hj
      rw [hvR_len] at hj; rw [hvR_eq j hj]
      exact word_lt_two_pow 21 len2 _ (hR_lt _ (hbij.1 j hj))
  have hlenB_pos : 0 < lenB := by
    have h37 : off ≤ logBin M 37 :=
      (fastEdge_le_index hM hu hm (seedPow_covers hu)
        (by simpa [tileSize] using hp (off / 256) hoff_rng.1 hoff_rng.2) (by decide : 0 < 37)).mp hoff_37
    have hbb_le := fastEdge_le_index hM hu hm (seedPow_covers hu)
      (by simpa [tileSize] using hp ((bb + 1) / 256) hbb_rng.1 hbb_rng.2) (by decide : 0 < 37)
    have h37_le_B0 : 37 ≤ B0 := by decide
    have hnot : ¬ (bb + 1 ≤ off) := fun hle => by
      have h1 := hbb_le.mpr (hle.trans h37); omega
    omega
  have hpL : ∀ a ∈ unitsFinset q, lenOut ≤ len1 ∨ (shiftedTuplePoly q M off k1 len1 a).natDegree < len1 := by
    intro a _; rcases hlen1 with ⟨rfl, hlen1_eq⟩ | hle
    · right; rw [hlen1_eq]; refine natDegree_lt_of_coeff_zero _ lenB hlenB_pos fun r hr => ?_
      unfold shiftedTuplePoly; rw [sum_range_monomial_coeff, ite_eq_right (by omega)]
    · left; exact hle
  have hpR : ∀ b ∈ unitsFinset q, lenOut ≤ len2 ∨ (shiftedTuplePoly q M off k2 len2 b).natDegree < len2 := by
    intro b _; rcases hlen2 with ⟨rfl, hlen2_eq⟩ | hle
    · right; rw [hlen2_eq]; refine natDegree_lt_of_coeff_zero _ lenB hlenB_pos fun r hr => ?_
      unfold shiftedTuplePoly; rw [sum_range_monomial_coeff, ite_eq_right (by omega)]
    · left; exact hle
  have hcoeff_eq : ∀ c ∈ unitsFinset q, ∀ r < lenOut,
      (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
        if (a * b) % q = c % q then shiftedTuplePoly q M off k1 len1 a * shiftedTuplePoly q M off k2 len2 b else 0).coeff r =
      count q wheel B0 (logBin M) (k1 + k2) c ((k1 + k2) * off + r) := by
    intro c hc r hr
    have hc' := mem_unitsFinset_iff.mp hc
    have h1' : k1 = 1 ∧ len1 = lenB ∨ r < len1 := by rcases hlen1 with h | h; left; exact h; right; omega
    have h2' : k2 = 1 ∧ len2 = lenB ∨ r < len2 := by rcases hlen2 with h | h; left; exact h; right; omega
    rw [count_conv_step q wheel B0 hq (logBin M) k1 k2 c ((k1 + k2) * off + r) hc'.1 hc'.2]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mod_eq_of_lt hc'.1]
    split_ifs with hab
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        (shiftedTuplePoly q M off k1 len1 a).coeff x * (shiftedTuplePoly q M off k2 len2 b).coeff y)]
      simp only [shiftedTuplePoly, sum_range_monomial_coeff]
      exact conv_term_filter_eq hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
        q k1 k2 a b len1 len2 r h1' h2'
    · exact Polynomial.coeff_zero _
  refine ⟨by rw [hvOut]; unfold runCyc21; exact runStep_length dims hv h (21 * (len1 + len2) + 16) 21 lenOut (by omega) (by omega) vL vR hvL_len hvR_len, fun i hi => ?_⟩
  rw [hvOut]; unfold runCyc21
  rw [dirichletConv_runStep q dims hv h (21 * (len1 + len2) + 16) 21 lenOut hh (by omega) (by omega) genVals hchk vL vR hvL_len hvR_len hBound hi]
  let target := unitElem q dims h genVals i % q
  have hsum_v : (∑ i' ∈ Finset.range (2 * dims.prod * h), ∑ j ∈ Finset.range (2 * dims.prod * h),
      if (unitElem q dims h genVals i' * unitElem q dims h genVals j) % q = target then vL.getD i' 0 * vR.getD j 0 else 0) =
      ∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
        if (a * b) % q = target then packedWord 21 len1 (shiftedTuplePoly q M off k1 len1 a) *
          packedWord 21 len2 (shiftedTuplePoly q M off k2 len2 b) else 0 := by
    have hinner : ∀ i' ∈ Finset.range (2 * dims.prod * h),
        (∑ j ∈ Finset.range (2 * dims.prod * h),
          if (unitElem q dims h genVals i' * unitElem q dims h genVals j) % q = target then vL.getD i' 0 * vR.getD j 0 else 0) =
        ∑ b ∈ unitsFinset q,
          if (unitElem q dims h genVals i' * b) % q = target then
            packedWord 21 len1 (shiftedTuplePoly q M off k1 len1 (unitElem q dims h genVals i')) *
            packedWord 21 len2 (shiftedTuplePoly q M off k2 len2 b)
          else 0 := by
      intro i' hi'
      have hi'' := Finset.mem_range.mp hi'
      refine Finset.sum_nbij' (unitElem q dims h genVals) (fun b => if hb : b ∈ unitsFinset q then Classical.choose (hbij.2.2 b hb) else 0)
        (fun j hj => hbij.1 j (Finset.mem_range.mp hj))
        (fun b hb => Finset.mem_range.mpr (by rw [dite_eq_left hb]; exact (Classical.choose_spec (hbij.2.2 b hb)).1))
        (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          have hb := hbij.1 j hj'
          rw [dite_eq_left hb]
          exact hbij.2.1 _ (Classical.choose_spec (hbij.2.2 _ hb)).1 _ hj' (Classical.choose_spec (hbij.2.2 _ hb)).2)
        (fun b hb => by rw [dite_eq_left hb]; exact (Classical.choose_spec (hbij.2.2 b hb)).2)
        (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          rw [hvL_pw i' hi'', hvR_pw j hj'])
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_nbij' (unitElem q dims h genVals) (fun a => if ha : a ∈ unitsFinset q then Classical.choose (hbij.2.2 a ha) else 0)
      (fun i' hi' => hbij.1 i' (Finset.mem_range.mp hi'))
      (fun a ha => Finset.mem_range.mpr (by rw [dite_eq_left ha]; exact (Classical.choose_spec (hbij.2.2 a ha)).1))
      (fun i' hi' => by
        have hi'' := Finset.mem_range.mp hi'
        have ha := hbij.1 i' hi''
        rw [dite_eq_left ha]
        exact hbij.2.1 _ (Classical.choose_spec (hbij.2.2 _ ha)).1 _ hi'' (Classical.choose_spec (hbij.2.2 _ ha)).2)
      (fun a ha => by rw [dite_eq_left ha]; exact (Classical.choose_spec (hbij.2.2 a ha)).2)
      (fun _ _ => rfl)
  let Psum := ∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
    if (a * b) % q = target then shiftedTuplePoly q M off k1 len1 a * shiftedTuplePoly q M off k2 len2 b else 0
  have hmod : (∑ a ∈ unitsFinset q, ∑ b ∈ unitsFinset q,
      if (a * b) % q = target then packedWord 21 len1 (shiftedTuplePoly q M off k1 len1 a) *
        packedWord 21 len2 (shiftedTuplePoly q M off k2 len2 b) else 0) ≡
      Psum.eval (2 ^ 21) [MOD (2 ^ 21) ^ lenOut] := by
    simp only [Psum, Polynomial.eval_finsetSum]
    refine Nat.ModEq.sum fun a ha => Nat.ModEq.sum fun b hb => ?_
    by_cases he : (a * b) % q = target
    · rw [ite_eq_left he, ite_eq_left he, Polynomial.eval_mul]
      exact ((eval_enough (w := 21) (hpL a ha)).mul (eval_enough (w := 21) (hpR b hb))).symm
    · rw [ite_eq_right he, ite_eq_right he, Polynomial.eval_zero]
  rw [hsum_v, pow_mul]
  have hmod2 : _ % (2 ^ 21) ^ lenOut = Psum.eval (2 ^ 21) % (2 ^ 21) ^ lenOut := hmod
  rw [hmod2]
  have hmod3 : Psum.eval (2 ^ 21) % (2 ^ 21) ^ lenOut =
      (∑ r ∈ Finset.range lenOut, Psum.coeff r * (2 ^ 21) ^ r) % (2 ^ 21) ^ lenOut :=
    poly_eval_mod_pow Psum (2 ^ 21) lenOut
  rw [hmod3]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hcoeff_eq _ (hbij.1 i hi) r (Finset.mem_range.mp hr)]

theorem runSq21_raw {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax off bb lenB : ℕ)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hlenB : off + lenB = bb + 1)
    (q k1 len1 lenOut : ℕ) (hq : 1 < q)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hh : 0 < h) (hchk : checkUnitTable q dims h genVals = true) (hPhi : 2 * dims.prod * h ≤ 256)
    (hlenOut_pos : 0 < lenOut) (hlenOut_le : lenOut ≤ len1 + len1)
    (hlen1 : k1 = 1 ∧ len1 = lenB ∨ lenOut ≤ len1)
    (vL : List ℕ) (hvL_len : vL.length = 2 * dims.prod * h)
    (hvL_eq : ∀ i < 2 * dims.prod * h, vL.getD i 0 = word (2 ^ 21) len1
      (fun r => count q wheel B0 (logBin M) k1 (unitElem q dims h genVals i) (k1 * off + r)))
    (hL_lt : ∀ a ∈ unitsFinset q, ∀ r < len1, count q wheel B0 (logBin M) k1 a (k1 * off + r) < 2 ^ 21)
    (vOut : List ℕ) (hvOut : vOut = runSq21 dims h (21 * (len1 + len1) + 16) lenOut vL) :
    vOut.length = 2 * dims.prod * h ∧
    ∀ i < 2 * dims.prod * h,
      vOut.getD i 0 =
        (∑ r ∈ Finset.range lenOut,
          count q wheel B0 (logBin M) (k1 + k1) (unitElem q dims h genVals i) ((k1 + k1) * off + r) * (2 ^ 21) ^ r) %
          (2 ^ 21) ^ lenOut := by
  have heq : runSq21 dims h (21 * (len1 + len1) + 16) lenOut vL =
      runCyc21 dims h (21 * (len1 + len1) + 16) lenOut vL vL := by
    unfold runSq21 runCyc21
    exact runStepSq_eq_runStep dims hv h (21 * (len1 + len1) + 16) 21 lenOut hh vL hvL_len
  rw [heq] at hvOut
  exact runCyc21_raw hM hu hm b0 nMax off bb lenB hp hoff_rng hbb_rng hoff_pos hoff_37 hbb_gt hlenB
    q k1 k1 len1 len1 lenOut hq dims hv h genVals hh hchk hPhi hlenOut_pos hlenOut_le hlen1 hlen1
    vL vL hvL_len hvL_len hvL_eq hvL_eq hL_lt hL_lt vOut hvOut

theorem word21_of_digit_sum {q M off k lenOut : ℕ}
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ)
    (hh : 0 < h) (hchk : checkUnitTable q dims h genVals = true)
    (vOut : List ℕ) (hv_len : vOut.length = 2 * dims.prod * h)
    (hraw : ∀ i < 2 * dims.prod * h,
      vOut.getD i 0 =
        (∑ r ∈ Finset.range lenOut,
          count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) * (2 ^ 21) ^ r) %
          (2 ^ 21) ^ lenOut)
    (uOut : ℕ → ℕ)
    (hu_tc : ∀ r < lenOut, totalCount q M k (k * off + r) ≤ uOut r)
    (hsum : (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ r ∈ Finset.range lenOut,
        lane 21 r (vOut.getD i 0)) = ∑ r ∈ Finset.range lenOut, uOut r) :
    (∀ i < 2 * dims.prod * h, ∀ r < lenOut,
      count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) < 2 ^ 21) ∧
    (∀ i < 2 * dims.prod * h,
      vOut.getD i 0 = word (2 ^ 21) lenOut
        (fun r => count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r))) := by
  have hbij := unitElem_bij q dims hv h hh genVals hchk
  have h2_21 : 2 ≤ (2 ^ 21 : ℕ) := by decide
  have hd_le : ∀ i < 2 * dims.prod * h,
      (∑ r ∈ Finset.range lenOut, lane 21 r (vOut.getD i 0)) ≤
        ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) := by
    intro i hi
    have hds := (digit_sum_carry_le (2 ^ 21) h2_21 lenOut 0
      (fun r => count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r))).1
    simp only [zero_add] at hds
    rw [← hraw i hi] at hds
    refine le_trans ?_ hds
    apply le_of_eq
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  have hsum_c : (∑ i ∈ Finset.range (2 * dims.prod * h),
        ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r)) =
      ∑ r ∈ Finset.range lenOut, totalCount q M k (k * off + r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold totalCount
    refine Finset.sum_nbij' (unitElem q dims h genVals)
      (fun a => if ha : a ∈ unitsFinset q then Classical.choose (hbij.2.2 a ha) else 0)
      (fun i hi => hbij.1 i (Finset.mem_range.mp hi))
      (fun a ha => Finset.mem_range.mpr (by rw [dite_eq_left ha]; exact (Classical.choose_spec (hbij.2.2 a ha)).1))
      (fun i hi => by
        have hi' := Finset.mem_range.mp hi
        have ha := hbij.1 i hi'
        rw [dite_eq_left ha]
        exact hbij.2.1 _ (Classical.choose_spec (hbij.2.2 _ ha)).1 _ hi' (Classical.choose_spec (hbij.2.2 _ ha)).2)
      (fun a ha => by rw [dite_eq_left ha]; exact (Classical.choose_spec (hbij.2.2 a ha)).2)
      (fun _ _ => rfl)
  have htot_le : (∑ r ∈ Finset.range lenOut, totalCount q M k (k * off + r)) ≤
      ∑ r ∈ Finset.range lenOut, uOut r :=
    Finset.sum_le_sum fun r hr => hu_tc r (Finset.mem_range.mp hr)
  have hd_eq : ∀ i ∈ Finset.range (2 * dims.prod * h),
      (∑ r ∈ Finset.range lenOut, lane 21 r (vOut.getD i 0)) =
        ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) := by
    have hsum_eq : (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ r ∈ Finset.range lenOut, lane 21 r (vOut.getD i 0)) =
        ∑ i ∈ Finset.range (2 * dims.prod * h),
          ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) := by
      have h1 : (∑ i ∈ Finset.range (2 * dims.prod * h), ∑ r ∈ Finset.range lenOut, lane 21 r (vOut.getD i 0)) ≤
          ∑ i ∈ Finset.range (2 * dims.prod * h),
            ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) :=
        Finset.sum_le_sum fun i hi => hd_le i (Finset.mem_range.mp hi)
      omega
    exact (Finset.sum_eq_sum_iff_of_le (fun i hi => hd_le i (Finset.mem_range.mp hi))).mp hsum_eq
  have hlt_all : ∀ i < 2 * dims.prod * h, ∀ r < lenOut,
      count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) < 2 ^ 21 := by
    intro i hi
    have hds := (digit_sum_carry_le (2 ^ 21) h2_21 lenOut 0
      (fun r => count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r))).2
    simp only [zero_add] at hds
    rw [← hraw i hi] at hds
    have hEq_i : (∑ r ∈ Finset.range lenOut, ((vOut.getD i 0 / (2 ^ 21) ^ r) % 2 ^ 21)) =
        ∑ r ∈ Finset.range lenOut, count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) := by
      rw [← hd_eq i (Finset.mem_range.mpr hi)]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [lane, Nat.shiftRight_eq_div_pow, pow_mul]
    exact hds hEq_i
  refine ⟨hlt_all, fun i hi => ?_⟩
  rw [hraw i hi]
  have hw_eq : (∑ r ∈ Finset.range lenOut,
      count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r) * (2 ^ 21) ^ r) =
      word (2 ^ 21) lenOut (fun r => count q wheel B0 (logBin M) k (unitElem q dims h genVals i) (k * off + r)) := rfl
  rw [hw_eq]
  exact Nat.mod_eq_of_lt (word_bound (2 ^ 21) lenOut _ (by positivity) (hlt_all i hi))

end Bmor10797aEngine
end
