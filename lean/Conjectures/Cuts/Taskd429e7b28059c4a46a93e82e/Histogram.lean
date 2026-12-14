import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.SieveDefs
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, K02, K08 and K09 (Apache-2.0). -/
noncomputable section

namespace PrimeAP

open CutSound CutSound.Word CutSound.SwarWord

namespace Hist
open CutSound.Hist hiding compactStage batchR

def compactStage (q s h hu cmin j0 cap : ℕ) : Bool × ℕ :=
  let n := 1 <<< h
  let A := 2 * q
  let e := HEdge.edgesX s h j0
  let E := Swar.laneMin C n (e.2 &&& lowMask (C * n)) cap
  let En := Swar.laneMin C n (e.2 >>> C) cap
  let beta := Swar.barrett C n E A
  let betan := Swar.barrett C n En A
  let lo := E - A * beta
  let lam := (lo >>> 1) &&& mask C n 8
  let c0 := betan - beta
  let last := lowMask C <<< (C * (n - 1))
  let c := c0 - (c0 &&& last) + (cmin <<< (C * (n - 1)))
  let dd := c + ones C n * 64 - ones C n * cmin
  let okD := (dd &&& (ones C n * 192)) == ones C n * 64
  let d := dd - ones C n * 64
  let okC := (c + ones C n * ((1 <<< 32) - (1 <<< hu) - 1)) &&& (ones C n <<< 32) == 0
  let pp := phasePrimes q
  let addr := tauAddr n A beta pp 0 + (d <<< 832)
  let op1 := ones C n * (fieldStarts pp.length + (1 <<< 832))
  let oh1 := Swar.reach 64 op1 addr 6 op1
  let op2 := ones C n <<< 896
  let oh2 := Swar.reach 128 op2 (lam <<< 896) 7 op2
  let cwd := oh1 + oh2 - ones C n * ((1 <<< 832) + (1 <<< 896))
  (e.1 && okD && okC, Swar.perm (h + 10) (tswaps h) cwd)
def batchR (q rb s h hu cmin j0 cap : ℕ) : Bool × ℕ :=
  let n := 1 <<< h
  let cs := compactStage q s h hu cmin j0 cap
  strict cs.2 fun tr =>
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  strict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (832 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (896 * n)) &&& lowMask (q * n)
  strict (X &&& valid) fun Lw =>
  strict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : ℕ) => Fold.rotr qn t (Fold.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : ℕ) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : ℕ) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  let Y := cnt 0 + (cnt 1 <<< (rb * n)) + (cnt 2 <<< (2 * rb * n)) + (cnt 3 <<< (3 * rb * n)) +
    (cnt 4 <<< (4 * rb * n)) + (cnt 5 <<< (5 * rb * n)) + (cnt 6 <<< (6 * rb * n)) + (cnt 7 <<< (7 * rb * n))
  (cs.1, Y)

theorem pre_base {q rb hu cmin cap : ℕ} (h : PrimeAP.Hist3.pre q rb hu cmin cap = true) :
    CutSound.Hist.pre q rb hu cmin 0 = true := by
  simp only [PrimeAP.Hist3.pre, Bool.and_eq_true] at h
  simp only [CutSound.Hist.pre, Nat.zero_div, Nat.zero_mul, Nat.zero_add, Bool.and_eq_true]
  exact ⟨h.1, by decide⟩

end Hist

namespace HistSegRec
open CutSound.HistSegRec hiding compactStage_link batchR_link

theorem compactStage_link (q s h hu cmin j0 cap : ℕ) :
    PrimeAP.Hist2.compactStage q s h hu cmin j0 cap = PrimeAP.Hist.compactStage q s h hu cmin j0 cap := by
  simp only [PrimeAP.Hist2.compactStage, PrimeAP.Hist.compactStage, edgesX_link, laneMin_link, barrett_link, lowMask_link,
    ones_link, mask_link, C_link, phasePrimes_link, tauAddr_link, fieldStarts_link, reach_link, perm_link,
    tswaps_link]
theorem batchR_link (q rb s h hu cmin j0 cap : ℕ) :
    PrimeAP.Hist3.batchR q rb s h hu cmin j0 cap = PrimeAP.Hist.batchR q rb s h hu cmin j0 cap := by
  simp only [PrimeAP.Hist3.batchR, PrimeAP.Hist.batchR, compactStage_link, natStrict_link, strikeAligned_link,
    strikePhase_link, alignedPrimes_link, phasePrimes_link, lowMask_link, bitLen_link, spreadRows_link, ones_link,
    rotr_link, foldTo_link]

end HistSegRec

namespace HistField
open CutSound.Hist
open CutSound.HistField hiding field_hot field_hot2 op1_eq addr_eq oh1_eq oh2_eq cwdL cwd_lane cwd_eq compact_cwd cwd_bit cwdL_tau cwdL_d cwdL_lam cwdL_lt

theorem field_hot (L k t d : ℕ) (ht : k < L → t < 64) (hd : d < 64) :
    (if (if k < L then (1:ℕ) else if k = 13 then 1 else 0) = 1 then
        2^(Nat.mod (if k < L then t else if k = 13 then d else 0) (2^6))
      else (if k < L then (1:ℕ) else if k = 13 then 1 else 0)) =
      (if k < L then (2:ℕ)^t else if k = 13 then 2^d else 0) := by
  have h64 : (64:ℕ) ≤ 2^6 := by norm_num
  by_cases h1 : k < L
  · have a1 : (if k < L then (1:ℕ) else if k = 13 then 1 else 0) = 1 := ite_eq_left h1
    have a2 : (if k < L then t else if k = 13 then d else 0) = t := ite_eq_left h1
    have a3 : (if k < L then (2:ℕ)^t else if k = 13 then 2^d else 0) = 2^t := ite_eq_left h1
    rw [a1, a2, a3, ite_eq_left (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le (ht h1) h64)]
  · by_cases h2 : k = 13
    · have a1 : (if k < L then (1:ℕ) else if k = 13 then 1 else 0) = 1 := by rw [ite_eq_right h1, ite_eq_left h2]
      have a2 : (if k < L then t else if k = 13 then d else 0) = d := by rw [ite_eq_right h1, ite_eq_left h2]
      have a3 : (if k < L then (2:ℕ)^t else if k = 13 then 2^d else 0) = 2^d := by
        rw [ite_eq_right h1, ite_eq_left h2]
      rw [a1, a2, a3, ite_eq_left (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le hd h64)]
    · have a1 : (if k < L then (1:ℕ) else if k = 13 then 1 else 0) = 0 := by rw [ite_eq_right h1, ite_eq_right h2]
      have a3 : (if k < L then (2:ℕ)^t else if k = 13 then 2^d else 0) = 0 := by
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [a1, a3, ite_eq_right (by decide : ¬ ((0:ℕ) = 1))]
theorem field_hot2 (k l : ℕ) (hl : l < 128) :
    (if (if k = 7 then (1:ℕ) else 0) = 1 then 2^(Nat.mod (if k = 7 then l else 0) (2^7))
      else (if k = 7 then (1:ℕ) else 0)) = (if k = 7 then (2:ℕ)^l else 0) := by
  by_cases h : k = 7
  · have a1 : (if k = 7 then (1:ℕ) else 0) = 1 := ite_eq_left h
    have a2 : (if k = 7 then l else 0) = l := ite_eq_left h
    have a3 : (if k = 7 then (2:ℕ)^l else 0) = 2^l := ite_eq_left h
    rw [a1, a2, a3, ite_eq_left (rfl : (1:ℕ) = 1), nmod_of_lt (lt_of_lt_of_le hl (by norm_num))]
  · have a1 : (if k = 7 then (1:ℕ) else 0) = 0 := ite_eq_right h
    have a3 : (if k = 7 then (2:ℕ)^l else 0) = 0 := ite_eq_right h
    rw [a1, a3, ite_eq_right (by decide : ¬ ((0:ℕ) = 1))]
private theorem one_shift (n : ℕ) : (1 : ℕ) <<< n = 2^n := Nat.one_shiftLeft n

private theorem mul_shift (x n : ℕ) : x <<< n = x * 2^n := Nat.shiftLeft_eq x n

theorem op1_eq (n L : ℕ) (hL : L ≤ 13) :
    ones C n * (fieldStarts L + (1 <<< 832)) =
      packed (64*16) n (fun _ => packed 64 16 (fun k => if k < L then 1 else if k = 13 then 1 else 0)) := by
  have h : fieldStarts L + (1 <<< 832) =
      packed 64 16 (fun k => if k < L then 1 else if k = 13 then 1 else 0) := by
    have e := two_part 64 L 16 13 1 (fun _ => 1) hL (by norm_num)
    rw [one_mul, show 64*13 = 832 by decide] at e
    rw [fieldStarts_eq, one_shift]
    exact e
  show ones (64*16) n * (fieldStarts L + (1 <<< 832)) = _
  rw [h, constant_eq (64*16) n _ (by norm_num)]
/- Here the word lanes are 1024 bits, and the quotient occupies 40 bits.
For a phase numerator below 2^38 and a divisor at most 64, the exact
division criterion of Swar.magic_div has ample room. -/
theorem barrett_phase_eq {C n d : ℕ} (hC : 104 ≤ C) (hd : 0 < d) (hd64 : d ≤ 64) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^38) : Swar.barrett C n (packed C n f) d = packed C n (fun i => f i / d) := by
  have wp : 0 < C := by omega
  have hq := nmod_add_div (2^64) d
  have hql := nmod_lt (2^64) hd
  have hm1 : 2^64 ≤ d * (2^64 / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hm2 : d * (2^64 / d + 1) ≤ 2^64 + d := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hmle : 2^64 / d + 1 ≤ 2^64 + 1 := by
    have := Nat.div_le_self (2^64) d
    omega
  have fit : Fits C n (fun i => f i * (2^64 / d + 1)) := by
    intro i hi
    show f i * (2^64 / d + 1) < 2^C
    have h1 : f i * (2^64 / d + 1) ≤ f i * (2^64 + 1) := Nat.mul_le_mul_left _ hmle
    have h2 : f i * (2^64 + 1) < 2^38 * (2^64 + 1) :=
      Nat.mul_lt_mul_of_pos_right (hf i hi) (by omega)
    have h3 : (2:ℕ)^38 * (2^64 + 1) < 2^104 := by norm_num
    have h4 : (2:ℕ)^104 ≤ 2^C := Nat.pow_le_pow_right (by decide) hC
    omega
  unfold Swar.barrett
  rw [Nat.one_shiftLeft, pack_scale]
  change slice C n 64 40 _ = _
  rw [slice_eq wp 64 40 _ fit (by omega)]
  apply pack_congr
  intro i hi
  have hsmall : f i * d < 2^64 := by
    have h1 : f i * d ≤ f i * 64 := Nat.mul_le_mul_left _ hd64
    have h2 := hf i hi
    omega
  have hdiv := Swar.magic_div (x := f i) hd (Nat.two_pow_pos 64) hm1 hm2 hsmall
  have hlt : f i / d < 2^40 := by
    have := Nat.div_le_self (f i) d
    have h40 : (2:ℕ)^38 < 2^40 := by norm_num
    have := hf i hi
    omega
  rw [Nat.shiftRight_eq_div_pow, hdiv, nmod_of_lt hlt]

theorem tauAddr_phase_eq {n A : ℕ} (β : ℕ → ℕ) : ∀ (ps : List ℕ) (j : ℕ),
    (∀ p ∈ ps, 0 < p ∧ p ≤ 64) → (∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^38) →
    tauAddr n A (packed C n β) ps j = packed C n (fun i => tauW A (β i) ps j)
  | [], j, _, _ => by
    show 0 = packed C n (fun _ => 0)
    rw [zero_word]
  | p :: ps, j, hp, hb => by
    have ih := tauAddr_phase_eq β ps (j+1) (fun r hr => hp r (List.mem_cons_of_mem _ hr))
      (fun i hi r hr => hb i hi r (List.mem_cons_of_mem _ hr))
    obtain ⟨p0, p64⟩ := hp p List.mem_cons_self
    have Cp : 0 < C := by decide
    have C104 : 104 ≤ C := by decide
    have e : tauAddr n A (packed C n β) (p :: ps) j =
        ((packed C n β * Swar.kap p A + ones C n * Swar.dlt p -
          p * Swar.barrett C n (packed C n β * Swar.kap p A + ones C n * Swar.dlt p) p) <<< (64 * j)) +
          tauAddr n A (packed C n β) ps (j + 1) := rfl
    have ht : packed C n β * Swar.kap p A + ones C n * Swar.dlt p =
        packed C n (fun i => β i * Swar.kap p A + Swar.dlt p) := by
      rw [pack_scale, constant_eq C n _ Cp, pack_add]
    rw [e, ih, ht, barrett_phase_eq C104 p0 p64 (fun i => β i * Swar.kap p A + Swar.dlt p)
        (fun i hi => hb i hi p List.mem_cons_self),
      scale_pack, pack_sub C n (fun i => β i * Swar.kap p A + Swar.dlt p)
        (fun i => p * ((β i * Swar.kap p A + Swar.dlt p) / p))
        (fun i _ => Nat.mul_div_le (β i * Swar.kap p A + Swar.dlt p) p),
      Nat.shiftLeft_eq, pack_scale, pack_add]
    apply pack_congr
    intro i _
    have h1 := nmod_add_div (β i * Swar.kap p A + Swar.dlt p) p
    show (β i * Swar.kap p A + Swar.dlt p - p * ((β i * Swar.kap p A + Swar.dlt p) / p)) * 2^(64 * j) +
        tauW A (β i) ps (j + 1) = tauV A (β i) p * 2^(64 * j) + tauW A (β i) ps (j + 1)
    rw [tauV, show β i * Swar.kap p A + Swar.dlt p - p * ((β i * Swar.kap p A + Swar.dlt p) / p) =
      Nat.mod (β i * Swar.kap p A + Swar.dlt p) p by omega]

theorem addr_eq {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 13) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 64)
    (β dl : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^38) :
    tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 832) =
      packed (64*16) n (fun i => packed 64 16 (fun k =>
        if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 13 then dl i else 0)) := by
  rw [tauAddr_phase_eq β ps 0 hp hb, mul_shift, pack_scale, pack_add]
  rw [show C = 64*16 by decide]
  refine pack_congr _ _ (fun i _ => ?_)
  show tauW A (β i) ps 0 + dl i * 2^832 = _
  rw [tauW_eq, Nat.mul_zero, pow_zero, Nat.one_mul, show 832 = 64*13 by decide]
  exact two_part 64 ps.length 16 13 (dl i) _ hL (by norm_num)
theorem oh1_eq {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 13) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 64)
    (β dl : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^38)
    (hd : ∀ i < n, dl i < 64) :
    Swar.reach 64 (ones C n * (fieldStarts ps.length + (1 <<< 832)))
        (tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 832)) 6
        (ones C n * (fieldStarts ps.length + (1 <<< 832))) =
      packed C n (fun i => packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0))) + 2^(832 + dl i)) := by
  have hτ : ∀ i, ∀ k < ps.length, tauV A (β i) (ps.getD k 0) < 64 := fun i k hk =>
    lt_of_lt_of_le (nmod_lt _ (hp _ (getD_mem ps k hk)).1) (hp _ (getD_mem ps k hk)).2
  have ho : ∀ k < 16, (if k < ps.length then (1:ℕ) else if k = 13 then 1 else 0) ≤ 1 := fun k _ => by
    split_ifs <;> omega
  have ha : ∀ i < n, ∀ k < 16,
      (if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 13 then dl i else 0) < 2^64 :=
    fun i hi k _ => by
      split_ifs with h1 h2
      · exact lt_of_lt_of_le (hτ i k h1) (by norm_num)
      · exact lt_of_lt_of_le (hd i hi) (by norm_num)
      · exact Nat.two_pow_pos 64
  have e832 : (2:ℕ)^832 = 2^(64*13) :=
    congrArg (fun k : ℕ => (2:ℕ)^k) (by decide : 832 = 64*13)
  have lane : ∀ i < n, packed 64 16 (fun k =>
      if (if k < ps.length then (1:ℕ) else if k = 13 then 1 else 0) = 1 then
        2^(Nat.mod (if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 13 then dl i else 0) (2^6))
      else (if k < ps.length then (1:ℕ) else if k = 13 then 1 else 0)) =
      packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0))) + 2^(832 + dl i) := by
    intro i hi
    rw [pow_add (2:ℕ) 832 (dl i), e832, Nat.mul_comm (2^(64*13)) (2^(dl i)),
      two_part 64 ps.length 16 13 (2^(dl i)) (fun k => 2^(tauV A (β i) (ps.getD k 0))) hL (by norm_num)]
    exact pack_congr _ _ (fun k _ => field_hot ps.length k _ (dl i) (fun hk => hτ i k hk) (hd i hi))
  rw [op1_eq n ps.length hL, addr_eq ps hL hp β dl hb,
    reach_blocks (p := 64) (b := 16) (n := n) (K := 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun k => if k < ps.length then 1 else if k = 13 then 1 else 0)
      (fun i k => if k < ps.length then tauV A (β i) (ps.getD k 0) else if k = 13 then dl i else 0) ho ha]
  rw [show C = 64*16 by decide]
  exact pack_congr _ _ lane
theorem oh2_eq {n : ℕ} (la : ℕ → ℕ) (hla : ∀ i < n, la i < 128) :
    Swar.reach 128 (ones C n <<< 896) (packed C n la <<< 896) 7 (ones C n <<< 896) =
      packed C n (fun i => 2^(896 + la i)) := by
  have e896 : (2:ℕ)^896 = 2^(128*7) :=
    congrArg (fun k : ℕ => (2:ℕ)^k) (by decide : 896 = 128*7)
  have h1 : ones C n <<< 896 =
      packed (128*8) n (fun _ => packed 128 8 (fun k => if k = 7 then 1 else 0)) := by
    show ones (128*8) n <<< 896 = _
    rw [mul_shift, constant_eq (128*8) n _ (by norm_num)]
    have he := single_one 128 8 7 (by norm_num)
    rw [show 128*7 = 896 by decide] at he
    exact congrArg (fun v => packed (128*8) n (fun _ => v)) he
  have h2 : packed C n la <<< 896 =
      packed (128*8) n (fun i => packed 128 8 (fun k => if k = 7 then la i else 0)) := by
    rw [mul_shift, pack_scale, e896, show C = 128*8 by decide]
    exact pack_congr _ _ (fun i _ => single_lane 128 8 7 (la i) (by norm_num))
  have ho : ∀ k < 8, (if k = 7 then (1:ℕ) else 0) ≤ 1 := fun k _ => by split_ifs <;> omega
  have ha : ∀ i < n, ∀ k < 8, (if k = 7 then la i else 0) < 2^128 := fun i hi k _ => by
    split_ifs
    · exact lt_of_lt_of_le (hla i hi) (by norm_num)
    · exact Nat.two_pow_pos 128
  have lane : ∀ i < n, packed 128 8 (fun k =>
      if (if k = 7 then (1:ℕ) else 0) = 1 then 2^(Nat.mod (if k = 7 then la i else 0) (2^7))
      else (if k = 7 then (1:ℕ) else 0)) = 2^(896 + la i) := by
    intro i hi
    rw [pow_add (2:ℕ) 896 (la i), e896, Nat.mul_comm (2^(128*7)) (2^(la i)),
      single_lane 128 8 7 (2^(la i)) (by norm_num)]
    exact pack_congr _ _ (fun k _ => field_hot2 k (la i) (hla i hi))
  rw [h1, h2, reach_blocks (p := 128) (b := 8) (n := n) (K := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun k => if k = 7 then 1 else 0) (fun i k => if k = 7 then la i else 0) ho ha]
  rw [show C = 128*8 by decide]
  exact pack_congr _ _ lane
def cwdL (T : ℕ → ℕ) (L d l : ℕ) : ℕ :=
  packed 64 L (fun k => 2^(T k)) + 2^832 * (2^d - 1 + 2^64 * (2^l - 1))
theorem cwd_lane (P d l : ℕ) :
    P + 2^(832 + d) + 2^(896 + l) - (2^832 + 2^896) = P + 2^832 * (2^d - 1 + 2^64 * (2^l - 1)) := by
  obtain ⟨X, hX⟩ : ∃ X, 2^d = X + 1 := ⟨2^d - 1, by have := Nat.two_pow_pos d; omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, 2^l = Y + 1 := ⟨2^l - 1, by have := Nat.two_pow_pos l; omega⟩
  have eX : 2^d - 1 = X := by omega
  have eY : 2^l - 1 = Y := by omega
  have e896 : (2:ℕ)^896 = 2^832 * 2^64 := by rw [show 896 = 832 + 64 by decide, pow_add]
  rw [pow_add (2:ℕ) 832 d, pow_add (2:ℕ) 896 l, eX, eY, hX, hY]
  apply Nat.sub_eq_of_eq_add
  rw [e896]
  generalize (2:ℕ)^832 = A
  ring
theorem cwd_eq {n : ℕ} (P dl la : ℕ → ℕ) :
    packed C n (fun i => P i + 2^(832 + dl i)) + packed C n (fun i => 2^(896 + la i)) -
        ones C n * ((1 <<< 832) + (1 <<< 896)) =
      packed C n (fun i => P i + 2^832 * (2^(dl i) - 1 + 2^64 * (2^(la i) - 1))) := by
  have Cp : 0 < C := by decide
  have hadd (x y z a b : ℕ) : 2^x + 2^y ≤ z + 2^(x+a) + 2^(y+b) := by
    apply Nat.add_le_add
    · apply le_trans _ (Nat.le_add_left _ _)
      apply Nat.pow_le_pow_right (by decide)
      omega
    · apply Nat.pow_le_pow_right (by decide)
      omega
  rw [pack_add, constant_eq C n _ Cp, one_shift, one_shift]
  have e := pack_sub C n (fun i => P i + 2^(832 + dl i) + 2^(896 + la i)) (fun _ => 2^832 + 2^896)
      (fun i _ => hadd 832 896 (P i) (dl i) (la i))
  rw [e]
  exact pack_congr _ _ (fun i _ => cwd_lane (P i) (dl i) (la i))
theorem compact_cwd {n A : ℕ} (ps : List ℕ) (hL : ps.length ≤ 13) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 64)
    (β dl la : ℕ → ℕ) (hb : ∀ i < n, ∀ p ∈ ps, β i * Swar.kap p A + Swar.dlt p < 2^38)
    (hd : ∀ i < n, dl i < 64) (hla : ∀ i < n, la i < 128) :
    Swar.reach 64 (ones C n * (fieldStarts ps.length + (1 <<< 832)))
        (tauAddr n A (packed C n β) ps 0 + (packed C n dl <<< 832)) 6
        (ones C n * (fieldStarts ps.length + (1 <<< 832))) +
      Swar.reach 128 (ones C n <<< 896) (packed C n la <<< 896) 7 (ones C n <<< 896) -
        ones C n * ((1 <<< 832) + (1 <<< 896)) =
      packed C n (fun i => cwdL (fun k => tauV A (β i) (ps.getD k 0)) ps.length (dl i) (la i)) := by
  rw [oh1_eq ps hL hp β dl hb hd, oh2_eq la hla]
  exact cwd_eq (fun i => packed 64 ps.length (fun k => 2^(tauV A (β i) (ps.getD k 0)))) dl la
theorem cwd_bit (T : ℕ → ℕ) (L d l : ℕ) (hL : L ≤ 13) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64) (b : ℕ) :
    (cwdL T L d l).testBit b =
      if b < 832 then (decide (b / 64 < L) && decide (T (b / 64) = Nat.mod b 64))
      else if b < 896 then decide (b - 832 < d) else decide (b - 896 < l) := by
  have hf : ∀ k < L, (fun k => 2^(T k)) k < 2^64 := fun k hk =>
    Nat.pow_lt_pow_right (by decide) (hT k hk)
  have hP : packed 64 L (fun k => 2^(T k)) < 2^832 :=
    by
      apply lt_of_lt_of_le (packed_lt 64 L _ hf)
      apply Nat.pow_le_pow_right (by decide)
      omega
  have hD : 2^d - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have := Nat.two_pow_pos d
    omega
  rw [cwdL, Nat.add_comm (packed 64 L _), Nat.testBit_two_pow_mul_add _ hP, Nat.add_comm (2^d - 1),
    Nat.testBit_two_pow_mul_add _ hD, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    tauBits T L hT]
  by_cases h1 : b < 832
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : b < 896
    · rw [ite_eq_left (show b - 832 < 64 by omega), ite_eq_left h2]
    · rw [ite_eq_right (show ¬ b - 832 < 64 by omega), ite_eq_right h2, show b - 832 - 64 = b - 896 by omega]
theorem cwdL_tau {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 13) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    {j t : ℕ} (hj : j < L) (ht : t < 64) : (cwdL T L d l).testBit (64*j + t) = decide (T j = t) := by
  have e1 : (64*j + t) / 64 = j := by omega
  have e2 : Nat.mod (64*j + t) 64 = t := by rw [Nat.add_comm, nmod_add_mul, nmod_of_lt ht]
  rw [cwd_bit T L d l hL hT hd, ite_eq_left (show 64*j + t < 832 by omega), e1, e2, decide_eq_true hj,
    Bool.true_and]
theorem cwdL_d {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 13) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    {r : ℕ} (hr : r < 64) : (cwdL T L d l).testBit (832 + r) = decide (r < d) := by
  rw [cwd_bit T L d l hL hT hd, ite_eq_right (show ¬ 832 + r < 832 by omega),
    ite_eq_left (show 832 + r < 896 by omega), show 832 + r - 832 = r by omega]
theorem cwdL_lam {T : ℕ → ℕ} {L : ℕ} (d l : ℕ) (hL : L ≤ 13) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    (r : ℕ) : (cwdL T L d l).testBit (896 + r) = decide (r < l) := by
  rw [cwd_bit T L d l hL hT hd, ite_eq_right (show ¬ 896 + r < 832 by omega),
    ite_eq_right (show ¬ 896 + r < 896 by omega), show 896 + r - 896 = r by omega]
theorem cwdL_lt (T : ℕ → ℕ) (L d l : ℕ) (hL : L ≤ 13) (hT : ∀ k < L, T k < 64) (hd : d ≤ 64)
    (hl : l ≤ 128) : cwdL T L d l < 2^C := by
  have hf : ∀ k < L, (fun k => 2^(T k)) k < 2^64 := fun k hk =>
    Nat.pow_lt_pow_right (by decide) (hT k hk)
  have hP : packed 64 L (fun k => 2^(T k)) < 2^832 :=
    by
      apply lt_of_lt_of_le (packed_lt 64 L _ hf)
      apply Nat.pow_le_pow_right (by decide)
      omega
  have hD : 2^d - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have := Nat.two_pow_pos d
    omega
  have hE : 2^l - 1 < 2^128 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hl
    have := Nat.two_pow_pos l
    omega
  have h1 := concat_lt hP (concat_lt hD hE)
  apply lt_of_lt_of_le h1
  apply Nat.pow_le_pow_right (by decide)
  decide

end HistField

end PrimeAP
end
end

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, K09 (Apache-2.0). -/
noncomputable section

namespace PrimeAP

open CutSound CutSound.Word CutSound.SwarWord CutSound.Hist

namespace HistData
open CutSound.HistData hiding dataY batchR_fst batchR_snd hiRows_eq valid_bit invLo_bit

def dataY (q rb h hu cmin tr : ℕ) : ℕ :=
  let n := 1 <<< h
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  strict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (832 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (896 * n)) &&& lowMask (q * n)
  strict (X &&& valid) fun Lw =>
  strict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : ℕ) => Fold.rotr qn t (Fold.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : ℕ) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : ℕ) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  cnt 0 + (cnt 1 <<< (rb * n)) + (cnt 2 <<< (2 * rb * n)) + (cnt 3 <<< (3 * rb * n)) +
    (cnt 4 <<< (4 * rb * n)) + (cnt 5 <<< (5 * rb * n)) + (cnt 6 <<< (6 * rb * n)) + (cnt 7 <<< (7 * rb * n))
theorem batchR_fst (q rb s h hu cmin j0 cap : ℕ) :
    (PrimeAP.Hist.batchR q rb s h hu cmin j0 cap).1 = (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 := by
  simp only [PrimeAP.Hist.batchR, strict_eq]
theorem batchR_snd (q rb s h hu cmin j0 cap : ℕ) :
    (PrimeAP.Hist.batchR q rb s h hu cmin j0 cap).2 = dataY q rb h hu cmin (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2 := by
  simp only [PrimeAP.Hist.batchR, dataY, strict_eq]
theorem hiRows_eq {n lv tr : ℕ} (d : ℕ → ℕ) (np : 0 < n) (hlv : 2^lv ≤ 64)
    (hT2 : ∀ r < 64, ∀ x < n, tr.testBit ((832 + r) * n + x) = decide (r < d (sig n x))) :
    (tr >>> (832 * n)) &&& lowMask (2^lv * n) = packed n (2^lv) (thermo n d) := by
  apply word_eq_of_testBit np _ (fun r _ => bw_lt n _)
  · intro r hr j hj
    have hlt : n * r + j < 2^lv * n := by
      rw [Nat.mul_comm n r]
      exact row_lt hr hj
    rw [field_bit _ _ _ _ hlt, show 832 * n + (n * r + j) = (832 + r) * n + j by ring,
      hT2 r (by omega) j hj]
    show decide (r < d (sig n j)) = (bw n (fun x => decide (r < d (sig n x)))).testBit j
    rw [bw_bit, decide_eq_true hj, Bool.true_and]
  · intro t ht
    have hc := Nat.mul_comm n (2^lv)
    rw [Nat.testBit_and, SwarSieve.lowMask_bit, decide_eq_false (show ¬ t < 2^lv * n by omega), Bool.and_false]
theorem valid_bit {n q U cmin lv tr : ℕ} (d : ℕ → ℕ) (np : 0 < n) (hq : 0 < q) (hlv : 2^lv ≤ 64)
    (hT2 : ∀ r < 64, ∀ x < n, tr.testBit ((832 + r) * n + x) = decide (r < d (sig n x)))
    (hd : ∀ x < n, d (sig n x) ≤ 2^lv) {u x : ℕ} (hu : u < U) (hx : x < n) :
    ((lowMask (q * cmin * n) |||
        ((Swar.spreadRows n (q * n) lv lv ((tr >>> (832 * n)) &&& lowMask ((1 <<< lv) * n)) * ones n q) <<<
          (q * cmin * n))) &&& lowMask (U * n)).testBit (u * n + x) =
      decide (u < q * cmin + q * d (sig n x)) := by
  have hle : n ≤ q * n := Nat.le_mul_of_pos_left n hq
  have hfit : Fits n (2^lv) (thermo n d) := fun r _ => bw_lt n _
  have hrep := replicate_rows n q (2^lv) np hq (thermo n d)
  rw [Nat.mul_comm n q] at hrep
  rw [Nat.one_shiftLeft, hiRows_eq d np hlv hT2, Swar.spreadRows_eq np hle lv (thermo n d) hfit, hrep,
    Nat.testBit_and, Nat.testBit_or, SwarSieve.lowMask_bit, SwarSieve.lowMask_bit, decide_eq_true (row_lt hu hx),
    Bool.and_true, Nat.testBit_shiftLeft]
  have hW : ∀ u' < 2^lv * q, (packed n (2^lv * q) (fun v => thermo n d (v / q))).testBit (u' * n + x) =
      decide (u' / q < d (sig n x)) := fun u' hu' => by
    have hf : ∀ v < 2^lv * q, (fun v => thermo n d (v / q)) v < 2^n := fun v _ => bw_lt n _
    rw [Nat.mul_comm u' n, word_testBit _ hf hu' hx, thermo, bw_bit, decide_eq_true hx, Bool.true_and]
  by_cases h1 : u < q * cmin
  · have a1 : u * n + x < q * cmin * n := row_lt h1 hx
    rw [decide_eq_true a1, Bool.true_or, decide_eq_true (show u < q * cmin + q * d (sig n x) by omega)]
  · have a1 : ¬ u * n + x < q * cmin * n := fun h => by
      have := row_ge (n := n) (x := x) (Nat.le_of_not_lt h1)
      omega
    have e1 : u * n + x - q * cmin * n = (u - q * cmin) * n + x := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right n (Nat.le_of_not_lt h1)
      omega
    rw [decide_eq_false a1, Bool.false_or, decide_eq_true (show u * n + x ≥ q * cmin * n by omega), Bool.true_and, e1]
    have hdx := hd x hx
    have hqd : q * d (sig n x) ≤ q * 2^lv := Nat.mul_le_mul_left q hdx
    have hdiv : (u - q * cmin) / q < d (sig n x) ↔ u - q * cmin < d (sig n x) * q := Nat.div_lt_iff_lt_mul hq
    by_cases h2 : u - q * cmin < 2^lv * q
    · rw [hW _ h2]
      apply decide_eq_decide.mpr
      rw [hdiv, Nat.mul_comm (d (sig n x)) q]
      omega
    · have hz : (packed n (2^lv * q) (fun v => thermo n d (v / q))).testBit ((u - q * cmin) * n + x) = false :=
        high_bit _ (fun v _ => bw_lt n _) (by rw [Nat.mul_comm n]; exact row_ge (Nat.le_of_not_lt h2))
      rw [hz, decide_eq_false]
      rw [Nat.mul_comm (2^lv) q] at h2
      omega
theorem invLo_bit {n q tr : ℕ} (lam : ℕ → ℕ)
    (hT3 : ∀ r < q, ∀ x < n, tr.testBit ((896 + r) * n + x) = decide (r < lam (sig n x)))
    {u x : ℕ} (hx : x < n) :
    ((tr >>> (896 * n)) &&& lowMask (q * n)).testBit (u * n + x) = decide (u < q ∧ u < lam (sig n x)) := by
  by_cases hu : u < q
  · rw [field_bit _ _ _ _ (row_lt hu hx), show 896 * n + (u * n + x) = (896 + u) * n + x by ring, hT3 u hu x hx]
    exact decide_eq_decide.mpr ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have hge : ¬ u * n + x < q * n := fun h => by
      have := row_ge (n := n) (x := x) (Nat.le_of_not_lt hu)
      omega
    rw [Nat.testBit_and, SwarSieve.lowMask_bit, decide_eq_false hge, Bool.and_false]
    exact (decide_eq_false (fun h => hu h.1)).symm

end HistData

namespace HistCompact
open CutSound.HistCompact hiding cwdW cs_eq clW cwdW_eq compact_sem' compact_sem

def cwdW (q s h cmin j0 cap : ℕ) : ℕ :=
  Swar.reach 64 (ones C (1 <<< h) * (fieldStarts (phasePrimes q).length + (1 <<< 832)))
      (tauAddr (1 <<< h) (2 * q) (betaW q s h j0 cap) (phasePrimes q) 0 + (dW q s h cmin j0 cap <<< 832)) 6
      (ones C (1 <<< h) * (fieldStarts (phasePrimes q).length + (1 <<< 832))) +
    Swar.reach 128 (ones C (1 <<< h) <<< 896) (lamW q s h j0 cap <<< 896) 7 (ones C (1 <<< h) <<< 896) -
    ones C (1 <<< h) * ((1 <<< 832) + (1 <<< 896))
theorem cs_eq (q s h hu cmin j0 cap : ℕ) : PrimeAP.Hist.compactStage q s h hu cmin j0 cap =
    ((HEdge.edgesX s h j0).1 && okDW q s h cmin j0 cap && okCW q s h hu cmin j0 cap,
      Swar.perm (h + 10) (tswaps h) (cwdW q s h cmin j0 cap)) := rfl
noncomputable def clW (R q h cmin j0 cap i : ℕ) : ℕ :=
  PrimeAP.HistField.cwdL (fun k => HistField.tauV (2 * q) (bf R q j0 cap i) ((phasePrimes q).getD k 0))
    (phasePrimes q).length (cf R q h cmin j0 cap i - cmin) (laf R q j0 cap i)
theorem cwdW_eq {R s h j0 cap q cmin : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (he : (HEdge.edgesX s h j0).1 = true)
    (hcap : cap < 2^32) (hq0 : 0 < q) (hq64 : q ≤ 128) (hc64 : cmin ≤ 64)
    (hqL : (phasePrimes q).length ≤ 13)
    (hD : ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i ∧ cf R q h cmin j0 cap i < cmin + 64) :
    cwdW q s h cmin j0 cap = packed C (2^h) (clW R q h cmin j0 cap) := by
  have hcm : ∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i := fun i hi => (hD i hi).1
  have hpp : ∀ p ∈ phasePrimes q, 0 < p ∧ p ≤ 64 := fun p hp => by
    have := phase_small hp
    omega
  have hbk : ∀ i < 2^h, ∀ p ∈ phasePrimes q,
      bf R q j0 cap i * Swar.kap p (2 * q) + Swar.dlt p < 2^38 := by
    intro i _ p hp
    obtain ⟨hp0, hp41⟩ := phase_small hp
    have hk : Swar.kap p (2 * q) < p := nmod_lt _ hp0
    have hd : Swar.dlt p < p := nmod_lt _ hp0
    have hbi := (bf_le R q j0 cap i).trans (Nat.div_le_self cap (2 * q))
    have hm : bf R q j0 cap i * Swar.kap p (2 * q) ≤ cap * 40 := Nat.mul_le_mul hbi (by omega)
    omega
  have hdl : ∀ i < 2^h, (fun i => cf R q h cmin j0 cap i - cmin) i < 64 := fun i hi => by
    have := hD i hi
    show cf R q h cmin j0 cap i - cmin < 64
    omega
  have hla : ∀ i < 2^h, laf R q j0 cap i < 128 := fun i _ => by
    have := nmod_lt (Ef R j0 cap i) (show 0 < 2 * q by omega)
    show Nat.mod (Ef R j0 cap i) (2 * q) / 2 < 128
    omega
  rw [cwdW, betaW_eq hs hj hb he hcap hq0 hq64, dW_eq hs hj hb he hcap hq0 hq64 hc64 hcm,
    lamW_eq hs hj hb he hcap hq0 hq64, Nat.one_shiftLeft h]
  exact PrimeAP.HistField.compact_cwd (phasePrimes q) hqL hpp (bf R q j0 cap) (fun i => cf R q h cmin j0 cap i - cmin)
    (laf R q j0 cap) hbk hdl hla
theorem compact_sem' {R s h hu cmin j0 cap q rb : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq3 : 3 ≤ q) (hqL : (phasePrimes q).length ≤ 13) (hq64 : q ≤ 128) (hcap : cap < 2^32)
    (hpre : PrimeAP.Hist3.pre q rb hu cmin cap = true) (hok : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true) :
    (∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < 2^h,
      (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2.testBit ((64 * k + t) * 2^h + x) =
        decide (HistField.tauV (2 * q) (bf R q j0 cap (HistData.sig (2^h) x)) ((phasePrimes q).getD k 0) = t)) ∧
    (∀ r < 64, ∀ x < 2^h, (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2.testBit ((832 + r) * 2^h + x) =
        decide (r < cf R q h cmin j0 cap (HistData.sig (2^h) x) - cmin)) ∧
    (∀ r < q, ∀ x < 2^h, (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2.testBit ((896 + r) * 2^h + x) =
        decide (r < laf R q j0 cap (HistData.sig (2^h) x))) ∧
    (∀ i < 2^h, cmin ≤ cf R q h cmin j0 cap i ∧ cf R q h cmin j0 cap i < cmin + 64 ∧
        cf R q h cmin j0 cap i ≤ 2^hu) := by
  obtain ⟨hu7, hc64, _, _⟩ := pre_facts (PrimeAP.Hist.pre_base hpre)
  have hq0 : 0 < q := by omega
  have hok' : ((HEdge.edgesX s h j0).1 && okDW q s h cmin j0 cap && okCW q s h hu cmin j0 cap) = true := by
    rw [cs_eq] at hok
    exact hok
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨he, hD⟩, hC⟩ := hok'
  have hcle := okC_facts hs hj hb he hcap hq0 hq64 hc64 (by omega) hC
  have h7 : (2:ℕ)^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
  have h128 : (2:ℕ)^7 = 128 := by norm_num
  have hsmall : ∀ i < 2^h, cf R q h cmin j0 cap i + 64 - cmin < 256 := fun i hi => by
    have := hcle i hi
    omega
  have hDf := okD_facts hs hj hb he hcap hq0 hq64 hc64 hsmall hD
  have hcw := cwdW_eq hs hj hb he hcap hq0 hq64 hc64 hqL hDf
  have hdle : ∀ i < 2^h, cf R q h cmin j0 cap i - cmin ≤ 64 := fun i hi => by
    have := hDf i hi
    omega
  have hlam : ∀ i, laf R q j0 cap i ≤ 128 := fun i => by
    have := nmod_lt (Ef R j0 cap i) (show 0 < 2 * q by omega)
    show Nat.mod (Ef R j0 cap i) (2 * q) / 2 ≤ 128
    omega
  have hT : ∀ i, ∀ k < (phasePrimes q).length,
      HistField.tauV (2 * q) (bf R q j0 cap i) ((phasePrimes q).getD k 0) < 64 := fun i k hk =>
    tau_lt q (bf R q j0 cap i) hk
  have hfit : Fits C (2^h) (clW R q h cmin j0 cap) := fun i hi =>
    PrimeAP.HistField.cwdL_lt _ _ _ _ hqL (hT i) (hdle i hi) (hlam i)
  have htr : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2 =
      Swar.perm (h + 10) (tswaps h) (packed C (2^h) (clW R q h cmin j0 cap)) := by
    rw [cs_eq, hcw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk t ht x hx
    have hr : 64 * k + t < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (PrimeAP.HistField.cwdL_tau _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) hk ht)
  · intro r hr64 x hx
    have hr : 832 + r < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (PrimeAP.HistField.cwdL_d _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) hr64)
  · intro r hrq x hx
    have hr : 896 + r < 1024 := by omega
    rw [htr]
    exact (tr_sig h3 h17 _ hfit hr hx).trans
      (PrimeAP.HistField.cwdL_lam _ _ hqL (hT _) (hdle _ (sig_lt h3 hx)) r)
  · intro i hi
    exact ⟨(hDf i hi).1, (hDf i hi).2, hcle i hi⟩
theorem compact_sem {R s h hu cmin j0 cap q rb : ℕ} (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (_hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (phasePrimes q).length ≤ 13) (hq64 : q ≤ 128)
    (hcap : cap < 2^32) (hpre : PrimeAP.Hist3.pre q rb hu cmin cap = true)
    (hok : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true) :
    let n := 2^h
    let E := fun i => min (Edge.ideal R (j0 + i)) cap
    let β := fun i => E i / (2 * q)
    let c := fun i => if i < n - 1 then β (i + 1) - β i else cmin
    let lam := fun i => Nat.mod (E i) (2 * q) / 2
    let tr := (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).2
    (∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < n, tr.testBit ((64 * k + t) * n + x) =
        decide (HistField.tauV (2 * q) (β (HistData.sig n x)) ((phasePrimes q).getD k 0) = t)) ∧
    (∀ r < 64, ∀ x < n, tr.testBit ((832 + r) * n + x) = decide (r < c (HistData.sig n x) - cmin)) ∧
    (∀ r < q, ∀ x < n, tr.testBit ((896 + r) * n + x) = decide (r < lam (HistData.sig n x))) ∧
    (∀ i < n, cmin ≤ c i ∧ c i < cmin + 64 ∧ c i ≤ 2^hu) :=
  compact_sem' hs hj hb h3 h17 hq3 hqL hq64 hcap hpre hok

end HistCompact

end PrimeAP
end
end

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, K10 (Apache-2.0). -/
noncomputable section

namespace PrimeAP

open CutSound CutSound.Word

namespace HistCntQ
open CutSound.SwarWord CutSound.Hist CutSound.HistData
open CutSound.HistCntQ hiding dataY_tail dataY_eqQ

theorem dataY_tail (q rb h hu cmin tr : ℕ) :
    PrimeAP.HistData.dataY q rb h hu cmin tr =
      tailY q rb (1 <<< h) hu ((q <<< hu) * (1 <<< h))
        ((lowMask ((q <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (q <<< hu) (alignedPrimes q) |||
            strikePhase (1 <<< h) (q <<< hu) tr (phasePrimes q) 0) &&& lowMask ((q <<< hu) * (1 <<< h)))) &&&
          ((lowMask (q * cmin * (1 <<< h)) ||| ((Swar.spreadRows (1 <<< h) (q * (1 <<< h))
              (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) (Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1))
              ((tr >>> (832 * (1 <<< h))) &&&
                lowMask ((1 <<< Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) * (1 <<< h))) *
              ones (1 <<< h) q) <<< (q * cmin * (1 <<< h)))) &&& lowMask ((q <<< hu) * (1 <<< h))))
        ((lowMask ((q <<< hu) * (1 <<< h)) - ((strikeAligned (1 <<< h) (q <<< hu) (alignedPrimes q) |||
            strikePhase (1 <<< h) (q <<< hu) tr (phasePrimes q) 0) &&& lowMask ((q <<< hu) * (1 <<< h)))) &&&
          ((tr >>> (896 * (1 <<< h))) &&& lowMask (q * (1 <<< h)))) := by
  simp only [PrimeAP.HistData.dataY, tailY, cntW, zlW, zdW, nlW, strict_eq]
theorem dataY_eqQ {q rb h hu cmin tr : ℕ} (β c lam : ℕ → ℕ) (hq : q / 2 * 2 + 1 = q) (hq128 : q ≤ 128)
    (h3 : 3 ≤ h) (_h17 : h ≤ 17) (hu7 : hu ≤ 7) (_hcmin : cmin ≤ 64)
    (hT1 : ∀ k < (phasePrimes q).length, ∀ t < 64, ∀ x < 2^h, tr.testBit ((64 * k + t) * 2^h + x) =
      decide (HistField.tauV (2 * q) (β (HistData.sig (2^h) x)) ((phasePrimes q).getD k 0) = t))
    (hT2 : ∀ r < 64, ∀ x < 2^h, tr.testBit ((832 + r) * 2^h + x) = decide (r < c (HistData.sig (2^h) x) - cmin))
    (hT3 : ∀ r < q, ∀ x < 2^h, tr.testBit ((896 + r) * 2^h + x) = decide (r < lam (HistData.sig (2^h) x)))
    (hc : ∀ i < 2^h, cmin ≤ c i ∧ c i < cmin + 64 ∧ c i ≤ 2^hu)
    (hle : ∀ a < q, ∀ i < 2^h - 1, Dc q β lam a i ≤ Lc q β c hu cmin a i + Dc q β lam a (i + 1)) :
    PrimeAP.HistData.dataY q rb h hu cmin tr = SegQ.YwQ q rb h (cntF q β c lam h hu cmin) ∧
      ∀ a i, cntF q β c lam h hu cmin a i < 256 := by
  refine ⟨?_, fun a i => ?_⟩
  · have np : 0 < 2^h := Nat.two_pow_pos h
    have hq0 : 0 < q := by omega
    obtain ⟨m, hn⟩ : ∃ m, 2^h = 8 * m :=
      ⟨2^(h - 3), by rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add, Nat.add_sub_cancel' h3]⟩
    have hm : 0 < m := by omega
    have hU : q * 2^hu < 2^39 := by
      have h1 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have h2 : q * 2^hu ≤ 128 * 2^7 := Nat.mul_le_mul hq128 h1
      have : (2:ℕ)^7 = 128 := by norm_num
      have : (2:ℕ)^39 = 549755813888 := by norm_num
      omega
    have hap := aligned_odd hq
    have hpp := phase_odd q
    have hlv := HistCnt.lv_bounds hu cmin
    have hT2' : ∀ r < 64, ∀ x < 2^h, tr.testBit ((832 + r) * 2^h + x) =
        decide (r < (fun i => c i - cmin) (HistData.sig (2^h) x)) := hT2
    have hd : ∀ x < 2^h, (fun i => c i - cmin) (HistData.sig (2^h) x) ≤
        2^(Swar.bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)) := fun x hx => by
      have hs : HistData.sig (2^h) x < 2^h := by
        rw [hn] at hx ⊢
        exact HistCnt.sig_lt hx
      obtain ⟨c1, c2, c3⟩ := hc _ hs
      have h2 := hlv.2
      show c (HistData.sig (2^h) x) - cmin ≤ _
      omega
    have e1 : (1:ℕ) <<< h = 2^h := by rw [Nat.one_shiftLeft]
    have e2 : q <<< hu = q * 2^hu := by rw [Nat.shiftLeft_eq]
    rw [dataY_tail, e1, e2]
    refine tail_eq β c lam hq0 hn hm hu7 ?_ ?_ ?_ ?_ hle
    · exact lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt (Nat.sub_le _ _) (lowMask_lt _))
    · exact lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt Nat.and_le_right (lowMask_lt _))
    · intro u hu x hx
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes q) (phasePrimes q) hap hpp hT1 hu hx,
        PrimeAP.HistData.valid_bit (q := q) (fun i => c i - cmin) np hq0 hlv.1 hT2' hd hu hx, ← Bool.decide_and]
    · intro u huq x hx
      have hu' : u < q * 2^hu := by
        have h1 : q * 1 ≤ q * 2^hu := Nat.mul_le_mul_left q (show 1 ≤ 2^hu from Nat.two_pow_pos hu)
        omega
      rw [Nat.testBit_and, X_bit β np hU (alignedPrimes q) (phasePrimes q) hap hpp hT1 hu' hx,
        PrimeAP.HistData.invLo_bit lam hT3 hx, ← Bool.decide_and]
  · unfold cntF
    split_ifs
    · have h1 := Lc_le q β c hu cmin a i
      have h2 := Dc_le q β lam a (i + 1)
      have h3 : 2^hu ≤ 2^7 := Nat.pow_le_pow_right (by decide) hu7
      have : (2:ℕ)^7 = 128 := by norm_num
      omega
    · norm_num

end HistCntQ

namespace BatchQ
open CutSound.SwarWord CutSound.HistCount
open CutSound.BatchQ hiding batch_dataQ batch_dataQP

theorem batch_dataQ {q R s cap h hu cmin j0 rb : ℕ}
    (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hq128 : q ≤ 128) (hqL : (Hist.phasePrimes q).length ≤ 13)
    (hcap : cap < 2^32) (hpre : PrimeAP.Hist3.pre q rb hu cmin cap = true)
    (hok : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true) :
    (PrimeAP.Hist.batchR q rb s h hu cmin j0 cap).2 = SegQ.YwQ q rb h (SegQ.bcnt q R cap h j0) ∧
      ∀ a i, SegQ.bcnt q R cap h j0 a i < 256 := by
  obtain ⟨hu7, hc64, _, _⟩ := HistCompact.pre_facts (PrimeAP.Hist.pre_base hpre)
  obtain ⟨hT1, hT2, hT3, hcc⟩ := PrimeAP.HistCompact.compact_sem' hs hj hb h3 h17 hq3 hqL hq128 hcap hpre hok
  have hle : ∀ a < q, ∀ l < 2^h - 1,
      HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a l ≤
        HistCntQ.Lc q (HistCompact.bf R q j0 cap) (HistCompact.cf R q h cmin j0 cap) hu cmin a l +
        HistCntQ.Dc q (HistCompact.bf R q j0 cap) (HistCompact.laf R q j0 cap) a (l + 1) :=
    fun a ha l hl => by
      have hcl := hcc l (by omega)
      have e := cnt_laneQ (hu := hu) hq ha hl hcl.1 hcl.2.2
      omega
  obtain ⟨hY, hlt⟩ := PrimeAP.HistCntQ.dataY_eqQ (rb := rb) (HistCompact.bf R q j0 cap)
    (HistCompact.cf R q h cmin j0 cap) (HistCompact.laf R q j0 cap) hq hq128 h3 h17 hu7 hc64 hT1 hT2 hT3 hcc hle
  refine ⟨?_, fun a i => ?_⟩
  · rw [PrimeAP.HistData.batchR_snd, hY]
    exact YwQ_congr h3 (fun a ha i _ => cntF_valQ hq ha hcc)
  · by_cases ha : a < q
    · rw [← cntF_valQ (l := i) hq ha hcc]
      exact hlt a i
    · unfold SegQ.bcnt
      split_ifs
      · rw [fcnt_big (show 0 < q by omega) (show q ≤ a by omega)]
        norm_num
      · norm_num
theorem batch_dataQP {q R s cap h hu cmin j0 rb : ℕ}
    (hs : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hq128 : q ≤ 128) (hqL : (Hist.phasePrimes q).length ≤ 13)
    (hcap : cap < 2^32) (hpre : PrimeAP.Hist3.pre q rb hu cmin cap = true)
    (hok : (PrimeAP.Hist3.batchR q rb s h hu cmin j0 cap).1 = true) :
    (PrimeAP.Hist3.batchR q rb s h hu cmin j0 cap).2 = SegQ.YwQ q rb h (SegQ.bcnt q R cap h j0) ∧
      ∀ a i, SegQ.bcnt q R cap h j0 a i < 256 := by
  rw [PrimeAP.HistSegRec.batchR_link] at hok ⊢
  rw [PrimeAP.HistData.batchR_fst] at hok
  exact batch_dataQ hs hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hok

end BatchQ

namespace SegPSem
open CutSound.SwarWord CutSound.SegQ
open CutSound.SegPSem hiding okSegP_condP okSegP_condU okSegP_checksP okSegP_checksU segRecP_eq_of segRecU_eq_of segRecP_val segRecU_val sliceP sliceTP sliceU sliceTU

theorem okSegP_condP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true ∧
      (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true := by
  cases hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · exfalso
    have h0 : PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = 0 := by
      simp only [PrimeAP.SegP.segRecP, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_false]
    rw [h0, okSegP_zero] at hok
    exact Bool.false_ne_true hok
  · cases hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0)
    · exfalso
      have h0 : PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = 0 := by
        simp only [PrimeAP.SegP.segRecP, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
          HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, Bool.cond_false]
      rw [h0, okSegP_zero] at hok
      exact Bool.false_ne_true hok
    · exact ⟨rfl, rfl⟩
theorem okSegP_condU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true ∧
      (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true := by
  cases hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · exfalso
    have h0 : PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 = 0 := by
      simp only [PrimeAP.SegP.segRecU, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_false]
    rw [h0, okSegP_zero] at hok
    exact Bool.false_ne_true hok
  · cases hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0)
    · exfalso
      have h0 : PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 = 0 := by
        simp only [PrimeAP.SegP.segRecU, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
          HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, Bool.cond_false]
      rw [h0, okSegP_zero] at hok
      exact Bool.false_ne_true hok
    · exact ⟨rfl, rfl⟩
theorem okSegP_checksP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 = true ∧ PrimeAP.Hist3.pre q 128 hu cmin cap = true ∧ 3 * a0 ≤ j0 ∧
      ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) = 0 := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2, beq_iff_eq.mp hm⟩
theorem okSegP_checksU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 = true ∧ PrimeAP.Hist3.pre q 128 hu cmin cap = true ∧ 3 * a0 ≤ j0 ∧
      ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) = 0 := by
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2, beq_iff_eq.mp hm⟩
theorem segRecP_eq_of {q s cap a0 ft : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true) :
    PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 =
      Pilot.SegP.recP h (Nat.mod (j0 - 3 * a0) 3) (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 0 cfg +
        (Pilot.SegP.tsl h ft (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 us <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) +
        2^(Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + 2^h * ft) := by
  simp only [PrimeAP.SegP.segRecP, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecU_eq_of {q s cap a0 ft w fs : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true) :
    PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      Pilot.SegP.recU h w fs (Nat.mod (j0 - 3 * a0) 3) (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 0 us +
        (Pilot.SegP.tsl h ft (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 us <<< (Pilot.SegP.nl h * w * us.length)) +
        2^(Pilot.SegP.nl h * w * us.length + 2^h * ft) := by
  simp only [PrimeAP.SegP.segRecU, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecP_val {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true) :
    PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 =
      recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg + (tslW h ft us cnt <<< (nlQ h * cfgWQ cfg)) +
        2^(nlQ h * cfgWQ cfg + 2^h * ft) := by
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hpre : PrimeAP.Hist3.pre q 128 hu cmin cap = true := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact hb2.1.2
  have hq := pre_q (PrimeAP.Hist.pre_base hpre)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
    have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
    omega
  obtain ⟨hft, hus, _⟩ := tOk_dec hT
  rw [segRecP_eq_of hb hm, hY, recP_eq h3 hrho hq hc h64 hlast cfg 0 hcfg, tsl_eq h3 hq hc hft us hus, nl_link,
    cfgW_link]
theorem segRecU_val {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) :
    PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      recUW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt 0 us + (tslW h ft us cnt <<< (nlQ h * w * us.length)) +
        2^(nlQ h * w * us.length + 2^h * ft) := by
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  have hpre : PrimeAP.Hist3.pre q 128 hu cmin cap = true := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact hb2.1.2
  have hq := pre_q (PrimeAP.Hist.pre_base hpre)
  have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
    have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
    omega
  obtain ⟨hfs, hfsw, hft, hus, _⟩ := uOk_dec hU
  rw [segRecU_eq_of hb hm, hY, recU_eq h3 hrho hfs hfsw hq hc us 0 hus, tsl_eq h3 hq hc hft us hus, nl_link]
theorem sliceP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ} {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) = partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) cnt es := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall : ∀ X ∈ cfg, partOk q X = true := by
    unfold cfgOkQ at hcfg
    exact List.all_eq_true.mp hcfg
  have hpfx : ∀ X ∈ pfx, partOk q X = true := fun X hX => hall X (by rw [hsplit]; exact List.mem_append.mpr (Or.inl hX))
  have hXok : partOk q (hs, w, fs, mode, bia, es) = true :=
    hall _ (by rw [hsplit]; exact List.mem_append.mpr (Or.inr List.mem_cons_self))
  have hR : recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 pfx +
      2^(nlQ h * cfgWQ pfx) * (partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) cnt es +
        2^(nlQ h * (hs * w)) * recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 sfx) := by
    rw [hsplit, recW_append, recW_shift h (Nat.mod (j0 - 3 * a0) 3) cnt ((hs, w, fs, mode, bia, es) :: sfx)
      (0 + nlQ h * cfgWQ pfx)]
    simp only [recW, Nat.shiftLeft_eq]
    rw [recW_shift h (Nat.mod (j0 - 3 * a0) 3) cnt sfx (0 + nlQ h * (hs * w))]
    ring
  have hW : cfgWQ cfg = cfgWQ pfx + (hs * w + cfgWQ sfx) := by
    rw [hsplit, cfgWQ_append]
    rfl
  have hsk : nlQ h * cfgWQ pfx + nlQ h * (hs * w) ≤ nlQ h * cfgWQ cfg := by
    rw [hW, Nat.mul_add, Nat.mul_add]
    omega
  have hv2 : PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, hv2, low_window (recW_lt h64 cfg hall) hsk, hR]
  exact slice_mid (recW_lt h64 pfx hpfx) (partW_lt h64 hXok)
theorem sliceTP {q s cap a0 ft lw : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true) :
    (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us cnt := by
  have hv := segRecP_val hok hY h3 hc hlast hcfg hT
  obtain ⟨hb, hm⟩ := okSegP_condP hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 192) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h64 := mask_small h3 hq cnt hc hm'
  have hall : ∀ X ∈ cfg, partOk q X = true := by
    unfold cfgOkQ at hcfg
    exact List.all_eq_true.mp hcfg
  obtain ⟨_, hus, hlen⟩ := tOk_dec hT
  have hv2 : PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 = recW h (Nat.mod (j0 - 3 * a0) 3) cnt 0 cfg +
      2^(nlQ h * cfgWQ cfg) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, Nat.one_shiftLeft, hv2]
  exact slice_mid (recW_lt h64 cfg hall)
    (tslW_lt (B := 63) (fun a ha i hi => by have := h64 a (hus a ha) i hi; omega) hlen)
theorem sliceU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ} {c : ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) (hcl : c < us.length) :
    (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * c))) &&&
        Pilot.lowMask (Pilot.SegP.nl h * w) = triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0) := by
  have hv := segRecU_val hok hY h3 hc hU
  obtain ⟨hfs, hfsw, _, _, _⟩ := uOk_dec hU
  have hfit : Fits (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) :=
    fun c _ => triW_lt hc hfs hfsw _
  have hv2 : PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      packed (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) +
        2^(nlQ h * w * us.length) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, recUW_packed, Nat.shiftLeft_eq, pow_add]
    ring
  have hsk : nlQ h * (w * c) + nlQ h * w ≤ nlQ h * w * us.length := by
    have e : nlQ h * (w * c) + nlQ h * w = nlQ h * w * (c + 1) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hcl)
  rw [nl_link, HistSegRec.lowMask_link, hv2, low_window (packed_lt _ _ _ hfit) hsk,
    show nlQ h * (w * c) = nlQ h * w * c + 0 by ring,
    HistSegRec.lane_extract (s := 0) (k := nlQ h * w) _ hfit hcl (by omega), Nat.shiftRight_zero, and_lowMask,
    nmod_of_lt (hfit c hcl)]
theorem sliceTU {q s cap a0 ft w fs lw : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ} {cnt : ℕ → ℕ → ℕ}
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hY : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h cnt)
    (h3 : 3 ≤ h) (hc : ∀ a i, cnt a i < 256) (hU : uOkQ q w fs ft us = true) :
    (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * us.length))) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us cnt := by
  have hv := segRecU_val hok hY h3 hc hU
  obtain ⟨hb, hm⟩ := okSegP_condU hok
  have hq : q ≤ 128 := by
    have hb2 := hb
    simp only [Bool.and_eq_true] at hb2
    exact pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  have hm' : YwQ q 128 h cnt &&& (ones 8 (128 * 2^h) * 128) = 0 := by
    rw [← hY]
    exact beq_iff_eq.mp hm
  have h128 := mask_smallU h3 hq cnt hc hm'
  obtain ⟨hfs, hfsw, _, hus, hlen⟩ := uOk_dec hU
  have hfit : Fits (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) :=
    fun c _ => triW_lt hc hfs hfsw _
  have hv2 : PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 =
      packed (nlQ h * w) us.length (fun c => triW h w fs (Nat.mod (j0 - 3 * a0) 3) cnt (us.getD c 0)) +
        2^(nlQ h * w * us.length) * (tslW h ft us cnt + 2^(2^h * ft) * 1) := by
    rw [hv, recUW_packed, Nat.shiftLeft_eq, pow_add]
    ring
  rw [nl_link, HistSegRec.lowMask_link, Nat.one_shiftLeft, hv2, ← Nat.mul_assoc]
  exact slice_mid (packed_lt _ _ _ hfit)
    (tslW_lt (B := 127) (fun a ha i hi => by have := h128 a (hus a ha) i hi; omega) hlen)

end SegPSem

namespace SegPBatch
open CutSound.SegQ CutSound.SegPSem
open CutSound.SegPBatch hiding dataP dataU batchP_part batchP_T batchU_class batchU_T

theorem dataP {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h (bcnt q R cap h j0) ∧
      ∀ a i, bcnt q R cap h j0 a i < 256 := by
  obtain ⟨h1, hpre, _, _⟩ := PrimeAP.SegPSem.okSegP_checksP hok
  have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hpre)
  have hcs : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true := by
    rw [← PrimeAP.HistData.batchR_fst q 128]
    exact h1
  exact PrimeAP.BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
theorem dataU {q R s cap a0 ft w fs lw h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 = YwQ q 128 h (bcnt q R cap h j0) ∧
      ∀ a i, bcnt q R cap h j0 a i < 256 := by
  obtain ⟨h1, hpre, _, _⟩ := PrimeAP.SegPSem.okSegP_checksU hok
  have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hpre)
  have hcs : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true := by
    rw [← PrimeAP.HistData.batchR_fst q 128]
    exact h1
  exact PrimeAP.BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
theorem batchP_part {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg pfx sfx : Pilot.SegP.Cfg}
    {hs w fs mode bia : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true)
    (hsplit : cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ pfx)) &&&
        Pilot.lowMask (Pilot.SegP.nl h * (hs * w)) =
      partW h hs w fs bia (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) es := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact PrimeAP.SegPSem.sliceP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT hsplit
theorem batchP_T {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hT : tOkQ q ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 >>> (Pilot.SegP.nl h * cfgWQ cfg)) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0) := by
  obtain ⟨hY, hc⟩ := dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact PrimeAP.SegPSem.sliceTP hok hY h3 hc (fun a => bcnt_last q R cap h j0 a) hcfg hT
theorem batchU_class {q R s cap a0 ft w fs lw h hu cmin j0 c : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true)
    (hcl : c < us.length) :
    (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * c))) &&&
        Pilot.lowMask (Pilot.SegP.nl h * w) = triW h w fs (Nat.mod (j0 - 3 * a0) 3) (bcnt q R cap h j0) (us.getD c 0) := by
  obtain ⟨hY, hc⟩ := dataU hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact PrimeAP.SegPSem.sliceU hok hY h3 hc hU hcl
theorem batchU_T {q R s cap a0 ft w fs lw h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0) = true) :
    (PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 >>> (Pilot.SegP.nl h * (w * us.length))) &&&
        Pilot.lowMask ((1 <<< h) * ft) = tslW h ft us (bcnt q R cap h j0) := by
  obtain ⟨hY, hc⟩ := dataU hcov hj hb h3 h17 hq hq3 hqL hcap hok
  exact PrimeAP.SegPSem.sliceTU hok hY h3 hc hU

end SegPBatch

namespace PWordSeg
open CutSound.SegQ
open CutSound.PWordSeg hiding bcnt64

theorem bcnt64 {q R s cap a0 ft lw h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hok : Pilot.SegP.okSegP ft lw h (PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0) = true) :
    ∀ a < q, ∀ i < 2^h, bcnt q R cap h j0 a i < 64 := by
  obtain ⟨hY, hc⟩ := PrimeAP.SegPBatch.dataP hcov hj hb h3 h17 hq hq3 hqL hcap hok
  obtain ⟨hb', hm⟩ := PrimeAP.SegPSem.okSegP_condP hok
  have hb2 := hb'
  simp only [Bool.and_eq_true] at hb2
  have hq128 : q ≤ 128 := SegPSem.pre_q (PrimeAP.Hist.pre_base hb2.1.2)
  refine SegPSem.mask_small h3 hq128 _ hc ?_
  rw [← hY]
  exact beq_iff_eq.mp hm

end PWordSeg

end PrimeAP
end
end

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, K11 (Apache-2.0). -/
noncomputable section

namespace PrimeAP

open CutSound

theorem Hist.phasePrimes_length (q : ℕ) : (CutSound.Hist.phasePrimes q).length ≤ 13 := by
  unfold CutSound.Hist.phasePrimes
  exact List.length_filter_le _ _

namespace SegQB
open CutSound.Word CutSound.SwarWord CutSound.SegQ CutSound.SegPSem

def rsumB (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, b => F b + rsumB F m (b + 1)
theorem rsumB_succ (F : ℕ → ℕ) (m b : ℕ) : rsumB F (m + 1) b = F b + rsumB F m (b + 1) := rfl
theorem rsumB_congr {F G : ℕ → ℕ} : ∀ (m b : ℕ), (∀ i < m, F (b + i) = G (b + i)) → rsumB F m b = rsumB G m b
  | 0, _, _ => rfl
  | m + 1, b, hFG => by
    have e0 := hFG 0 (by omega)
    rw [Nat.add_zero] at e0
    have ih : rsumB F m (b + 1) = rsumB G m (b + 1) := rsumB_congr m (b + 1) (fun i hi => by
      have e := hFG (i + 1) (by omega)
      rw [show b + (i + 1) = b + 1 + i by omega] at e
      exact e)
    rw [rsumB_succ F m b, rsumB_succ G m b, e0, ih]
theorem rsumB_split (F : ℕ → ℕ) : ∀ (k m b : ℕ), rsumB F (k + m) b = rsumB F k b + rsumB F m (b + k)
  | 0, m, b => by simp only [Nat.zero_add, Nat.add_zero, rsumB]
  | k + 1, m, b => by
    rw [show k + 1 + m = (k + m) + 1 by omega, rsumB_succ F (k + m) b, rsumB_succ F k b,
      rsumB_split F k m (b + 1), show b + 1 + k = b + (k + 1) by omega]
    omega
theorem rsumB_front (F : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : rsumB F m 0 = F 0 + rsumB F (m - 1) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [rsumB_succ, Nat.add_sub_cancel, Nat.zero_add]
theorem rsumB_eq_sum (F : ℕ → ℕ) : ∀ m b, rsumB F m b = ∑ i ∈ Finset.range m, F (b + i)
  | 0, b => by simp [rsumB]
  | m + 1, b => by
    rw [rsumB_succ, rsumB_eq_sum F m (b + 1), Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range m, F (b + 1 + i) = F (b + (i + 1)) := fun i _ => by
      rw [show b + 1 + i = b + (i + 1) by omega]
    rw [Finset.sum_congr rfl e, Nat.add_zero]
    exact Nat.add_comm _ _
theorem sum_packedB (W N m : ℕ) (G : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range m, packed W N (fun k => G i k) = packed W N (fun k => ∑ i ∈ Finset.range m, G i k) := by
  simp only [packed, word, Finset.sum_mul]
  exact Finset.sum_comm
theorem sum_slotsB (w m : ℕ) (G : ℕ → ℕ) : ∑ i ∈ Finset.range m, G i * 2^(i * w) = packed w m G := by
  simp only [packed, word]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm w i]
def sfB : ℕ → List (ℕ × ℕ × Bool) → Bool
  | _, [] => true
  | b, (_, c, _) :: r => decide (b ≤ c) && sfB c r
def cfgSorted (cfg : Pilot.SegP.Cfg) : Bool := cfg.all (fun X => sfB 0 X.2.2.2.2.2)
theorem sfB_le : ∀ (b : ℕ) (r : List (ℕ × ℕ × Bool)), sfB b r = true → ∀ e ∈ r, b ≤ e.2.1
  | _, [], _, e, he => by simp at he
  | b, (a, c, g) :: r, hs, e, he => by
    simp only [sfB, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp he with h1 | h1
    · rw [h1]
      exact hs.1
    · exact le_trans hs.1 (sfB_le c r hs.2 e h1)
theorem triS_cons (h fs rho Y b : ℕ) (ng : Bool) (a c : ℕ) (g : Bool) (r : List (ℕ × ℕ × Bool)) :
    Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) =
      (if c = b ∧ g = ng then Pilot.SegP.tri h fs rho Y a else 0) + Pilot.SegP.triS h fs rho Y b ng r := by
  by_cases hy : c = b ∧ g = ng
  · have e : (c == b && g == ng) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact hy
    rw [ite_eq_left hy]
    simp only [Pilot.SegP.triS, e, Bool.cond_true]
  · have e : (c == b && g == ng) = false := by
      cases hx : (c == b && g == ng)
      · rfl
      · exfalso
        apply hy
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        exact hx
    rw [ite_eq_right hy, Nat.zero_add]
    simp only [Pilot.SegP.triS, e, Bool.cond_false]
theorem triS_cons_ne {h fs rho Y b : ℕ} {ng : Bool} {a c : ℕ} {g : Bool} {r : List (ℕ × ℕ × Bool)} (hcb : c ≠ b) :
    Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) = Pilot.SegP.triS h fs rho Y b ng r := by
  rw [triS_cons, ite_eq_right (fun hy => hcb hy.1), Nat.zero_add]
theorem triS_zero {h fs rho Y b : ℕ} {ng : Bool} : ∀ (r : List (ℕ × ℕ × Bool)), (∀ e ∈ r, e.2.1 ≠ b) →
    Pilot.SegP.triS h fs rho Y b ng r = 0
  | [], _ => rfl
  | (a, c, g) :: r, hr => by
    have hcb : c ≠ b := hr (a, c, g) List.mem_cons_self
    rw [triS_cons_ne hcb, triS_zero r (fun e he => hr e (List.mem_cons_of_mem _ he))]
def slotFB (h hs w fs bia rho Y : ℕ) (r : List (ℕ × ℕ × Bool)) (c : ℕ) : ℕ :=
  Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho Y c false r) (Pilot.SegP.triS h fs rho Y c true r)
theorem slotFB_def (h hs w fs bia rho Y : ℕ) (r : List (ℕ × ℕ × Bool)) (c : ℕ) :
    slotFB h hs w fs bia rho Y r c =
      Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho Y c false r) (Pilot.SegP.triS h fs rho Y c true r) :=
  rfl
theorem slotFB_cons_ne {h hs w fs bia rho Y a c c' : ℕ} {g : Bool} {r : List (ℕ × ℕ × Bool)} (hcc : c ≠ c') :
    slotFB h hs w fs bia rho Y ((a, c, g) :: r) c' = slotFB h hs w fs bia rho Y r c' := by
  unfold slotFB
  rw [triS_cons_ne hcc, triS_cons_ne hcc]
theorem slotFB_zero {h hs w fs bia rho Y c' : ℕ} {r : List (ℕ × ℕ × Bool)} (hr : ∀ e ∈ r, e.2.1 ≠ c') :
    slotFB h hs w fs bia rho Y r c' = Pilot.SegQ.slotB h hs w fs bia rho c' 0 0 := by
  unfold slotFB
  rw [triS_zero r hr, triS_zero r hr]
theorem gapB_eq (h hs w fs bia rho : ℕ) : ∀ m b, Pilot.SegQ.gapB h hs w fs bia rho m b =
    rsumB (fun c => Pilot.SegQ.slotB h hs w fs bia rho c 0 0) m b
  | 0, _ => rfl
  | m + 1, b => by
    rw [rsumB_succ]
    simp only [Pilot.SegQ.gapB]
    rw [gapB_eq h hs w fs bia rho m (b + 1)]
theorem passB_inv (h hs w fs bia rho Y : ℕ) :
    ∀ (r : List (ℕ × ℕ × Bool)) (b P N acc : ℕ), sfB b r = true → (∀ e ∈ r, e.2.1 < hs) → b < hs →
      Pilot.SegQ.passB h hs w fs bia rho Y r b P N acc =
        acc + Pilot.SegQ.slotB h hs w fs bia rho b (P + Pilot.SegP.triS h fs rho Y b false r)
            (N + Pilot.SegP.triS h fs rho Y b true r) +
          rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - b) (b + 1)
  | [], b, P, N, acc, _, _, _ => by
    have e : rsumB (slotFB h hs w fs bia rho Y []) (hs - 1 - b) (b + 1) =
        rsumB (fun c => Pilot.SegQ.slotB h hs w fs bia rho c 0 0) (hs - 1 - b) (b + 1) :=
      rsumB_congr _ _ (fun i _ => slotFB_zero (fun e he => by simp at he))
    rw [e, ← gapB_eq h hs w fs bia rho (hs - 1 - b) (b + 1)]
    simp only [Pilot.SegQ.passB, Pilot.SegP.triS, Nat.add_zero]
  | (a, c, g) :: r, b, P, N, acc, hsf, hlt, hb => by
    have hsf' : b ≤ c ∧ sfB c r = true := by
      simp only [sfB, Bool.and_eq_true, decide_eq_true_eq] at hsf
      exact hsf
    have hc : c < hs := hlt (a, c, g) List.mem_cons_self
    have hlt' : ∀ e ∈ r, e.2.1 < hs := fun e he => hlt e (List.mem_cons_of_mem _ he)
    have hge : ∀ e ∈ r, c ≤ e.2.1 := sfB_le c r hsf'.2
    simp only [Pilot.SegQ.passB, HistSegRec.natStrict_link, strict_eq]
    by_cases hcb : c = b
    · have e1 : (c == b) = true := by
        rw [hcb]
        exact beq_self_eq_true b
      have hsfb : sfB b r = true := by
        rw [← hcb]
        exact hsf'.2
      have hR : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - b) (b + 1) =
          rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - b) (b + 1) :=
        rsumB_congr _ _ (fun i _ => slotFB_cons_ne (by omega))
      rw [e1, Bool.cond_true, hR, triS_cons h fs rho Y b false a c g r, triS_cons h fs rho Y b true a c g r]
      cases g
      · rw [Bool.cond_false, passB_inv h hs w fs bia rho Y r b (P + Pilot.SegP.tri h fs rho Y a) N acc hsfb hlt' hb,
          ite_eq_left (show c = b ∧ false = false from ⟨hcb, rfl⟩),
          ite_eq_right (show ¬ (c = b ∧ false = true) from fun hy => Bool.false_ne_true hy.2), Nat.zero_add,
          Nat.add_assoc P]
      · rw [Bool.cond_true, passB_inv h hs w fs bia rho Y r b P (N + Pilot.SegP.tri h fs rho Y a) acc hsfb hlt' hb,
          ite_eq_right (show ¬ (c = b ∧ true = false) from fun hy => Bool.false_ne_true hy.2.symm),
          ite_eq_left (show c = b ∧ true = true from ⟨hcb, rfl⟩), Nat.zero_add, Nat.add_assoc N]
    · have e1 : (c == b) = false := by
        cases hx : (c == b)
        · rfl
        · exact absurd (beq_iff_eq.mp hx) hcb
      have hbc : b < c := lt_of_le_of_ne hsf'.1 (Ne.symm hcb)
      have hz : ∀ ng, Pilot.SegP.triS h fs rho Y b ng ((a, c, g) :: r) = 0 := fun ng =>
        triS_zero _ (fun e he => by
          rcases List.mem_cons.mp he with h1 | h1
          · rw [h1]
            exact hcb
          · have := hge e h1
            omega)
      have hsplit : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - b) (b + 1) =
          Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1) + slotFB h hs w fs bia rho Y ((a, c, g) :: r) c +
            rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - c) (c + 1) := by
        have e := rsumB_split (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (c - 1 - b) (hs - c) (b + 1)
        rw [show c - 1 - b + (hs - c) = hs - 1 - b by omega, show b + 1 + (c - 1 - b) = c by omega] at e
        have hg : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (c - 1 - b) (b + 1) =
            rsumB (fun c' => Pilot.SegQ.slotB h hs w fs bia rho c' 0 0) (c - 1 - b) (b + 1) :=
          rsumB_congr _ _ (fun i hi => slotFB_zero (fun e he => by
            rcases List.mem_cons.mp he with h1 | h1
            · rw [h1]
              show c ≠ b + 1 + i
              omega
            · have := hge e h1
              omega))
        have ht : rsumB (slotFB h hs w fs bia rho Y ((a, c, g) :: r)) (hs - 1 - c) (c + 1) =
            rsumB (slotFB h hs w fs bia rho Y r) (hs - 1 - c) (c + 1) :=
          rsumB_congr _ _ (fun i _ => slotFB_cons_ne (by omega))
        rw [e, show hs - c = hs - 1 - c + 1 by omega, rsumB_succ (slotFB h hs w fs bia rho Y ((a, c, g) :: r))
          (hs - 1 - c) c, gapB_eq h hs w fs bia rho (c - 1 - b) (b + 1), hg, ht]
        omega
      rw [e1, Bool.cond_false, hz false, hz true, Nat.add_zero, Nat.add_zero, hsplit]
      cases g
      · rw [Bool.cond_false, passB_inv h hs w fs bia rho Y r c (Pilot.SegP.tri h fs rho Y a) 0
            (acc + Pilot.SegQ.slotB h hs w fs bia rho b P N + Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1))
            hsf'.2 hlt' hc,
          slotFB_def h hs w fs bia rho Y ((a, c, false) :: r) c, triS_cons h fs rho Y c false a c false r,
          triS_cons h fs rho Y c true a c false r, ite_eq_left (show c = c ∧ false = false from ⟨rfl, rfl⟩),
          ite_eq_right (show ¬ (c = c ∧ false = true) from fun hy => Bool.false_ne_true hy.2)]
        simp only [Nat.add_zero, Nat.zero_add]; omega
      · rw [Bool.cond_true, passB_inv h hs w fs bia rho Y r c 0 (Pilot.SegP.tri h fs rho Y a)
            (acc + Pilot.SegQ.slotB h hs w fs bia rho b P N + Pilot.SegQ.gapB h hs w fs bia rho (c - 1 - b) (b + 1))
            hsf'.2 hlt' hc,
          slotFB_def h hs w fs bia rho Y ((a, c, true) :: r) c, triS_cons h fs rho Y c false a c true r,
          triS_cons h fs rho Y c true a c true r,
          ite_eq_right (show ¬ (c = c ∧ true = false) from fun hy => Bool.false_ne_true hy.2.symm),
          ite_eq_left (show c = c ∧ true = true from ⟨rfl, rfl⟩)]
        simp only [Nat.add_zero, Nat.zero_add]; omega
theorem biasT_eq {h fs rho : ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hfs : 8 ≤ fs) :
    Pilot.SegQ.biasT h fs rho = packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r =>
      if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0)) := by
  have hind : ∀ i, (fun i => if i < 2^h - 1 then 1 else 0) i < 256 := fun i => by
    dsimp only
    split_ifs <;> norm_num
  have hones : ones 8 (2^h - 1) = packed 8 (2^h) (fun i => if i < 2^h - 1 then 1 else 0) := by
    rw [ones_eq 8 (2^h - 1) (by norm_num), packed_extend 8 (2^h - 1) 1, Nat.sub_add_cancel Nat.one_le_two_pow]
  unfold Pilot.SegQ.biasT
  rw [HistSegRec.ones_link, Nat.one_shiftLeft, hones, triR_eq h3 hrho hfs _ hind, Nat.shiftLeft_eq, pack_scale]
  apply pack_congr
  intro k _
  rw [pack_scale]
  apply pack_congr
  intro r _
  simp only [gF]
  split_ifs <;> omega
theorem nest2AddB (N fs : ℕ) (A B : ℕ → ℕ → ℕ) :
    packed 32 N (fun k => packed fs 3 (A k)) + packed 32 N (fun k => packed fs 3 (B k)) =
      packed 32 N (fun k => packed fs 3 (fun r => A k r + B k r)) := by
  rw [pack_add]
  apply pack_congr
  intro k _
  exact pack_add fs 3 (A k) (B k)
theorem nest2SubB (N fs : ℕ) (A B : ℕ → ℕ → ℕ) (hle : ∀ k < N, ∀ r < 3, B k r ≤ A k r) :
    packed 32 N (fun k => packed fs 3 (A k)) - packed 32 N (fun k => packed fs 3 (B k)) =
      packed 32 N (fun k => packed fs 3 (fun r => A k r - B k r)) := by
  rw [pack_sub 32 N (fun k => packed fs 3 (A k)) (fun k => packed fs 3 (B k))
    (fun k hk => packed_mono fs 3 (fun r hr => hle k hk r hr))]
  apply pack_congr
  intro k hk
  exact pack_sub fs 3 (A k) (B k) (fun r hr => hle k hk r hr)
theorem slotB_eq {q h hs w fs mode bia rho c : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) (hcs : c < hs) :
    Pilot.SegQ.slotB h hs w fs bia rho c (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es)
        (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c true es) =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r)) * 2^(c * w)) := by
  obtain ⟨hfs, hfs3, hfsw, hQ, hes, hslot⟩ := partOk_iff hX
  have hes1 : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hd : ∀ p, digP h fs bia rho cnt es c p < 2^fs := fun p => digP_lt h64 hes1 (hslot c hcs) (by omega) p
  have hfit : Fits 32 (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r))) :=
    fun k _ => fit3 hfs3 _ (fun r _ => hd _)
  have hD : (bif bia == 0 then Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es
      else (Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c false es + Pilot.SegQ.biasT h fs rho) -
        Pilot.SegP.triS h fs rho (YwQ q 128 h cnt) c true es) =
      packed 32 (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es c (3 * k + r))) := by
    rw [triS_eq h3 hrho hq hc hfs c false es hes1, triS_eq h3 hrho hq hc hfs c true es hes1]
    cases hb0 : (bia == 0)
    · have hbia : bia ≠ 0 := by
        intro e
        rw [e] at hb0
        simp at hb0
      have hle : ∀ k < 2^(h-1), ∀ r < 3, sumB h cnt rho c (3 * k + r) true es ≤
          sumB h cnt rho c (3 * k + r) false es +
            (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0) := by
        intro k _ r _
        by_cases hreal : rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1
        · rw [ite_eq_left hreal]
          have h1 := sumB_le h64 (rho := rho) (b := c) (p := 3 * k + r) true es hes1
          have h2 := ((slot_bounds (hslot c hcs)).2 hbia).2
          omega
        · rw [ite_eq_right hreal, sumB_zero true (fun a => gB_nonreal hlast hreal) es]
          omega
      simp only [Bool.cond_false]
      rw [biasT_eq h3 hrho hfs,
        nest2AddB (2^(h-1)) fs (fun k r => sumB h cnt rho c (3 * k + r) false es)
          (fun k r => if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0),
        nest2SubB (2^(h-1)) fs
          (fun k r => sumB h cnt rho c (3 * k + r) false es +
            (if rho ≤ 3 * k + r ∧ 3 * k + r - rho < 2^h - 1 then 2^(fs - 1) else 0))
          (fun k r => sumB h cnt rho c (3 * k + r) true es) hle]
      apply pack_congr
      intro k _
      apply pack_congr
      intro r _
      show _ = digP h fs bia rho cnt es c (3 * k + r)
      unfold digP
      rw [ite_eq_right hbia]
    · have hbia : bia = 0 := by simpa using hb0
      simp only [Bool.cond_true]
      apply pack_congr
      intro k _
      apply pack_congr
      intro r _
      show _ = digP h fs bia rho cnt es c (3 * k + r)
      unfold digP
      rw [ite_eq_left hbia]
  unfold Pilot.SegQ.slotB
  rw [hD, HistSegRec.spreadRows_link, Swar.spreadRows_eq (n := 32) (Q := hs * w) (by norm_num) hQ (h - 1) _ hfit,
    Nat.shiftLeft_eq, pack_scale]
theorem passB_part {q h hs w fs mode bia rho : ℕ} {cnt : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)}
    (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0)
    (hX : partOk q (hs, w, fs, mode, bia, es) = true) (hsf : sfB 0 es = true) :
    Pilot.SegQ.passB h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 =
      Pilot.SegP.part h hs w fs mode bia rho (YwQ q 128 h cnt) es := by
  obtain ⟨hfs, hfs3, hfsw, hQ, hes, hslot⟩ := partOk_iff hX
  have hs1 : 1 ≤ hs := by
    rcases Nat.eq_zero_or_pos hs with h0 | h0
    · rw [h0, Nat.zero_mul] at hQ
      omega
    · exact h0
  rw [part_eq h3 hrho hq hc h64 hlast hX]
  have e1 : Pilot.SegQ.passB h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 =
      rsumB (slotFB h hs w fs bia rho (YwQ q 128 h cnt) es) hs 0 := by
    rw [passB_inv h hs w fs bia rho (YwQ q 128 h cnt) es 0 0 0 0 hsf (fun e he => (hes e he).2) (by omega),
      rsumB_front _ hs1, slotFB_def h hs w fs bia rho (YwQ q 128 h cnt) es 0]
    simp only [Nat.zero_add, Nat.sub_zero]
  have e2 : ∀ i ∈ Finset.range hs, slotFB h hs w fs bia rho (YwQ q 128 h cnt) es (0 + i) =
      packed (hs * w) (2^(h-1)) (fun k => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w)) := by
    intro i hi
    rw [Nat.zero_add, slotFB_def]
    exact slotB_eq h3 hrho hq hc h64 hlast hX (Finset.mem_range.mp hi)
  have e3 : packed (hs * w) (2^(h-1)) (fun k => ∑ i ∈ Finset.range hs,
        packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w)) =
      packed (hs * w) (2^(h-1)) (fun k => packed w hs (fun i => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)))) :=
    pack_congr _ _ (fun k _ => sum_slotsB w hs _)
  rw [e1, rsumB_eq_sum, Finset.sum_congr rfl e2]
  exact (sum_packedB (hs * w) (2^(h-1)) hs
    (fun i k => packed fs 3 (fun r => digP h fs bia rho cnt es i (3 * k + r)) * 2^(i * w))).trans
    (e3.trans (toPartW h3 hrho cnt es (fun k b r => digP h fs bia rho cnt es b (3 * k + r)) (fun k b r => rfl)))
theorem recB_eq {q h rho : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hrho : rho ≤ 2) (hq : q ≤ 128)
    (hc : ∀ a i, cnt a i < 256) (h64 : ∀ a < q, ∀ i < 2^h, cnt a i < 64) (hlast : ∀ a, cnt a (2^h - 1) = 0) :
    ∀ (cfg : Pilot.SegP.Cfg) (off : ℕ), cfgOkQ q cfg = true → cfgSorted cfg = true →
      Pilot.SegQ.recB h rho (YwQ q 128 h cnt) off cfg = Pilot.SegP.recP h rho (YwQ q 128 h cnt) off cfg
  | [], _, _, _ => rfl
  | (hs, w, fs, mode, bia, es) :: rest, off, hok, hsrt => by
    simp only [cfgOkQ, List.all_cons, Bool.and_eq_true] at hok
    simp only [cfgSorted, List.all_cons, Bool.and_eq_true] at hsrt
    simp only [Pilot.SegQ.recB, Pilot.SegP.recP]
    rw [passB_part h3 hrho hq hc h64 hlast hok.1 hsrt.1, recB_eq h3 hrho hq hc h64 hlast rest _ hok.2 hsrt.2]
theorem evens16 (N : ℕ) (g : ℕ → ℕ) (hg : ∀ i, g i < 256) :
    packed 8 (N * 2) g &&& (ones 16 N * 255) = packed 16 N (fun t => g (2 * t)) := by
  have e1 : packed 8 (N * 2) g = packed 16 N (fun t => packed 8 2 (fun r => g (2 * t + r))) := by
    have e := packed_blocks 8 2 (by norm_num) (fun t r => g (2 * t + r)) N
    refine Eq.trans ?_ e.symm
    apply pack_congr
    intro u _
    show g u = g (2 * (u / 2) + Nat.mod u 2)
    rw [show 2 * (u / 2) + Nat.mod u 2 = u from (Nat.add_comm _ _).trans (nmod_add_div u 2)]
  have hfit : Fits 16 N (fun t => packed 8 2 (fun r => g (2 * t + r))) := fun t _ =>
    lt_of_lt_of_le (packed_lt 8 2 _ (fun r _ => lt_of_lt_of_le (hg _) (by norm_num))) (by norm_num)
  rw [e1, packed_and_const (c := 255) (by norm_num) _ hfit (by norm_num)]
  apply pack_congr
  intro t _
  have e2 : packed 8 2 (fun r => g (2 * t + r)) = g (2 * t) + 2^8 * g (2 * t + 1) := by
    simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, pow_zero, pow_one,
      Nat.mul_one, Nat.zero_add]
    ring
  show packed 8 2 (fun r => g (2 * t + r)) &&& 255 = g (2 * t)
  rw [e2, ← lowMask8, and_lowMask, nmod_add_mul, nmod_of_lt (lt_of_lt_of_le (hg _) (by norm_num))]
theorem shr8B (M : ℕ) (g : ℕ → ℕ) (hg0 : g 0 < 256) :
    packed 8 (M + 1) g >>> 8 = packed 8 (M + 1) (fun i => if i < M then g (i + 1) else 0) := by
  rw [packed_cons 8 M g, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 8),
    Nat.div_eq_of_lt (lt_of_lt_of_le hg0 (by norm_num)), Nat.zero_add, packed_extend 8 M 1]
theorem odds16 (N : ℕ) (g : ℕ → ℕ) (hg : ∀ i, g i < 256) (hN : 1 ≤ N) :
    (packed 8 (N * 2) g >>> 8) &&& (ones 16 N * 255) = packed 16 N (fun t => g (2 * t + 1)) := by
  have hg' : ∀ i, (if i < N * 2 - 1 then g (i + 1) else 0) < 256 := fun i => by
    split_ifs
    · exact hg _
    · norm_num
  have e : N * 2 = N * 2 - 1 + 1 := by omega
  rw [e, shr8B (N * 2 - 1) g (hg 0), ← e, evens16 N (fun i => if i < N * 2 - 1 then g (i + 1) else 0) hg']
  apply pack_congr
  intro t ht
  show (if 2 * t < N * 2 - 1 then g (2 * t + 1) else 0) = g (2 * t + 1)
  rw [ite_eq_left (by omega)]
theorem eo_row {h : ℕ} (h3 : 3 ≤ h) (f : ℕ → ℕ) (hf : ∀ i, f i < 256) :
    (packed 8 (2^h) f &&& (ones 16 (2^(h-1)) * 255)) +
        (((packed 8 (2^h) f >>> 8) &&& (ones 16 (2^(h-1)) * 255)) <<< (8 * 2^h)) =
      packed 16 (2^(h-1)) (fun t => f (2 * t)) + packed 16 (2^(h-1)) (fun t => f (2 * t + 1)) * 2^(8 * 2^h) := by
  obtain ⟨hN, h4⟩ := pow_half h3
  have e : packed 8 (2^h) f = packed 8 (2^(h-1) * 2) f := by
    rw [hN, Nat.mul_comm]
  rw [e, evens16 (2^(h-1)) f hf, odds16 (2^(h-1)) f hf (by omega), Nat.shiftLeft_eq]
theorem eoB_eq {q h : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256) :
    ∀ us : List ℕ, (∀ a ∈ us, a < q) →
      Pilot.SegQ.eoB h (YwQ q 128 h cnt) us =
        packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) +
          packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t + 1))).sum) * 2^(8 * 2^h)
  | [], _ => by simp [Pilot.SegQ.eoB, packed, word]
  | a :: rest, hus => by
    have ih := eoB_eq h3 hq hc rest (fun b hb => hus b (List.mem_cons_of_mem _ hb))
    simp only [Pilot.SegQ.eoB, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft]
    rw [rowP_eq h3 hq (hus a List.mem_cons_self) cnt hc, eo_row h3 (cnt a) (fun i => hc a i), ih]
    have e1 : packed 16 (2^(h-1)) (fun t => ((a :: rest).map (fun b => cnt b (2 * t))).sum) =
        packed 16 (2^(h-1)) (fun t => cnt a (2 * t)) +
          packed 16 (2^(h-1)) (fun t => (rest.map (fun b => cnt b (2 * t))).sum) := by
      rw [pack_add]
      apply pack_congr
      intro t _
      simp only [List.map_cons, List.sum_cons]
    have e2 : packed 16 (2^(h-1)) (fun t => ((a :: rest).map (fun b => cnt b (2 * t + 1))).sum) =
        packed 16 (2^(h-1)) (fun t => cnt a (2 * t + 1)) +
          packed 16 (2^(h-1)) (fun t => (rest.map (fun b => cnt b (2 * t + 1))).sum) := by
      rw [pack_add]
      apply pack_congr
      intro t _
      simp only [List.map_cons, List.sum_cons]
    rw [e1, e2]
    ring
theorem tslB_eq {q h ft : ℕ} {cnt : ℕ → ℕ → ℕ} (h3 : 3 ≤ h) (hq : q ≤ 128) (hc : ∀ a i, cnt a i < 256)
    (hft : 8 ≤ ft) (us : List ℕ) (hus : ∀ a ∈ us, a < q) (hb : ∀ a ∈ us, ∀ i < 2^h, cnt a i ≤ 127)
    (h16 : us.length * 127 < 2^16) :
    Pilot.SegQ.tslB h ft us (YwQ q 128 h cnt) = tslW h ft us cnt := by
  obtain ⟨hN, h4⟩ := pow_half h3
  have hfitE : Fits 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) := fun t ht =>
    lt_of_le_of_lt (sum_le_len _ (fun a ha => hb a ha (2 * t) (by omega))) h16
  have hfitO : Fits 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t + 1))).sum) := fun t ht =>
    lt_of_le_of_lt (sum_le_len _ (fun a ha => hb a ha (2 * t + 1) (by omega))) h16
  have hA : packed 16 (2^(h-1)) (fun t => (us.map (fun a => cnt a (2 * t))).sum) < 2^(8 * 2^h) := by
    have h1 := packed_lt 16 (2^(h-1)) _ hfitE
    rwa [show 16 * 2^(h-1) = 8 * 2^h by omega] at h1
  have e3 : ∀ t, (us.map (fun a => cnt a (2 * t))).sum + (us.map (fun a => cnt a (2 * t + 1))).sum * 2^ft =
      packed ft 2 (fun r => (us.map (fun a => cnt a (2 * t + r))).sum) := fun t => by
    simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, Nat.add_zero, pow_zero, pow_one,
      Nat.mul_one, Nat.zero_add]
  have e4 : 2^h = 2^(h-1) * 2 := by
    rw [hN, Nat.mul_comm]
  unfold Pilot.SegQ.tslB
  simp only [HistSegRec.natStrict_link, strict_eq, HistSegRec.lowMask_link, HistSegRec.spreadRows_link,
    Nat.one_shiftLeft]
  rw [eoB_eq h3 hq hc us hus, and_lowMask, nmod_add_mul_right, nmod_of_lt hA, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add,
    Swar.spreadRows_eq (n := 16) (Q := 2 * ft) (by norm_num) (by omega) (h - 1) _ hfitE,
    Swar.spreadRows_eq (n := 16) (Q := 2 * ft) (by norm_num) (by omega) (h - 1) _ hfitO,
    Nat.shiftLeft_eq, pack_scale, pack_add]
  unfold tslW
  calc packed (2 * ft) (2^(h-1)) (fun i => (us.map (fun a => cnt a (2 * i))).sum +
          (us.map (fun a => cnt a (2 * i + 1))).sum * 2^ft)
      = packed (ft * 2) (2^(h-1)) (fun t => packed ft 2 (fun r => (us.map (fun a => cnt a (2 * t + r))).sum)) := by
        rw [Nat.mul_comm 2 ft]
        exact pack_congr _ _ (fun t _ => e3 t)
    _ = packed ft (2^(h-1) * 2) (fun u => (us.map (fun a => cnt a (2 * (u / 2) + Nat.mod u 2))).sum) :=
        packed_blocks ft 2 (by norm_num) (fun t r => (us.map (fun a => cnt a (2 * t + r))).sum) (2^(h-1))
    _ = packed ft (2^h) (fun i => (us.map (fun a => cnt a i)).sum) := by
        rw [← e4]
        apply pack_congr
        intro u _
        rw [show 2 * (u / 2) + Nat.mod u 2 = u from (Nat.add_comm _ _).trans (nmod_add_div u 2)]
theorem segRecB_eq_of {q s cap a0 ft : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg} {h hu cmin j0 : ℕ}
    (hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0) = true) :
    PrimeAP.SegQ.segRecB q s cap a0 ft us cfg h hu cmin j0 =
      Pilot.SegQ.recB h (Nat.mod (j0 - 3 * a0) 3) (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 0 cfg +
        (Pilot.SegQ.tslB h ft us (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) +
        2^(Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + 2^h * ft) := by
  simp only [PrimeAP.SegQ.segRecB, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecUB_eq_of {q s cap a0 ft w fs : ℕ} {us : List ℕ} {h hu cmin j0 : ℕ}
    (hb : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0) = true)
    (hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0) = true) :
    PrimeAP.SegQ.segRecUB q s cap a0 ft w fs us h hu cmin j0 =
      Pilot.SegP.recU h w fs (Nat.mod (j0 - 3 * a0) 3) (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 0 us +
        (Pilot.SegQ.tslB h ft us (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 <<< (Pilot.SegP.nl h * w * us.length)) +
        2^(Pilot.SegP.nl h * w * us.length + 2^h * ft) := by
  simp only [PrimeAP.SegQ.segRecUB, PrimeAP.HistSegRec.batchR_link, hb, Bool.cond_true,
    HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm]
theorem segRecB_eq {q R s cap a0 ft h hu cmin j0 : ℕ} {us : List ℕ} {cfg : Pilot.SegP.Cfg}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hcfg : cfgOkQ q cfg = true) (hsrt : cfgSorted cfg = true) (hT : tOkQ q ft us = true)
    (hT16 : us.length * 127 < 2^16) :
    PrimeAP.SegQ.segRecB q s cap a0 ft us cfg h hu cmin j0 = PrimeAP.SegP.segRecP q s cap a0 ft us cfg h hu cmin j0 := by
  cases hbo : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · simp only [PrimeAP.SegQ.segRecB, PrimeAP.SegP.segRecP, PrimeAP.HistSegRec.batchR_link, hbo,
      Bool.cond_false]
  · cases hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 192)) == 0)
    · simp only [PrimeAP.SegQ.segRecB, PrimeAP.SegP.segRecP, PrimeAP.HistSegRec.batchR_link, hbo,
        Bool.cond_true, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, Bool.cond_false]
    · rw [segRecB_eq_of hbo hm, PrimeAP.SegPSem.segRecP_eq_of hbo hm]
      have hb2 := hbo
      simp only [Bool.and_eq_true] at hb2
      have h1 : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 = true := hb2.1.1
      have hpre : PrimeAP.Hist3.pre q 128 hu cmin cap = true := hb2.1.2
      have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hpre)
      have hcs : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true := by
        rw [← PrimeAP.HistData.batchR_fst q 128]
        exact h1
      obtain ⟨hY, hc⟩ := PrimeAP.BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
      have hm' : YwQ q 128 h (bcnt q R cap h j0) &&& (ones 8 (128 * 2^h) * 192) = 0 := by
        rw [← hY]
        exact beq_iff_eq.mp hm
      have h64 := mask_small h3 hq128 _ hc hm'
      have hrho : Nat.mod (j0 - 3 * a0) 3 ≤ 2 := by
        have := nmod_lt (j0 - 3 * a0) (show 0 < 3 by norm_num)
        omega
      obtain ⟨hft, hus, _⟩ := tOk_dec hT
      rw [hY, recB_eq h3 hrho hq128 hc h64 (fun a => SegPBatch.bcnt_last q R cap h j0 a) cfg 0 hcfg hsrt,
        tslB_eq h3 hq128 hc hft us hus (fun a ha i hi => by
          have := h64 a (hus a ha) i hi
          omega) hT16,
        tsl_eq h3 hq128 hc hft us hus]
theorem segRecUB_eq {q R s cap a0 ft w fs h hu cmin j0 : ℕ} {us : List ℕ}
    (hcov : Edge.Covers R 1 (Edge.unit s)) (hj : j0 < 2^40)
    (hb : (HEdge.mhi s h).1 ≤ 2^161 ∧ (HEdge.mhi s h).2 ≤ 2^161) (h3 : 3 ≤ h) (h17 : h ≤ 17)
    (hq : q / 2 * 2 + 1 = q) (hq3 : 3 ≤ q) (hqL : (Hist.phasePrimes q).length ≤ 13) (hcap : cap < 2^32)
    (hU : uOkQ q w fs ft us = true) (hT16 : us.length * 127 < 2^16) :
    PrimeAP.SegQ.segRecUB q s cap a0 ft w fs us h hu cmin j0 = PrimeAP.SegP.segRecU q s cap a0 ft w fs us h hu cmin j0 := by
  cases hbo : ((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0)
  · simp only [PrimeAP.SegQ.segRecUB, PrimeAP.SegP.segRecU, PrimeAP.HistSegRec.batchR_link, hbo,
      Bool.cond_false]
  · cases hm : (((PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).2 &&& (ones 8 (128 * 2^h) * 128)) == 0)
    · simp only [PrimeAP.SegQ.segRecUB, PrimeAP.SegP.segRecU, PrimeAP.HistSegRec.batchR_link, hbo,
        Bool.cond_true, HistSegRec.natStrict_link, strict_eq, HistSegRec.ones_link, Nat.one_shiftLeft, hm, Bool.cond_false]
    · rw [segRecUB_eq_of hbo hm, PrimeAP.SegPSem.segRecU_eq_of hbo hm]
      have hb2 := hbo
      simp only [Bool.and_eq_true] at hb2
      have h1 : (PrimeAP.Hist.batchR q 128 s h hu cmin j0 cap).1 = true := hb2.1.1
      have hpre : PrimeAP.Hist3.pre q 128 hu cmin cap = true := hb2.1.2
      have hq128 : q ≤ 128 := pre_q (PrimeAP.Hist.pre_base hpre)
      have hcs : (PrimeAP.Hist.compactStage q s h hu cmin j0 cap).1 = true := by
        rw [← PrimeAP.HistData.batchR_fst q 128]
        exact h1
      obtain ⟨hY, hc⟩ := PrimeAP.BatchQ.batch_dataQ hcov hj hb h3 h17 hq hq3 hq128 hqL hcap hpre hcs
      have hm' : YwQ q 128 h (bcnt q R cap h j0) &&& (ones 8 (128 * 2^h) * 128) = 0 := by
        rw [← hY]
        exact beq_iff_eq.mp hm
      have h128 := mask_smallU h3 hq128 _ hc hm'
      obtain ⟨_, _, hft, hus, _⟩ := uOk_dec hU
      rw [hY, tslB_eq h3 hq128 hc hft us hus (fun a ha i hi => by
          have := h128 a (hus a ha) i hi
          omega) hT16,
        tsl_eq h3 hq128 hc hft us hus]

end SegQB

end PrimeAP
end
end
