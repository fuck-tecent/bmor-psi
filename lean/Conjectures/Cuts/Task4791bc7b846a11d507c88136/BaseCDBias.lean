import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPipe

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
def biasStep (st Q base e B : ℕ) : ℕ × ℕ × ℕ :=
  let m := Q - base
  (B * (m * (base + e) + m * (m - 1) / 2), (st * (Q + e) + (st - 1)) * B, st * B)
def biasComb4 (st cc o_cc o128 : ℕ) (fm : List (ℕ × ℕ)) (o B Q1 Q3 Q5 Q7 e1 e3 e5 e7 : ℕ) : ℕ :=
  let s1 := biasStep st Q1 (1 * o) e1 B; let s3 := biasStep st Q3 (3 * o) e3 B
  let s5 := biasStep st Q5 (5 * o) e5 B; let s7 := biasStep st Q7 (7 * o) e7 B
  combineSWith st cc o128 fm
    (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1)
    ((420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1) * o_cc)
    ((420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2) * o_cc)
def biasComb3 (st cc o_cc o128 : ℕ) (fm : List (ℕ × ℕ)) (o B Q2 Q4 Q6 e2 e4 e6 : ℕ) : ℕ :=
  let s2 := biasStep st Q2 (2 * o) e2 B; let s4 := biasStep st Q4 (4 * o) e4 B
  let s6 := biasStep st Q6 (6 * o) e6 B
  combineSWith st cc o128 fm
    (210 * s2.1 + 105 * s4.1 + 70 * s6.1)
    ((210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1) * o_cc)
    ((210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2) * o_cc)
def computeBiasWords (tk : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let st := tierStride tk; let cc := tierCC tk; let D := tierD tk
  let Q := tierJ0 tk + 1; let o := tierO tk; let B := 1 <<< (tierW tk - 1)
  load (repeatBitsBin 20 128 cc 1) fun o_cc =>
  load (repeatBitsBin 20 128 (cc + 1) 1) fun o128 =>
  loadPairList (mkFastMasks D 128) fun fm =>
  load (biasComb4 st cc o_cc o128 fm o B (Q - 1) (Q - 3) (Q - 5) (Q - 7) 0 0 0 0) fun bpL =>
  load (biasComb3 st cc o_cc o128 fm o B Q Q Q 2 4 6) fun bnL =>
  load (biasComb4 st cc o_cc o128 fm o B Q Q Q Q 1 3 5 7) fun bpH =>
  load (biasComb3 st cc o_cc o128 fm o B (Q - 2) (Q - 4) (Q - 6) 0 0 0) fun bnH =>
    (bpL, bnL, bpH, bnH)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cBias524k : CacheVal (computeBiasWords 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cBias262k : CacheVal (computeBiasWords 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cBias131k : CacheVal (computeBiasWords 2) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cBias65k  : CacheVal (computeBiasWords 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def biasValOf : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => cBias524k.val | 1 => cBias262k.val | 2 => cBias131k.val | _ => cBias65k.val
private theorem biasValOf_eq {tk : ℕ} (htk : tk < 4) : biasValOf tk = computeBiasWords tk := by
  interval_cases tk
  · exact cBias524k.eq
  · exact cBias262k.eq
  · exact cBias131k.eq
  · exact cBias65k.eq
def biasFn (tk k b : ℕ) : ℕ := if k * tierO tk ≤ b then 2 ^ (tierW tk - 1) else 0
private theorem biasStep_sum {st Q base e B : ℕ} (hst : st = 1 ∨ st = 2) (hbQ : base ≤ Q) (i : ℕ) :
    let s := biasStep st Q base e B
    s.1 + total (fun b => s.2.1 + st * (b * s.2.2)) i =
      ∑ b ∈ range (Q + st * i), (b + e) * (if base ≤ b then B else 0) := by
  intro s
  induction i with
  | zero =>
    dsimp only [s, biasStep]
    simp only [total, range_zero, sum_empty, Nat.add_zero, Nat.mul_zero]
    conv_rhs => rw [show Q = base + (Q - base) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ range base, (x + e) * (if base ≤ x then B else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [show ¬ base ≤ x by have := mem_range.mp hx; omega]
    rw [hz, Nat.zero_add]
    calc B * ((Q - base) * (base + e) + (Q - base) * (Q - base - 1) / 2)
        = B * (∑ _t ∈ range (Q - base), (base + e) + ∑ t ∈ range (Q - base), t) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]
      _ = ∑ t ∈ range (Q - base), B * ((base + e) + t) := by rw [← Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun t _ => by rw [ite_eq_left (Nat.le_add_right _ _)]; ring
  | succ i ih =>
    have hsucc : total (fun b => s.2.1 + st * (b * s.2.2)) (i + 1) =
        total (fun b => s.2.1 + st * (b * s.2.2)) i + (s.2.1 + st * (i * s.2.2)) :=
      Finset.sum_range_succ _ i
    rw [hsucc, ← Nat.add_assoc, ih]
    dsimp only [s, biasStep]
    rcases hst with rfl | rfl
    · rw [show Q + 1 * (i + 1) = (Q + 1 * i) + 1 by ring, Finset.sum_range_succ,
        ite_eq_left (by omega : base ≤ Q + 1 * i)]; ring
    · rw [show Q + 2 * (i + 1) = (Q + 2 * i) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ite_eq_left (by omega : base ≤ Q + 2 * i), ite_eq_left (by omega : base ≤ Q + 2 * i + 1)]; ring
theorem biasWords_spec {tk : ℕ} (htk : tk < 4) :
    let J := fun i => tierJ0 tk + tierStride tk * i
    let loB := fun k i => ∑ b ∈ range (J i + 1 - k), b * biasFn tk k b
    let hiB := fun k i => ∑ b ∈ range (J i + 1), (b + k) * biasFn tk k b
    let bpLF := fun i => 420 * loB 1 i + 140 * loB 3 i + 84 * loB 5 i + 60 * loB 7 i
    let bnLF := fun i => 210 * hiB 2 i + 105 * hiB 4 i + 70 * hiB 6 i
    let bpHF := fun i => 420 * hiB 1 i + 140 * hiB 3 i + 84 * hiB 5 i + 60 * hiB 7 i
    let bnHF := fun i => 210 * loB 2 i + 105 * loB 4 i + 70 * loB 6 i
    biasValOf tk = (packed 128 (tierNC tk) bpLF, packed 128 (tierNC tk) bnLF,
                    packed 128 (tierNC tk) bpHF, packed 128 (tierNC tk) bnHF) ∧
    (∀ i < tierNC tk, bpLF i ≤ orbitCap tk ∧ bnLF i ≤ orbitCap tk ∧
                      bpHF i ≤ orbitCap tk ∧ bnHF i ≤ orbitCap tk) := by
  intro J loB hiB bpLF bnLF bpHF bnHF
  have htop : tierJ0 tk + tierStride tk * tierCC tk = tierTopBin tk := by interval_cases tk <;> decide
  have hD : tierCC tk ≤ 2 ^ tierD tk := by interval_cases tk <;> decide
  have hcc20 : tierCC tk + 1 < 2 ^ 20 := by interval_cases tk <;> decide
  have hst : tierStride tk = 1 ∨ tierStride tk = 2 := by interval_cases tk <;> decide
  have h7o : 7 * tierO tk + 7 ≤ tierJ0 tk + 1 := by interval_cases tk <;> decide
  have hcap_lt : orbitCap tk < 2 ^ 128 - 1 := by interval_cases tk <;> decide
  have hB_lt : 2 ^ (tierW tk - 1) < 2 ^ tierW tk := Nat.pow_lt_pow_right (by decide) (by interval_cases tk <;> decide)
  have hB28 : 2 ^ (tierW tk - 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by interval_cases tk <;> decide)
  have hbd_sum : ∀ k M e, M ≤ tierTopBin tk + 1 → e ≤ 7 →
      ∑ b ∈ range M, (b + e) * biasFn tk k b ≤ (tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk) := fun k M e hM he => by
    calc ∑ b ∈ range M, (b + e) * biasFn tk k b
        ≤ ∑ _b ∈ range M, (tierTopBin tk + 8) * (1 <<< tierW tk) := Finset.sum_le_sum fun b hb => by
          rw [Nat.one_shiftLeft]; refine Nat.mul_le_mul (by have := mem_range.mp hb; omega) ?_
          unfold biasFn; split_ifs; exact hB_lt.le; exact Nat.zero_le _
      _ = M * ((tierTopBin tk + 8) * (1 <<< tierW tk)) := by simp
      _ ≤ (tierTopBin tk + 8) * ((tierTopBin tk + 8) * (1 <<< tierW tk)) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hcap_all : ∀ i < tierNC tk, bpLF i ≤ orbitCap tk ∧ bnLF i ≤ orbitCap tk ∧
      bpHF i ≤ orbitCap tk ∧ bnHF i ≤ orbitCap tk := fun i hi => by
    have hJi : J i ≤ tierTopBin tk := by
      have := Nat.mul_le_mul_left (tierStride tk) (show i ≤ tierCC tk by unfold tierNC at hi; omega); dsimp only [J]; omega
    have l1 := hbd_sum 1 (J i + 1 - 1) 0 (by omega) (by decide)
    have l3 := hbd_sum 3 (J i + 1 - 3) 0 (by omega) (by decide)
    have l5 := hbd_sum 5 (J i + 1 - 5) 0 (by omega) (by decide)
    have l7 := hbd_sum 7 (J i + 1 - 7) 0 (by omega) (by decide)
    have h1 := hbd_sum 1 (J i + 1) 1 (by omega) (by decide)
    have h3 := hbd_sum 3 (J i + 1) 3 (by omega) (by decide)
    have h5 := hbd_sum 5 (J i + 1) 5 (by omega) (by decide)
    have h7 := hbd_sum 7 (J i + 1) 7 (by omega) (by decide)
    have h2 := hbd_sum 2 (J i + 1) 2 (by omega) (by decide)
    have h4 := hbd_sum 4 (J i + 1) 4 (by omega) (by decide)
    have h6 := hbd_sum 6 (J i + 1) 6 (by omega) (by decide)
    have l2 := hbd_sum 2 (J i + 1 - 2) 0 (by omega) (by decide)
    have l4 := hbd_sum 4 (J i + 1 - 4) 0 (by omega) (by decide)
    have l6 := hbd_sum 6 (J i + 1 - 6) 0 (by omega) (by decide)
    simp only [Nat.add_zero] at l1 l3 l5 l7 l2 l4 l6
    have horb : orbitCap tk = 704 * ((tierTopBin tk + 8) * (tierTopBin tk + 8) * (1 <<< tierW tk)) := by unfold orbitCap; ring
    rw [horb]; dsimp only [bpLF, bnLF, bpHF, bnHF, loB, hiB]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have ho_cc : repeatBitsBin 20 128 (tierCC tk) 1 = packed 128 (tierCC tk) (fun _ => 1) :=
    repeatBitsBin_eq 20 128 (tierCC tk) 1 (by decide) (by decide) (by omega)
  have ho128 : repeatBitsBin 20 128 (tierCC tk + 1) 1 = ones 128 (tierCC tk + 1) := by
    rw [repeatBitsBin_eq 20 128 (tierCC tk + 1) 1 (by decide) (by decide) hcc20, ones_eq 128 (tierCC tk + 1) (by decide)]
  have hcomb : ∀ (f : ℕ → ℕ) (low cY cC : ℕ),
      (∀ i ≤ tierCC tk, low + total (fun b => cY + tierStride tk * (b * cC)) i = f i) →
      f (tierCC tk) ≤ orbitCap tk → cC < 2 ^ 128 →
      combineSWith (tierStride tk) (tierCC tk) (repeatBitsBin 20 128 (tierCC tk + 1) 1)
        (mkFastMasks (tierD tk) 128) low (cY * repeatBitsBin 20 128 (tierCC tk) 1) (cC * repeatBitsBin 20 128 (tierCC tk) 1) =
      packed 128 (tierNC tk) f := by
    intro f low cY cC hsum hcapF hcC
    have hsm : total (fun b => cY + tierStride tk * (b * cC)) (tierCC tk) < 2 ^ 128 - 1 := by
      have := hsum (tierCC tk) le_rfl; omega
    unfold combineSWith
    rw [load_eq, load_eq, load_eq, load_eq, fastWith_eq (tierD tk) 128 _ (by decide), prefixWF_eq, ho128, ho_cc,
      scale_pack, scale_pack]
    simp only [Nat.mul_one]
    change combineS (tierStride tk) 128 (tierCC tk) (tierD tk) low (packed 128 (tierCC tk) (fun _ => cY)) (packed 128 (tierCC tk) (fun _ => cC)) = _
    rw [combineS_eq (by decide) hD low _ _ (fun _ _ => hcC) hsm]
    exact pack_congr 128 (tierNC tk) fun i hi => hsum i (by unfold tierNC at hi; omega)
  refine ⟨?_, hcap_all⟩
  rw [biasValOf_eq htk]; unfold computeBiasWords; simp only [load_eq, loadPairList_eq]
  have hB1 : 1 <<< (tierW tk - 1) = 2 ^ (tierW tk - 1) := Nat.one_shiftLeft _
  have hst2 : tierStride tk ≤ 2 := by omega
  have hcC4 : (420 * (tierStride tk * 2 ^ (tierW tk - 1)) + 140 * (tierStride tk * 2 ^ (tierW tk - 1)) +
      84 * (tierStride tk * 2 ^ (tierW tk - 1)) + 60 * (tierStride tk * 2 ^ (tierW tk - 1))) < 2 ^ 128 := by
    have : tierStride tk * 2 ^ (tierW tk - 1) ≤ 2 * 2 ^ 28 := Nat.mul_le_mul hst2 hB28; omega
  have hcC3 : (210 * (tierStride tk * 2 ^ (tierW tk - 1)) + 105 * (tierStride tk * 2 ^ (tierW tk - 1)) +
      70 * (tierStride tk * 2 ^ (tierW tk - 1))) < 2 ^ 128 := by
    have : tierStride tk * 2 ^ (tierW tk - 1) ≤ 2 * 2 ^ 28 := Nat.mul_le_mul hst2 hB28; omega
  have hS : ∀ k Q e i, k * tierO tk ≤ Q →
      let s := biasStep (tierStride tk) Q (k * tierO tk) e (2 ^ (tierW tk - 1))
      s.1 + total (fun b => s.2.1 + tierStride tk * (b * s.2.2)) i =
        ∑ b ∈ range (Q + tierStride tk * i), (b + e) * biasFn tk k b := fun k Q e i hle =>
    biasStep_sum hst hle i
  have hle_k : ∀ k, k ≤ 7 → k * tierO tk ≤ tierJ0 tk + 1 - 7 := fun k hk => by
    have := Nat.mul_le_mul_right (tierO tk) hk; omega
  have hcomb4_sum : ∀ Q1 Q3 Q5 Q7 e1 e3 e5 e7 i,
      1 * tierO tk ≤ Q1 → 3 * tierO tk ≤ Q3 → 5 * tierO tk ≤ Q5 → 7 * tierO tk ≤ Q7 →
      let s1 := biasStep (tierStride tk) Q1 (1 * tierO tk) e1 (2 ^ (tierW tk - 1))
      let s3 := biasStep (tierStride tk) Q3 (3 * tierO tk) e3 (2 ^ (tierW tk - 1))
      let s5 := biasStep (tierStride tk) Q5 (5 * tierO tk) e5 (2 ^ (tierW tk - 1))
      let s7 := biasStep (tierStride tk) Q7 (7 * tierO tk) e7 (2 ^ (tierW tk - 1))
      (420 * s1.1 + 140 * s3.1 + 84 * s5.1 + 60 * s7.1) +
        total (fun b => (420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1) +
          tierStride tk * (b * (420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2))) i =
      420 * (∑ b ∈ range (Q1 + tierStride tk * i), (b + e1) * biasFn tk 1 b) +
      140 * (∑ b ∈ range (Q3 + tierStride tk * i), (b + e3) * biasFn tk 3 b) +
       84 * (∑ b ∈ range (Q5 + tierStride tk * i), (b + e5) * biasFn tk 5 b) +
       60 * (∑ b ∈ range (Q7 + tierStride tk * i), (b + e7) * biasFn tk 7 b) := by
    intro Q1 Q3 Q5 Q7 e1 e3 e5 e7 i h1 h3 h5 h7 s1 s3 s5 s7
    rw [← hS 1 Q1 e1 i h1, ← hS 3 Q3 e3 i h3, ← hS 5 Q5 e5 i h5, ← hS 7 Q7 e7 i h7]
    have hsplit : total (fun b => (420 * s1.2.1 + 140 * s3.2.1 + 84 * s5.2.1 + 60 * s7.2.1) +
        tierStride tk * (b * (420 * s1.2.2 + 140 * s3.2.2 + 84 * s5.2.2 + 60 * s7.2.2))) i =
        420 * total (fun b => s1.2.1 + tierStride tk * (b * s1.2.2)) i +
        140 * total (fun b => s3.2.1 + tierStride tk * (b * s3.2.2)) i +
         84 * total (fun b => s5.2.1 + tierStride tk * (b * s5.2.2)) i +
         60 * total (fun b => s7.2.1 + tierStride tk * (b * s7.2.2)) i := by
      simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]; dsimp only [s1, s3, s5, s7]; ring
  have hcomb3_sum : ∀ Q2 Q4 Q6 e2 e4 e6 i,
      2 * tierO tk ≤ Q2 → 4 * tierO tk ≤ Q4 → 6 * tierO tk ≤ Q6 →
      let s2 := biasStep (tierStride tk) Q2 (2 * tierO tk) e2 (2 ^ (tierW tk - 1))
      let s4 := biasStep (tierStride tk) Q4 (4 * tierO tk) e4 (2 ^ (tierW tk - 1))
      let s6 := biasStep (tierStride tk) Q6 (6 * tierO tk) e6 (2 ^ (tierW tk - 1))
      (210 * s2.1 + 105 * s4.1 + 70 * s6.1) +
        total (fun b => (210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1) +
          tierStride tk * (b * (210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2))) i =
      210 * (∑ b ∈ range (Q2 + tierStride tk * i), (b + e2) * biasFn tk 2 b) +
      105 * (∑ b ∈ range (Q4 + tierStride tk * i), (b + e4) * biasFn tk 4 b) +
       70 * (∑ b ∈ range (Q6 + tierStride tk * i), (b + e6) * biasFn tk 6 b) := by
    intro Q2 Q4 Q6 e2 e4 e6 i h2 h4 h6 s2 s4 s6
    rw [← hS 2 Q2 e2 i h2, ← hS 4 Q4 e4 i h4, ← hS 6 Q6 e6 i h6]
    have hsplit : total (fun b => (210 * s2.2.1 + 105 * s4.2.1 + 70 * s6.2.1) +
        tierStride tk * (b * (210 * s2.2.2 + 105 * s4.2.2 + 70 * s6.2.2))) i =
        210 * total (fun b => s2.2.1 + tierStride tk * (b * s2.2.2)) i +
        105 * total (fun b => s4.2.1 + tierStride tk * (b * s4.2.2)) i +
         70 * total (fun b => s6.2.1 + tierStride tk * (b * s6.2.2)) i := by
      simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]; dsimp only [s2, s4, s6]; ring
  have hcc_lt : tierCC tk < tierNC tk := by unfold tierNC; omega
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · unfold biasComb4; rw [hB1]
    exact hcomb bpLF _ _ _ (fun i _ => by
      rw [hcomb4_sum _ _ _ _ 0 0 0 0 i (by have := hle_k 1 (by decide); omega) (by have := hle_k 3 (by decide); omega)
        (by have := hle_k 5 (by decide); omega) (by have := hle_k 7 (by decide); omega)]
      dsimp only [bpLF, loB, J]; simp only [Nat.add_zero]
      rw [show tierJ0 tk + 1 - 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 1 by omega,
        show tierJ0 tk + 1 - 3 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 3 by omega,
        show tierJ0 tk + 1 - 5 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 5 by omega,
        show tierJ0 tk + 1 - 7 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 7 by omega])
      (hcap_all (tierCC tk) hcc_lt).1 (by simpa [biasStep] using hcC4)
  · unfold biasComb3; rw [hB1]
    exact hcomb bnLF _ _ _ (fun i _ => by
      rw [hcomb3_sum _ _ _ 2 4 6 i (by have := hle_k 2 (by decide); omega) (by have := hle_k 4 (by decide); omega)
        (by have := hle_k 6 (by decide); omega)]
      dsimp only [bnLF, hiB, J]
      rw [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.1 (by simpa [biasStep] using hcC3)
  · unfold biasComb4; rw [hB1]
    exact hcomb bpHF _ _ _ (fun i _ => by
      rw [hcomb4_sum _ _ _ _ 1 3 5 7 i (by have := hle_k 1 (by decide); omega) (by have := hle_k 3 (by decide); omega)
        (by have := hle_k 5 (by decide); omega) (by have := hle_k 7 (by decide); omega)]
      dsimp only [bpHF, hiB, J]
      rw [show tierJ0 tk + 1 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.2.1 (by simpa [biasStep] using hcC4)
  · unfold biasComb3; rw [hB1]
    exact hcomb bnHF _ _ _ (fun i _ => by
      rw [hcomb3_sum _ _ _ 0 0 0 i (by have := hle_k 2 (by decide); omega) (by have := hle_k 4 (by decide); omega)
        (by have := hle_k 6 (by decide); omega)]
      dsimp only [bnHF, loB, J]; simp only [Nat.add_zero]
      rw [show tierJ0 tk + 1 - 2 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 2 by omega,
        show tierJ0 tk + 1 - 4 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 4 by omega,
        show tierJ0 tk + 1 - 6 + tierStride tk * i = tierJ0 tk + tierStride tk * i + 1 - 6 by omega])
      (hcap_all (tierCC tk) hcc_lt).2.2.2 (by simpa [biasStep] using hcC3)
end Task4791Tiers
