import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.ModCommon3
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Base
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Tree

namespace A27AHist17
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AIntegerNode A27AScale17Edges A27AModCommon

noncomputable section

/-! ### Analytic scalar guard (`sp k < capVal` deduced directly from `A27AHist16.scalar_cap`) -/

abbrev capVal : ℕ := 4 * A27AHist16.capVal

private theorem logBin_div_mult (n : ℕ) : logBin n / 2 = A27AScale16Edges.logBin n := by
  unfold logBin A27AScale16Edges.logBin
  have h2 : (131072 : ℝ) * Real.log (n : ℝ) = 2 * (65536 * Real.log (n : ℝ)) := by ring
  rw [h2]
  by_cases hx : 0 ≤ (65536 : ℝ) * Real.log (n : ℝ)
  · set a := ⌊(65536 : ℝ) * Real.log (n : ℝ)⌋₊
    have hlo : (2 * a : ℕ) ≤ ⌊2 * ((65536 : ℝ) * Real.log (n : ℝ))⌋₊ := by
      rw [Nat.le_floor_iff (by linarith)]
      have ha := Nat.floor_le hx
      push_cast; linarith
    have hhi : ⌊2 * ((65536 : ℝ) * Real.log (n : ℝ))⌋₊ < 2 * a + 2 := by
      rw [Nat.floor_lt (by linarith)]
      have ha := Nat.lt_floor_add_one ((65536 : ℝ) * Real.log (n : ℝ))
      push_cast; linarith
    omega
  · have hx' := not_le.mp hx
    rw [Nat.floor_of_nonpos (le_of_lt hx'), Nat.floor_of_nonpos (by linarith)]

theorem scalar_cap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i < len k,
    (sp B0 (fun m => logBin m - origin) k).coeff i < capVal := by
  intro k hk1 hk7 i hi
  let fCur : ℕ → ℕ := fun m => logBin m - origin
  let f16 : ℕ → ℕ := fun m => A27AScale16Edges.logBin m - A27AHist16.origin
  have hf_div : ∀ a : A27AAtomTuples.Atom B0, fCur (A27AAtomTuples.value a) / 2 = f16 (A27AAtomTuples.value a) := fun a => by
    dsimp only [fCur, f16, origin, A27AHist16.origin]
    have hd := logBin_div_mult (A27AAtomTuples.value a)
    have hge := atom_ge_origin a
    dsimp only [origin] at hge
    omega
  have hidx_bounds : ∀ t : Fin k → A27AAtomTuples.Atom B0,
      2 * A27AAtomTuples.index f16 t ≤ A27AAtomTuples.index fCur t ∧
      A27AAtomTuples.index fCur t ≤ 2 * A27AAtomTuples.index f16 t + 1 * k := fun t => by
    unfold A27AAtomTuples.index
    have hlo : ∑ r : Fin k, 2 * f16 (A27AAtomTuples.value (t r)) ≤ ∑ r : Fin k, fCur (A27AAtomTuples.value (t r)) :=
      Finset.sum_le_sum fun r _ => by have := hf_div (t r); omega
    have hhi : ∑ r : Fin k, fCur (A27AAtomTuples.value (t r)) ≤ ∑ r : Fin k, (2 * f16 (A27AAtomTuples.value (t r)) + 1) :=
      Finset.sum_le_sum fun r _ => by have := hf_div (t r); omega
    rw [← Finset.mul_sum] at hlo
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm k 1] at hhi
    exact ⟨hlo, hhi⟩
  let S : Finset ℕ := Finset.Icc (i / 2 - 3) (i / 2)
  have hS_ne : S.Nonempty := ⟨i / 2, Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩
  have hS_card : S.card ≤ 4 := by
    dsimp only [S]; rw [Nat.card_Icc]; omega
  have hlen16 : i / 2 < A27AHist16.len k := by
    interval_cases k <;> (simp only [len, A27AHist16.len] at hi ⊢; omega)
  have hle_sum : (sp B0 fCur k).coeff i ≤ ∑ u ∈ S, (sp B0 f16 k).coeff u := by
    simp only [sp_coeff, A27ABinTransfer.count_tuples, Nat.mod_one, and_true]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro t _
    by_cases hhit : A27AAtomTuples.index fCur t = i
    · have hb := hidx_bounds t
      have hmem : A27AAtomTuples.index f16 t ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left hhit, Finset.sum_eq_single (A27AAtomTuples.index f16 t)]
      · simp
      · intro u _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right hhit]; exact Nat.zero_le _
  have hlt_each : ∀ u ∈ S, (sp B0 f16 k).coeff u < A27AHist16.capVal := fun u hu => by
    have hu_le : u ≤ i / 2 := (Finset.mem_Icc.mp hu).2
    exact A27AHist16.scalar_cap k hk1 hk7 u (lt_of_le_of_lt hu_le hlen16)
  have hsum_lt : ∑ u ∈ S, (sp B0 f16 k).coeff u < ∑ _u ∈ S, A27AHist16.capVal :=
    Finset.sum_lt_sum_of_nonempty hS_ne hlt_each
  rw [Finset.sum_const, smul_eq_mul] at hsum_lt
  have hcap_le : S.card * A27AHist16.capVal ≤ capVal :=
    Nat.mul_le_mul_right _ hS_card
  exact lt_of_le_of_lt hle_sum (lt_of_lt_of_le hsum_lt hcap_le)


def lenBits (k : ℕ) : ℕ := 24 * len k

theorem dec7_lenBits : Dec7 lenBits := by
  unfold Dec7 lenBits len; decide

abbrev bV (k : ℕ) : ℕ := ones 24 (len k) * 2 ^ 23
abbrev mW_ext : ℕ := A27AW96.mask96 ((len 2 + 3) / 4) 24
abbrev mR_ext : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1
def blkL (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i) x
def blkH (x i : ℕ) : ℕ := getLane (96 * nodes) (2 * i + 1) x

def extractLeafWin (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : LeafWin :=
  extractLeafWinG (4 * start) origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

def finishLeafWin (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (lw : LeafWin) : ℕ × ℕ :=
  finishLeafWinG nodes (4 * start) origin (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 m96 ones96 ramp96 fMasks lw

def coordStep (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  coordStepG start nodes deg origin (len 1) (len 2) (len 3) (len 4) (len 5) (len 6) (len 7)
    biasLoPack.1 biasHiPack.1 b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

theorem finishLeafWin_extract_cast {M96 mLow winMask m96 ones96 ramp96 : ℕ}
    {fMasks : List ℕ}
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hmLow : mLow = A27AW96.mask96 ((len 2 + 3) / 4) 24)
    (hwinMask : winMask = Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nodes + 1) + 8))) 1)
    (hm96 : m96 = A27AW96.mask96 (nodes + 1) 24)
    (hones96 : ones96 = ones 96 nodes)
    (hfMasks : fMasks = fastMasksAux 96 deg 1)
    (hramp96 : ramp96 = fastApply ones96 fMasks 0)
    (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    let p := finishLeafWin m96 ones96 ramp96 fMasks (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    let q := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) = ((q.1 : ℕ) : ZMod M96) ∧
    ((p.2 : ℕ) : ZMod M96) = ((q.2 : ℕ) : ZMod M96) := by
  unfold finishLeafWin extractLeafWin coordStep coordStepG
  exact finishLeafWinG_extract_cast (r := 0) (st := start) (nd := nodes) (d := deg) (orig := origin)
    (l1 := len 1) (l2 := len 2) (l3 := len 3) (l4 := len 4) (l5 := len 5) (l6 := len 6) (l7 := len 7)
    (L := (len 2 + 3) / 4) (biasLo := biasLoPack.1) (biasHi := biasHiPack.1)
    (Nat.zero_le _) hM96 hmLow hwinMask hm96 hones96 hfMasks hramp96
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m96D : { x : ℕ // x = A27AW96.mask96 (nodes + 1) 24 } := by refine ⟨?v, haveI _x : ?v = A27AW96.mask96 (nodes + 1) 24 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ones96D : { x : ℕ // x = ones 96 nodes } := by refine ⟨?v, haveI _x : ?v = ones 96 nodes := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def fMasksD : { xs : List ℕ // xs = fastMasksAux 96 deg 1 } := by refine ⟨?v, ?h⟩; case h => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ramp96D : { x : ℕ // x = fastLetChunks 15 3 0 ones96D.1 } := by refine ⟨?v, haveI _x : ?v = fastLetChunks 15 3 0 ones96D.1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

theorem ramp96D_eq : ramp96D.1 = fastApply ones96D.1 fMasksD.1 0 := by
  rw [ramp96D.2, ones96D.2, fMasksD.2]
  exact rampChunks_eq (by decide) (by decide)

theorem sum_count_le_sp {q sz k t : ℕ} (res : ℕ → ℕ)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) ≤ (sp B0 (fun m => logBin m - origin) k).coeff t := by
  have h1 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) =
      ∑ c ∈ range sz, count q B0 (fun m => logBin m - origin) k (res c) t :=
    Finset.sum_congr rfl fun c _ => (count_shift logBin atom_ge_origin).symm
  rw [h1, sp_coeff, count_tuples]; simp_rw [count_tuples]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro tup _
  by_cases hi : A27AAtomTuples.index (fun m => logBin m - origin) tup = t
  · simp only [hi, Nat.mod_one, true_and, ite_true]
    by_cases hex : ∃ c ∈ range sz, A27AAtomTuples.product tup % q = res c % q
    · obtain ⟨c0, hc0, heq⟩ := hex
      rw [Finset.sum_eq_single c0]
      · simp [heq]
      · intro c hc hne
        have hneq : A27AAtomTuples.product tup % q ≠ res c % q := by
          intro h2; have := heq.symm.trans h2
          rw [Nat.mod_eq_of_lt (hres_lt c0 (mem_range.mp hc0)), Nat.mod_eq_of_lt (hres_lt c (mem_range.mp hc))] at this
          exact hne (hres_inj c0 (mem_range.mp hc0) c (mem_range.mp hc) this).symm
        simp [hneq]
      · intro h; exact absurd hc0 h
    · push Not at hex; rw [Finset.sum_eq_zero fun c hc => by simp [hex c hc]]; exact Nat.zero_le 1
  · simp [hi]

theorem signed_sum_lt {q sz k t : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (ht : t < len k)
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q) :
    |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ) := by
  have h1 : |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| ≤
      ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
    calc |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)|
        ≤ ∑ c ∈ range sz, |sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ) := by
          apply Finset.sum_le_sum; intro c hc
          have habs : |(count q B0 logBin k (res c) (k * origin + t) : ℤ)| = (count q B0 logBin k (res c) (k * origin + t) : ℤ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, habs]
          have hsc := hsgn c (mem_range.mp hc)
          nlinarith [Nat.cast_nonneg (α := ℤ) (count q B0 logBin k (res c) (k * origin + t))]
  have h2 : ∑ c ∈ range sz, count q B0 logBin k (res c) (k * origin + t) < 2 ^ 23 :=
    (sum_count_le_sp res hres_inj hres_lt).trans_lt ((scalar_cap k hk1 hk7 t ht).trans (by decide))
  have h2z : (∑ c ∈ range sz, (count q B0 logBin k (res c) (k * origin + t) : ℤ)) < (2 ^ 23 : ℤ) := by exact_mod_cast h2
  linarith

theorem eval_sum_cast {q : ℕ} (G : GroupSpec q) (sgn : ℕ → ℤ) (k : ℕ) {M : ℕ} (hM : M = 2 ^ lenBits k) :
    ∑ c ∈ range G.size, (sgn c : ZMod M) *
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M) =
    ∑ t ∈ range (len k),
      ((∑ c ∈ range G.size, sgn c * (count q B0 logBin k (G.res c) (k * origin + t) : ℤ)) : ZMod M) *
        ((2 ^ 24 : ℕ) : ZMod M) ^ t := by
  have hM' : M = 2 ^ (24 * len k) := hM; subst hM'
  have h1 : ∀ c ∈ range G.size,
      (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod (2 ^ (24 * len k))) =
      ∑ t ∈ range (len k), ((count q B0 logBin k (G.res c) (k * origin + t) : ℕ) : ZMod (2 ^ (24 * len k))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * len k))) ^ t := fun c hc => by
    rw [eval_mod_pow_eq_sum]; apply Finset.sum_congr rfl; intro t _
    rw [tp_coeff G B0 _ k c t (mem_range.mp hc), count_shift logBin atom_ge_origin]
  rw [Finset.sum_congr rfl fun c hc => by rw [h1 c hc]]
  simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro c _
  simp only [Int.cast_natCast]; ring

theorem hcov_k (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (i : ℕ) (hi : i < nodes) :
    4 * (start + i) + 1 - k * origin ≤ len k ∨ k * (topBin - origin) < len k := by
  interval_cases k
  · exact Or.inr (by decide)
  all_goals exact Or.inl (by simp only [start, nodes, origin, len] at hi ⊢; omega)

theorem stride_step_M {q sz k m n nd M1 M96 z : ℕ}
    (hk : 1 ≤ k) (hb : blocks ≤ 7000000) (hrange : start + nd ≤ blocks)
    (hnodes : nd + 1 ≤ 7000000) (hdeg : nd ≤ 2 ^ deg)
    (hs : k ≤ 4 * start) (hn : n ≤ 25000000)
    (hM1 : M1 = 2 ^ m) (hm : m = 24 * n) (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hcov : ∀ i < nd, 4 * (start + i) + 1 - k * origin ≤ n ∨ k * (topBin - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod M1) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (count q B0 logBin k (res c) (k * origin + t) : ℤ)) : ZMod M1) *
        ((2 ^ 24 : ℕ) : ZMod M1) ^ t) :
    ((A27AStride4Fast.stride4Let start nd deg (k * origin) k 0 n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) k 0 (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowLoGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) ∧
    ((A27AStride4Fast.stride4Let start nd deg (k * origin) 0 k n (md (24 * n) (Nat.add z (ones 24 n * 2 ^ 23))) : ℕ) : ZMod M96) -
        ((stride4 start nd blocks deg (k * origin) 0 k (ones 24 n * 2 ^ 23) : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) *
        (∑ i ∈ range nd, ((rowHiGen q B0 logBin k (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) := by
  subst hm; subst hM1; subst hM96
  exact A27AStride4Fast.stride4Let_unbias_sub_cast (blocks := blocks) hk hb hrange hnodes hdeg hs hn
    logBin res sgn atom_ge_origin atom_le_topBin hcov hbd hz

theorem combine_M {q sz nd M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nd))
    (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    {biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
      bL1 bU1 bL2 bU2 bL3 bU3 bL4 bU4 bL5 bU5 bL6 bU6 bL7 bU7 : ℕ}
    (hbiasLo : ((biasLo : ℕ) : ZMod M96) =
      420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7)
    (hbiasHi : ((biasHi : ℕ) : ZMod M96) =
      420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7)
    (h1 : ((L1 : ℕ) : ZMod M96) - bL1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U1 : ℕ) : ZMod M96) - bU1 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 1 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h2 : ((L2 : ℕ) : ZMod M96) - bL2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U2 : ℕ) : ZMod M96) - bU2 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 2 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h3 : ((L3 : ℕ) : ZMod M96) - bL3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U3 : ℕ) : ZMod M96) - bU3 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 3 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h4 : ((L4 : ℕ) : ZMod M96) - bL4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U4 : ℕ) : ZMod M96) - bU4 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 4 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h5 : ((L5 : ℕ) : ZMod M96) - bL5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U5 : ℕ) : ZMod M96) - bU5 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 5 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h6 : ((L6 : ℕ) : ZMod M96) - bL6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U6 : ℕ) : ZMod M96) - bU6 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 6 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i)
    (h7 : ((L7 : ℕ) : ZMod M96) - bL7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowLoGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
      ((U7 : ℕ) : ZMod M96) - bU7 = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((rowHiGen q B0 logBin 7 (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) :
    let p := combineNode nd biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) = ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nd, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hM96; exact coord_combine_cast logBin res sgn hbiasLo hbiasHi h1 h2 h3 h4 h5 h6 h7

set_option maxHeartbeats 4000000 in
theorem coordStep_cast {q sz M1 M2 M3 M4 M5 M6 M7 M96 : ℕ} (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hsgn : ∀ c < sz, |sgn c| ≤ 1)
    (hres_inj : ∀ a < sz, ∀ b < sz, res a = res b → a = b)
    (hres_lt : ∀ c < sz, res c < q)
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6)
    (hM7 : M7 = 2 ^ lenBits 7) (hM96 : M96 = 2 ^ (96 * nodes))
    {b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hb1 : b1 = ones 24 (len 1) * 2 ^ 23) (hb2 : b2 = ones 24 (len 2) * 2 ^ 23)
    (hb3 : b3 = ones 24 (len 3) * 2 ^ 23) (hb4 : b4 = ones 24 (len 4) * 2 ^ 23)
    (hb5 : b5 = ones 24 (len 5) * 2 ^ 23) (hb6 : b6 = ones 24 (len 6) * 2 ^ 23)
    (hb7 : b7 = ones 24 (len 7) * 2 ^ 23)
    {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = ∑ t ∈ range (len 1), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 1 (res c) (1 * origin + t) : ℤ)) : ZMod M1) * ((2 ^ 24 : ℕ) : ZMod M1) ^ t)
    (hz2 : ((z2 : ℕ) : ZMod M2) = ∑ t ∈ range (len 2), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 2 (res c) (2 * origin + t) : ℤ)) : ZMod M2) * ((2 ^ 24 : ℕ) : ZMod M2) ^ t)
    (hz3 : ((z3 : ℕ) : ZMod M3) = ∑ t ∈ range (len 3), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 3 (res c) (3 * origin + t) : ℤ)) : ZMod M3) * ((2 ^ 24 : ℕ) : ZMod M3) ^ t)
    (hz4 : ((z4 : ℕ) : ZMod M4) = ∑ t ∈ range (len 4), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 4 (res c) (4 * origin + t) : ℤ)) : ZMod M4) * ((2 ^ 24 : ℕ) : ZMod M4) ^ t)
    (hz5 : ((z5 : ℕ) : ZMod M5) = ∑ t ∈ range (len 5), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 5 (res c) (5 * origin + t) : ℤ)) : ZMod M5) * ((2 ^ 24 : ℕ) : ZMod M5) ^ t)
    (hz6 : ((z6 : ℕ) : ZMod M6) = ∑ t ∈ range (len 6), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 6 (res c) (6 * origin + t) : ℤ)) : ZMod M6) * ((2 ^ 24 : ℕ) : ZMod M6) ^ t)
    (hz7 : ((z7 : ℕ) : ZMod M7) = ∑ t ∈ range (len 7), ((∑ c ∈ range sz, sgn c * (count q B0 logBin 7 (res c) (7 * origin + t) : ℤ)) : ZMod M7) * ((2 ^ 24 : ℕ) : ZMod M7) ^ t) :
    let p := coordStep b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
    ((p.2 : ℕ) : ZMod M96) =
      ∑ c ∈ range sz, (sgn c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i := by
  subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6; subst hb7
  unfold coordStep coordStepG coordStepPhaseG stride4PhaseLet; simp only [bindN_eq, Nat.sub_zero, Nat.add_zero]
  have s1 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM1 rfl hM96 res sgn (hcov_k 1 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz1
  have s2 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM2 rfl hM96 res sgn (hcov_k 2 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz2
  have s3 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM3 rfl hM96 res sgn (hcov_k 3 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz3
  have s4 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM4 rfl hM96 res sgn (hcov_k 4 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz4
  have s5 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM5 rfl hM96 res sgn (hcov_k 5 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz5
  have s6 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM6 rfl hM96 res sgn (hcov_k 6 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz6
  have s7 := stride_step_M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM7 rfl hM96 res sgn (hcov_k 7 (by decide) (by decide)) (fun t ht => signed_sum_lt (by decide) (by decide) ht res sgn hsgn hres_inj hres_lt) hz7
  exact combine_M hM96 res sgn (biasLo_cast hM96.dvd) (biasHi_cast hM96.dvd) s1 s2 s3 s4 s5 s6 s7

def stepL (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  bindLW (extractLeafWin mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    (finishLeafWin m96 ones96 ramp96 fMasks)

private theorem withCtx {P : Prop}
    (h : ∀ M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7,
      M1 = 2 ^ lenBits 1 → M2 = 2 ^ lenBits 2 → M3 = 2 ^ lenBits 3 → M4 = 2 ^ lenBits 4 →
      M5 = 2 ^ lenBits 5 → M6 = 2 ^ lenBits 6 → M7 = 2 ^ lenBits 7 →
      mLow = mW_ext → winMask = mR_ext →
      bb1 = bV 1 → bb2 = bV 2 → bb3 = bV 3 → bb4 = bV 4 → bb5 = bV 5 → bb6 = bV 6 → bb7 = bV 7 → P) : P :=
  h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

abbrev sumK {q : ℕ} (G : GroupSpec q) (k M : ℕ) (sgnF : ℕ → ℤ) : ZMod M :=
  ∑ c ∈ range G.size, (sgnF c : ZMod M) *
    (((tp G B0 (fun m => logBin m - origin) k c).eval (2 ^ 24) : ℕ) : ZMod M)

abbrev tPair {q : ℕ} (G : GroupSpec q) (M96 : ℕ) (sgnF : ℕ → ℤ) (lo hi : ℕ) : Prop :=
  ((lo : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortLoGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i ∧
  ((hi : ℕ) : ZMod M96) = ∑ c ∈ range G.size, (sgnF c : ZMod M96) * ∑ i ∈ range nodes, ((shortHiGen q B0 logBin (G.res c) (4 * (start + i)) : ℤ) : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i

theorem mkLaneS {q M96 M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 blkV : ℕ}
    {L : List (ℕ × ℕ)} (G : GroupSpec q)
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (hmLow : mLow = mW_ext) (hwinMask : winMask = mR_ext)
    (hbV1 : bb1 = bV 1) (hbV2 : bb2 = bV 2) (hbV3 : bb3 = bV 3) (hbV4 : bb4 = bV 4)
    (hbV5 : bb5 = bV 5) (hbV6 : bb6 = bV 6) (hbV7 : bb7 = bV 7)
    (hblk : blkV = packPairs (96 * nodes) L) (i : ℕ) (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = sumK G 1 M1 sgnF)
    (hz2 : ((z2 : ℕ) : ZMod M2) = sumK G 2 M2 sgnF)
    (hz3 : ((z3 : ℕ) : ZMod M3) = sumK G 3 M3 sgnF)
    (hz4 : ((z4 : ℕ) : ZMod M4) = sumK G 4 M4 sgnF)
    (hz5 : ((z5 : ℕ) : ZMod M5) = sumK G 5 M5 sgnF)
    (hz6 : ((z6 : ℕ) : ZMod M6) = sumK G 6 M6 sgnF)
    (hz7 : ((z7 : ℕ) : ZMod M7) = sumK G 7 M7 sgnF)
    (hi : i < L.length)
    (hp : getP L i = stepL m96D.1 ones96D.1 ramp96D.1 fMasksD.1 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 z1 z2 z3 z4 z5 z6 z7) :
    tPair G M96 sgnF (blkL blkV i) (blkH blkV i) := by
  have hbp := blkP_cast hM96 hblk hi
  rw [hp] at hbp; unfold stepL at hbp; simp only [bindLW_eq] at hbp
  have hfe := finishLeafWin_extract_cast hM96 hmLow hwinMask m96D.2 ones96D.2 fMasksD.2 ramp96D_eq bb1 bb2 bb3 bb4 bb5 bb6 bb7 z1 z2 z3 z4 z5 z6 z7
  have hcs := coordStep_cast G.res sgnF hsgn G.res_inj G.res_lt hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM96 hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
    (hz1.trans (eval_sum_cast G sgnF 1 hM1)) (hz2.trans (eval_sum_cast G sgnF 2 hM2))
    (hz3.trans (eval_sum_cast G sgnF 3 hM3)) (hz4.trans (eval_sum_cast G sgnF 4 hM4))
    (hz5.trans (eval_sum_cast G sgnF 5 hM5)) (hz6.trans (eval_sum_cast G sgnF 6 hM6))
    (hz7.trans (eval_sum_cast G sgnF 7 hM7))
  exact ⟨hbp.1.trans (hfe.1.trans hcs.1), hbp.2.trans (hfe.2.trans hcs.2)⟩

theorem shortBox_abs_q (q phi : ℕ) (hphi : q.totient = phi)
    (hfit : (phi : ℤ) * (1089 * (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (k : ℕ) (hk : k < nodes) (a : ℕ) :
    |(q.totient : ℤ) * shortLoGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) ∧
    |(q.totient : ℤ) * shortHiGen q B0 logBin a (4 * (start + k))| < (2 ^ 86 : ℤ) := by
  rw [hphi]
  have hfit_k : (phi : ℤ) * (1089 * (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ) := by
    have hm : (4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal ≤ (4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hmz : (((4 * (start + k) + 1) * (4 * (start + k) + 7) * capVal : ℕ) : ℤ) ≤ (((4 * (start + nodes) + 1) * (4 * (start + nodes) + 7) * capVal : ℕ) : ℤ) := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℤ) phi]
  apply shortBox_abs_of_scalar logBin hfit_k atom_ge_origin
  intro m hm1 hm7 t ht
  by_cases h1 : m = 1
  · subst h1
    by_cases hlt : t < len 1
    · exact scalar_cap 1 (by decide) (by decide) t hlt
    · rw [sp_coeff, count_shift logBin atom_ge_origin, Nat.one_mul,
          count_zero_of_gt logBin atom_le_topBin (by simp only [len, origin, topBin] at hlt ⊢; omega)]
      decide
  · have hlt : t < len m := by
      interval_cases m
      · exact absurd rfl h1
      all_goals (simp only [len, start, nodes, origin] at hk ht ⊢; omega)
    exact scalar_cap m hm1 hm7 t hlt

def runSDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => natOps N) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1 v2 v3 v4 v5 v6 v7) fun p0 => [p0]

def runQiDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => qiOps (natOps N)) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1.1 v2.1 v3.1 v4.1 v5.1 v6.1 v7.1) fun p0 =>
  bindP (lp v1.2 v2.2 v3.2 v4.2 v5.2 v6.2 v7.2) fun p1 => [p0, p1]

def runQwDirect (m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (x : ℕ × ℕ) : List (ℕ × ℕ) :=
  bindN mW_ext fun mLow =>
  bindN mR_ext fun winMask =>
  bindN (bV 1) fun b1 => bindN (bV 2) fun b2 => bindN (bV 3) fun b3 =>
  bindN (bV 4) fun b4 => bindN (bV 5) fun b5 => bindN (bV 6) fun b6 => bindN (bV 7) fun b7 =>
  chain7 (fun N => qwOps (natOps N)) lenBits x fun v1 v2 v3 v4 v5 v6 v7 =>
  let lp := stepL m96 ones96 ramp96 fMasks mLow winMask b1 b2 b3 b4 b5 b6 b7
  bindP (lp v1.1 v2.1 v3.1 v4.1 v5.1 v6.1 v7.1) fun p0 =>
  bindP (lp v1.2 v2.2 v3.2 v4.2 v5.2 v6.2 v7.2) fun p1 => [p0, p1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_S {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1)
    (x : ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runSDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : ZMod M), z = (x : ZMod M) ^ k → z = sumK G k M sgn0) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runSDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => ZMod M) (fun N => natOps N) (fun M => fun z : ℕ => (z : ZMod M)) lenBits dec7_lenBits (fun N M hM => natGood hM) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact mL 0 sgn0 hsgn0 hvk1 hvk2 hvk3 hvk4 hvk5 hvk6 hvk7 (by change 0 < 1; decide) rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_Qi {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 sgn1 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1) (hsgn1 : ∀ c < G.size, |sgn1 c| ≤ 1)
    (x : ℕ × ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runQiDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qi (ZMod M)), z = castI (fun z : ℕ => (z : ZMod M)) x ^ k → z.re = sumK G k M sgn0 ∧ z.im = sumK G k M sgn1) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) ∧ tPair G M96 sgn1 (blkL blkW 1) (blkH blkW 1) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runQiDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => Qi (ZMod M)) (fun N => qiOps (natOps N)) (fun M => castI (fun z : ℕ => (z : ZMod M))) lenBits dec7_lenBits (fun N M hM => qiGood (natGood hM)) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact ⟨mL 0 sgn0 hsgn0 hvk1.1 hvk2.1 hvk3.1 hvk4.1 hvk5.1 hvk6.1 hvk7.1 (by change 0 < 2; decide) rfl,
    mL 1 sgn1 hsgn1 hvk1.2 hvk2.2 hvk3.2 hvk4.2 hvk5.2 hvk6.2 hvk7.2 (by change 1 < 2; decide) rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem sound_Qw {q M96 : ℕ} (G : GroupSpec q) (hM96 : M96 = 2 ^ (96 * nodes))
    (sgn0 sgn1 : ℕ → ℤ) (hsgn0 : ∀ c < G.size, |sgn0 c| ≤ 1) (hsgn1 : ∀ c < G.size, |sgn1 c| ≤ 1)
    (x : ℕ × ℕ) (blkW : ℕ) (hblk : blkW = packPairs (96 * nodes) (runQwDirect m96D.1 ones96D.1 ramp96D.1 fMasksD.1 x))
    (hx : ∀ (k M : ℕ), 1 ≤ k → k ≤ 7 → M = 2 ^ lenBits k → ∀ (z : Qw (ZMod M)), z = castW (fun z : ℕ => (z : ZMod M)) x ^ k → z.re = sumK G k M sgn0 ∧ z.im = sumK G k M sgn1) :
    tPair G M96 sgn0 (blkL blkW 0) (blkH blkW 0) ∧ tPair G M96 sgn1 (blkL blkW 1) (blkH blkW 1) := by
  apply withCtx; intro M1 M2 M3 M4 M5 M6 M7 mLow winMask bb1 bb2 bb3 bb4 bb5 bb6 bb7 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7
  unfold runQwDirect at hblk; simp only [bindN_eq] at hblk
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, hch1, hch2, hch3, hch4, hch5, hch6, hch7, heq⟩ :=
    chain7_ex (Y := fun M => Qw (ZMod M)) (fun N => qwOps (natOps N)) (fun M => castW (fun z : ℕ => (z : ZMod M))) lenBits dec7_lenBits (fun N M hM => qwGood (natGood hM)) x hM1 hM2 hM3 hM4 hM5 hM6 hM7 _
  rw [heq] at hblk; simp only [bindP_eq] at hblk
  rw [← hmLow, ← hwinMask, ← hbV1, ← hbV2, ← hbV3, ← hbV4, ← hbV5, ← hbV6, ← hbV7] at hblk
  have hvk1 := hx 1 M1 (by decide) (by decide) hM1 _ hch1
  have hvk2 := hx 2 M2 (by decide) (by decide) hM2 _ hch2
  have hvk3 := hx 3 M3 (by decide) (by decide) hM3 _ hch3
  have hvk4 := hx 4 M4 (by decide) (by decide) hM4 _ hch4
  have hvk5 := hx 5 M5 (by decide) (by decide) hM5 _ hch5
  have hvk6 := hx 6 M6 (by decide) (by decide) hM6 _ hch6
  have hvk7 := hx 7 M7 (by decide) (by decide) hM7 _ hch7
  have mL := mkLaneS G hM96 hM1 hM2 hM3 hM4 hM5 hM6 hM7 hmLow hwinMask hbV1 hbV2 hbV3 hbV4 hbV5 hbV6 hbV7 hblk
  exact ⟨mL 0 sgn0 hsgn0 hvk1.1 hvk2.1 hvk3.1 hvk4.1 hvk5.1 hvk6.1 hvk7.1 (by change 0 < 2; decide) rfl,
    mL 1 sgn1 hsgn1 hvk1.2 hvk2.2 hvk3.2 hvk4.2 hvk5.2 hvk6.2 hvk7.2 (by change 1 < 2; decide) rfl⟩

abbrev t0Q2 : ℕ := 302817706884953929283949

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem table0_d2_ok : allRange 8 254 0 (fun i =>
    Nat.ble (Nat.mul 2 (table0 (Nat.add i 1)).1) (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) &&
    Nat.ble (Nat.add (table0 i).1 (table0 (Nat.add i 2)).1) (Nat.add (Nat.mul 2 (table0 (Nat.add i 1)).1) t0Q2)) = true := by decide +kernel

theorem table0_conv (i : ℕ) (hi : i < 254) :
    2 * (table0 (i + 1)).1 ≤ (table0 i).1 + (table0 (i + 2)).1 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.1

theorem table0_quad (i : ℕ) (hi : i < 254) :
    (table0 i).1 + (table0 (i + 2)).1 ≤ 2 * (table0 (i + 1)).1 + t0Q2 := by
  have h := (allRange_eq 8 254 0 _ (by decide)).mp table0_d2_ok i hi
  rw [Nat.zero_add, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h; exact h.2

abbrev linL : ℕ := 256
abbrev nLin : ℕ := 75451
abbrev nBlks : ℕ := 295
abbrev dBlks : ℕ := 9
abbrev rampD : ℕ := 8
abbrev linAtS (linW lastV k : ℕ) : ℕ := linAt linL nLin linW lastV k
abbrev blkFitS (linW b : ℕ) : Bool := blkFit linL nLin linW b
abbrev buildLinTabS (linW lastV : ℕ) : ℕ := buildLinTab linL nLin nBlks dBlks rampD linW lastV

abbrev chkBlkS (qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ) : Bool :=
  let fwq := Nat.mul FW qMulV
  let D := Nat.mul fwq 1
  let c1 := Nat.mul (420 * 1 * R0) fwq
  let c4c1p := Nat.mul (4 * c1) phi
  let c3 := Nat.mul (420 * 1 * phiWheel) cMulV
  let c420fp := Nat.mul (Nat.mul 420 fwq) phi
  let c420sfp := Nat.mul (Nat.mul (420 * 1) fwq) phi
  chkBlkG 1 1 4 1 4 t0Q2 31 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b

def chkChunkS (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  chkChunkG 1 1 4 1 4 t0Q2 31 start linL nLin (fun q => (anchor q).1) (fun i => (table0 i).1)
    d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW

theorem chkChunkS_elim {d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (h : chkChunkS d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt → chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true :=
  chkChunkG_elim hcnt h

def chkLastS (qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ) : Bool :=
  bindN (nodeX nLin) fun l =>
  bindN (nodeX (Nat.add nLin 1)) fun u =>
  let dL := Nat.div l B0
  let dU := Nat.div u B0
  if Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1))) then false else
  let jL := Nat.mul 4 (Nat.add start nLin)
  let jU := Nat.add jL 4
  let jS := Nat.mul 1 (Nat.div jL 1)
  let jUS := Nat.mul 1 (Nat.div jU 1)
  let rL := unpackRegFrom regW dL
  let rU := unpackRegFrom regW dU
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  Nat.blt lastLoV A27ACompare.half && Nat.blt lastHiV A27ACompare.half &&
  okLoOne 1 1 qMulV cMulV E E0 phi v sq cLo rL.nz rL.sumLogNz jL lastLoV &&
  okHiOne 1 1 qMulV cMulV E E0 phi w sq cHi rU.nz rU.sumLogNz jU lastHiV

theorem okLoS_sound {q qMulV cMulV E E0 phi regW k linL : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX k / B0) (_hd2 : nodeX k / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX k) = j →
      ceLoF k = ((Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg : ℕ) : ℤ))
    (hnz : nzF k = (unpackRegFrom regW (nodeX k / B0)).nz)
    (hsl : slF k = (unpackRegFrom regW (nodeX k / B0)).sumLogNz)
    (hok : okLoOne 1 1 qMulV cMulV E E0 phi (min (nodeX (k + 1)) (10 ^ 11)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX k) (Nat.mul (Nat.sub (1 * ((4 * (start + k)) / 1)) R0) (unpackRegFrom regW (nodeX k / B0)).il)) (unpackRegFrom regW (nodeX k / B0)).oHiNeg)
      (unpackRegFrom regW (nodeX k / B0)).nz (unpackRegFrom regW (nodeX k / B0)).sumLogNz (4 * (start + k)) linL = true) :
    targetLo 1 1 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linL : ℤ) - (2 ^ 86 : ℤ) := by
  have hk' : k < nodes := by omega
  have hjS_eq : 1 * ((4 * (start + k)) / 1) = 4 * (start + k) := by omega
  have hjS : R0 ≤ 4 * (start + k) := by dsimp only [R0, start]; omega
  have hlog : A27AScale17Edges.logBin (nodeX k) = 4 * (start + k) := logBin17_nodeX hk'
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okLoOne_arith (by decide) hphi hqM hcM hqMp hok

theorem okHiS_sound {q qMulV cMulV E E0 phi regW k linH : ℕ}
    {nzF slF : ℕ → ℕ} {ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hk : k < nodes - 1) (_hd1 : 39 ≤ nodeX (k + 1) / B0) (_hd2 : nodeX (k + 1) / B0 ≤ 405)
    (hce : ∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX (k + 1)) = j →
      ceHiF (k + 1) = ((Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg : ℕ) : ℤ))
    (hnz : nzF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).nz)
    (hsl : slF (k + 1) = (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz)
    (hok : okHiOne 1 1 qMulV cMulV E E0 phi (max (nodeX k) (10 ^ 10)) (Nat.sqrt (max (nodeX k) (10 ^ 10)))
      (Nat.add (Nat.mul (nodeX (k + 1)) (Nat.mul (Nat.sub (Nat.add (1 * ((4 * (start + (k + 1))) / 1)) 1) R0) (unpackRegFrom regW (nodeX (k + 1) / B0)).iu)) (unpackRegFrom regW (nodeX (k + 1) / B0)).oLoNeg)
      (unpackRegFrom regW (nodeX (k + 1) / B0)).nz (unpackRegFrom regW (nodeX (k + 1) / B0)).sumLogNz (4 * (start + (k + 1))) linH = true) :
    (linH : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 1 1 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)) := by
  have hk' : k + 1 < nodes := by omega
  have hjS_eq : 1 * ((4 * (start + (k + 1))) / 1) = 4 * (start + (k + 1)) := by omega
  have hjS : R0 ≤ 4 * (start + (k + 1)) := by dsimp only [R0, start]; omega
  have hlog : A27AScale17Edges.logBin (nodeX (k + 1)) = 4 * (start + (k + 1)) := logBin17_nodeX hk'
  rw [hjS_eq] at hok
  rw [hce _ hjS hlog, hnz, hsl]
  exact okHiOne_arith (by decide) hphi hqM hcM hqMp hok

theorem chkBlkS_sound {q qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (_hb : b < nBlks) (hok : chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true) :
    blkFitS loLineW b = true ∧ blkFitS hiLineW b = true ∧
    ∀ r < min linL (nLin - b * linL),
      targetLo 1 1 q E E0 (4 * (start + (b * linL + r))) (nzF (b * linL + r)) (slF (b * linL + r)) (nodeX (b * linL + r + 1)) (nodeX (b * linL + r)) (ceLoF (b * linL + r))
        ≤ (linBlk loLineW b r : ℤ) - (2 ^ 86 : ℤ) ∧
      (linBlk hiLineW b r : ℤ) - (2 ^ 86 : ℤ)
        ≤ targetHi 1 1 q E E0 (4 * (start + (b * linL + r + 1))) (nzF (b * linL + r + 1)) (slF (b * linL + r + 1)) (nodeX (b * linL + r)) (ceHiF (b * linL + r + 1)) := by
  have hg := chkBlkG_sound (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) table0_conv table0_quad hok
  refine ⟨hg.1, hg.2.1, fun r hr => ?_⟩
  obtain ⟨hdL1, hdL2, hdU1, hdU2, hLo, hHi⟩ := hg.2.2 r hr
  set k := b * linL + r
  have hk_lt : k < nodes - 1 := by
    have hlt_sub : r < nLin - b * linL := lt_of_lt_of_le hr (Nat.min_le_right _ _)
    have h1 : k < nLin := Nat.add_lt_of_lt_sub' hlt_sub
    exact h1.trans (by decide : nLin < nodes - 1)
  have hl_eq : A27AEdgeTable.ceilProd (anchor (4 * (start + k) / 256)).1 (table0 (4 * (start + k) % 256)).1 = nodeX k := by rfl
  have hjU_eq : 4 * (start + k) + 4 = 4 * (start + (k + 1)) := by ring
  have hu_eq : A27AEdgeTable.ceilProd (anchor ((4 * (start + k) + 4) / 256)).1 (table0 ((4 * (start + k) + 4) % 256)).1 = nodeX (k + 1) := by
    rw [hjU_eq]; rfl
  rw [hl_eq] at hdL1 hdL2 hLo hHi
  rw [hu_eq] at hdU1 hdU2 hLo hHi
  have hrk := hreg k hdL1 hdL2
  have hrk1 := hreg (k + 1) hdU1 hdU2
  refine ⟨okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrk.1 hrk.2.2.1 hrk.2.2.2 ?_,
          okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrk1.2.1 hrk1.2.2.1 hrk1.2.2.2 ?_⟩
  · exact hLo
  · rw [hjU_eq] at hHi; exact hHi

theorem chkLastS_sound {q qMulV cMulV E E0 phi regW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    lastLoV < A27ACompare.half ∧ lastHiV < A27ACompare.half ∧
    targetLo 1 1 q E E0 (4 * (start + nLin)) (nzF nLin) (slF nLin) (nodeX (nLin + 1)) (nodeX nLin) (ceLoF nLin)
      ≤ (lastLoV : ℤ) - (2 ^ 86 : ℤ) ∧
    (lastHiV : ℤ) - (2 ^ 86 : ℤ)
      ≤ targetHi 1 1 q E E0 (4 * (start + (nLin + 1))) (nzF (nLin + 1)) (slF (nLin + 1)) (nodeX nLin) (ceHiF (nLin + 1)) := by
  unfold chkLastS at hok; simp only [bindN_eq] at hok
  set l := nodeX nLin; set u := nodeX (Nat.add nLin 1)
  set dL := Nat.div l B0; set dU := Nat.div u B0
  have hd_ok : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU) = false := by
    cases hc : (Nat.blt dL 39 || Nat.blt 405 dL || Nat.blt dU 39 || Nat.blt 405 dU); rfl; simp [hc] at hok
  rw [hd_ok] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hdL1 : 39 ≤ dL := by by_contra hc; have : Nat.blt dL 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdL2 : dL ≤ 405 := by by_contra hc; have : Nat.blt 405 dL = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU1 : 39 ≤ dU := by by_contra hc; have : Nat.blt dU 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hdU2 : dU ≤ 405 := by by_contra hc; have : Nat.blt 405 dU = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  set w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  set v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  have hw_eq : w = max (nodeX nLin) (10 ^ 10) := by
    dsimp only [w, l]; by_cases h : 10 ^ 10 ≤ nodeX nLin
    · rw [ite_eq_left (Nat.ble_eq.mpr h), max_eq_left h]
    · have hbf : Nat.ble (10 ^ 10) (nodeX nLin) = false := by cases hc : Nat.ble (10 ^ 10) (nodeX nLin); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), max_eq_right (Nat.le_of_not_ge h)]
  have hv_eq : v = min (nodeX (nLin + 1)) (10 ^ 11) := by
    dsimp only [v, u]; by_cases h : nodeX (nLin + 1) ≤ 10 ^ 11
    · rw [ite_eq_left (Nat.ble_eq.mpr h), min_eq_left h]
    · have hbf : Nat.ble (nodeX (nLin + 1)) (10 ^ 11) = false := by cases hc : Nat.ble (nodeX (nLin + 1)) (10 ^ 11); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), min_eq_right (Nat.le_of_not_ge h)]
  set sq := sqrtInit w
  have hsq_chk : Nat.ble (Nat.mul sq sq) w = true ∧ Nat.blt w (Nat.mul (sq + 1) (sq + 1)) = true := by
    cases hc : (Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (sq + 1) (sq + 1)))
    · rw [hc] at hok; simp at hok
    · exact Bool.and_eq_true_iff.mp hc
  rw [Bool.and_eq_true_iff.mpr hsq_chk] at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  have hsq_eq : sq = Nat.sqrt (max (nodeX nLin) (10 ^ 10)) := by
    rw [← hw_eq]; exact Nat.eq_sqrt.mpr ⟨Nat.ble_eq.mp hsq_chk.1, Nat.blt_eq.mp hsq_chk.2⟩
  have hjU_eq : Nat.add (Nat.mul 4 (Nat.add start nLin)) 4 = 4 * (start + (nLin + 1)) := by change 4 * (start + nLin) + 4 = _; ring
  have hk_lt : nLin < nodes - 1 := by decide
  obtain ⟨⟨⟨hl, hh⟩, hL⟩, hH⟩ := hok
  have hrL := hreg nLin hdL1 hdL2
  have hrU := hreg (nLin + 1) hdU1 hdU2
  exact ⟨Nat.blt_eq.mp hl, Nat.blt_eq.mp hh,
    okLoS_sound hphi hqM hcM hqMp hk_lt hdL1 hdL2 hrL.1 hrL.2.2.1 hrL.2.2.2 (by rw [← hsq_eq, ← hv_eq]; exact hL),
    okHiS_sound hphi hqM hcM hqMp hk_lt hdU1 hdU2 hrU.2.1 hrU.2.2.1 hrU.2.2.2 (by rw [← hsq_eq, ← hw_eq, ← hjU_eq]; exact hH)⟩

abbrev LinSpec (q E E0 loLineW hiLineW lastLoV lastHiV : ℕ) (nzF slF : ℕ → ℕ) (ceLoF ceHiF : ℕ → ℤ) : Prop :=
  (buildLinTab linL nLin nBlks dBlks rampD loLineW lastLoV = packed 96 (nodes - 1) (linAtS loLineW lastLoV)) ∧
  (buildLinTab linL nLin nBlks dBlks rampD hiLineW lastHiV = packed 96 (nodes - 1) (linAtS hiLineW lastHiV)) ∧
  (∀ k < nodes - 1, linAtS loLineW lastLoV k < A27ACompare.half) ∧
  (∀ k < nodes - 1, linAtS hiLineW lastHiV k < A27ACompare.half) ∧
  (∀ k < nodes - 1, targetLo 1 1 q E E0 (4 * (start + k)) (nzF k) (slF k) (nodeX (k + 1)) (nodeX k) (ceLoF k) ≤ (linAtS loLineW lastLoV k : ℤ) - (2 ^ 86 : ℤ)) ∧
  (∀ k < nodes - 1, (linAtS hiLineW lastHiV k : ℤ) - (2 ^ 86 : ℤ) ≤ targetHi 1 1 q E E0 (4 * (start + (k + 1))) (nzF (k + 1)) (slF (k + 1)) (nodeX k) (ceHiF (k + 1)))

theorem linSpecS {q qMulV cMulV E E0 phi regW loLineW hiLineW lastLoV lastHiV : ℕ}
    {nzF slF : ℕ → ℕ} {ceLoF ceHiF : ℕ → ℤ}
    (hphi : q.totient = phi) (hqM : A27AIntegerNode.qMul q = qMulV) (hcM : A27AIntegerNode.cMul q = cMulV) (hqMp : 0 < qMulV)
    (hreg : ∀ i, 39 ≤ nodeX i / B0 → nodeX i / B0 ≤ 405 →
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceLoF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub j R0) (unpackRegFrom regW (nodeX i / B0)).il)) (unpackRegFrom regW (nodeX i / B0)).oHiNeg : ℕ) : ℤ)) ∧
      (∀ j, R0 ≤ j → A27AScale17Edges.logBin (nodeX i) = j →
        ceHiF i = ((Nat.add (Nat.mul (nodeX i) (Nat.mul (Nat.sub (Nat.add j 1) R0) (unpackRegFrom regW (nodeX i / B0)).iu)) (unpackRegFrom regW (nodeX i / B0)).oLoNeg : ℕ) : ℤ)) ∧
      nzF i = (unpackRegFrom regW (nodeX i / B0)).nz ∧
      slF i = (unpackRegFrom regW (nodeX i / B0)).sumLogNz)
    (hblks : ∀ b < nBlks, chkBlkS qMulV cMulV E E0 phi regW loLineW hiLineW b = true)
    (hlast_ok : chkLastS qMulV cMulV E E0 phi regW lastLoV lastHiV = true) :
    LinSpec q E E0 loLineW hiLineW lastLoV lastHiV nzF slF ceLoF ceHiF := by
  have hbs : ∀ b < nBlks, _ := fun b hb => chkBlkS_sound hphi hqM hcM hqMp hreg hb (hblks b hb)
  have hfitL : ∀ b < nBlks, blkFitS loLineW b = true := fun b hb => (hbs b hb).1
  have hfitH : ∀ b < nBlks, blkFitS hiLineW b = true := fun b hb => (hbs b hb).2.1
  have hlast := chkLastS_sound hphi hqM hcM hqMp hreg hlast_ok
  refine ⟨buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitL,
    buildLinTab_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfitH,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitL hlast.1 hk,
    fun k hk => linAt_lt_half (by decide) (by decide) hfitH hlast.2.1 hk,
    fun k hk => ?_, fun k hk => ?_⟩
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).1
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.1
  · unfold linAtS linAt
    by_cases hkl : k < nLin
    · rw [ite_eq_left hkl]
      have hb : k / linL < nBlks := by dsimp only [nBlks, linL, nLin] at hkl ⊢; omega
      have hdm : (k / linL) * linL + k % linL = k := by
        have := Nat.div_add_mod k linL; rw [Nat.mul_comm] at this; exact this
      have hr : k % linL < min linL (nLin - (k / linL) * linL) := by
        have h1 : k % linL < linL := Nat.mod_lt k (by decide); omega
      have h := ((hbs (k / linL) hb).2.2 (k % linL) hr).2
      rwa [hdm] at h
    · rw [ite_eq_right hkl]
      have heq : k = nLin := by dsimp only [nLin, nodes] at hkl hk ⊢; omega
      subst heq; exact hlast.2.2.2




/-! ### Shared Mod* evaluation & soundness helpers -/

def ex1 (m b v : ℕ) : ℕ × ℕ := extractK1G (4 * start) origin (len 1) m b v
def exK (m w b k v : ℕ) : LevelWin := extractKG (4 * start) origin m w b k (len k) v

def finLo (lw : LeafWin) : ℕ := finishLeafWinLoG nodes (4 * start) origin (len 2) (len 4) (len 6) biasLoPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 15 3 0) lw
def finHi (lw : LeafWin) : ℕ := finishLeafWinHiG nodes (4 * start) origin (len 3) (len 5) (len 7) biasHiPack.1 m96D.1 ones96D.1 ramp96D.1 (fastLetChunks 15 3 0) lw

def finChunk (g : ℕ → LeafWin) (a m : ℕ) : List (ℕ × ℕ) := mkList a m fun i => let lw := g i; (finLo lw, finHi lw)

theorem fLo {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g1 l j = finLo (g (a + j)) := by dsimp only [g1]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

theorem fHi {l : List (ℕ × ℕ)} {g : ℕ → LeafWin} {a m : ℕ} (j : ℕ) (hl : l = finChunk g a m) (hj : j < m := by decide) :
    g2 l j = finHi (g (a + j)) := by dsimp only [g2]; rw [hl, finChunk, mkList_getD _ a m _ j hj]

def runLW {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List LeafWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step1 o lenBits x fun v1 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 1))) fun b1 =>
  bindList bindPZ (mkList 0 d fun i => ex1 mL b1 (get v1 i)) fun c1 =>
  step2 o lenBits x fun v2 t2_3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b2 2 (get v2 i)) fun l2 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 3))) fun b3 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b3 3 (get v3 i)) fun l3 =>
  step4 o lenBits t2_3 fun v4 t4_7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 4))) fun b4 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b4 4 (get v4 i)) fun l4 =>
  step5 o lenBits t2_3 t3_5 fun v5 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 5))) fun b5 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b5 5 (get v5 i)) fun l5 =>
  step67 o lenBits t3_5 t4_7 fun v6 v7 => bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 6))) fun b6 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b6 6 (get v6 i)) fun l6 =>
  bindZ (Nat.shiftRight b2 (Nat.mul 24 (len 2 - len 7))) fun b7 =>
  bindList bindL1 (mkList 0 d fun i => exK mL wM b7 7 (get v7 i)) fun l7 =>
  mkList 0 d fun i => mergeLevels (c1.getD i (0, 0)) (l2.getD i zeroL1) (l3.getD i zeroL1) (l4.getD i zeroL1) (l5.getD i zeroL1) (l6.getD i zeroL1) (l7.getD i zeroL1)

theorem runLW_ex {α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops α) (c : ∀ M, α → Y M) (hg : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M))
    (d : ℕ) (get : α → ℕ → ℕ) (x : α) {M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (h1 : M1 = 2 ^ lenBits 1) (h2 : M2 = 2 ^ lenBits 2) (h3 : M3 = 2 ^ lenBits 3)
    (h4 : M4 = 2 ^ lenBits 4) (h5 : M5 = 2 ^ lenBits 5) (h6 : M6 = 2 ^ lenBits 6) (h7 : M7 = 2 ^ lenBits 7) :
    ∃ v1 v2 v3 v4 v5 v6 v7 : α,
      c M1 v1 = c M1 x ^ 1 ∧ c M2 v2 = c M2 x ^ 2 ∧ c M3 v3 = c M3 x ^ 3 ∧ c M4 v4 = c M4 x ^ 4 ∧
      c M5 v5 = c M5 x ^ 5 ∧ c M6 v6 = c M6 x ^ 6 ∧ c M7 v7 = c M7 x ^ 7 ∧
      ∀ i < d, (runLW o d get x).getD i dLW =
        extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7)
          (get v1 i) (get v2 i) (get v3 i) (get v4 i) (get v5 i) (get v6 i) (get v7 i) := by
  generalize hr0 : runLW o d get x = r0
  have hr : r0 = runLW o d get x := hr0.symm
  unfold runLW at hr; simp only [bindZ_eq] at hr
  obtain ⟨v1, hc1, he1⟩ := step1_ex (Y := Y) o c lenBits hg x h1 _
  rw [he1] at hr; simp only [bindList_eq _ bindPZ_eq, bindList_eq _ bindL1_eq] at hr
  obtain ⟨v2, t2_3, hc2, ht2, he2⟩ := step2_ex (Y := Y) o c lenBits dec7_lenBits hg x h2 _
  rw [he2] at hr
  obtain ⟨v3, t3_5, hc3, ht3, he3⟩ := step3_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h3 _
  rw [he3] at hr
  obtain ⟨v4, t4_7, hc4, ht4, he4⟩ := step4_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 ht2 h4 _
  rw [he4] at hr
  obtain ⟨v5, hc5, he5⟩ := step5_ex (Y := Y) o c lenBits dec7_lenBits hg x t2_3 t3_5 ht2 ht3 h5 _
  rw [he5] at hr
  obtain ⟨v6, v7, hc6, hc7, he67⟩ := step67_ex_poly (Y := Y) o c lenBits dec7_lenBits hg x t3_5 t4_7 ht3 ht4 h6 h7
  rw [he67] at hr
  rw [ones_shiftRight (by decide : len 1 ≤ len 2), ones_shiftRight (by decide : len 3 ≤ len 2),
      ones_shiftRight (by decide : len 4 ≤ len 2), ones_shiftRight (by decide : len 5 ≤ len 2),
      ones_shiftRight (by decide : len 6 ≤ len 2), ones_shiftRight (by decide : len 7 ≤ len 2), shl23_eq] at hr
  refine ⟨v1, v2, v3, v4, v5, v6, v7, hc1, hc2, hc3, hc4, hc5, hc6, hc7, fun i hi => ?_⟩
  rw [hr]; simp only [mkList_getD _ 0 d _ i hi, Nat.zero_add]
  dsimp only [ex1, exK, extractLeafWin]; exact mergeLevels_extract_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def runS1 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : List (ℕ × ℕ) :=
  bindZ mW_ext fun mL => bindZ (Nat.shiftLeft (ones 24 (len 1)) 23) fun b1 =>
  step1 o lenBits x fun v1 => mkList 0 d fun i => ex1 mL b1 (get v1 i)

def runS2 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  step2 o lenBits x fun v2 t2_3 => (t2_3, mkList 0 d fun i => exK mL wM b2 2 (get v2 i))

def runS3 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (x t2_3 : α) : α × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  step3 o lenBits x t2_3 fun v3 t3_5 => (t3_5, mkList 0 d fun i => exK mL wM b3 3 (get v3 i))

def runS2Half {β : Type} (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (sqVal : β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 2)) 23) fun b2 =>
  (so (lenBits 2)).bind sqVal fun v => ((so (lenBits 3)).red v, mkList 0 d fun i => exK mL wM b2 2 (sget v i))

def runS3Half {α β : Type} (o : ℕ → Ops α) (so : ℕ → Ops β) (d : ℕ) (sget : β → ℕ → ℕ) (x : α) (mVal : α → β) : β × List LevelWin :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 3)) 23) fun b3 =>
  (o (lenBits 3)).bind ((o (lenBits 3)).red x) fun x1_3 =>
  (so (lenBits 3)).bind (mVal x1_3) fun v => ((so (lenBits 5)).red v, mkList 0 d fun i => exK mL wM b3 3 (sget v i))

def runS47 {α : Type} (o : ℕ → Ops α) (d : ℕ) (get : α → ℕ → ℕ) (t2_3 t3_5 : α) : List LeafWinB :=
  bindZ mW_ext fun mL => bindZ mR_ext fun wM => bindZ (Nat.shiftLeft (ones 24 (len 4)) 23) fun b4 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 5))) fun b5 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 6))) fun b6 =>
  bindZ (Nat.shiftRight b4 (Nat.mul 24 (len 4 - len 7))) fun b7 =>
  chain7B3 o lenBits t2_3 t3_5 fun v4 v5 v6 v7 =>
  mkList 0 d fun i => extractLeafWinBG (4 * start) origin (len 4) (len 5) (len 6) (len 7) mL wM b4 b5 b6 b7 (get v4 i) (get v5 i) (get v6 i) (get v7 i)

theorem mkTPair {q M96 M1 M2 M3 M4 M5 M6 M7 lo hi : ℕ} (G : GroupSpec q)
    (hM96 : M96 = 2 ^ (96 * nodes))
    (hM1 : M1 = 2 ^ lenBits 1) (hM2 : M2 = 2 ^ lenBits 2) (hM3 : M3 = 2 ^ lenBits 3)
    (hM4 : M4 = 2 ^ lenBits 4) (hM5 : M5 = 2 ^ lenBits 5) (hM6 : M6 = 2 ^ lenBits 6) (hM7 : M7 = 2 ^ lenBits 7)
    (sgnF : ℕ → ℤ) (hsgn : ∀ c < G.size, |sgnF c| ≤ 1)
    (lw : LeafWin) {z1 z2 z3 z4 z5 z6 z7 : ℕ}
    (hz1 : ((z1 : ℕ) : ZMod M1) = sumK G 1 M1 sgnF) (hz2 : ((z2 : ℕ) : ZMod M2) = sumK G 2 M2 sgnF)
    (hz3 : ((z3 : ℕ) : ZMod M3) = sumK G 3 M3 sgnF) (hz4 : ((z4 : ℕ) : ZMod M4) = sumK G 4 M4 sgnF)
    (hz5 : ((z5 : ℕ) : ZMod M5) = sumK G 5 M5 sgnF) (hz6 : ((z6 : ℕ) : ZMod M6) = sumK G 6 M6 sgnF)
    (hz7 : ((z7 : ℕ) : ZMod M7) = sumK G 7 M7 sgnF)
    (hlw : lw = extractLeafWin mW_ext mR_ext (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7)
    (hlo : lo = finLo lw) (hhi : hi = finHi lw) :
    tPair G M96 sgnF lo hi := by
  have hfl : ∀ z < 2 ^ (96 * (3 * 2 ^ 15)), fastLetChunks 15 3 0 z = A27AStride4Fast.fastLet 96 z deg 1 0 :=
    fun z hz => fastLetChunks_eq (by decide) hz
  have hlo' : lo = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).1 :=
    hlo.trans (finishLeafWinLoG_eq (by decide) ones96D.2 hfl lw)
  have hhi' : hi = (finishLeafWin m96D.1 ones96D.1 ramp96D.1 (fastMasksAux 96 deg 1) lw).2 :=
    hhi.trans (finishLeafWinHiG_eq (by decide) ones96D.2 hfl lw)
  rw [hlw] at hlo' hhi'
  have hfe := finishLeafWin_extract_cast hM96 rfl rfl m96D.2 ones96D.2 rfl (ramp96D_eq.trans (by rw [fMasksD.2])) (bV 1) (bV 2) (bV 3) (bV 4) (bV 5) (bV 6) (bV 7) z1 z2 z3 z4 z5 z6 z7
  have hcs := coordStep_cast G.res sgnF hsgn G.res_inj G.res_lt hM1 hM2 hM3 hM4 hM5 hM6 hM7 hM96 rfl rfl rfl rfl rfl rfl rfl
    (hz1.trans (eval_sum_cast G sgnF 1 hM1)) (hz2.trans (eval_sum_cast G sgnF 2 hM2))
    (hz3.trans (eval_sum_cast G sgnF 3 hM3)) (hz4.trans (eval_sum_cast G sgnF 4 hM4))
    (hz5.trans (eval_sum_cast G sgnF 5 hM5)) (hz6.trans (eval_sum_cast G sgnF 6 hM6))
    (hz7.trans (eval_sum_cast G sgnF 7 hM7))
  exact ⟨by rw [hlo']; exact hfe.1.trans hcs.1, by rw [hhi']; exact hfe.2.trans hcs.2⟩

end
end A27AHist17
