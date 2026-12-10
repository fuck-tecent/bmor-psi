import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB08

section
namespace Ap2PowMomentEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes


/-! ## Fast Division-Free Unsigned Moment Primitives (`W = 30 -> 240`) -/

def maskFast (w n k : ℕ) : ℕ :=
  let o := onesFast w n
  (o <<< k) - o

theorem maskFast_eq {w n k : ℕ} (hw : 0 < w) (hn : n < 2 ^ 28) :
    maskFast w n k = mask w n k := by
  rw [maskFast, Nat.shiftLeft_eq, show onesFast w n * 2 ^ k - onesFast w n =
    onesFast w n * (2 ^ k - 1) from by rw [Nat.mul_sub, Nat.mul_one],
    onesFast_eq hw hn, ← Nat.one_shiftLeft, ← mask]

def lowSumsFast (L cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (30 * cut))
  let u := (1 <<< 90) - 1
  let mf := maskFast 90 L 30
  let a0 := ((xl >>> (30 * 0)) &&& mf) % (u * u)
  let a1 := ((xl >>> (30 * 1)) &&& mf) % (u * u)
  let a2 := ((xl >>> (30 * 2)) &&& mf) % (u * u)
  (a0 % u + a1 % u + a2 % u, 3 * (a0 / u + a1 / u + a2 / u) + a1 % u + 2 * (a2 % u))

theorem lowSumsFast_eq {L cut x : ℕ} (hc : cut ≤ 3 * L) (hL : L ≤ 2 ^ 25) :
    lowSumsFast L cut x = (∑ t ∈ range cut, lane 30 t x, ∑ t ∈ range cut, t * lane 30 t x) := by
  have hL28 : L < 2 ^ 28 := lt_of_le_of_lt hL (by decide)
  rw [← lowSums_eq L cut x hc hL]
  simp only [lowSumsFast, lowSums, maskFast_eq (by decide : 0 < 90) hL28]

def lowSumsRange30 (K cut : ℕ) (chunks : List ℕ) : ℕ × ℕ :=
  let nFull := cut / K
  let rem := cut % K
  let acc0 := (List.range nFull).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
    let len := K
    let L := (len + 2) / 3
    let (s0, s1) := lowSumsFast L len (chunks.getD c 0)
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0)
  if rem = 0 then acc0
  else
    let L := (rem + 2) / 3
    let (s0, s1) := lowSumsFast L rem (chunks.getD nFull 0)
    (acc0.1 + s0, acc0.2 + (nFull * K) * s0 + s1)

theorem lowSumsRange30_eq {K cut nOut : ℕ} (hK : 0 < K) (hK23 : K ≤ 2 ^ 24)
    (hcut : cut ≤ nOut * K) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOut * K, g m < 2 ^ 30)
    (hchunks : ∀ c < nOut, chunks.getD c 0 = packed 30 K (fun r => g (c * K + r))) :
    lowSumsRange30 K cut chunks = (∑ m ∈ range cut, g m, ∑ m ∈ range cut, m * g m) := by
  let stepFn : ℕ × ℕ → ℕ → ℕ × ℕ := fun acc c =>
    let (s0, s1) := lowSumsFast ((K + 2) / 3) K (chunks.getD c 0)
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)
  have hK_cut : ∀ m, cut / K ≤ m → False → True := fun _ _ _ => trivial
  have hL_le : (K + 2) / 3 ≤ 2 ^ 25 := by omega
  have hK_3L : K ≤ 3 * ((K + 2) / 3) := by omega
  have hchunk_sums : ∀ c, (c + 1) * K ≤ cut →
      lowSumsFast ((K + 2) / 3) K (chunks.getD c 0) =
        (∑ r ∈ range K, g (c * K + r), ∑ r ∈ range K, r * g (c * K + r)) := by
    intro c hcK
    have hc_out : c < nOut := by nlinarith
    have hc_fit : Fits 30 K (fun r => g (c * K + r)) := fun r hr =>
      hg_fit (c * K + r) (by nlinarith)
    rw [lowSumsFast_eq hK_3L hL_le, hchunks c hc_out]
    refine Prod.ext ?_ ?_
    · dsimp only
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [lane_packed 30 K _ hc_fit r, if_pos (mem_range.mp hr)]
    · dsimp only
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [lane_packed 30 K _ hc_fit r, if_pos (mem_range.mp hr)]
  have hfold : ∀ q, q ≤ cut / K →
      (List.range q).foldl stepFn (0, 0) =
        (∑ m ∈ range (q * K), g m, ∑ m ∈ range (q * K), m * g m) := by
    intro q hq
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      have hqK : (q + 1) * K ≤ cut := by
        calc (q + 1) * K ≤ (cut / K) * K := Nat.mul_le_mul_right K hq
          _ ≤ cut := Nat.div_mul_le_self cut K
      dsimp only [stepFn]
      rw [hchunk_sums q hqK, Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_add]
      refine Prod.ext rfl ?_
      have hadd : (∑ x ∈ range K, (q * K + x) * g (q * K + x)) =
          q * K * ∑ r ∈ range K, g (q * K + r) + ∑ r ∈ range K, r * g (q * K + r) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hadd]; ring
  have hacc0 := hfold (cut / K) le_rfl
  unfold lowSumsRange30
  dsimp only
  change (let rem := cut % K; if rem = 0 then (List.range (cut / K)).foldl stepFn (0, 0) else _) = _
  rw [hacc0]
  have hdivmod : (cut / K) * K + cut % K = cut := Nat.div_add_mod' cut K
  by_cases hrem : cut % K = 0
  · rw [if_pos hrem]
    have hmul : (cut / K) * K = cut := by omega
    rw [hmul]
  · rw [if_neg hrem]
    have hc_out : cut / K < nOut := by
      have hm : cut % K < K := Nat.mod_lt cut hK
      exact (Nat.mul_lt_mul_right hK).mp (by omega)
    have hrem_lt : cut % K < K := Nat.mod_lt cut hK
    have hLrem_le : (cut % K + 2) / 3 ≤ 2 ^ 25 := by omega
    have hrem_3L : cut % K ≤ 3 * ((cut % K + 2) / 3) := by omega
    have hc_fit : Fits 30 K (fun r => g ((cut / K) * K + r)) := fun r hr =>
      hg_fit ((cut / K) * K + r) (by nlinarith)
    rw [lowSumsFast_eq hrem_3L hLrem_le, hchunks (cut / K) hc_out]
    have htail : (∑ t ∈ range (cut % K), lane 30 t (packed 30 K (fun r => g ((cut / K) * K + r)))) =
        ∑ t ∈ range (cut % K), g ((cut / K) * K + t) :=
      Finset.sum_congr rfl fun t ht => by
        rw [lane_packed 30 K _ hc_fit t, if_pos ((mem_range.mp ht).trans hrem_lt)]
    have htail1 : (∑ t ∈ range (cut % K), t * lane 30 t (packed 30 K (fun r => g ((cut / K) * K + r)))) =
        ∑ t ∈ range (cut % K), t * g ((cut / K) * K + t) :=
      Finset.sum_congr rfl fun t ht => by
        rw [lane_packed 30 K _ hc_fit t, if_pos ((mem_range.mp ht).trans hrem_lt)]
    rw [htail, htail1]
    conv_rhs => rw [← hdivmod, Finset.sum_range_add, Finset.sum_range_add]
    refine Prod.ext rfl ?_
    have hadd : (∑ x ∈ range (cut % K), ((cut / K) * K + x) * g ((cut / K) * K + x)) =
        (cut / K) * K * ∑ r ∈ range (cut % K), g ((cut / K) * K + r) +
        ∑ r ∈ range (cut % K), r * g ((cut / K) * K + r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hadd]; ring

def extractWin30 (K start len : ℕ) (chunks : List ℕ) : ℕ :=
  if len = 0 then 0
  else
    let c0 := start / K
    let c1 := (start + len - 1) / K
    ∑ c ∈ Finset.Icc c0 c1,
      let cStart := c * K
      let segLo := max start cStart
      let segHi := min (start + len) (cStart + K)
      let inOff := segLo - cStart
      let outOff := segLo - start
      let take := segHi - segLo
      (((chunks.getD c 0) >>> (30 * inOff)) % (1 <<< (30 * take))) <<< (30 * outOff)

theorem extractWin30_eq {K start len nOut : ℕ} (hK : 0 < K)
    (hlen : start + len ≤ nOut * K) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOut * K, g m < 2 ^ 30)
    (hchunks : ∀ c < nOut, chunks.getD c 0 = packed 30 K (fun r => g (c * K + r))) :
    extractWin30 K start len chunks = packed 30 len (fun r => g (start + r)) := by
  by_cases hl0 : len = 0
  · subst hl0; simp [extractWin30, packed, word]
  unfold extractWin30
  rw [if_neg hl0]
  dsimp only
  have hpiece : ∀ c ∈ Finset.Icc (start / K) ((start + len - 1) / K),
      ((((chunks.getD c 0) >>> (30 * (max start (c * K) - c * K))) %
          (1 <<< (30 * (min (start + len) (c * K + K) - max start (c * K))))) <<<
          (30 * (max start (c * K) - start))) =
        ∑ t ∈ Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start),
          g (start + t) * (2 ^ 30) ^ t := by
    intro c hc
    have hcb := Finset.mem_Icc.mp hc
    have hc_out : c < nOut := by
      have hc1 : c ≤ (start + len - 1) / K := hcb.2
      have h1 : c * K ≤ start + len - 1 := (Nat.le_div_iff_mul_le hK).mp hc1
      exact (Nat.mul_lt_mul_right hK).mp (by omega)
    have hc_fit : Fits 30 K (fun r => g (c * K + r)) := fun r hr =>
      hg_fit (c * K + r) (by nlinarith)
    have hhi_le : min (start + len) (c * K + K) ≤ c * K + K := min_le_right _ _
    have hlo_ge : c * K ≤ max start (c * K) := le_max_right _ _
    have hseg : max start (c * K) ≤ min (start + len) (c * K + K) := by
      have ha1 : start < c * K + K := by
        have := Nat.div_mul_le_self start K
        have : start / K * K ≤ c * K := Nat.mul_le_mul_right K hcb.1
        have := Nat.lt_div_mul_add (a := start) hK
        omega
      have ha2 : c * K < start + len := by
        have h1 : c * K ≤ start + len - 1 := (Nat.le_div_iff_mul_le hK).mp hcb.2
        omega
      omega
    rw [hchunks c hc_out, low_lanes 30 _ _ (by decide)]
    have hpack : packed 30 (min (start + len) (c * K + K) - max start (c * K))
        (fun t => lane 30 t (packed 30 K (fun r => g (c * K + r)) >>> (30 * (max start (c * K) - c * K)))) =
        packed 30 (min (start + len) (c * K + K) - max start (c * K))
          (fun r => g (max start (c * K) + r)) := by
      refine pack_congr 30 _ fun r hr => ?_
      rw [lane_shr, lane_packed 30 K _ hc_fit, if_pos (by omega),
        show c * K + (r + (max start (c * K) - c * K)) = max start (c * K) + r by omega]
    rw [hpack, Nat.shiftLeft_eq]
    simp only [packed, word, Finset.sum_mul]
    rw [pow_mul]
    have heq_rng : (range (min (start + len) (c * K + K) - max start (c * K))) =
        (range (min (start + len) (c * K + K) - start - (max start (c * K) - start))) := by
      congr 1; omega
    have hico : Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start) =
        (range (min (start + len) (c * K + K) - max start (c * K))).image
          (fun r => (max start (c * K) - start) + r) := by
      ext t; simp only [mem_Ico, mem_image, mem_range]; constructor
      · intro ⟨ha, hb⟩; exact ⟨t - (max start (c * K) - start), by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hico, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : start + ((max start (c * K) - start) + r) = max start (c * K) + r := by omega
    rw [h1, pow_add]
    ring
  rw [Finset.sum_congr rfl hpiece]
  have hIco : ∀ d, start / K ≤ d →
      (∑ c ∈ Finset.Icc (start / K) d,
        ∑ t ∈ Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start),
          g (start + t) * (2 ^ 30) ^ t) =
      ∑ t ∈ Finset.Ico 0 (min (start + len) (d * K + K) - start),
        g (start + t) * (2 ^ 30) ^ t := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hlo : max start (start / K * K) - start = 0 := by
        have := Nat.div_mul_le_self start K; omega
      rw [hlo]
    | succ d hd ih =>
      have hsub : Finset.Icc (start / K) (d + 1) = insert (d + 1) (Finset.Icc (start / K) d) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp [Finset.mem_Icc]), ih, add_comm]
      have hdK : (d + 1) * K = d * K + K := by ring
      have ha : start < d * K + K := by
        have := Nat.div_mul_le_self start K
        have : start / K * K ≤ d * K := Nat.mul_le_mul_right K hd
        have := Nat.lt_div_mul_add (a := start) hK
        omega
      by_cases hle : d * K + K ≤ start + len
      · have hstep_lo : max start ((d + 1) * K) - start = min (start + len) (d * K + K) - start := by omega
        have hle2 : min (start + len) (d * K + K) - start ≤ min (start + len) ((d + 1) * K + K) - start := by
          refine Nat.sub_le_sub_right (min_le_min_left _ ?_) start; rw [hdK]; omega
        rw [hstep_lo, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle2]
      · have hlt_i : min (start + len) ((d + 1) * K + K) - start ≤ max start ((d + 1) * K) - start := by omega
        have heq_m : min (start + len) (d * K + K) - start = min (start + len) ((d + 1) * K + K) - start := by
          have : d * K + K ≤ (d + 1) * K + K := by rw [hdK]; omega
          omega
        rw [Finset.Ico_eq_empty_of_le hlt_i, Finset.sum_empty, add_zero, heq_m]
  have hbound : start / K ≤ (start + len - 1) / K := Nat.div_le_div_right (by omega)
  rw [hIco ((start + len - 1) / K) hbound]
  have htop : min (start + len) (((start + len - 1) / K) * K + K) - start = len := by
    have := Nat.lt_div_mul_add (a := start + len - 1) hK
    omega
  rw [htop, Nat.Ico_zero_eq_range]
  rfl

/-! ## Signed 44-Bit-to-30-Bit Moment Evaluators (`W = 44 -> 240`) -/

private theorem residue_word44 (L r x : ℕ) (hr : r < 3) :
    ((x >>> (44 * r)) &&& mask 132 L 44) = packed 132 L (fun m => lane 44 (3 * m + r) x) := by
  have ml : ∀ i < L, (2 : ℕ) ^ 44 - 1 < 2 ^ 132 := fun _ _ => by norm_num
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right
      (by rw [mask_eq _ _ _ (by decide)]; exact word_bound _ _ _ (Nat.two_pow_pos 132) ml)
  · exact fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos 44)).trans (by norm_num)
  · intro i hi
    rw [lane_shift_mask (k := 44) (s := 44 * r) (by omega)
      (by rw [mask_eq _ _ _ (by decide)]; exact lane_word 132 L _ ml hi)]
    exact lane_sub 44 3 i r x hr

private theorem sum_range_id_nat (n : ℕ) : ∑ m ∈ range n, m = n * (n - 1) / 2 := by
  have h : 2 * ∑ m ∈ range n, m = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, Nat.succ_sub_one]
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
  exact (Nat.mul_div_cancel_left _ (by decide)).symm.trans (congrArg (· / 2) h)

private theorem delta44to30_eq : (1 <<< 43) - (1 <<< 29) = 2 ^ 43 - 2 ^ 29 := by decide

def lowSumsFast44With (mf cut x : ℕ) : ℕ × ℕ :=
  let xl := x % (1 <<< (44 * cut))
  let u := (1 <<< 132) - 1
  let a0 := ((xl >>> (44 * 0)) &&& mf) % (u * u)
  let a1 := ((xl >>> (44 * 1)) &&& mf) % (u * u)
  let a2 := ((xl >>> (44 * 2)) &&& mf) % (u * u)
  (a0 % u + a1 % u + a2 % u, 3 * (a0 / u + a1 / u + a2 / u) + a1 % u + 2 * (a2 % u))

def lowSumsFast44 (L cut x : ℕ) : ℕ × ℕ :=
  lowSumsFast44With (maskFast 132 L 44) cut x

theorem lowSumsFast44With_eq (L cut x : ℕ) :
    lowSumsFast44With (maskFast 132 L 44) cut x = lowSumsFast44 L cut x := rfl

theorem lowSumsFast44_eq {L cut x : ℕ} (hc : cut ≤ 3 * L) (hL : L ≤ 2 ^ 25) :
    lowSumsFast44 L cut x = (∑ t ∈ range cut, lane 44 t x, ∑ t ∈ range cut, t * lane 44 t x) := by
  have hL28 : L < 2 ^ 28 := lt_of_le_of_lt hL (by decide)
  have c44 : (2 : ℕ) ^ 44 = 17592186044416 := by norm_num
  have c25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have cu : (2 : ℕ) ^ 132 - 1 = 5444517870735015415413993718908291383295 := by norm_num
  have u_eq : (1 <<< 132) - 1 = 2 ^ 132 - 1 := by rw [Nat.one_shiftLeft]
  have hxl : ∀ t, lane 44 t (x % (1 <<< (44 * cut))) = if t < cut then lane 44 t x else 0 := fun t => by
    rw [low_lanes 44 cut x (by decide),
      lane_packed 44 cut (fun t => lane 44 t x) (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hb : ∀ t, lane 44 t (x % (1 <<< (44 * cut))) < 2 ^ 44 := fun t => Nat.mod_lt _ (Nat.two_pow_pos _)
  have q2 : L * (L * 17592186044416) ≤ 33554432 * (33554432 * 17592186044416) :=
    Nat.mul_le_mul (c25 ▸ hL) (Nat.mul_le_mul_right _ (c25 ▸ hL))
  have lt0 (r : ℕ) : total (fun m => lane 44 (3 * m + r) (x % (1 <<< (44 * cut)))) L < 2 ^ 132 - 1 := by
    have t0 := total_cap (n := L) (f := fun m => lane 44 (3 * m + r) (x % (1 <<< (44 * cut)))) fun m _ => (hb _).le
    rw [cu]; rw [c44] at t0; omega
  have key (r : ℕ) (hr : r < 3) :
      (((x % (1 <<< (44 * cut))) >>> (44 * r)) &&& mask 132 L 44) % ((2 ^ 132 - 1) * (2 ^ 132 - 1)) =
        total (fun m => lane 44 (3 * m + r) (x % (1 <<< (44 * cut)))) L +
          (2 ^ 132 - 1) * total (fun m => m * lane 44 (3 * m + r) (x % (1 <<< (44 * cut)))) L := by
    rw [residue_word44 L r _ hr]
    apply mod_square
    have t0 := lt0 r
    have t1 := total_cap (n := L) (f := fun m => m * lane 44 (3 * m + r) (x % (1 <<< (44 * cut))))
      (L := L * 2 ^ 44) fun m hm => Nat.mul_le_mul hm.le (hb _).le
    rw [cu] at t0 ⊢; rw [c44] at t1
    have : (5444517870735015415413993718908291383295 : ℕ) *
        total (fun m => m * lane 44 (3 * m + r) (x % (1 <<< (44 * cut)))) L ≤
        5444517870735015415413993718908291383295 * (33554432 * (33554432 * 17592186044416)) :=
      Nat.mul_le_mul_left _ (t1.trans q2)
    omega
  have split (S0 S1 : ℕ) (hs : S0 < 2 ^ 132 - 1) :
      (S0 + (2 ^ 132 - 1) * S1) % (2 ^ 132 - 1) = S0 ∧ (S0 + (2 ^ 132 - 1) * S1) / (2 ^ 132 - 1) = S1 := by
    have pos : 0 < 2 ^ 132 - 1 := by norm_num
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs],
      by rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hs, Nat.zero_add]⟩
  simp only [lowSumsFast44, lowSumsFast44With, maskFast_eq (by decide : 0 < 132) hL28, u_eq]
  rw [key 0 (by decide), key 1 (by decide), key 2 (by decide)]
  obtain ⟨m0, d0⟩ := split _ _ (lt0 0)
  obtain ⟨m1, d1⟩ := split _ _ (lt0 1)
  obtain ⟨m2, d2⟩ := split _ _ (lt0 2)
  rw [m0, d0, m1, d1, m2, d2]
  have full : ∀ G : ℕ → ℕ, ∑ t ∈ range cut, G t * lane 44 t x =
      ∑ t ∈ range (3 * L), G t * lane 44 t (x % (1 <<< (44 * cut))) := by
    intro G
    rw [← sum_cut (fun t => G t * lane 44 t x) hc]
    exact Finset.sum_congr rfl fun t _ => by rw [hxl]; split <;> simp
  have f1 := full (fun _ => 1)
  have f2 := full (fun t => t)
  simp only [one_mul] at f1
  rw [f1, f2, regroup3, regroup3]
  refine Prod.ext ?_ ?_
  · simp only [total, ← Finset.sum_add_distrib, Nat.add_zero]
  · simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.add_zero]
    exact Finset.sum_congr rfl fun m _ => by ring

def lowSumsRange44 (K cut : ℕ) (chunks : List ℕ) : ℕ × ℕ :=
  let nFull := cut / K
  let rem := cut % K
  let LFull := (K + 2) / 3
  let mfFull := maskFast 132 LFull 44
  let acc0 := (List.range nFull).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
    let (s0, s1) := lowSumsFast44With mfFull K (chunks.getD c 0)
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0)
  if rem = 0 then acc0
  else
    let L := (rem + 2) / 3
    let (s0, s1) := lowSumsFast44 L rem (chunks.getD nFull 0)
    (acc0.1 + s0, acc0.2 + (nFull * K) * s0 + s1)

theorem lowSumsRange44_eq {K cut nOut : ℕ} (hK : 0 < K) (hK23 : K ≤ 2 ^ 24)
    (hcut : cut ≤ nOut * K) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOut * K, g m < 2 ^ 44)
    (hchunks : ∀ c < nOut, chunks.getD c 0 = packed 44 K (fun r => g (c * K + r))) :
    lowSumsRange44 K cut chunks = (∑ m ∈ range cut, g m, ∑ m ∈ range cut, m * g m) := by
  let stepFn : ℕ × ℕ → ℕ → ℕ × ℕ := fun acc c =>
    let (s0, s1) := lowSumsFast44 ((K + 2) / 3) K (chunks.getD c 0)
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)
  have hL_le : (K + 2) / 3 ≤ 2 ^ 25 := by omega
  have hK_3L : K ≤ 3 * ((K + 2) / 3) := by omega
  have hchunk_sums : ∀ c, (c + 1) * K ≤ cut →
      lowSumsFast44 ((K + 2) / 3) K (chunks.getD c 0) =
        (∑ r ∈ range K, g (c * K + r), ∑ r ∈ range K, r * g (c * K + r)) := by
    intro c hcK
    have hc_out : c < nOut := by nlinarith
    have hc_fit : Fits 44 K (fun r => g (c * K + r)) := fun r hr =>
      hg_fit (c * K + r) (by nlinarith)
    rw [lowSumsFast44_eq hK_3L hL_le, hchunks c hc_out]
    refine Prod.ext ?_ ?_
    · dsimp only
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [lane_packed 44 K _ hc_fit r, if_pos (mem_range.mp hr)]
    · dsimp only
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [lane_packed 44 K _ hc_fit r, if_pos (mem_range.mp hr)]
  have hfold : ∀ q, q ≤ cut / K →
      (List.range q).foldl stepFn (0, 0) =
        (∑ m ∈ range (q * K), g m, ∑ m ∈ range (q * K), m * g m) := by
    intro q hq
    induction q with
    | zero => simp
    | succ q ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega)]
      have hqK : (q + 1) * K ≤ cut := by
        calc (q + 1) * K ≤ (cut / K) * K := Nat.mul_le_mul_right K hq
          _ ≤ cut := Nat.div_mul_le_self cut K
      dsimp only [stepFn]
      rw [hchunk_sums q hqK, Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_add]
      refine Prod.ext rfl ?_
      have hadd : (∑ x ∈ range K, (q * K + x) * g (q * K + x)) =
          (q * K) * ∑ r ∈ range K, g (q * K + r) + ∑ r ∈ range K, r * g (q * K + r) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hadd]; ring
  have hacc0 := hfold (cut / K) le_rfl
  unfold lowSumsRange44
  dsimp only
  simp only [lowSumsFast44With_eq]
  change (let rem := cut % K; if rem = 0 then (List.range (cut / K)).foldl stepFn (0, 0) else _) = _
  rw [hacc0]
  have hdivmod : (cut / K) * K + cut % K = cut := Nat.div_add_mod' cut K
  by_cases hrem : cut % K = 0
  · rw [if_pos hrem]
    have hmul : (cut / K) * K = cut := by omega
    rw [hmul]
  · rw [if_neg hrem]
    have hc_out : cut / K < nOut := by
      have hm : cut % K < K := Nat.mod_lt cut hK
      exact (Nat.mul_lt_mul_right hK).mp (by omega)
    have hrem_lt : cut % K < K := Nat.mod_lt cut hK
    have hLrem_le : (cut % K + 2) / 3 ≤ 2 ^ 25 := by omega
    have hrem_3L : cut % K ≤ 3 * ((cut % K + 2) / 3) := by omega
    have hc_fit : Fits 44 K (fun r => g ((cut / K) * K + r)) := fun r hr =>
      hg_fit ((cut / K) * K + r) (by nlinarith)
    rw [lowSumsFast44_eq hrem_3L hLrem_le, hchunks (cut / K) hc_out]
    have htail : (∑ t ∈ range (cut % K), lane 44 t (packed 44 K (fun r => g ((cut / K) * K + r)))) =
        ∑ t ∈ range (cut % K), g ((cut / K) * K + t) :=
      Finset.sum_congr rfl fun t ht => by
        rw [lane_packed 44 K _ hc_fit t, if_pos ((mem_range.mp ht).trans hrem_lt)]
    have htail1 : (∑ t ∈ range (cut % K), t * lane 44 t (packed 44 K (fun r => g ((cut / K) * K + r)))) =
        ∑ t ∈ range (cut % K), t * g ((cut / K) * K + t) :=
      Finset.sum_congr rfl fun t ht => by
        rw [lane_packed 44 K _ hc_fit t, if_pos ((mem_range.mp ht).trans hrem_lt)]
    rw [htail, htail1]
    conv_rhs => rw [← hdivmod, Finset.sum_range_add, Finset.sum_range_add]
    refine Prod.ext rfl ?_
    have hadd : (∑ x ∈ range (cut % K), ((cut / K) * K + x) * g ((cut / K) * K + x)) =
        (cut / K) * K * ∑ r ∈ range (cut % K), g ((cut / K) * K + r) +
        ∑ r ∈ range (cut % K), r * g ((cut / K) * K + r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hadd]; ring

def lowSumsRange44to30 (K cut : ℕ) (chunks : List ℕ) : ℕ × ℕ :=
  let (s0, s1) := lowSumsRange44 K cut chunks
  let delta := (1 <<< 43) - (1 <<< 29)
  (s0 - cut * delta, s1 - (cut * (cut - 1) / 2) * delta)

theorem lowSumsRange44to30_eq {K cut nOut : ℕ} (hK : 0 < K) (hK23 : K ≤ 2 ^ 24)
    (hcut : cut ≤ nOut * K) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOut * K, g m < 2 ^ 30)
    (hchunks : ∀ c < nOut, chunks.getD c 0 = packed 44 K (fun r => g (c * K + r) + (2 ^ 43 - 2 ^ 29))) :
    lowSumsRange44to30 K cut chunks = (∑ m ∈ range cut, g m, ∑ m ∈ range cut, m * g m) := by
  have hg44 : ∀ m < nOut * K, g m + (2 ^ 43 - 2 ^ 29) < 2 ^ 44 := fun m hm => by
    have h1 := hg_fit m hm
    have h2 : (2 : ℕ) ^ 30 + (2 ^ 43 - 2 ^ 29) < 2 ^ 44 := by norm_num
    omega
  have h44 := lowSumsRange44_eq hK hK23 hcut hg44 hchunks
  unfold lowSumsRange44to30
  rw [h44, delta44to30_eq]
  dsimp only
  have hs0 : ∑ m ∈ range cut, (g m + (2 ^ 43 - 2 ^ 29)) =
      (∑ m ∈ range cut, g m) + cut * (2 ^ 43 - 2 ^ 29) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hs1 : ∑ m ∈ range cut, m * (g m + (2 ^ 43 - 2 ^ 29)) =
      (∑ m ∈ range cut, m * g m) + (cut * (cut - 1) / 2) * (2 ^ 43 - 2 ^ 29) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_range_id_nat]
  rw [hs0, hs1, Nat.add_sub_cancel, Nat.add_sub_cancel]

def extractWin44to30 (dPiece K start len : ℕ) (chunks : List ℕ) : ℕ :=
  if len = 0 then 0
  else
    let delta := (1 <<< 43) - (1 <<< 29)
    let c0 := start / K
    let c1 := (start + len - 1) / K
    ∑ c ∈ Finset.Icc c0 c1,
      let cStart := c * K
      let segLo := max start cStart
      let segHi := min (start + len) (cStart + K)
      let inOff := segLo - cStart
      let outOff := segLo - start
      let take := segHi - segLo
      let piece44 := ((chunks.getD c 0) >>> (44 * inOff)) % (1 <<< (44 * take))
      (compactFast44to30 take (piece44 - onesFast 44 take * delta)) <<< (30 * outOff)

theorem extractWin44to30_eq {dPiece K start len nOut : ℕ} (hK : 0 < K)
    (hKd : K ≤ 2 ^ dPiece) (hK28 : K < 2 ^ 28)
    (hlen : start + len ≤ nOut * K) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOut * K, g m < 2 ^ 30)
    (hchunks : ∀ c < nOut, chunks.getD c 0 = packed 44 K (fun r => g (c * K + r) + (2 ^ 43 - 2 ^ 29))) :
    extractWin44to30 dPiece K start len chunks = packed 30 len (fun r => g (start + r)) := by
  by_cases hl0 : len = 0
  · subst hl0; simp [extractWin44to30, packed, word]
  unfold extractWin44to30
  rw [if_neg hl0]
  dsimp only
  have hg44 : ∀ m < nOut * K, g m + (2 ^ 43 - 2 ^ 29) < 2 ^ 44 := fun m hm => by
    have h1 := hg_fit m hm
    have h2 : (2 : ℕ) ^ 30 + (2 ^ 43 - 2 ^ 29) < 2 ^ 44 := by norm_num
    omega
  have hpiece : ∀ c ∈ Finset.Icc (start / K) ((start + len - 1) / K),
      (compactFast44to30 (min (start + len) (c * K + K) - max start (c * K))
        ((((chunks.getD c 0) >>> (44 * (max start (c * K) - c * K))) %
            (1 <<< (44 * (min (start + len) (c * K + K) - max start (c * K))))) -
          onesFast 44 (min (start + len) (c * K + K) - max start (c * K)) * ((1 <<< 43) - (1 <<< 29)))) <<<
          (30 * (max start (c * K) - start)) =
        ∑ t ∈ Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start),
          g (start + t) * (2 ^ 30) ^ t := by
    intro c hc
    have hcb := Finset.mem_Icc.mp hc
    have hc_out : c < nOut := by
      have hc1 : c ≤ (start + len - 1) / K := hcb.2
      have h1 : c * K ≤ start + len - 1 := (Nat.le_div_iff_mul_le hK).mp hc1
      exact (Nat.mul_lt_mul_right hK).mp (by omega)
    have hc_fit : Fits 44 K (fun r => g (c * K + r) + (2 ^ 43 - 2 ^ 29)) := fun r hr =>
      hg44 (c * K + r) (by nlinarith)
    have hhi_le : min (start + len) (c * K + K) ≤ c * K + K := min_le_right _ _
    have hlo_ge : c * K ≤ max start (c * K) := le_max_right _ _
    have hseg : max start (c * K) ≤ min (start + len) (c * K + K) := by
      have ha1 : start < c * K + K := by
        have := Nat.div_mul_le_self start K
        have : start / K * K ≤ c * K := Nat.mul_le_mul_right K hcb.1
        have := Nat.lt_div_mul_add (a := start) hK
        omega
      have ha2 : c * K < start + len := by
        have h1 : c * K ≤ start + len - 1 := (Nat.le_div_iff_mul_le hK).mp hcb.2
        omega
      omega
    set take := min (start + len) (c * K + K) - max start (c * K)
    have htake_le_K : take ≤ K := by omega
    have htake28 : take < 2 ^ 28 := lt_of_le_of_lt htake_le_K hK28
    have htake_le_d : take ≤ 2 ^ dPiece := le_trans htake_le_K hKd
    rw [hchunks c hc_out, low_lanes 44 _ _ (by decide)]
    have hpack : packed 44 take
        (fun t => lane 44 t (packed 44 K (fun r => g (c * K + r) + (2 ^ 43 - 2 ^ 29)) >>>
          (44 * (max start (c * K) - c * K)))) =
        packed 44 take (fun r => g (max start (c * K) + r) + (2 ^ 43 - 2 ^ 29)) := by
      refine pack_congr 44 take fun r hr => ?_
      rw [lane_shr, lane_packed 44 K _ hc_fit, if_pos (by omega),
        show c * K + (r + (max start (c * K) - c * K)) = max start (c * K) + r by omega]
    have hfit_delta : Fits 44 take (fun _ => 2 ^ 43 - 2 ^ 29) := fun _ _ => by norm_num
    have hfit_take30 : Fits 30 take (fun r => g (max start (c * K) + r)) := fun r hr => by
      have hm_lt : max start (c * K) + r < start + len := by omega
      exact hg_fit _ (hm_lt.trans_le hlen)
    rw [hpack, delta44to30_eq, onesFast_eq (by decide) htake28, constant_eq 44 take _ (by decide),
      pack_sub 44 take _ _ (fun _ _ => le_add_self)]
    have hsub_eq : packed 44 take (fun r => g (max start (c * K) + r) + (2 ^ 43 - 2 ^ 29) - (2 ^ 43 - 2 ^ 29)) =
        packed 44 take (fun r => g (max start (c * K) + r)) :=
      pack_congr 44 take fun r _ => Nat.add_sub_cancel _ _
    rw [hsub_eq, compactFast44to30_eq hfit_take30, Nat.shiftLeft_eq]
    simp only [packed, word, Finset.sum_mul]
    rw [pow_mul]
    have hico : Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start) =
        (range take).image (fun r => (max start (c * K) - start) + r) := by
      ext t; simp only [mem_Ico, mem_image, mem_range]; constructor
      · intro ⟨ha, hb⟩; exact ⟨t - (max start (c * K) - start), by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hico, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : start + ((max start (c * K) - start) + r) = max start (c * K) + r := by omega
    rw [h1, pow_add]
    ring
  rw [Finset.sum_congr rfl hpiece]
  have hIco : ∀ d, start / K ≤ d →
      (∑ c ∈ Finset.Icc (start / K) d,
        ∑ t ∈ Finset.Ico (max start (c * K) - start) (min (start + len) (c * K + K) - start),
          g (start + t) * (2 ^ 30) ^ t) =
      ∑ t ∈ Finset.Ico 0 (min (start + len) (d * K + K) - start),
        g (start + t) * (2 ^ 30) ^ t := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hlo : max start (start / K * K) - start = 0 := by
        have := Nat.div_mul_le_self start K; omega
      rw [hlo]
    | succ d hd ih =>
      have hsub : Finset.Icc (start / K) (d + 1) = insert (d + 1) (Finset.Icc (start / K) d) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hsub, Finset.sum_insert (by simp [Finset.mem_Icc]), ih, add_comm]
      have hdK : (d + 1) * K = d * K + K := by ring
      have ha : start < d * K + K := by
        have := Nat.div_mul_le_self start K
        have : start / K * K ≤ d * K := Nat.mul_le_mul_right K hd
        have := Nat.lt_div_mul_add (a := start) hK
        omega
      by_cases hle : d * K + K ≤ start + len
      · have hstep_lo : max start ((d + 1) * K) - start = min (start + len) (d * K + K) - start := by omega
        have hle2 : min (start + len) (d * K + K) - start ≤ min (start + len) ((d + 1) * K + K) - start := by
          refine Nat.sub_le_sub_right (min_le_min_left _ ?_) start; rw [hdK]; omega
        rw [hstep_lo, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle2]
      · have hlt_i : min (start + len) ((d + 1) * K + K) - start ≤ max start ((d + 1) * K) - start := by omega
        have heq_m : min (start + len) (d * K + K) - start = min (start + len) ((d + 1) * K + K) - start := by
          have : d * K + K ≤ (d + 1) * K + K := by rw [hdK]; omega
          omega
        rw [Finset.Ico_eq_empty_of_le hlt_i, Finset.sum_empty, add_zero, heq_m]
  have hbound : start / K ≤ (start + len - 1) / K := Nat.div_le_div_right (by omega)
  rw [hIco ((start + len - 1) / K) hbound]
  have htop : min (start + len) (((start + len - 1) / K) * K + K) - start = len := by
    have := Nat.lt_div_mul_add (a := start + len - 1) hK
    omega
  rw [htop, Nat.Ico_zero_eq_range]
  rfl

def foldFast (nb z : ℕ) : ℕ × ℕ :=
  let o1 := oddsFast 30 (2 * (2 * nb)) z
  let y1 := evensFast 30 (2 * (2 * nb)) z + o1
  let h2 := oddsFast 60 (2 * nb) y1
  let y2 := evensFast 60 (2 * nb) y1 + h2
  let d2 := evensFast 60 (2 * nb) o1 + oddsFast 60 (2 * nb) o1 + 2 * h2
  let h3 := oddsFast 120 nb y2
  (evensFast 120 nb y2 + h3, evensFast 120 nb d2 + oddsFast 120 nb d2 + 4 * h3)

theorem foldFast_eq {nb : ℕ} (hnb : 2 * (2 * nb) < 2 ^ 28) (g : ℕ → ℕ)
    (fit : Fits 30 (2 * (2 * (2 * nb))) g) :
    foldFast nb (packed 30 (2 * (2 * (2 * nb))) g) =
      (packed 240 nb (cnt8 g), packed 240 nb (delta8 g)) := by
  rw [← fold_eq nb g fit]
  have h2nb : 2 * nb < 2 ^ 28 := by omega
  have hnb28 : nb < 2 ^ 28 := by omega
  simp only [foldFast, Ap2PowMomentLaw.fold, evensFast_eq (by decide : 0 < 30) hnb, oddsFast_eq (by decide : 0 < 30) hnb,
    evensFast_eq (by decide : 0 < 60) h2nb, oddsFast_eq (by decide : 0 < 60) h2nb,
    evensFast_eq (by decide : 0 < 120) hnb28, oddsFast_eq (by decide : 0 < 120) hnb28]

def fold2_240 (d M c d8 : ℕ) : ℕ × ℕ :=
  let evc := compactFast d 480 240 (evensFast 240 M c)
  let odc := compactFast d 480 240 (oddsFast 240 M c)
  let evd := compactFast d 480 240 (evensFast 240 M d8)
  let odd := compactFast d 480 240 (oddsFast 240 M d8)
  (evc + odc, evd + odd + 8 * odc)

theorem fold2_240_eq {d M : ℕ} (hM : M ≤ 2 ^ d) (hM28 : M < 2 ^ 28)
    (g : ℕ → ℕ) (hg : ∀ p < 16 * M, g p < 2 ^ 30) :
    fold2_240 d M (packed 240 (2 * M) (cnt8 g)) (packed 240 (2 * M) (delta8 g)) =
      (packed 240 M (fun t => ∑ r ∈ range 16, g (16 * t + r)),
       packed 240 M (fun t => ∑ r ∈ range 16, r * g (16 * t + r))) := by
  have c30 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  have hfitc : Fits 240 (2 * M) (cnt8 g) := fun j hj => by
    have h0 := hg (8 * j) (by omega); have h1 := hg (8 * j + 1) (by omega)
    have h2 := hg (8 * j + 2) (by omega); have h3 := hg (8 * j + 3) (by omega)
    have h4 := hg (8 * j + 4) (by omega); have h5 := hg (8 * j + 5) (by omega)
    have h6 := hg (8 * j + 6) (by omega); have h7 := hg (8 * j + 7) (by omega)
    unfold cnt8; refine lt_of_lt_of_le ?_ (by norm_num : 8 * 2 ^ 30 ≤ 2 ^ 240); omega
  have hfitd : Fits 240 (2 * M) (delta8 g) := fun j hj => by
    have h1 := hg (8 * j + 1) (by omega); have h2 := hg (8 * j + 2) (by omega)
    have h3 := hg (8 * j + 3) (by omega); have h4 := hg (8 * j + 4) (by omega)
    have h5 := hg (8 * j + 5) (by omega); have h6 := hg (8 * j + 6) (by omega)
    have h7 := hg (8 * j + 7) (by omega)
    unfold delta8; refine lt_of_lt_of_le ?_ (by norm_num : 28 * 2 ^ 30 ≤ 2 ^ 240); omega
  have hevc : compactFast d 480 240 (evensFast 240 M (packed 240 (2 * M) (cnt8 g))) =
      packed 240 M (fun t => cnt8 g (2 * t)) := by
    rw [compactFast_eq _ _ _ _ (by decide), evensFast_eq (by decide) hM28, evens_eq (by decide) _ hfitc]
    exact compact_n (by decide) (by decide) hM _ fun t ht => hfitc (2 * t) (by omega)
  have hodc : compactFast d 480 240 (oddsFast 240 M (packed 240 (2 * M) (cnt8 g))) =
      packed 240 M (fun t => cnt8 g (2 * t + 1)) := by
    rw [compactFast_eq _ _ _ _ (by decide), oddsFast_eq (by decide) hM28, odds_eq (by decide) _ hfitc]
    exact compact_n (by decide) (by decide) hM _ fun t ht => hfitc (2 * t + 1) (by omega)
  have hevd : compactFast d 480 240 (evensFast 240 M (packed 240 (2 * M) (delta8 g))) =
      packed 240 M (fun t => delta8 g (2 * t)) := by
    rw [compactFast_eq _ _ _ _ (by decide), evensFast_eq (by decide) hM28, evens_eq (by decide) _ hfitd]
    exact compact_n (by decide) (by decide) hM _ fun t ht => hfitd (2 * t) (by omega)
  have hodd : compactFast d 480 240 (oddsFast 240 M (packed 240 (2 * M) (delta8 g))) =
      packed 240 M (fun t => delta8 g (2 * t + 1)) := by
    rw [compactFast_eq _ _ _ _ (by decide), oddsFast_eq (by decide) hM28, odds_eq (by decide) _ hfitd]
    exact compact_n (by decide) (by decide) hM _ fun t ht => hfitd (2 * t + 1) (by omega)
  unfold fold2_240; dsimp only
  rw [hevc, hodc, hevd, hodd, scale_pack, pack_add, pack_add, pack_add]
  refine Prod.ext (pack_congr 240 M fun t _ => ?_) (pack_congr 240 M fun t _ => ?_)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, cnt8]
    ring_nf
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, cnt8, delta8]
    ring_nf

def foldB (b d M z : ℕ) : ℕ × ℕ :=
  match b with
  | 0 => (expandPow2Fast d 30 240 z, 0)
  | 1 =>
    let ev := evensFast 30 M z
    let od := oddsFast 30 M z
    (expandPow2Fast d 60 240 (ev + od), expandPow2Fast d 60 240 od)
  | 2 =>
    let o1 := oddsFast 30 (2 * M) z
    let y1 := evensFast 30 (2 * M) z + o1
    let h2 := oddsFast 60 M y1
    let y2 := evensFast 60 M y1 + h2
    let d2 := evensFast 60 M o1 + oddsFast 60 M o1 + 2 * h2
    (expandPow2Fast d 120 240 y2, expandPow2Fast d 120 240 d2)
  | 3 => foldFast M z
  | _ =>
    let (c8, d8) := foldFast (2 * M) z
    fold2_240 d M c8 d8

theorem foldB_eq {b d M : ℕ} (hb : b ≤ 4) (hM : M ≤ 2 ^ d) (hM26 : 8 * M < 2 ^ 28)
    (g : ℕ → ℕ) (hg : Fits 30 (2 ^ b * M) g) :
    foldB b d M (packed 30 (2 ^ b * M) g) =
      (packed 240 M (fun t => ∑ r ∈ range (2 ^ b), g (2 ^ b * t + r)),
       packed 240 M (fun t => ∑ r ∈ range (2 ^ b), r * g (2 ^ b * t + r))) := by
  have hM28 : M < 2 ^ 28 := by omega
  have h2M28 : 2 * M < 2 ^ 28 := by omega
  have h4M28 : 2 * (2 * M) < 2 ^ 28 := by omega
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp only [pow_zero, one_mul, foldB]
    rw [expandPow2Fast_n (by decide) (by decide) hM _ (by simpa using hg)]
    refine Prod.ext (pack_congr 240 M fun t _ => ?_) ?_
    · simp
    · simp [packed, word]
  · simp only [pow_one, foldB]
    have hg2 : Fits 30 (2 * M) g := hg
    rw [evensFast_eq (by decide) hM28, oddsFast_eq (by decide) hM28,
      evens_eq (by decide) _ hg2, odds_eq (by decide) _ hg2, pack_add]
    have hfit_sum : Fits 60 M (fun i => g (2 * i) + g (2 * i + 1)) := fun i hi => by
      have h0 := hg2 (2 * i) (by omega); have h1 := hg2 (2 * i + 1) (by omega)
      refine lt_of_lt_of_le (add_lt_add h0 h1) (by norm_num)
    have hfit_od : Fits 60 M (fun i => g (2 * i + 1)) := fun i hi =>
      (hg2 (2 * i + 1) (by omega)).trans (by norm_num)
    rw [expandPow2Fast_n (by decide) (by decide) hM _ hfit_sum,
      expandPow2Fast_n (by decide) (by decide) hM _ hfit_od]
    refine Prod.ext (pack_congr 240 M fun t _ => ?_) (pack_congr 240 M fun t _ => ?_)
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
  · have h4M : (2 : ℕ) ^ 2 * M = 2 * (2 * M) := by ring
    simp only [foldB]
    have hg4 : Fits 30 (2 * (2 * M)) g := h4M ▸ hg
    rw [h4M, evensFast_eq (by decide) h2M28, oddsFast_eq (by decide) h2M28,
      evens_eq (by decide) _ hg4, odds_eq (by decide) _ hg4, pack_add,
      show 2 * 30 = 60 by rfl]
    have ho1_fit : Fits 60 (2 * M) (fun j => g (2 * j + 1)) := fun j hj =>
      (hg4 (2 * j + 1) (by omega)).trans (by norm_num)
    have hy1_fit : Fits 60 (2 * M) (fun j => g (2 * j) + g (2 * j + 1)) := fun j hj => by
      have h0 := hg4 (2 * j) (by omega); have h1 := hg4 (2 * j + 1) (by omega)
      refine lt_of_lt_of_le (add_lt_add h0 h1) (by norm_num)
    simp only [evensFast_eq (w := 60) (by decide) hM28, oddsFast_eq (w := 60) (by decide) hM28]
    rw [evens_eq (by decide) _ hy1_fit, odds_eq (by decide) _ hy1_fit,
      evens_eq (by decide) _ ho1_fit, odds_eq (by decide) _ ho1_fit,
      scale_pack, pack_add, pack_add, pack_add, show 2 * 60 = 120 by rfl]
    have hy2_fit : Fits 120 M (fun t => g (2 * (2 * t)) + g (2 * (2 * t) + 1) + (g (2 * (2 * t + 1)) + g (2 * (2 * t + 1) + 1))) := fun t ht => by
      have h0 := hg4 (2 * (2 * t)) (by omega); have h1 := hg4 (2 * (2 * t) + 1) (by omega)
      have h2 := hg4 (2 * (2 * t + 1)) (by omega); have h3 := hg4 (2 * (2 * t + 1) + 1) (by omega)
      have hlt4 : g (2 * (2 * t)) + g (2 * (2 * t) + 1) + (g (2 * (2 * t + 1)) + g (2 * (2 * t + 1) + 1)) < 4 * 2 ^ 30 := by
        linarith
      exact hlt4.trans_le (by norm_num)
    have hd2_fit : Fits 120 M (fun t => g (2 * (2 * t) + 1) + g (2 * (2 * t + 1) + 1) + 2 * (g (2 * (2 * t + 1)) + g (2 * (2 * t + 1) + 1))) := fun t ht => by
      have h1 := hg4 (2 * (2 * t) + 1) (by omega)
      have h2 := hg4 (2 * (2 * t + 1)) (by omega); have h3 := hg4 (2 * (2 * t + 1) + 1) (by omega)
      have hlt6 : g (2 * (2 * t) + 1) + g (2 * (2 * t + 1) + 1) + 2 * (g (2 * (2 * t + 1)) + g (2 * (2 * t + 1) + 1)) < 6 * 2 ^ 30 := by
        linarith
      exact hlt6.trans_le (by norm_num)
    rw [expandPow2Fast_n (by decide) (by decide) hM _ hy2_fit,
      expandPow2Fast_n (by decide) (by decide) hM _ hd2_fit]
    refine Prod.ext (pack_congr 240 M fun t _ => ?_) (pack_congr 240 M fun t _ => ?_)
    · simp [Finset.sum_range_succ]; ring
    · simp [Finset.sum_range_succ]; ring
  · have h8M : (2 : ℕ) ^ 3 * M = 2 * (2 * (2 * M)) := by ring
    have hg8 : Fits 30 (2 * (2 * (2 * M))) g := h8M ▸ hg
    rw [h8M]; dsimp only [foldB]
    rw [foldFast_eq h4M28 g hg8]
    refine Prod.ext (pack_congr 240 M fun t _ => ?_) (pack_congr 240 M fun t _ => ?_)
    · simp [cnt8, Finset.sum_range_succ]
    · simp [delta8, Finset.sum_range_succ]
  · have h16M : (2 : ℕ) ^ 4 * M = 2 * (2 * (2 * (2 * M))) := by ring
    have hg16 : Fits 30 (2 * (2 * (2 * (2 * M)))) g := h16M ▸ hg
    have hg16' : ∀ p < 16 * M, g p < 2 ^ 30 := fun p hp => hg16 p (by omega)
    rw [h16M]; dsimp only [foldB]
    rw [foldFast_eq (by omega : 2 * (2 * (2 * M)) < 2 ^ 28) g hg16]
    dsimp only
    exact fold2_240_eq hM hM28 g hg16'

/-! ## Unified Per-Stage Moment Evaluator `evalStageMom` -/

def dGrid (k : ℕ) : ℕ :=
  if k = 0 then 20 else if k = 1 then 19 else if k ≤ 3 then 18 else 17

def stageSh (p : ℕ) : ℕ :=
  if p ≤ 4 then p else 2 * stageStride p - 2 + p

def stageBase (k p : ℕ) (isHi : Bool) : ℕ :=
  if isHi then JStart k else JStart k - stageSh p

def stageA (k p : ℕ) (isHi : Bool) : ℕ :=
  let s := stageStride p
  let op := (p * jBase k) / s
  if isHi then s * op + stageSh p else s * op

def stageW0 (k p : ℕ) (isHi : Bool) : ℕ :=
  let s := stageStride p
  let op := (p * jBase k) / s
  stageBase k p isHi / s - op + 1

def stageLim (k p : ℕ) (isHi : Bool) (i : ℕ) : ℕ :=
  let s := stageStride p
  let op := (p * jBase k) / s
  if p = 1 then c1NumChunks k * Kchunk k
  else (stageBase k p isHi + ws k * i) / s - op + 1

def evalStageMom (k p : ℕ) (isHi : Bool) (chunks : List ℕ) : ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := NGrid k
  let W0 := stageW0 k p isHi
  let A := stageA k p isHi
  if p = 1 then
    let (low0, low1) := lowSumsRange30 K (c1NumChunks k * K) chunks
    (A * low0 + low1) * onesFast 240 N
  else if ws k % s = 0 then
    let step := ws k / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let (low0, low1) := lowSumsRange30 K W0 chunks
    let win := extractWin30 K W0 (step * (N - 1)) chunks
    let d := dGrid k
    let (cntW, delW) := foldB b d (N - 1) win
    let c0 := (prefixW 240 (N - 1) cntW) <<< 240
    let d0 := (prefixW 240 (N - 1) delW) <<< 240
    let c1 := (prefixW 240 (N - 1) (fast d 240 cntW)) <<< 240
    (A * low0 + s * low1) * onesFast 240 N + (A + s * W0) * c0 + s * d0 + (s * step) * c1
  else
    let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
    let d0 := dGrid k - dup
    let phase := (stageBase k p isHi % s) / ws k
    let tMax := (phase + N - 1) / (2 ^ dup)
    let (low0, low1) := lowSumsRange30 K W0 chunks
    let win := extractWin30 K W0 tMax chunks
    let w240 := expandPow2Fast d0 30 240 win
    let c0 := (prefixW 240 tMax w240) <<< 240
    let c1 := (prefixW 240 tMax (fast d0 240 w240)) <<< 240
    let momT := (A * low0 + s * low1) * onesFast 240 (tMax + 1) + (A + s * W0) * c0 + s * c1
    ((dupPow2 dup d0 240 momT) >>> (240 * phase)) % (1 <<< (240 * N))

theorem shl_240_eq {N : ℕ} (hN : 0 < N) {h : ℕ → ℕ} (hfit : Fits 240 (N - 1) h) :
    (packed 240 (N - 1) h) <<< 240 =
      packed 240 N (fun i => if i = 0 then 0 else h (i - 1)) := by
  have h1 : N = 1 + (N - 1) := by omega
  conv_rhs => rw [h1, packed, Ap2PowWords.split (2 ^ 240) 1 (N - 1)]
  have h0 : word (2 ^ 240) 1 (fun i => if i = 0 then 0 else h (i - 1)) = 0 := by
    simp [word]
  rw [h0, zero_add, pow_one, Nat.shiftLeft_eq, Nat.mul_comm]
  congr 1
  exact pack_congr 240 (N - 1) fun j _ => by simp

theorem mom_params_ok : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
    0 < NGrid k ∧ NGrid k ≤ 2 ^ dGrid k ∧ NGrid k < 2 ^ 20 ∧
    0 < KStage k p ∧ KStage k p ≤ 2 ^ 24 ∧
    limS k p ≤ nOutStage k p * KStage k p ∧
    (∀ isHi : Bool,
      (p ≠ 1 → stageW0 k p isHi ≤ limS k p) ∧
      stageA k p isHi < 2 ^ 28 ∧
      (p ≠ 1 → stageW0 k p isHi < 2 ^ 27) ∧
      (p ≠ 1 → ws k % stageStride p = 0 →
        stageW0 k p isHi + (ws k / stageStride p) * (NGrid k - 1) ≤ limS k p ∧
        (let step := ws k / stageStride p
         let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
         b ≤ 4 ∧ 2 ^ b = ws k / stageStride p)) ∧
      (p ≠ 1 → ws k % stageStride p ≠ 0 →
        let dup := if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3
        let d0 := dGrid k - dup
        let phase := (stageBase k p isHi % stageStride p) / ws k
        let tMax := (phase + NGrid k - 1) / (2 ^ dup)
        2 ^ dup * ws k = stageStride p ∧
        stageW0 k p isHi + tMax ≤ limS k p ∧
        tMax + 1 ≤ 2 ^ d0 ∧ d0 ≤ 18)) := by
  intro k hk p hp
  have hp_eq : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hk_eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_eq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun isHi => ?_⟩ <;>
    cases isHi <;> dsimp only <;> decide

theorem mom_lim_rel : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < NGrid k,
    (p = 1 → stageLim k 1 isHi i ≤ (stageBase k 1 isHi + ws k * i) - (1 * jBase k) / 1 + 1) ∧
    (p ≠ 1 → ws k % stageStride p = 0 →
      (stageBase k p isHi + ws k * i) / stageStride p - (p * jBase k) / stageStride p + 1 =
        stageW0 k p isHi + (ws k / stageStride p) * i) := by
  have h1 : ∀ k ≤ 4, ∀ isHi : Bool,
      c1NumChunks k * Kchunk k ≤ (stageBase k 1 isHi) - jBase k + 1 := by decide
  have hdiv : ∀ k ≤ 4, ∀ p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      ws k % stageStride p = 0 →
      stageStride p ∣ ws k ∧
        (p * jBase k) / stageStride p ≤ stageBase k p isHi / stageStride p := by decide
  intro k hk p hp isHi i hi
  constructor
  · intro hp1; subst hp1
    have hle := h1 k hk isHi
    simp only [stageLim, stageStride, Nat.div_one, Nat.one_mul, ↓reduceIte]
    omega
  · intro hp1 hmod
    have hp27 : p ∈ ({2, 3, 4, 5, 6, 7} : Finset ℕ) := by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact (hp1 rfl).elim
      · exact h
    obtain ⟨hd_ws, hop_le⟩ := hdiv k hk p hp27 isHi hmod
    have hp_eq : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp27
      omega
    have hs_pos : 0 < stageStride p := by
      rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨b, hb⟩ := hd_ws
    have hdiv_lhs : (stageBase k p isHi + ws k * i) / stageStride p =
        stageBase k p isHi / stageStride p + b * i := by
      rw [hb, show stageStride p * b * i = (b * i) * stageStride p by ring,
        Nat.add_mul_div_right _ _ hs_pos]
    have hdiv_ws : ws k / stageStride p = b := by
      rw [hb, Nat.mul_div_right _ hs_pos]
    rw [hdiv_lhs, stageW0, hdiv_ws]
    omega

theorem mom_lim_dup_rel : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool, ∀ i < NGrid k,
    p ≠ 1 → ws k % stageStride p ≠ 0 →
    let s := stageStride p
    let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
    let phase := (stageBase k p isHi % s) / ws k
    (stageBase k p isHi + ws k * i) / s - (p * jBase k) / s + 1 =
      stageW0 k p isHi + (phase + i) / (2 ^ dup) := by
  have hop : ∀ k ≤ 4, ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ isHi : Bool,
      p ≠ 1 → ws k % stageStride p ≠ 0 →
      (p * jBase k) / stageStride p ≤ stageBase k p isHi / stageStride p ∧
      0 < ws k ∧
      (let s := stageStride p
       let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
       2 ^ dup * ws k = s) := by decide
  intro k hk p hp isHi i _ hp1 hmod
  obtain ⟨hop_le, hw_pos, hsw⟩ := hop k hk p hp isHi hp1 hmod
  set s := stageStride p
  set dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
  set phase := (stageBase k p isHi % s) / ws k
  dsimp only at hsw
  change 2 ^ dup * ws k = s at hsw
  have hs_pos : 0 < s := by
    rw [← hsw]; exact Nat.mul_pos (Nat.two_pow_pos dup) hw_pos
  have hbase_eq : stageBase k p isHi = s * (stageBase k p isHi / s) + stageBase k p isHi % s :=
    (Nat.div_add_mod (stageBase k p isHi) s).symm
  have hmod_s : stageBase k p isHi % s = ws k * phase + stageBase k p isHi % s % ws k :=
    (Nat.div_add_mod (stageBase k p isHi % s) (ws k)).symm
  have hq := Nat.div_add_mod (phase + i) (2 ^ dup)
  have hrem_lt : ws k * ((phase + i) % 2 ^ dup) + stageBase k p isHi % s % ws k < s := by
    have h1 : (phase + i) % 2 ^ dup < 2 ^ dup := Nat.mod_lt _ (Nat.two_pow_pos dup)
    have h2 : stageBase k p isHi % s % ws k < ws k := Nat.mod_lt _ hw_pos
    calc ws k * ((phase + i) % 2 ^ dup) + stageBase k p isHi % s % ws k
        < ws k * ((phase + i) % 2 ^ dup) + ws k := Nat.add_lt_add_left h2 _
      _ = ws k * ((phase + i) % 2 ^ dup + 1) := by ring
      _ ≤ ws k * 2 ^ dup := Nat.mul_le_mul_left _ h1
      _ = s := by rw [Nat.mul_comm, hsw]
  have hdiv : (stageBase k p isHi + ws k * i) / s =
      stageBase k p isHi / s + (phase + i) / 2 ^ dup := by
    have hsum : stageBase k p isHi + ws k * i =
        s * (stageBase k p isHi / s + (phase + i) / 2 ^ dup) +
          (ws k * ((phase + i) % 2 ^ dup) + stageBase k p isHi % s % ws k) := by
      calc stageBase k p isHi + ws k * i
          = s * (stageBase k p isHi / s) + (ws k * (phase + i) + stageBase k p isHi % s % ws k) := by
            conv_lhs => rw [hbase_eq, hmod_s]
            ring
        _ = s * (stageBase k p isHi / s) +
            (ws k * (2 ^ dup * ((phase + i) / 2 ^ dup) + (phase + i) % 2 ^ dup) + stageBase k p isHi % s % ws k) := by
            rw [hq]
        _ = s * (stageBase k p isHi / s + (phase + i) / 2 ^ dup) +
            (ws k * ((phase + i) % 2 ^ dup) + stageBase k p isHi % s % ws k) := by
            rw [← hsw]; ring
    rw [hsum, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  dsimp only [s, dup, phase] at *
  rw [hdiv]
  unfold stageW0
  dsimp only
  rw [Nat.add_comm (stageBase k p isHi / stageStride p) _, Nat.add_sub_assoc hop_le]
  ring

theorem mem7_props {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) :
    1 ≤ p ∧ p ≤ 7 ∧ stageStride p ≤ 64 ∧ limS k p < 2 ^ 28 := by
  have hp_eq : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
  have hk_eq : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hp_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk_eq with rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalStageMom_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (isHi : Bool) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 30 (KStage k p) (fun r => g (c * KStage k p + r))) :
    evalStageMom k p isHi chunks =
      packed 240 (NGrid k) (fun i =>
        ∑ m ∈ range (stageLim k p isHi i), (stageA k p isHi + stageStride p * m) * g m) := by
  obtain ⟨hN_pos, hNd, hN20, hK_pos, hK23, hlim_le, hmeta⟩ := mom_params_ok k hk p hp
  obtain ⟨hW0_lim, hA28, hW027, hdiv_meta, hdup_meta⟩ := hmeta isHi
  have hs_le64 : stageStride p ≤ 64 := (mem7_props hk hp).2.2.1
  have hN28 : NGrid k < 2 ^ 28 := hN20.trans (by decide)
  by_cases hp1 : p = 1
  · subst hp1
    have hs1 : stageStride 1 = 1 := rfl
    have hlim_eq : limS k 1 = c1NumChunks k * KStage k 1 := by
      simp only [limS, KStage, stageStride, Nat.div_one, ↓reduceIte]
    have hlow := lowSumsRange30_eq hK_pos hK23 (hlim_eq ▸ hlim_le) hg_fit hchunks
    have hK1 : KStage k 1 = Kchunk k := by simp [KStage, stageStride]
    unfold evalStageMom
    simp only [↓reduceIte]
    rw [hK1] at hlow ⊢
    rw [hlow, onesFast_eq (by decide : 0 < 240) hN28, Nat.mul_comm _ (ones 240 (NGrid k)),
      constant_eq 240 (NGrid k) _ (by decide)]
    refine pack_congr 240 (NGrid k) fun i _ => ?_
    simp only [stageLim, hs1, one_mul, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · by_cases hmod : ws k % stageStride p = 0
    · obtain ⟨hwin_lim, hb_meta⟩ := hdiv_meta hp1 hmod
      set step := ws k / stageStride p
      set b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
      obtain ⟨hb4, hbpow⟩ := hb_meta
      have hlow := lowSumsRange30_eq hK_pos hK23 ((hW0_lim hp1).trans hlim_le) hg_fit hchunks
      have hwin_eq := extractWin30_eq hK_pos (hwin_lim.trans hlim_le) hg_fit hchunks
      have hg_win_fit : Fits 30 (2 ^ b * (NGrid k - 1)) (fun r => g (stageW0 k p isHi + r)) := fun r hr => by
        rw [hbpow] at hr
        exact hg_fit _ (by omega)
      have hM_le_d : NGrid k - 1 ≤ 2 ^ dGrid k := by omega
      have hM26 : 8 * (NGrid k - 1) < 2 ^ 28 := by omega
      have hfold := foldB_eq hb4 hM_le_d hM26 (fun r => g (stageW0 k p isHi + r)) hg_win_fit
      let cntf := fun t => ∑ r ∈ range (2 ^ b), g (stageW0 k p isHi + (2 ^ b * t + r))
      let delf := fun t => ∑ r ∈ range (2 ^ b), r * g (stageW0 k p isHi + (2 ^ b * t + r))
      have hcnt_lt34 : ∀ t < NGrid k - 1, cntf t ≤ 16 * 2 ^ 30 := fun t ht => by
        have h2b16 : 2 ^ b ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) hb4).trans (by norm_num)
        have h1 : cntf t ≤ ∑ _r ∈ range (2 ^ b), 2 ^ 30 :=
          Finset.sum_le_sum fun r hr => (hg_win_fit (2 ^ b * t + r) (by
            have hr' := mem_range.mp hr
            nlinarith)).le
        calc cntf t ≤ 2 ^ b * 2 ^ 30 := h1.trans_eq (by simp)
          _ ≤ 16 * 2 ^ 30 := Nat.mul_le_mul_right _ h2b16
      have hdel_lt38 : ∀ t < NGrid k - 1, delf t ≤ 256 * 2 ^ 30 := fun t ht => by
        have h2b16 : 2 ^ b ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) hb4).trans (by norm_num)
        have h1 : delf t ≤ ∑ _r ∈ range (2 ^ b), 16 * 2 ^ 30 :=
          Finset.sum_le_sum fun r hr => by
            have hr' := mem_range.mp hr
            exact Nat.mul_le_mul (hr'.le.trans h2b16) (hg_win_fit _ (by nlinarith)).le
        calc delf t ≤ 2 ^ b * (16 * 2 ^ 30) := h1.trans_eq (by simp)
          _ ≤ 16 * (16 * 2 ^ 30) := Nat.mul_le_mul_right _ h2b16
          _ = 256 * 2 ^ 30 := by ring
      have htot_c0 : total cntf (NGrid k - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap hcnt_lt34
        have h2 : (NGrid k - 1) * (16 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc (NGrid k - 1) * (16 * 2 ^ 30) ≤ 2 ^ 20 * (16 * 2 ^ 30) := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have htot_d0 : total delf (NGrid k - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap hdel_lt38
        have h2 : (NGrid k - 1) * (256 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc (NGrid k - 1) * (256 * 2 ^ 30) ≤ 2 ^ 20 * (256 * 2 ^ 30) := Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hcnt_fit : Fits 240 (NGrid k - 1) cntf := fun t ht =>
        (hcnt_lt34 t ht).trans_lt (by norm_num)
      have hfast_c : fast (dGrid k) 240 (packed 240 (NGrid k - 1) cntf) =
          packed 240 (NGrid k - 1) (fun t => t * cntf t) :=
        fast_ok (by decide) hM_le_d cntf hcnt_fit
      have htot_c1 : total (fun t => t * cntf t) (NGrid k - 1) < 2 ^ 240 - 1 := by
        have h1 := total_cap (f := fun t => t * cntf t) (n := NGrid k - 1) (L := 2 ^ 20 * (16 * 2 ^ 30))
          fun t ht => Nat.mul_le_mul (by omega) (hcnt_lt34 t ht)
        have h2 : (NGrid k - 1) * (2 ^ 20 * (16 * 2 ^ 30)) < 2 ^ 240 - 1 := by
          calc (NGrid k - 1) * (2 ^ 20 * (16 * 2 ^ 30)) ≤ 2 ^ 20 * (2 ^ 20 * (16 * 2 ^ 30)) :=
                Nat.mul_le_mul_right _ (by omega)
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hfit_cum_c0 : Fits 240 (NGrid k - 1) (cumulative cntf) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := cntf) (Finset.range_mono (show i + 1 ≤ NGrid k - 1 by omega))
        exact this.trans_lt (htot_c0.trans (by norm_num))
      have hfit_cum_d0 : Fits 240 (NGrid k - 1) (cumulative delf) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := delf) (Finset.range_mono (show i + 1 ≤ NGrid k - 1 by omega))
        exact this.trans_lt (htot_d0.trans (by norm_num))
      have hfit_cum_c1 : Fits 240 (NGrid k - 1) (cumulative (fun t => t * cntf t)) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := fun t => t * cntf t)
          (Finset.range_mono (show i + 1 ≤ NGrid k - 1 by omega))
        exact this.trans_lt (htot_c1.trans (by norm_num))
      have hwin_eq2 : extractWin30 (KStage k p) (stageW0 k p isHi) (ws k / stageStride p * (NGrid k - 1)) chunks =
          packed 30 (2 ^ b * (NGrid k - 1)) (fun r => g (stageW0 k p isHi + r)) := by
        rw [hwin_eq]; exact congrArg (fun n => packed 30 (n * (NGrid k - 1)) _) hbpow.symm
      have hfold2 : foldB (if ws k / stageStride p = 1 then 0 else if ws k / stageStride p = 2 then 1 else
          if ws k / stageStride p = 4 then 2 else if ws k / stageStride p = 8 then 3 else 4)
          (dGrid k) (NGrid k - 1) (extractWin30 (KStage k p) (stageW0 k p isHi) (ws k / stageStride p * (NGrid k - 1)) chunks) =
          (packed 240 (NGrid k - 1) cntf, packed 240 (NGrid k - 1) delf) := by
        rw [hwin_eq2]; exact hfold
      unfold evalStageMom
      simp only [hp1, hmod, ↓reduceIte]
      rw [hlow, hfold2]
      dsimp only
      rw [hfast_c, prefix_eq (by decide) _ _ htot_c0, prefix_eq (by decide) _ _ htot_d0,
        prefix_eq (by decide) _ _ htot_c1, shl_240_eq hN_pos hfit_cum_c0,
        shl_240_eq hN_pos hfit_cum_d0, shl_240_eq hN_pos hfit_cum_c1,
        onesFast_eq (by decide : 0 < 240) hN28,
        Nat.mul_comm _ (ones 240 (NGrid k)), constant_eq 240 (NGrid k) _ (by decide),
        scale_pack, scale_pack, scale_pack, pack_add, pack_add, pack_add]
      refine pack_congr 240 (NGrid k) fun i hi => ?_
      have hlim_i : stageLim k p isHi i = stageW0 k p isHi + step * i := by
        simpa only [stageLim, hp1, ↓reduceIte] using
          (mom_lim_rel k hk p hp isHi i hi).2 hp1 hmod
      rw [hlim_i, Finset.sum_range_add]
      have hlow_eq : (∑ m ∈ range (stageW0 k p isHi), (stageA k p isHi + stageStride p * m) * g m) =
          stageA k p isHi * ∑ m ∈ range (stageW0 k p isHi), g m +
          stageStride p * ∑ m ∈ range (stageW0 k p isHi), m * g m := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hlow_eq]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hi_ge : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hstep_b : step = 2 ^ b := hbpow.symm
        simp only [hi0, ↓reduceIte, cumulative, total]
        have htail_eq :
            (∑ x ∈ range (step * i), (stageA k p isHi + stageStride p * (stageW0 k p isHi + x)) *
              g (stageW0 k p isHi + x)) =
            (stageA k p isHi + stageStride p * stageW0 k p isHi) * ∑ t ∈ range i, cntf t +
              stageStride p * ∑ t ∈ range i, delf t +
              stageStride p * step * ∑ t ∈ range i, t * cntf t := by
          rw [hstep_b, show (2 ^ b) * i = ∑ _t ∈ range i, 2 ^ b by simp [Nat.mul_comm]]
          clear htot_c0 htot_d0 htot_c1 hfit_cum_c0 hfit_cum_d0 hfit_cum_c1 hi hlim_i hi0 hi_ge
          induction i with
          | zero => simp
          | succ j ih =>
            simp only [Finset.sum_range_succ]
            have hsp : (∑ x ∈ range (∑ _t ∈ range j, 2 ^ b + 2 ^ b),
                (stageA k p isHi + stageStride p * (stageW0 k p isHi + x)) * g (stageW0 k p isHi + x)) =
                (∑ x ∈ range (∑ _t ∈ range j, 2 ^ b),
                  (stageA k p isHi + stageStride p * (stageW0 k p isHi + x)) * g (stageW0 k p isHi + x)) +
                (∑ r ∈ range (2 ^ b),
                  (stageA k p isHi + stageStride p * (stageW0 k p isHi + (2 ^ b * j + r))) *
                    g (stageW0 k p isHi + (2 ^ b * j + r))) := by
              rw [Finset.sum_range_add]
              congr 1
              exact Finset.sum_congr rfl fun r _ => by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm j (2 ^ b)]
            have hblk : (∑ r ∈ range (2 ^ b),
                (stageA k p isHi + stageStride p * (stageW0 k p isHi + (2 ^ b * j + r))) *
                  g (stageW0 k p isHi + (2 ^ b * j + r))) =
                (stageA k p isHi + stageStride p * stageW0 k p isHi) * cntf j +
                stageStride p * delf j + stageStride p * 2 ^ b * (j * cntf j) := by
              simp only [cntf, delf, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ => by ring
            rw [hsp, ih, hblk]; ring
        have hci : i - 1 + 1 = i := by omega
        rw [hci, htail_eq]; ring
    · obtain ⟨hsw_eq, htmax_lim, htmax_d0, hd0_le18⟩ := hdup_meta hp1 hmod
      set dup := if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3
      set d0 := dGrid k - dup
      set phase := (stageBase k p isHi % stageStride p) / ws k
      set tMax := (phase + NGrid k - 1) / (2 ^ dup)
      have hlow := lowSumsRange30_eq hK_pos hK23 ((hW0_lim hp1).trans hlim_le) hg_fit hchunks
      have hwin_eq := extractWin30_eq hK_pos (htmax_lim.trans hlim_le) hg_fit hchunks
      have htmax_le_d0 : tMax ≤ 2 ^ d0 := by omega
      have htmax_18 : tMax + 1 ≤ 2 ^ 18 := htmax_d0.trans (Nat.pow_le_pow_right (by decide) hd0_le18)
      have htmax_le18 : tMax ≤ 2 ^ 18 := by omega
      have htmax_28 : tMax < 2 ^ 28 := lt_of_le_of_lt htmax_le18 (by decide)
      have htmax1_28 : tMax + 1 < 2 ^ 28 := lt_of_le_of_lt htmax_18 (by decide)
      have hg_win_fit : Fits 30 tMax (fun r => g (stageW0 k p isHi + r)) := fun r hr =>
        hg_fit _ (by omega)
      have hsp_win : expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 k p isHi) tMax chunks) =
          packed 240 tMax (fun r => g (stageW0 k p isHi + r)) := by
        rw [hwin_eq]
        exact expandPow2Fast_n (by decide) (by decide) htmax_le_d0 _ hg_win_fit
      let wfn := fun r => g (stageW0 k p isHi + r)
      have hw_lt30 : ∀ r < tMax, wfn r ≤ 2 ^ 30 := fun r hr => (hg_win_fit r hr).le
      have htot0 : total wfn tMax < 2 ^ 240 - 1 := by
        have h1 := total_cap hw_lt30
        have h2 : tMax * 2 ^ 30 < 2 ^ 240 - 1 := by
          calc tMax * 2 ^ 30 ≤ 2 ^ 18 * 2 ^ 30 := Nat.mul_le_mul_right _ htmax_le18
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have htot1 : total (fun t => t * wfn t) tMax < 2 ^ 240 - 1 := by
        have h1 := total_cap (f := fun t => t * wfn t) (n := tMax) (L := 2 ^ 18 * 2 ^ 30)
          fun t ht => Nat.mul_le_mul (ht.le.trans htmax_le18) (hw_lt30 t ht)
        have h2 : tMax * (2 ^ 18 * 2 ^ 30) < 2 ^ 240 - 1 := by
          calc tMax * (2 ^ 18 * 2 ^ 30) ≤ 2 ^ 18 * (2 ^ 18 * 2 ^ 30) := Nat.mul_le_mul_right _ htmax_le18
            _ < 2 ^ 240 - 1 := by norm_num
        exact h1.trans_lt h2
      have hw_fit240 : Fits 240 tMax wfn := fun r hr => (hg_win_fit r hr).trans (by norm_num)
      have hfast_w : fast d0 240 (packed 240 tMax wfn) = packed 240 tMax (fun t => t * wfn t) :=
        fast_ok (by decide) htmax_le_d0 wfn hw_fit240
      have hfit_c0 : Fits 240 tMax (cumulative wfn) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := wfn) (Finset.range_mono (show i + 1 ≤ tMax by omega))
        exact this.trans_lt (htot0.trans (by norm_num))
      have hfit_c1 : Fits 240 tMax (cumulative (fun t => t * wfn t)) := fun i hi => by
        have := Finset.sum_le_sum_of_subset (f := fun t => t * wfn t) (Finset.range_mono (show i + 1 ≤ tMax by omega))
        exact this.trans_lt (htot1.trans (by norm_num))
      let momfn : ℕ → ℕ := fun q =>
        if q < tMax + 1 then
          ∑ m ∈ range (stageW0 k p isHi + q), (stageA k p isHi + stageStride p * m) * g m
        else 0
      have hmom_fit : Fits 240 (2 ^ d0) momfn := fun q _ => by
        dsimp only [momfn]
        split_ifs with hq
        · have hW0_lt := hW027 hp1
          have hbd1 : ∑ m ∈ range (stageW0 k p isHi + q), (stageA k p isHi + stageStride p * m) * g m ≤
              (stageW0 k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 18)) * 2 ^ 30) := by
            refine (Finset.sum_le_sum (g := fun _ => (2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 18)) * 2 ^ 30) fun m hm =>
              Nat.mul_le_mul ?_ (hg_fit m (by have := mem_range.mp hm; omega)).le).trans_eq (by simp)
            have hm' := mem_range.mp hm
            have := hA28.le; have := hs_le64; nlinarith
          have hbd2 : (stageW0 k p isHi + q) * ((2 ^ 28 + 64 * (2 ^ 27 + 2 ^ 18)) * 2 ^ 30) < 2 ^ 240 :=
            (Nat.mul_le_mul_right _ (by omega : stageW0 k p isHi + q ≤ 2 ^ 27 + 2 ^ 18)).trans_lt (by norm_num)
          exact hbd1.trans_lt hbd2
        · exact Nat.two_pow_pos 240
      have hmomT :
          (stageA k p isHi * (lowSumsRange30 (KStage k p) (stageW0 k p isHi) chunks).1 +
              stageStride p * (lowSumsRange30 (KStage k p) (stageW0 k p isHi) chunks).2) *
              onesFast 240 (tMax + 1) +
            (stageA k p isHi + stageStride p * stageW0 k p isHi) *
              (prefixW 240 tMax (expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 k p isHi) tMax chunks)) <<< 240) +
            stageStride p *
              (prefixW 240 tMax (fast d0 240 (expandPow2Fast d0 30 240 (extractWin30 (KStage k p) (stageW0 k p isHi) tMax chunks))) <<< 240) =
          packed 240 (2 ^ d0) momfn := by
        have hpos1 : 0 < tMax + 1 := Nat.add_pos_right tMax (by decide)
        have hfit_c0' : Fits 240 (tMax + 1 - 1) (cumulative wfn) := fun i hi => hfit_c0 i (by omega)
        have hfit_c1' : Fits 240 (tMax + 1 - 1) (cumulative (fun t => t * wfn t)) := fun i hi => hfit_c1 i (by omega)
        have hshl0 : (packed 240 tMax (cumulative wfn)) <<< 240 =
            packed 240 (tMax + 1) (fun i => if i = 0 then 0 else cumulative wfn (i - 1)) := by
          simpa only [Nat.add_sub_cancel] using shl_240_eq hpos1 hfit_c0'
        have hshl1 : (packed 240 tMax (cumulative (fun t => t * wfn t))) <<< 240 =
            packed 240 (tMax + 1) (fun i => if i = 0 then 0 else cumulative (fun t => t * wfn t) (i - 1)) := by
          simpa only [Nat.add_sub_cancel] using shl_240_eq hpos1 hfit_c1'
        rw [hlow, hsp_win, hfast_w, prefix_eq (by decide) _ _ htot0, prefix_eq (by decide) _ _ htot1,
          hshl0, hshl1,
          onesFast_eq (by decide : 0 < 240) htmax1_28,
          Nat.mul_comm _ (ones 240 (tMax + 1)),
          constant_eq 240 (tMax + 1) _ (by decide),
          scale_pack, scale_pack, pack_add, pack_add]
        dsimp only
        have hpad : packed 240 (2 ^ d0) momfn = packed 240 (tMax + 1) momfn := by
          have heq : momfn = (fun i => if i < tMax + 1 then momfn i else 0) := by
            funext q
            by_cases hq : q < tMax + 1
            · rw [if_pos hq]
            · rw [if_neg hq]; dsimp only [momfn]; rw [if_neg hq]
          conv_lhs => rw [heq]
          exact padded 240 (tMax + 1) (2 ^ d0) momfn htmax_d0
        rw [hpad]
        refine pack_congr 240 (tMax + 1) fun q hqt => ?_
        simp only [momfn, hqt, ↓reduceIte, Finset.sum_range_add]
        have hlow_eq : (∑ m ∈ range (stageW0 k p isHi), (stageA k p isHi + stageStride p * m) * g m) =
            stageA k p isHi * ∑ m ∈ range (stageW0 k p isHi), g m +
            stageStride p * ∑ m ∈ range (stageW0 k p isHi), m * g m := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [hlow_eq]
        by_cases hq0 : q = 0
        · subst hq0; simp
        · simp only [hq0, ↓reduceIte, cumulative, total]
          have hq1 : q - 1 + 1 = q := by omega
          have htail : (∑ x ∈ range q, (stageA k p isHi + stageStride p * (stageW0 k p isHi + x)) * wfn x) =
              (stageA k p isHi + stageStride p * stageW0 k p isHi) * ∑ t ∈ range q, wfn t +
              stageStride p * ∑ t ∈ range q, t * wfn t := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ => by ring
          rw [hq1, htail]; ring
      have hdup := dupPow2_eq dup d0 240 (by decide) momfn hmom_fit
      have hdup_fit : Fits 240 (2 ^ (d0 + dup)) (fun r => momfn (r / 2 ^ dup)) := fun r hr =>
        hmom_fit (r / 2 ^ dup) (by rw [pow_add] at hr; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mpr hr)
      unfold evalStageMom
      simp only [hp1, hmod, ↓reduceIte]
      rw [hmomT, hdup, low_lanes 240 (NGrid k) _ (by decide)]
      refine pack_congr 240 (NGrid k) fun i hi => ?_
      rw [lane_shr, lane_packed 240 (2 ^ (d0 + dup)) _ hdup_fit]
      have hq_le : (phase + i) / 2 ^ dup ≤ tMax := Nat.div_le_div_right (by omega)
      have hq_lt : (phase + i) / 2 ^ dup < tMax + 1 := Nat.lt_succ_of_le hq_le
      have hlt_pow : i + phase < 2 ^ (d0 + dup) := by
        rw [pow_add, Nat.add_comm i phase]
        exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dup)).mp hq_lt)
          (Nat.mul_le_mul_right _ htmax_d0)
      dsimp only [phase] at hlt_pow
      rw [if_pos hlt_pow, Nat.add_comm i]
      dsimp only [momfn]
      rw [if_pos hq_lt]
      have hlim_i : stageLim k p isHi i = stageW0 k p isHi + (phase + i) / 2 ^ dup := by
        simpa only [stageLim, hp1, ↓reduceIte] using
          mom_lim_dup_rel k hk p hp isHi i hi hp1 hmod
      rw [hlim_i]

def evalStageMom44 (k p : ℕ) (isHi : Bool) (chunks : List ℕ) : ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := NGrid k
  let dP := dChunk k p
  let W0 := stageW0 k p isHi
  let A := stageA k p isHi
  if p = 1 then
    let (low0, low1) := lowSumsRange44to30 K (c1NumChunks k * K) chunks
    (A * low0 + low1) * onesFast 240 N
  else if ws k % s = 0 then
    let step := ws k / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let (low0, low1) := lowSumsRange44to30 K W0 chunks
    let win := extractWin44to30 dP K W0 (step * (N - 1)) chunks
    let d := dGrid k
    let (cntW, delW) := foldB b d (N - 1) win
    let c0 := (prefixW 240 (N - 1) cntW) <<< 240
    let d0 := (prefixW 240 (N - 1) delW) <<< 240
    let c1 := (prefixW 240 (N - 1) (fast d 240 cntW)) <<< 240
    (A * low0 + s * low1) * onesFast 240 N + (A + s * W0) * c0 + s * d0 + (s * step) * c1
  else
    let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
    let d0 := dGrid k - dup
    let phase := (stageBase k p isHi % s) / ws k
    let tMax := (phase + N - 1) / (2 ^ dup)
    let (low0, low1) := lowSumsRange44to30 K W0 chunks
    let win := extractWin44to30 dP K W0 tMax chunks
    let w240 := expandPow2Fast d0 30 240 win
    let c0 := (prefixW 240 tMax w240) <<< 240
    let c1 := (prefixW 240 tMax (fast d0 240 w240)) <<< 240
    let momT := (A * low0 + s * low1) * onesFast 240 (tMax + 1) + (A + s * W0) * c0 + s * c1
    ((dupPow2 dup d0 240 momT) >>> (240 * phase)) % (1 <<< (240 * N))

theorem evalStageMom44_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    (isHi : Bool) {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 44 (KStage k p) (fun r => g (c * KStage k p + r) + (2 ^ 43 - 2 ^ 29))) :
    evalStageMom44 k p isHi chunks =
      packed 240 (NGrid k) (fun i =>
        ∑ m ∈ range (stageLim k p isHi i), (stageA k p isHi + stageStride p * m) * g m) := by
  obtain ⟨hKd, hK28, _, hK_pos, _⟩ := coord_params_ok k hk p hp
  have hK23 : KStage k p ≤ 2 ^ 24 := (mom_params_ok k hk p hp).2.2.2.2.1
  have hlim_le : limS k p ≤ nOutStage k p * KStage k p := (mom_params_ok k hk p hp).2.2.2.2.2.1
  have hmeta := (mom_params_ok k hk p hp).2.2.2.2.2.2 isHi
  let chunks30 := (List.range (nOutStage k p)).map (fun c => packed 30 (KStage k p) (fun r => g (c * KStage k p + r)))
  have hchunks30 : ∀ c < nOutStage k p, chunks30.getD c 0 = packed 30 (KStage k p) (fun r => g (c * KStage k p + r)) := by
    intro c hc
    simp only [chunks30, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some]
  have hlow_eq : ∀ cut, cut ≤ nOutStage k p * KStage k p →
      lowSumsRange44to30 (KStage k p) cut chunks = lowSumsRange30 (KStage k p) cut chunks30 := fun cut hcut => by
    rw [lowSumsRange44to30_eq hK_pos hK23 hcut hg_fit hchunks,
      lowSumsRange30_eq hK_pos hK23 hcut hg_fit hchunks30]
  have hwin_eq : ∀ start len, start + len ≤ nOutStage k p * KStage k p →
      extractWin44to30 (dChunk k p) (KStage k p) start len chunks = extractWin30 (KStage k p) start len chunks30 := by
    intro start len hlen
    rw [extractWin44to30_eq hK_pos hKd hK28 hlen hg_fit hchunks,
      extractWin30_eq hK_pos hlen hg_fit hchunks30]
  have hmain : evalStageMom44 k p isHi chunks = evalStageMom k p isHi chunks30 := by
    unfold evalStageMom44 evalStageMom
    by_cases hp1 : p = 1
    · subst hp1
      have hcut1 : c1NumChunks k * KStage k 1 ≤ nOutStage k 1 * KStage k 1 := by
        simp [nOutStage]
      simp only [↓reduceIte, hlow_eq _ hcut1]
    · have hW0_lim := hmeta.1 hp1
      by_cases hmod : ws k % stageStride p = 0
      · have hwin_lim := (hmeta.2.2.2.1 hp1 hmod).1
        simp only [hp1, hmod, ↓reduceIte,
          hlow_eq _ (hW0_lim.trans hlim_le), hwin_eq _ _ (hwin_lim.trans hlim_le)]
      · have hwin_lim := (hmeta.2.2.2.2 hp1 hmod).2.1
        simp only [hp1, hmod, ↓reduceIte,
          hlow_eq _ (hW0_lim.trans hlim_le), hwin_eq _ _ (hwin_lim.trans hlim_le)]
  rw [hmain]
  exact evalStageMom_eq hk hp isHi hg_fit hchunks30

private def addWinDeltaLoop (W0 win : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, l0, l1 => (l0, l1)
  | n + 1, r, l0, l1 =>
    let v := (win >>> (30 * r)) % (1 <<< 30)
    addWinDeltaLoop W0 win n (r + 1) (l0 + v) (l1 + (W0 + r) * v)

def addWinDelta (W0 delta win low0 low1 : ℕ) : ℕ × ℕ :=
  addWinDeltaLoop W0 win delta 0 low0 low1

private theorem addWinDeltaLoop_eq (W0 win : ℕ) (g : ℕ → ℕ) :
    ∀ n r l0 l1, (∀ j < n, (win >>> (30 * (r + j))) % (1 <<< 30) = g (W0 + r + j)) →
    addWinDeltaLoop W0 win n r l0 l1 =
      (l0 + ∑ j ∈ range n, g (W0 + r + j),
       l1 + ∑ j ∈ range n, (W0 + r + j) * g (W0 + r + j)) := by
  intro n
  induction n with
  | zero => intro r l0 l1 _; simp [addWinDeltaLoop]
  | succ n ih =>
    intro r l0 l1 h
    unfold addWinDeltaLoop
    dsimp only
    have hv : (win >>> (30 * r)) % (1 <<< 30) = g (W0 + r) := by
      simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ n)
    rw [hv, ih (r + 1) (l0 + g (W0 + r)) (l1 + (W0 + r) * g (W0 + r))
      (fun j hj => by
        rw [show r + 1 + j = r + (j + 1) by omega, show W0 + (r + 1) + j = W0 + r + (j + 1) by omega]
        exact h (j + 1) (by omega))]
    rw [Finset.sum_range_succ' (fun j => g (W0 + r + j)) n,
      Finset.sum_range_succ' (fun j => (W0 + r + j) * g (W0 + r + j)) n]
    simp only [Nat.add_zero, show ∀ j, W0 + (r + 1) + j = W0 + r + (j + 1) from fun _ => by omega]
    exact Prod.ext (by ring) (by ring)

theorem addWinDelta_eq {W0 delta len : ℕ} (hdelta : delta ≤ len) (g : ℕ → ℕ)
    (hg : ∀ r < len, g (W0 + r) < 2 ^ 30) (low0 low1 : ℕ) :
    addWinDelta W0 delta (packed 30 len (fun r => g (W0 + r))) low0 low1 =
      (low0 + ∑ r ∈ range delta, g (W0 + r),
       low1 + ∑ r ∈ range delta, (W0 + r) * g (W0 + r)) := by
  refine addWinDeltaLoop_eq W0 (packed 30 len (fun r => g (W0 + r))) g delta 0 low0 low1 fun j hj => ?_
  rw [← Ap2PowHistLanes.mask_mod]
  exact (Ap2PowHistLanes.lane_of_packed (fun r => g (W0 + r)) hg (by omega : 0 + j < len)).trans (by simp [Nat.add_assoc])

def evalStageMom44Pair (k p : ℕ) (chunks : List ℕ) : ℕ × ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := NGrid k
  let dP := dChunk k p
  if p = 1 then
    let (low0, low1) := lowSumsRange44to30 K (c1NumChunks k * K) chunks
    let ones := onesFast 240 N
    ((stageA k 1 false * low0 + low1) * ones,
     (stageA k 1 true  * low0 + low1) * ones)
  else
    let W0F := stageW0 k p false
    let W0T := stageW0 k p true
    let AF := stageA k p false
    let AT := stageA k p true
    let delta := W0T - W0F
    let (low0F, low1F) := lowSumsRange44to30 K W0F chunks
    if ws k % s = 0 then
      let step := ws k / s
      let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
      let len := step * (N - 1)
      let lenU := delta + len
      let winU := extractWin44to30 dP K W0F lenU chunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * len))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
      let d := dGrid k
      let ones := onesFast 240 N
      let (cntWF, delWF) := foldB b d (N - 1) winF
      let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
      let d0F := (prefixW 240 (N - 1) delWF) <<< 240
      let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
      let mF := (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
      let (cntWT, delWT) := foldB b d (N - 1) winT
      let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
      let d0T := (prefixW 240 (N - 1) delWT) <<< 240
      let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
      let mT := (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T
      (mF, mT)
    else
      let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
      let d0 := dGrid k - dup
      let phaseF := (stageBase k p false % s) / ws k
      let phaseT := (stageBase k p true % s) / ws k
      let tMaxF := (phaseF + N - 1) / (2 ^ dup)
      let tMaxT := (phaseT + N - 1) / (2 ^ dup)
      let lenU := max tMaxF (delta + tMaxT)
      let winU := extractWin44to30 dP K W0F lenU chunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * tMaxF))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * tMaxT))
      let w240F := expandPow2Fast d0 30 240 winF
      let c0F := (prefixW 240 tMaxF w240F) <<< 240
      let c1F := (prefixW 240 tMaxF (fast d0 240 w240F)) <<< 240
      let momTF := (AF * low0F + s * low1F) * onesFast 240 (tMaxF + 1) + (AF + s * W0F) * c0F + s * c1F
      let mF := ((dupPow2 dup d0 240 momTF) >>> (240 * phaseF)) % (1 <<< (240 * N))
      let w240T := expandPow2Fast d0 30 240 winT
      let c0T := (prefixW 240 tMaxT w240T) <<< 240
      let c1T := (prefixW 240 tMaxT (fast d0 240 w240T)) <<< 240
      let momTT := (AT * low0T + s * low1T) * onesFast 240 (tMaxT + 1) + (AT + s * W0T) * c0T + s * c1T
      let mT := ((dupPow2 dup d0 240 momTT) >>> (240 * phaseT)) % (1 <<< (240 * N))
      (mF, mT)

theorem evalStageMom44Pair_eq {k p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {chunks : List ℕ} {g : ℕ → ℕ}
    (hg_fit : ∀ m < nOutStage k p * KStage k p, g m < 2 ^ 30)
    (hchunks : ∀ c < nOutStage k p, chunks.getD c 0 = packed 44 (KStage k p) (fun r => g (c * KStage k p + r) + (2 ^ 43 - 2 ^ 29))) :
    evalStageMom44Pair k p chunks = (evalStageMom44 k p false chunks, evalStageMom44 k p true chunks) := by
  by_cases hp1 : p = 1
  · subst hp1
    simp [evalStageMom44Pair, evalStageMom44]
  · obtain ⟨hKd, hK28, _, hK_pos, _⟩ := coord_params_ok k hk p hp
    have hK23 : KStage k p ≤ 2 ^ 24 := (mom_params_ok k hk p hp).2.2.2.2.1
    have hlim_le : limS k p ≤ nOutStage k p * KStage k p := (mom_params_ok k hk p hp).2.2.2.2.2.1
    have hmetaF := (mom_params_ok k hk p hp).2.2.2.2.2.2 false
    have hmetaT := (mom_params_ok k hk p hp).2.2.2.2.2.2 true
    have hW0F_lim := hmetaF.1 hp1
    have hW0T_lim := hmetaT.1 hp1
    have hW0_all : ∀ k' ≤ 4, ∀ p' ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ),
        stageW0 k' p' false ≤ stageW0 k' p' true := by decide
    have hW0_le : stageW0 k p false ≤ stageW0 k p true := hW0_all k hk p hp
    set W0F := stageW0 k p false
    set W0T := stageW0 k p true
    set delta := W0T - W0F
    have hW0_add : W0F + delta = W0T := by omega
    have hlowF_eq : lowSumsRange44to30 (KStage k p) W0F chunks =
        (∑ m ∈ range W0F, g m, ∑ m ∈ range W0F, m * g m) :=
      lowSumsRange44to30_eq hK_pos hK23 (hW0F_lim.trans hlim_le) hg_fit hchunks
    have hlowT_eq : lowSumsRange44to30 (KStage k p) W0T chunks =
        (∑ m ∈ range W0T, g m, ∑ m ∈ range W0T, m * g m) :=
      lowSumsRange44to30_eq hK_pos hK23 (hW0T_lim.trans hlim_le) hg_fit hchunks
    have hadd_delta_eq : ∀ lenU, delta ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        addWinDelta W0F delta (extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks)
          (lowSumsRange44to30 (KStage k p) W0F chunks).1 (lowSumsRange44to30 (KStage k p) W0F chunks).2 =
          lowSumsRange44to30 (KStage k p) W0T chunks := by
      intro lenU hdl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        addWinDelta_eq hdl g (fun r hr => hg_fit _ (by omega)), hlowF_eq, hlowT_eq]
      dsimp only
      rw [← hW0_add, Finset.sum_range_add, Finset.sum_range_add]
    have hsliceF_eq : ∀ lenF lenU, lenF ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        (extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks) % (1 <<< (30 * lenF)) =
          extractWin44to30 (dChunk k p) (KStage k p) W0F lenF chunks := by
      intro lenF lenU hfl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        extractWin44to30_eq hK_pos hKd hK28 (by omega : W0F + lenF ≤ nOutStage k p * KStage k p) hg_fit hchunks]
      have hsp := (Ap2PowHistLanes.splitWord 30 lenF (lenU - lenF) (fun r => g (W0F + r)) (fun r hr => hg_fit _ (by omega))).1
      rwa [show lenF + (lenU - lenF) = lenU by omega] at hsp
    have hsliceT_eq : ∀ lenT lenU, delta + lenT ≤ lenU → W0F + lenU ≤ nOutStage k p * KStage k p →
        ((extractWin44to30 (dChunk k p) (KStage k p) W0F lenU chunks) >>> (30 * delta)) % (1 <<< (30 * lenT)) =
          extractWin44to30 (dChunk k p) (KStage k p) W0T lenT chunks := by
      intro lenT lenU htl hbd
      rw [extractWin44to30_eq hK_pos hKd hK28 hbd hg_fit hchunks,
        extractWin44to30_eq hK_pos hKd hK28 (by omega : W0T + lenT ≤ nOutStage k p * KStage k p) hg_fit hchunks]
      have hsp1 := (Ap2PowHistLanes.splitWord 30 delta (lenU - delta) (fun r => g (W0F + r)) (fun r hr => hg_fit _ (by omega))).2
      rw [show delta + (lenU - delta) = lenU by omega] at hsp1
      rw [hsp1]
      have hfun_sh : (fun j => g (W0F + (delta + j))) = fun j => g (W0T + j) :=
        funext fun j => by congr 1; omega
      rw [hfun_sh]
      have hsp2 := (Ap2PowHistLanes.splitWord 30 lenT (lenU - delta - lenT) (fun j => g (W0T + j))
        (fun r hr => hg_fit _ (by omega))).1
      rwa [show lenT + (lenU - delta - lenT) = lenU - delta by omega] at hsp2
    by_cases hmod : ws k % stageStride p = 0
    · have hwinF_lim := (hmetaF.2.2.2.1 hp1 hmod).1
      have hwinT_lim := (hmetaT.2.2.2.1 hp1 hmod).1
      set len := (ws k / stageStride p) * (NGrid k - 1)
      have hbdU : W0F + (delta + len) ≤ nOutStage k p * KStage k p := by
        have := hwinT_lim.trans hlim_le; dsimp [W0T, len] at *; omega
      have hlowT := hadd_delta_eq (delta + len) (by omega) hbdU
      have hwinF := hsliceF_eq len (delta + len) (by omega) hbdU
      have hwinT := hsliceT_eq len (delta + len) le_rfl hbdU
      unfold evalStageMom44Pair evalStageMom44
      simp only [hp1, hmod, ↓reduceIte]
      dsimp only [W0F, W0T, delta, len] at hlowT hwinF hwinT ⊢
      rw [hlowT, hwinF, hwinT]
    · have hwinF_lim := (hmetaF.2.2.2.2 hp1 hmod).2.1
      have hwinT_lim := (hmetaT.2.2.2.2 hp1 hmod).2.1
      set dup := if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3
      set tMaxF := ((stageBase k p false % stageStride p) / ws k + NGrid k - 1) / (2 ^ dup)
      set tMaxT := ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) / (2 ^ dup)
      set lenU := max tMaxF (delta + tMaxT)
      have hbdU : W0F + lenU ≤ nOutStage k p * KStage k p := by
        have h1 := hwinF_lim.trans hlim_le
        have h2 := hwinT_lim.trans hlim_le
        dsimp [W0F, W0T, delta, tMaxF, tMaxT, dup, lenU] at *
        omega
      have hlowT := hadd_delta_eq lenU (le_trans (le_add_right le_rfl) (le_max_right _ _)) hbdU
      have hwinF := hsliceF_eq tMaxF lenU (le_max_left _ _) hbdU
      have hwinT := hsliceT_eq tMaxT lenU (le_max_right _ _) hbdU
      unfold evalStageMom44Pair evalStageMom44
      simp only [hp1, hmod, ↓reduceIte]
      dsimp only [W0F, W0T, delta, tMaxF, tMaxT, dup, lenU] at hlowT hwinF hwinT ⊢
      rw [hlowT, hwinF, hwinT]

def lowSumsChunk44 (K chunk : ℕ) : ℕ × ℕ :=
  lowSumsFast44 ((K + 2) / 3) K chunk

def lowSumsRange44FromPartials (K cut : ℕ) (partials : List (ℕ × ℕ)) (remChunk : ℕ) : ℕ × ℕ :=
  let nFull := cut / K
  let rem := cut % K
  let acc0 := (List.range nFull).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
    let (s0, s1) := partials.getD c (0, 0)
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0)
  if rem = 0 then acc0
  else
    let L := (rem + 2) / 3
    let (s0, s1) := lowSumsFast44 L rem remChunk
    (acc0.1 + s0, acc0.2 + (nFull * K) * s0 + s1)

theorem lowSumsRange44FromPartials_eq {K cut : ℕ} {chunks : List ℕ}
    {partials : List (ℕ × ℕ)} {remChunk : ℕ}
    (hpart : ∀ c < cut / K, partials.getD c (0, 0) = lowSumsChunk44 K (chunks.getD c 0))
    (hrem : cut % K ≠ 0 → remChunk = chunks.getD (cut / K) 0) :
    lowSumsRange44FromPartials K cut partials remChunk = lowSumsRange44 K cut chunks := by
  have hfold : ∀ q ≤ cut / K,
      (List.range q).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
        let (s0, s1) := partials.getD c (0, 0)
        (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0) =
      (List.range q).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
        let (s0, s1) := lowSumsFast44 ((K + 2) / 3) K (chunks.getD c 0)
        (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0) := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le hq), hpart q hq]
      rfl
  unfold lowSumsRange44FromPartials lowSumsRange44
  dsimp only
  simp only [lowSumsFast44With_eq]
  rw [hfold (cut / K) le_rfl]
  by_cases h0 : cut % K = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, hrem h0]

def lowSumsRange44to30FromPartials (K cut : ℕ) (partials : List (ℕ × ℕ)) (remChunk : ℕ) : ℕ × ℕ :=
  let (s0, s1) := lowSumsRange44FromPartials K cut partials remChunk
  let delta := (1 <<< 43) - (1 <<< 29)
  (s0 - cut * delta, s1 - (cut * (cut - 1) / 2) * delta)

theorem lowSumsRange44to30FromPartials_eq {K cut : ℕ} {chunks : List ℕ}
    {partials : List (ℕ × ℕ)} {remChunk : ℕ}
    (hpart : ∀ c < cut / K, partials.getD c (0, 0) = lowSumsChunk44 K (chunks.getD c 0))
    (hrem : cut % K ≠ 0 → remChunk = chunks.getD (cut / K) 0) :
    lowSumsRange44to30FromPartials K cut partials remChunk = lowSumsRange44to30 K cut chunks := by
  unfold lowSumsRange44to30FromPartials lowSumsRange44to30
  rw [lowSumsRange44FromPartials_eq hpart hrem]

def extractWin44to30From (dPiece K start len cBase : ℕ) (winChunks : List ℕ) : ℕ :=
  if len = 0 then 0
  else
    let delta := (1 <<< 43) - (1 <<< 29)
    let c0 := start / K
    let c1 := (start + len - 1) / K
    ∑ c ∈ Finset.Icc c0 c1,
      let cStart := c * K
      let segLo := max start cStart
      let segHi := min (start + len) (cStart + K)
      let inOff := segLo - cStart
      let outOff := segLo - start
      let take := segHi - segLo
      let piece44 := ((winChunks.getD (c - cBase) 0) >>> (44 * inOff)) % (1 <<< (44 * take))
      (compactFast44to30 take (piece44 - onesFast 44 take * delta)) <<< (30 * outOff)

theorem extractWin44to30From_eq {dPiece K start len cBase : ℕ} {chunks winChunks : List ℕ}
    (hwin : len ≠ 0 → ∀ c ∈ Finset.Icc (start / K) ((start + len - 1) / K),
      winChunks.getD (c - cBase) 0 = chunks.getD c 0) :
    extractWin44to30From dPiece K start len cBase winChunks = extractWin44to30 dPiece K start len chunks := by
  by_cases hl0 : len = 0
  · simp [extractWin44to30From, extractWin44to30, hl0]
  · unfold extractWin44to30From extractWin44to30
    rw [if_neg hl0, if_neg hl0]
    dsimp only
    exact Finset.sum_congr rfl fun c hc => by rw [hwin hl0 c hc]

def evalStageMom44PairSplitLen (k p : ℕ) : ℕ :=
  let s := stageStride p
  let N := NGrid k
  let W0F := stageW0 k p false
  let W0T := stageW0 k p true
  let delta := W0T - W0F
  if ws k % s = 0 then
    delta + (ws k / s) * (N - 1)
  else
    let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
    let phaseF := (stageBase k p false % s) / ws k
    let phaseT := (stageBase k p true % s) / ws k
    let tMaxF := (phaseF + N - 1) / (2 ^ dup)
    let tMaxT := (phaseT + N - 1) / (2 ^ dup)
    max tMaxF (delta + tMaxT)

def evalStageMom44PairSplit (k p : ℕ) (partials : List (ℕ × ℕ)) (cBase : ℕ) (winChunks : List ℕ) : ℕ × ℕ :=
  let s := stageStride p
  let K := KStage k p
  let N := NGrid k
  let dP := dChunk k p
  if p = 1 then
    (0, 0)
  else
    let W0F := stageW0 k p false
    let W0T := stageW0 k p true
    let AF := stageA k p false
    let AT := stageA k p true
    let delta := W0T - W0F
    let remChunk := winChunks.getD (W0F / K - cBase) 0
    let (low0F, low1F) := lowSumsRange44to30FromPartials K W0F partials remChunk
    if ws k % s = 0 then
      let step := ws k / s
      let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
      let len := step * (N - 1)
      let lenU := delta + len
      let winU := extractWin44to30From dP K W0F lenU cBase winChunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * len))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
      let d := dGrid k
      let ones := onesFast 240 N
      let (cntWF, delWF) := foldB b d (N - 1) winF
      let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
      let d0F := (prefixW 240 (N - 1) delWF) <<< 240
      let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
      let mF := (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
      let (cntWT, delWT) := foldB b d (N - 1) winT
      let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
      let d0T := (prefixW 240 (N - 1) delWT) <<< 240
      let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
      let mT := (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T
      (mF, mT)
    else
      let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
      let d0 := dGrid k - dup
      let phaseF := (stageBase k p false % s) / ws k
      let phaseT := (stageBase k p true % s) / ws k
      let tMaxF := (phaseF + N - 1) / (2 ^ dup)
      let tMaxT := (phaseT + N - 1) / (2 ^ dup)
      let lenU := max tMaxF (delta + tMaxT)
      let winU := extractWin44to30From dP K W0F lenU cBase winChunks
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winF := winU % (1 <<< (30 * tMaxF))
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * tMaxT))
      let w240F := expandPow2Fast d0 30 240 winF
      let c0F := (prefixW 240 tMaxF w240F) <<< 240
      let c1F := (prefixW 240 tMaxF (fast d0 240 w240F)) <<< 240
      let momTF := (AF * low0F + s * low1F) * onesFast 240 (tMaxF + 1) + (AF + s * W0F) * c0F + s * c1F
      let mF := ((dupPow2 dup d0 240 momTF) >>> (240 * phaseF)) % (1 <<< (240 * N))
      let w240T := expandPow2Fast d0 30 240 winT
      let c0T := (prefixW 240 tMaxT w240T) <<< 240
      let c1T := (prefixW 240 tMaxT (fast d0 240 w240T)) <<< 240
      let momTT := (AT * low0T + s * low1T) * onesFast 240 (tMaxT + 1) + (AT + s * W0T) * c0T + s * c1T
      let mT := ((dupPow2 dup d0 240 momTT) >>> (240 * phaseT)) % (1 <<< (240 * N))
      (mF, mT)

theorem evalStageMom44PairSplit_eq {k p : ℕ} (hp1 : p ≠ 1) {chunks : List ℕ}
    {partials : List (ℕ × ℕ)} {cBase : ℕ} {winChunks : List ℕ}
    (hpart : ∀ c < stageW0 k p false / KStage k p, partials.getD c (0, 0) = lowSumsChunk44 (KStage k p) (chunks.getD c 0))
    (hrem : stageW0 k p false % KStage k p ≠ 0 → winChunks.getD (stageW0 k p false / KStage k p - cBase) 0 = chunks.getD (stageW0 k p false / KStage k p) 0)
    (hwin : evalStageMom44PairSplitLen k p ≠ 0 →
      ∀ c ∈ Finset.Icc (stageW0 k p false / KStage k p) ((stageW0 k p false + evalStageMom44PairSplitLen k p - 1) / KStage k p),
        winChunks.getD (c - cBase) 0 = chunks.getD c 0) :
    evalStageMom44PairSplit k p partials cBase winChunks = evalStageMom44Pair k p chunks := by
  have hlow := lowSumsRange44to30FromPartials_eq hpart hrem
  by_cases hmod : ws k % stageStride p = 0
  · have hlen : evalStageMom44PairSplitLen k p =
        (stageW0 k p true - stageW0 k p false) + (ws k / stageStride p) * (NGrid k - 1) := by
      unfold evalStageMom44PairSplitLen; dsimp only; simp only [hmod, ↓reduceIte]
    have hw : extractWin44to30From (dChunk k p) (KStage k p) (stageW0 k p false)
          ((stageW0 k p true - stageW0 k p false) + (ws k / stageStride p) * (NGrid k - 1)) cBase winChunks =
        extractWin44to30 (dChunk k p) (KStage k p) (stageW0 k p false)
          ((stageW0 k p true - stageW0 k p false) + (ws k / stageStride p) * (NGrid k - 1)) chunks :=
      extractWin44to30From_eq fun hl => by simpa only [hlen] using hwin (hlen ▸ hl)
    unfold evalStageMom44PairSplit evalStageMom44Pair
    dsimp only
    simp only [hp1, hmod, ↓reduceIte]
    rw [hlow, hw]
  · have hlen : evalStageMom44PairSplitLen k p =
        max (((stageBase k p false % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3)))
          ((stageW0 k p true - stageW0 k p false) + ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3))) := by
      unfold evalStageMom44PairSplitLen; dsimp only; simp only [hmod, ↓reduceIte]
    have hw : extractWin44to30From (dChunk k p) (KStage k p) (stageW0 k p false)
          (max (((stageBase k p false % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3)))
            ((stageW0 k p true - stageW0 k p false) + ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3))))
          cBase winChunks =
        extractWin44to30 (dChunk k p) (KStage k p) (stageW0 k p false)
          (max (((stageBase k p false % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3)))
            ((stageW0 k p true - stageW0 k p false) + ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) / (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3))))
          chunks :=
      extractWin44to30From_eq fun hl => by simpa only [hlen] using hwin (hlen ▸ hl)
    unfold evalStageMom44PairSplit evalStageMom44Pair
    dsimp only
    simp only [hp1, hmod, ↓reduceIte]
    rw [hlow, hw]

def evalStageMom44SideSplit (k p : ℕ) (isHi : Bool) (low0F low1F winU : ℕ) : ℕ :=
  let s := stageStride p
  let N := NGrid k
  let W0F := stageW0 k p false
  let W0T := stageW0 k p true
  let AF := stageA k p false
  let AT := stageA k p true
  let delta := W0T - W0F
  if ws k % s = 0 then
    let step := ws k / s
    let b := if step = 1 then 0 else if step = 2 then 1 else if step = 4 then 2 else if step = 8 then 3 else 4
    let len := step * (N - 1)
    let d := dGrid k
    let ones := onesFast 240 N
    if !isHi then
      let winF := winU % (1 <<< (30 * len))
      let (cntWF, delWF) := foldB b d (N - 1) winF
      let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
      let d0F := (prefixW 240 (N - 1) delWF) <<< 240
      let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
      (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
    else
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
      let (cntWT, delWT) := foldB b d (N - 1) winT
      let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
      let d0T := (prefixW 240 (N - 1) delWT) <<< 240
      let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
      (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T
  else
    let dup := if s / ws k = 2 then 1 else if s / ws k = 4 then 2 else 3
    let d0 := dGrid k - dup
    let phaseF := (stageBase k p false % s) / ws k
    let phaseT := (stageBase k p true % s) / ws k
    let tMaxF := (phaseF + N - 1) / (2 ^ dup)
    let tMaxT := (phaseT + N - 1) / (2 ^ dup)
    if !isHi then
      let winF := winU % (1 <<< (30 * tMaxF))
      let w240F := expandPow2Fast d0 30 240 winF
      let c0F := (prefixW 240 tMaxF w240F) <<< 240
      let c1F := (prefixW 240 tMaxF (fast d0 240 w240F)) <<< 240
      let momTF := (AF * low0F + s * low1F) * onesFast 240 (tMaxF + 1) + (AF + s * W0F) * c0F + s * c1F
      ((dupPow2 dup d0 240 momTF) >>> (240 * phaseF)) % (1 <<< (240 * N))
    else
      let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
      let winT := (winU >>> (30 * delta)) % (1 <<< (30 * tMaxT))
      let w240T := expandPow2Fast d0 30 240 winT
      let c0T := (prefixW 240 tMaxT w240T) <<< 240
      let c1T := (prefixW 240 tMaxT (fast d0 240 w240T)) <<< 240
      let momTT := (AT * low0T + s * low1T) * onesFast 240 (tMaxT + 1) + (AT + s * W0T) * c0T + s * c1T
      ((dupPow2 dup d0 240 momTT) >>> (240 * phaseT)) % (1 <<< (240 * N))

theorem evalStageMom44SideSplit_pair_eq {k p : ℕ} (hp1 : p ≠ 1)
    (partials : List (ℕ × ℕ)) (cBase : ℕ) (winChunks : List ℕ) :
    let K := KStage k p
    let W0F := stageW0 k p false
    let low := lowSumsRange44to30FromPartials K W0F partials (winChunks.getD (W0F / K - cBase) 0)
    let winU := extractWin44to30From (dChunk k p) K W0F (evalStageMom44PairSplitLen k p) cBase winChunks
    (evalStageMom44SideSplit k p false low.1 low.2 winU,
     evalStageMom44SideSplit k p true low.1 low.2 winU) =
      evalStageMom44PairSplit k p partials cBase winChunks := by
  intro K W0F low winU
  unfold evalStageMom44PairSplit
  dsimp only [K, W0F, low, winU]
  rw [if_neg hp1]
  by_cases hmod : ws k % stageStride p = 0
  · have hlen : evalStageMom44PairSplitLen k p =
        (stageW0 k p true - stageW0 k p false) + (ws k / stageStride p) * (NGrid k - 1) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [if_pos hmod]
    rw [hlen]
    unfold evalStageMom44SideSplit
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
  · have hlen : evalStageMom44PairSplitLen k p =
        max (((stageBase k p false % stageStride p) / ws k + NGrid k - 1) /
              (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3)))
          ((stageW0 k p true - stageW0 k p false) +
            ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) /
              (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3))) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [if_neg hmod]
    rw [hlen]
    unfold evalStageMom44SideSplit
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]

/-! ## Bias Cancellation, Inverse 2-Adic Transform, and `s8` Subtraction -/

private theorem fwdCyc_add {t d : ℕ} (f g : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdCyc t d (fun v i => f v i + g v i) u m = fwdCyc t d f u m + fwdCyc t d g u m := by
  induction d generalizing f g with
  | zero => rfl
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte]; ring
    · simp only [fwdCyc, htr, ↓reduceIte]
      have heq : (fun v i => (f v i + g v i) + (f (2 ^ r + v) i + g (2 ^ r + v) i)) =
          (fun v i => (f v i + f (2 ^ r + v) i) + (g v i + g (2 ^ r + v) i)) := by
        funext v i; ring
      rw [heq, ih]

private theorem fwdCyc_sum_col {α : Type*} (t d : ℕ) (s : Finset α) (F : α → ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdCyc t d (fun v i => ∑ x ∈ s, F x v i) u m = ∑ x ∈ s, fwdCyc t d (F x) u m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction d with
    | zero => rfl
    | succ r ih =>
      by_cases htr : t = r + 1
      · simp [fwdCyc, htr]
      · simp only [fwdCyc, htr, ↓reduceIte, add_zero]; exact ih
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    rw [fwdCyc_add, ih]

theorem fwdBlock_sum_col {α : Type*} (k σ t : ℕ) (s : Finset α) (F : α → ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdBlock k σ t (fun v i => ∑ x ∈ s, F x v i) u m = ∑ x ∈ s, fwdBlock k σ t (F x) u m := by
  unfold fwdBlock c2Branch
  have heq : (fun v i => if σ = 0 then (∑ x ∈ s, F x v i) + ∑ x ∈ s, F x (2 ^ k + v) i
        else (∑ x ∈ s, F x v i) - ∑ x ∈ s, F x (2 ^ k + v) i) =
      fun v i => ∑ x ∈ s, if σ = 0 then F x v i + F x (2 ^ k + v) i else F x v i - F x (2 ^ k + v) i := by
    funext v i; by_cases hs : σ = 0 <;> simp [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [heq, fwdCyc_sum_col]

private theorem fwdCyc_smul {t d : ℕ} (c : ℤ) (F : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdCyc t d (fun v i => c * F v i) u m = c * fwdCyc t d F u m := by
  induction d generalizing F with
  | zero => rfl
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte]; ring
    · simp only [fwdCyc, htr, ↓reduceIte]
      have heq : (fun v i => c * F v i + c * F (2 ^ r + v) i) =
          (fun v i => c * (F v i + F (2 ^ r + v) i)) := by
        funext v i; ring
      rw [heq, ih]

theorem fwdBlock_smul (k σ t : ℕ) (c : ℤ) (F : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdBlock k σ t (fun v i => c * F v i) u m = c * fwdBlock k σ t F u m := by
  unfold fwdBlock c2Branch
  have heq : (fun v i => if σ = 0 then c * F v i + c * F (2 ^ k + v) i else c * F v i - c * F (2 ^ k + v) i) =
      fun v i => c * (if σ = 0 then F v i + F (2 ^ k + v) i else F v i - F (2 ^ k + v) i) := by
    funext v i; by_cases hs : σ = 0 <;> (simp [hs]; ring)
  rw [heq, fwdCyc_smul]

theorem fwdBlock_col_const_eq (k σ t : ℕ) (F : ℕ → ℕ → ℤ) (n u m : ℕ) :
    fwdBlock k σ t (fun v _ => F v n) u m = fwdBlock k σ t F u n := by
  have hc : ∀ (P : ℕ → ℕ → ℤ), fwdCyc t k (fun v _ => P v n) u m = fwdCyc t k P u n := by
    intro P
    induction k generalizing P with
    | zero => rfl
    | succ r ih =>
      by_cases htr : t = r + 1
      · simp only [fwdCyc, htr, ↓reduceIte]
      · simp only [fwdCyc, htr, ↓reduceIte]; exact ih (fun v i => P v i + P (2 ^ r + v) i)
  unfold fwdBlock c2Branch; dsimp only
  exact hc (fun v i => if σ = 0 then F v i + F (2 ^ k + v) i else F v i - F (2 ^ k + v) i)

def stageChunks0 (o : BlockOut0) (p : ℕ) : List ℕ :=
  match p with | 1 => o.s1 | 2 => o.s2 | 3 => o.s3 | 4 => o.s4 | 5 => o.s5 | 6 => o.s6 | _ => o.s7

def stageChunksPos (o : BlockOutPos) (p u : ℕ) : List ℕ :=
  let xs := match p with | 1 => o.s1 | 2 => o.s2 | 3 => o.s3 | 4 => o.s4 | 5 => o.s5 | 6 => o.s6 | _ => o.s7
  xs.map (fun chunk => chunk.getD u 0)

def biasChunks (k p : ℕ) : List ℕ :=
  List.replicate (nOutStage k p) (biasFast 30 (KStage k p))

structure BiasPack where
  bLoP : ℕ
  bLoN : ℕ
  bHiP : ℕ
  bHiN : ℕ
  b240 : ℕ

def mkBiasPack (k : ℕ) : BiasPack :=
  let getB := fun p isHi => evalStageMom k p isHi (biasChunks k p)
  ⟨840 * getB 1 false + 280 * getB 3 false + 168 * getB 5 false + 120 * getB 7 false,
   420 * getB 2 true  + 210 * getB 4 true  + 140 * getB 6 true,
   840 * getB 1 true  + 280 * getB 3 true  + 168 * getB 5 true  + 120 * getB 7 true,
   420 * getB 2 false + 210 * getB 4 false + 140 * getB 6 false,
   biasFast 240 (NGrid k)⟩

def encChannelPair (bp : BiasPack) (getM : ℕ → Bool → ℕ) : ℕ × ℕ :=
  let loPos := 840 * getM 1 false + 280 * getM 3 false + 168 * getM 5 false + 120 * getM 7 false
  let loNeg := 420 * getM 2 true  + 210 * getM 4 true  + 140 * getM 6 true
  let hiPos := 840 * getM 1 true  + 280 * getM 3 true  + 168 * getM 5 true  + 120 * getM 7 true
  let hiNeg := 420 * getM 2 false + 210 * getM 4 false + 140 * getM 6 false
  ((loPos + bp.bLoN + bp.b240) - (loNeg + bp.bLoP),
   (hiPos + bp.bHiN + bp.b240) - (hiNeg + bp.bHiP))


end Ap2PowMomentEngine
end
