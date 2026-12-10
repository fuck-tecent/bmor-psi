import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Part2
import Conjectures.Cuts.Task69c32d27a631ecd4a4cd9d69.PsiSubThetaTight

noncomputable section

namespace M69c.ThetaCommon

open M847f.Const M847f.Pipeline M847f.PipelineWalk M847f.ProfileCtxMod
open M847f.StreamProfile M847f.PQProfile M847f.TileBound M847f.MobProfile
open M847f.RoughMobius
open M69c.PsiSubTheta Finset

-- ==================== Shared Arithmetic & SWAR Helpers ====================

theorem expHalf_node_bounds {j : ℕ} (hj : j / R < 16384) :
    let b := M847f.GridHelpers.expHalfBracketWith M847f.MicroAnchor.rowAnchor j
    b.1 ≤ M847f.MonotonicityBridge.node j ∧ M847f.MonotonicityBridge.node j ≤ b.2 := by
  have h := M847f.GridHelpers.expHalfBracketWith_spec M847f.MicroAnchor.rowAnchor
    (fun r hr => M847f.MicroAnchor.rowAnchor_bounds hr) hj
  exact ⟨Nat.le_floor h.1, Nat.floor_le_of_le h.2⟩

theorem logB_bounds56 :
    ((34 * M847f.RoundedLog.log2Lo56 : ℕ) : ℝ) ≤ (Q56 : ℝ) * Real.log (B : ℝ) ∧
    (Q56 : ℝ) * Real.log (B : ℝ) ≤ ((34 * M847f.RoundedLog.log2Hi56 : ℕ) : ℝ) := by
  have hB : (B : ℝ) = (2 : ℝ) ^ (34 : ℕ) := by norm_num [B]
  rw [hB, Real.log_pow]
  have h2 := M847f.RoundedLog.log2_bounds56
  push_cast
  constructor <;> linarith [h2.1, h2.2]

theorem lg_D_large_eq (w B0 n : ℕ) :
    M847f.LargeGrouped.D (M847f.LargeGrouped.rough w (ArithmeticFunction.moebius : M847f.LargeGrouped.AF) *
      M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough w (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B0) n =
    M847f.LogSplit.D (M847f.LogSplit.rough w (ArithmeticFunction.moebius : M847f.LogSplit.AF) *
      M847f.LogSplit.largeFactors (M847f.LogSplit.rough w (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B0) n := by
  simp only [M847f.LargeGrouped.D, M847f.LogSplit.D, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
    ArithmeticFunction.coe_mk, ArithmeticFunction.mul_apply]
  congr 1; apply Finset.sum_congr rfl; intro p _
  have hlf : M847f.LargeGrouped.largeFactors (M847f.LargeGrouped.rough w (ArithmeticFunction.zeta : M847f.LargeGrouped.AF)) B0 p.2 =
      M847f.LogSplit.largeFactors (M847f.LogSplit.rough w (ArithmeticFunction.zeta : M847f.LogSplit.AF)) B0 p.2 := by
    change (if B0 < p.2 then (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LargeGrouped.AF) p.2 else 0) else 0) =
      (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LogSplit.AF) p.2 else 0) -
        (if p.2 ≤ B0 then (if p.2.Coprime w then (ArithmeticFunction.zeta : M847f.LogSplit.AF) p.2 else 0) else 0)
    by_cases h : B0 < p.2
    · have hle : ¬ p.2 ≤ B0 := by omega
      simp [h, hle]
    · have hle : p.2 ≤ B0 := by omega
      simp [h, hle]
  rw [hlf]; rfl

theorem mobius_const_of_zero {mu : ℕ → ℤ} {D1 D2 : ℕ} (hle : D1 ≤ D2)
    (hz : ∀ d, D1 < d → d ≤ D2 → mu d = 0) :
    M847f.LargeGrouped.H_real mu D2 = H_real mu D1 ∧
    M847f.LargeGrouped.M_real mu D2 = M_real mu D1 ∧
    M847f.LargeGrouped.L_real mu D2 = L_real mu D1 ∧
    M847f.LargeGrouped.A_real mu D2 = A_real mu D1 ∧
    M847f.LargeGrouped.AL_real mu D2 = AL_real mu D1 := by
  have hsum : ∀ (f : ℕ → ℝ), (∀ d, D1 < d → d ≤ D2 → f d = 0) →
      ∑ d ∈ Icc 1 D2, f d = ∑ d ∈ Icc 1 D1, f d := fun f hf => by
    symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    intro d hd hnot; simp only [Finset.mem_Icc] at hd hnot
    exact hf d (by omega) hd.2
  refine ⟨hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2]),
    hsum _ (fun d h1 h2 => by simp [hz d h1 h2])⟩

theorem sum_range_two_mul_pair (f : ℕ → ℕ) (p : ℕ) :
    ∀ m, (∑ i ∈ range (2 * (m + 1)), f (p + i) = ∑ v ∈ range (m + 1), (f (p + 2 * v) + f (p + 2 * v + 1))) ∧
      (∑ i ∈ range (2 * (m + 1)), (p + i) * f (p + i) =
        ∑ v ∈ range (m + 1), ((p + 2 * v) * f (p + 2 * v) + (p + 2 * v + 1) * f (p + 2 * v + 1))) := by
  intro m
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    have h2 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
    constructor
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih.1]
      simp only [Nat.add_assoc]
    · rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih.2]
      simp only [Nat.add_assoc]

theorem word24_as_word48 (n : ℕ) (f : ℕ → ℕ) :
    word (2 ^ 24) (2 * n) f = word (2 ^ 48) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1)) := by
  induction n with
  | zero => simp [word]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, M847f.Stage1.word_split, ih]
    simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
    have hpow : (2 ^ 24 : ℕ) ^ (2 * m) = (2 ^ 48) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hpow]; ring

theorem word_mod_low24 {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 24) :
    word (2 ^ 24) N f % ((1 : ℕ) <<< (24 * n)) = word (2 ^ 24) n f := by
  have hN : N = n + (N - n) := by omega
  rw [hN]
  exact (M847f.ProfileCtxMod.word_mod_split (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))).1

theorem pair96_lo_hi_24 {n : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 * n, f i < 2 ^ 24) :
    let w := word (2 ^ 96) n (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1))
    let m24 := word (2 ^ 96) n (fun _ => 2 ^ 24 - 1)
    w &&& m24 = word (2 ^ 96) n (fun u => f (2 * u)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 96) n (fun u => f (2 * u + 1)) := by
  intro w m24
  have hB : ∀ u < n, f (2 * u) + 2 ^ 24 * f (2 * u + 1) < 2 ^ 96 := fun u hu => by
    have a0 := hf (2 * u) (by omega); have a1 := hf (2 * u + 1) (by omega); omega
  constructor
  · rw [M847f.BaseSieve.word_and (w := 96) (by decide) _ _ hB (fun _ _ => by decide)]
    apply M847f.BaseSieve.word_congr; intro u hu
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf (2 * u) (by omega))]
  · rw [M847f.BaseSieve.word_shr_and (w := 96) (s := 24) (k := 24) (by decide) (by decide) _ hB]
    apply M847f.BaseSieve.word_congr; intro u hu
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24),
      Nat.div_eq_of_lt (hf (2 * u) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hf (2 * u + 1) (by omega))]

theorem slice_2048_lo_hi_24 {f : ℕ → ℕ} {st st' : Stream24} {p raw : ℕ}
    (hv : st.Valid f) (hge : st.baseIdx ≤ p) (hbb : st.blockBins = 65536)
    (hbd : p + 2048 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : st.slice p 2048 = (st', raw)) :
    st'.Valid f ∧ st'.baseIdx ≤ p ∧ st'.blockBins = 65536 ∧
    st'.baseIdx + st'.blocks.length * st'.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    raw = word (2 ^ 24) 2048 (fun i => f (p + i)) ∧
    (∀ i < 2048, f (p + i) < 2 ^ 24) ∧
    let w := M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw
    let m24 := word (2 ^ 96) 1024 (fun _ => 2 ^ 24 - 1)
    w &&& m24 = word (2 ^ 96) 1024 (fun v => f (p + 2 * v)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 96) 1024 (fun v => f (p + 2 * v + 1)) := by
  have hs := Stream24.slice_spec hv hge (by omega) hbd
  rw [hsl] at hs; dsimp only at hs
  obtain ⟨hv', hbb', htot', hbase', hraw⟩ := hs
  have hlt24 : ∀ i < 2048, f (p + i) < 2 ^ 24 := fun i hi => hv.2.1 (p + i) (by omega) (by omega)
  have h48 : raw = word (2 ^ 48) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) := by
    rw [hraw]
    have h := word24_as_word48 1024 (fun i => f (p + i))
    rw [show 2 * 1024 = 2048 by decide] at h; rw [h]
    apply M847f.BaseSieve.word_congr; intro v _; simp only [Nat.add_assoc]
  have hsp : M847f.Spread96.spreadLoop 48 96 9 (spreadMasks 48 96 10 10) raw =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) := by
    rw [h48]
    exact spreadLoop_spec (Win := 48) (Wout := 96) (D := 10) (by decide) (by decide)
      (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) (fun v hv => by
        have a0 := hlt24 (2 * v) (by omega); have a1 := hlt24 (2 * v + 1) (by omega); rw [← Nat.add_assoc] at a1; omega)
  have hpair := pair96_lo_hi_24 (n := 1024) (fun i => f (p + i)) hlt24
  dsimp only at hpair
  have hp1 : word (2 ^ 96) 1024 (fun u => f (p + 2 * u) + 2 ^ 24 * f (p + (2 * u + 1))) =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v) + 2 ^ 24 * f (p + 2 * v + 1)) :=
    M847f.BaseSieve.word_congr (fun v _ => by simp only [Nat.add_assoc])
  have hp2 : word (2 ^ 96) 1024 (fun u => f (p + (2 * u + 1))) =
      word (2 ^ 96) 1024 (fun v => f (p + 2 * v + 1)) :=
    M847f.BaseSieve.word_congr (fun v _ => by simp only [Nat.add_assoc])
  rw [hp1, hp2] at hpair
  exact ⟨hv', hbase', by omega, htot', hraw, hlt24, by rw [hsp]; exact hpair.1, by rw [hsp]; exact hpair.2⟩

def fvCoarse (isEven : Bool) (g : ℕ → ℕ) (p v : ℕ) : ℕ :=
  if isEven then (if v % 2 = 0 then g (p + v / 2) else 0)
  else (if v % 2 = 1 then g (p + v / 2) else 0)

theorem slice_512_coarse_24 {g : ℕ → ℕ} {st st' : Stream24} {p raw : ℕ} (isEven : Bool)
    (hv : st.Valid g) (hge : st.baseIdx ≤ p) (hbb : st.blockBins = 16384)
    (hbd : p + 512 ≤ st.baseIdx + st.blocks.length * st.blockBins)
    (hsl : st.slice p 512 = (st', raw)) :
    st'.Valid g ∧ st'.baseIdx ≤ p ∧ st'.blockBins = 16384 ∧
    st'.baseIdx + st'.blocks.length * st'.blockBins = st.baseIdx + st.blocks.length * st.blockBins ∧
    raw = word (2 ^ 24) 512 (fun i => g (p + i)) ∧
    (∀ i < 512, g (p + i) < 2 ^ 24) ∧
    (let w := M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw
     if isEven then w else w <<< 96) = word (2 ^ 96) 1024 (fvCoarse isEven g p) := by
  have hs := Stream24.slice_spec hv hge (by omega) hbd
  rw [hsl] at hs; dsimp only at hs
  obtain ⟨hv', hbb', htot', hbase', hraw⟩ := hs
  have hlt24 : ∀ i < 512, g (p + i) < 2 ^ 24 := fun i hi => hv.2.1 (p + i) (by omega) (by omega)
  have hsp : M847f.Spread96.spreadLoop 24 192 8 (spreadMasks 24 192 9 9) raw =
      word (2 ^ 192) 512 (fun i => g (p + i)) := by
    rw [hraw]
    exact spreadLoop_spec (Win := 24) (Wout := 192) (D := 9) (by decide) (by decide) (fun i => g (p + i)) hlt24
  refine ⟨hv', hbase', by omega, htot', hraw, hlt24, ?_⟩
  dsimp only; rw [hsp]
  cases isEven with
  | true =>
    simp only [↓reduceIte]
    exact M847f.Stage3.word192_as_word96_even 512 (fun i => g (p + i))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact M847f.Stage3.word192_shl96_as_word96_odd 512 (fun i => g (p + i))

theorem pqLeaf24_update_fine {pctx : ProfileCtx} (hp : pctx.Valid)
    {f : ℕ → ℕ} {p K raw : ℕ} (hK : K ≤ 1024)
    (hraw : raw = word (2 ^ 24) 2048 (fun i => f (p + i)))
    (hlt : ∀ i < 2048, f (p + i) < 2 ^ 24) :
    let res := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * (2 * K))))
    (∑ i ∈ range p, f i) + res.1 = ∑ i ∈ range (p + 2 * K), f i ∧
    (∑ i ∈ range p, i * f i) + res.2 + p * res.1 = ∑ i ∈ range (p + 2 * K), i * f i := by
  have hmod : raw % ((1 : ℕ) <<< (24 * (2 * K))) = word (2 ^ 24) (2 * K) (fun i => f (p + i)) := by
    rw [hraw]
    exact word_mod_low24 (by omega) _ hlt
  have hpq : pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * (2 * K)))) =
      (∑ i ∈ range (2 * K), f (p + i), ∑ i ∈ range (2 * K), i * f (p + i)) := by
    rw [hmod, hp.1, hp.2.1, hp.2.2.2.2.2]
    exact pqLeaf24_spec exactPQ48_leaf (by omega) _ (fun i hi => hlt i (by omega))
  dsimp only; rw [hpq]; dsimp only
  have hsc := M847f.Stage2.pq_shift_combine f p (2 * K)
  exact ⟨hsc.1.symm, by rw [hsc.2]⟩

theorem pqLeaf24_update_coarse {pctx : ProfileCtx} (hp : pctx.Valid)
    {g : ℕ → ℕ} {p nC raw : ℕ} (hnC : nC ≤ 512)
    (hraw : raw = word (2 ^ 24) 512 (fun i => g (p + i)))
    (hlt : ∀ i < 512, g (p + i) < 2 ^ 24) :
    let res := pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * nC)))
    (∑ i ∈ range p, g i) + res.1 = ∑ i ∈ range (p + nC), g i ∧
    (∑ i ∈ range p, (4 * i) * g i) + 4 * (res.2 + p * res.1) = ∑ i ∈ range (p + nC), (4 * i) * g i := by
  have hmod : raw % ((1 : ℕ) <<< (24 * nC)) = word (2 ^ 24) nC (fun i => g (p + i)) := by
    rw [hraw]
    exact word_mod_low24 hnC _ hlt
  have hpq : pqLeaf24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (raw % ((1 : ℕ) <<< (24 * nC))) =
      (∑ i ∈ range nC, g (p + i), ∑ i ∈ range nC, i * g (p + i)) := by
    rw [hmod, hp.1, hp.2.1, hp.2.2.2.2.2]
    exact pqLeaf24_spec exactPQ48_leaf (by omega) _ (fun i hi => hlt i (by omega))
  dsimp only; rw [hpq]; dsimp only
  have hsc := M847f.Stage2.pq_shift_combine g p nC
  refine ⟨hsc.1.symm, ?_⟩
  have h4 : ∀ N, ∑ i ∈ range N, (4 * i) * g i = 4 * ∑ i ∈ range N, i * g i := fun N => by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [h4 p, h4 (p + nC), hsc.2]; ring

private theorem cap96Val_pow_local : ((1 : ℕ) <<< (96 * 1024)) = (2 ^ 96) ^ 1024 := by
  rw [Nat.one_shiftLeft, pow_mul]

theorem prefixes96_of_lt94 (f : ℕ → ℕ) (hf : ∀ v < 1024, f v < 2 ^ 72) :
    let w := word (2 ^ 96) 1024 f
    let b96 := 2 ^ 96 - 1
    let tot := w % b96
    (tot * ((1 : ℕ) <<< (96 * 1024)) - w) / b96 =
      word (2 ^ 96) 1024 (fun u => ∑ v ∈ range (u + 1), f v) ∧
    ∀ u < 1024, (∑ v ∈ range (u + 1), f v) < 2 ^ 94 := by
  intro w b96 tot
  have htot_lt : M847f.PackedRank.total f 1024 < 2 ^ 94 := by
    unfold M847f.PackedRank.total
    have hsum : ∑ v ∈ range 1024, f v ≤ ∑ _v ∈ range 1024, 2 ^ 72 :=
      Finset.sum_le_sum (fun v hv => (hf v (Finset.mem_range.mp hv)).le)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hbd : 1024 * 2 ^ 72 < 2 ^ 94 := by decide
    omega
  have htot_eq : tot = M847f.PackedRank.total f 1024 := by
    have hm := M847f.PackedRank.word_mod f 1024 (2 ^ 96) (by decide)
    change w % (2 ^ 96 - 1) = M847f.PackedRank.total f 1024 % (2 ^ 96 - 1) at hm
    have hlt96 : M847f.PackedRank.total f 1024 < 2 ^ 96 - 1 := lt_trans htot_lt (by decide)
    dsimp only [tot, b96]
    rw [hm, Nat.mod_eq_of_lt hlt96]
  constructor
  · rw [htot_eq]
    have hpre := M847f.PackedRank.prefixes f 1024 (2 ^ 96) (by decide)
    dsimp only [b96, w]
    rw [cap96Val_pow_local]
    exact hpre
  · intro u hu
    have hle : ∑ v ∈ range (u + 1), f v ≤ M847f.PackedRank.total f 1024 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega

theorem nat_mul_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * b < A * B :=
  lt_of_le_of_lt (Nat.mul_le_mul_right b ha.le) (Nat.mul_lt_mul_of_pos_left hb (Nat.zero_lt_of_lt ha))

theorem sum_shift_mul (f : ℕ → ℕ) (p m : ℕ) :
    ∑ i ∈ range (p + m), i * f i =
      (∑ i ∈ range p, i * f i) + ∑ j ∈ range m, (p + j) * f (p + j) := by
  rw [Finset.sum_range_add]

theorem if_not_false_eq_true {α : Type*} {b : Bool} {x y : α}
    (h : (if !b then (false, x) else (true, y)).1 = true) : b = true := by
  cases b <;> simp at h ⊢

-- ==================== Analytic & Integer Root Helpers ====================

theorem exp_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  have hsum : ∑ k ∈ range 3, t ^ k / (k.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg ht0] at hbd
  have hrem : t ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ)) ≤ t ^ 2 / 2 := by
    have h1 : ((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by norm_num [Nat.factorial]
    rw [h1]; nlinarith [sq_nonneg t]
  linarith [(abs_sub_le_iff.mp hbd).1, hrem]

theorem exp_le_secant {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hT : T ≤ 1 / 100) :
    Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := by
  have hbd := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht0]; linarith) (by decide)
  have hsum : ∑ k ∈ range 3, t ^ k / (k.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg ht0] at hbd
  have h1 : ((Nat.succ 3 : ℕ) : ℝ) / ((3).factorial * (3 : ℕ) : ℝ) = 2 / 9 := by norm_num [Nat.factorial]
  have h2 : t ^ 2 ≤ T * t := by nlinarith
  have h3 : t ^ 3 ≤ T ^ 2 * t := by
    have : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
    nlinarith
  have h4 : (2 / 9 : ℝ) * t ^ 3 ≤ (1 / 4 : ℝ) * T ^ 2 * t := by nlinarith [show 0 ≤ t ^ 3 by positivity]
  rw [h1] at hbd
  linarith [(abs_sub_le_iff.mp hbd).1, h2, h4]

theorem exp_ge_midpoint {t T : ℝ} (hT0 : 0 ≤ T) :
    (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := by
  have hsum : ∑ k ∈ range 3, (T / 2) ^ k / (k.factorial : ℝ) = 1 + T / 2 + T ^ 2 / 8 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have h1 : 1 + T / 2 + T ^ 2 / 8 ≤ Real.exp (T / 2) := by
    rw [← hsum]; exact Real.sum_le_exp_of_nonneg (by linarith) 3
  have h2 : 1 - T / 2 + t ≤ Real.exp (t - T / 2) := by
    have := Real.add_one_le_exp (t - T / 2); linarith
  have hexp : Real.exp t = Real.exp (T / 2) * Real.exp (t - T / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  by_cases hneg : 0 ≤ 1 - T / 2 + t
  · exact mul_le_mul h1 h2 hneg (Real.exp_pos _).le
  · have hlhs : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hneg)
    exact hlhs.trans (by positivity)

def icbrtHiAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k + 1, lo, hi =>
      let mid := (lo + hi) / 2
      if n ≤ mid * mid * mid then icbrtHiAux n k lo mid else icbrtHiAux n k (mid + 1) hi

def icbrtHi (n : ℕ) : ℕ :=
  icbrtHiAux n 26 0 (Nat.sqrt n + 1)

private theorem icbrtHiAux_le (n : ℕ) :
    ∀ (k lo hi : ℕ), n ≤ hi ^ 3 → n ≤ (icbrtHiAux n k lo hi) ^ 3 := by
  intro k
  induction k with
  | zero => intro lo hi h; exact h
  | succ k ih =>
    intro lo hi h
    unfold icbrtHiAux
    dsimp only
    split_ifs with hmid
    · apply ih
      simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc] using hmid
    · exact ih ((lo + hi) / 2 + 1) hi h

theorem le_icbrtHi_cube (n : ℕ) : n ≤ (icbrtHi n) ^ 3 := by
  apply icbrtHiAux_le
  have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
    simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
  have hsq' : n ≤ (Nat.sqrt n + 1) ^ 2 := by simpa only [pow_two] using hsq.le
  have hpos : 1 ≤ Nat.sqrt n + 1 := Nat.succ_pos _
  have hpow : (Nat.sqrt n + 1) ^ 2 ≤ (Nat.sqrt n + 1) ^ 3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hpos
  exact le_trans hsq' hpow

theorem sqrt_le_succ_sqrt {x xEnd : ℕ} (hx : x ≤ xEnd) :
    Real.sqrt (x : ℝ) ≤ ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  have hsq : xEnd < (Nat.sqrt xEnd + 1) * (Nat.sqrt xEnd + 1) := by
    simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' xEnd
  have hnat : x ≤ (Nat.sqrt xEnd + 1) * (Nat.sqrt xEnd + 1) := le_trans hx hsq.le
  have hR : (x : ℝ) ≤ ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) * ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith [show ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) ^ 2 = ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) * ((Nat.sqrt xEnd + 1 : ℕ) : ℝ) by ring]

theorem cbrt_le_icbrtHi {x xEnd : ℕ} (hx : x ≤ xEnd) :
    (x : ℝ) ^ (1 / 3 : ℝ) ≤ ((icbrtHi xEnd : ℕ) : ℝ) := by
  have hnat : x ≤ (icbrtHi xEnd) ^ 3 := le_trans hx (le_icbrtHi_cube xEnd)
  have hR : (x : ℝ) ≤ ((icbrtHi xEnd : ℕ) : ℝ) ^ (3 : ℕ) := by exact_mod_cast hnat
  have hrpow := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hpow3 : (((icbrtHi xEnd : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = ((icbrtHi xEnd : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  linarith [hrpow, hpow3]

theorem log_four_le_rat : Real.log (4 : ℝ) ≤ (1386295 / 1000000 : ℝ) := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

-- ==================== 8400 * log(x) Tile Affine Bounds ====================

def tileAffineBoundsUpTheta (j0 K X0_lo X0_hi Xend_hi H_hi : ℕ) (M_int L_lo : ℤ)
    (A_int AL_lo wcB logBLo56 : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let L_end_num := 2 * j0 + 1 + 4 * km
  let rateUp := 4200 * L_end_num + M
  let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
  let den1 := 10 * L_end_num * M ^ 3
  let c1_const : ℤ :=
    (((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℤ) - ((840 * M * 2 : ℕ) : ℤ)
  let c1_slope : ℤ := (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℤ)
  let sHi := Nat.sqrt Xend_hi + 1
  let cHi := icbrtHi Xend_hi
  let eUp : ℤ := -((cdiv (840 * M * 398295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_end_num : ℕ) : ℤ)
  let L0_num := 2 * j0 + 1 - 2 * M
  let den3_c := 11573306655157 * Q56 * 2
  let c3_const : ℤ := -((cdiv (840 * 1605264998400 * H_hi * X0_hi * L0_num) den3_c : ℕ) : ℤ)
  let num3_s := L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)
  let den3_s := 11573306655157 * Q56 * M ^ 3
  let c3_slope : ℤ := -((cdiv (840 * 1605264998400 * H_hi * X0_hi * num3_s) den3_s : ℕ) : ℤ)
  let c4_const : ℤ :=
    (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) / (11573306655157 : ℤ) +
    (((840 * M * wcB : ℕ) : ℤ) * L_lo) / (Q56 : ℤ)
  let c5_pos : ℤ := ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℤ)
  let c5_neg : ℤ := (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℤ)
  let c5_const : ℤ := c5_neg - c5_pos
  (c1_const + eUp + c3_const + c4_const + c5_const, c1_slope + c3_slope)

set_option maxHeartbeats 800000 in
theorem tileAffineBoundsUpTheta_spec
    {j0 K X0_lo X0_hi Xend_hi H_hi : ℕ} {M_int L_lo : ℤ} {A_int AL_lo wcB logBLo56 : ℕ}
    {H_r M_r L_r A_r AL_r : ℝ}
    (hj0 : 2 * M ≤ 2 * j0 + 1)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hH_nn : 0 ≤ H_r) (hH : H_r ≤ (H_hi : ℝ) / (Q56 : ℝ))
    (hM : M_r = (M_int : ℝ))
    (hL : (L_lo : ℝ) / (Q56 : ℝ) ≤ L_r)
    (hA : A_r = (A_int : ℝ))
    (hAL : (AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_r)
    (hlogB : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ))
    (u : ℕ) (hu : u < K)
    {x_cur x_prev : ℕ}
    (hcur_le : (x_cur : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)))
    (hcur_pos : 0 < x_cur)
    (hcur_end : x_cur ≤ Xend_hi)
    (hprev_le_cur : x_prev ≤ x_cur)
    (hprev_gt1 : 1 < x_prev)
    (hprev_end : x_prev ≤ Xend_hi)
    (hprev_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) - 1 ≤ (x_prev : ℝ))
    (hprev_le : (x_prev : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ))) :
    let ab := tileAffineBoundsUpTheta j0 K X0_lo X0_hi Xend_hi H_hi M_int L_lo A_int AL_lo wcB logBLo56
    (ab.1 : ℝ) + (ab.2 : ℝ) * (u : ℝ) ≤
      (840 * M : ℝ) * (
        ((x_prev : ℝ) + thetaBudget (x_prev : ℝ) + (988 / 1000 : ℝ) * Real.sqrt (x_cur : ℝ))
        - alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r
        - alpha47 * (B : ℝ) * M_r
        + (wcB : ℝ) * L_r
        - err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)
        - 15 * Real.log (x_cur : ℝ)) := by
  let km := K - 1
  let E0 := Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ))
  let t : ℝ := (2 * (u : ℝ)) / (M : ℝ)
  let T : ℝ := (2 * (km : ℝ)) / (M : ℝ)
  let L_end_num : ℕ := 2 * j0 + 1 + 4 * km
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hQ56pos : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hkm_lt : km < 1024 := by dsimp [km]; omega
  have hu_le : u ≤ km := by dsimp [km]; omega
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    dsimp [t, T]
    apply div_le_div_of_nonneg_right _ hMpos.le
    have : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
    linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT_small : T ≤ 1 / 100 := by
    dsimp [T]
    have hkmR : (km : ℝ) ≤ 1024 := by exact_mod_cast (show km ≤ 1024 by omega)
    have hMval : (M : ℝ) = 11599872 := by norm_num [M]
    rw [hMval]; linarith
  have hLend_pos : (0 : ℝ) < (L_end_num : ℝ) := by dsimp [L_end_num]; positivity
  have hLend_ge : (2 * M : ℕ) ≤ L_end_num := by dsimp [L_end_num]; omega
  have hexp_cur : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) = E0 * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_prev : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) - (2 : ℝ) / (M : ℝ)) =
      E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hlog_cur : Real.log (x_cur : ℝ) ≤ ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
    have hxpos : (0 : ℝ) < x_cur := by exact_mod_cast hcur_pos
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hcur_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    linarith
  have hlog_end : Real.log (x_cur : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
    have : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
    linarith [hlog_cur, htT]
  have hlog_prev_pos : 0 < Real.log (x_prev : ℝ) := Real.log_pos (by exact_mod_cast hprev_gt1)
  have hlog_prev_le : Real.log (x_prev : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
    have hxpos : (0 : ℝ) < x_prev := by exact_mod_cast (lt_trans Nat.zero_lt_one hprev_gt1)
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hprev_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    have h3 : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
    linarith [htT]
  have hrate_le : (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) ≤
      1 + 1 / ((8400 : ℝ) * Real.log (x_prev : ℝ)) := by
    have hinv : (M : ℝ) / (4200 * (L_end_num : ℝ)) ≤ 1 / ((8400 : ℝ) * Real.log (x_prev : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_prev_le (by norm_num : (0 : ℝ) ≤ 8400 * (M : ℝ))
      have h2 : 8400 * (M : ℝ) * ((L_end_num : ℝ) / (2 * (M : ℝ))) = 4200 * (L_end_num : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith
    linarith
  have hrate_le2 : 1 + (M : ℝ) / (4200 * (L_end_num : ℝ)) ≤ 2 := by
    have h1 : (M : ℝ) ≤ 4200 * (L_end_num : ℝ) := by
      have : (2 * M : ℝ) ≤ (L_end_num : ℝ) := by exact_mod_cast hLend_ge
      linarith
    have h2 : (M : ℝ) / (4200 * (L_end_num : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith
  have hterm1 :
      let rateUp := 4200 * L_end_num + M
      let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
      let den1 := 10 * L_end_num * M ^ 3
      ((((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℝ) - ((840 * M * 2 : ℕ) : ℝ)) +
        (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℝ) * (u : ℝ) ≤
      (840 * M : ℝ) * ((x_prev : ℝ) + (x_prev : ℝ) / ((8400 : ℝ) * Real.log (x_prev : ℝ))) := by
    dsimp only
    let rateUp := 4200 * L_end_num + M
    let poly1 := (M - 2) * (2 * M ^ 2 + 2 * M * km + km ^ 2)
    let den1 := 10 * L_end_num * M ^ 3
    have h1 : (((rateUp * X0_lo * poly1 * (M - km)) / den1 : ℕ) : ℝ) ≤
        ((rateUp * X0_lo * poly1 * (M - km) : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : (((rateUp * X0_lo * poly1 * 2) / den1 : ℕ) : ℝ) ≤
        ((rateUp * X0_lo * poly1 * 2 : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) := Nat.cast_div_le
    have hM2 : 2 ≤ M := by decide
    have hMkm : km ≤ M := by dsimp [M]; omega
    have hcomb :
        ((rateUp * X0_lo * poly1 * (M - km) : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) +
        ((rateUp * X0_lo * poly1 * 2 : ℕ) : ℝ) / ((den1 : ℕ) : ℝ) * (u : ℝ) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) * (X0_lo : ℝ) *
          (1 - 2 / (M : ℝ)) * (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
      dsimp [rateUp, poly1, den1, T, t]
      push_cast [Nat.cast_sub hM2, Nat.cast_sub hMkm]
      field_simp [hMpos.ne', hLend_pos.ne']
      ring
    have hexp_m2 : 1 - 2 / (M : ℝ) ≤ Real.exp (-(2 : ℝ) / (M : ℝ)) := by
      have h := Real.add_one_le_exp (-(2 : ℝ) / (M : ℝ))
      have heq : -(2 : ℝ) / (M : ℝ) + 1 = 1 - 2 / (M : ℝ) := by ring
      linarith
    have hexp_mid : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := exp_ge_midpoint hT0
    have hprod_ge : (X0_lo : ℝ) * (1 - 2 / (M : ℝ)) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) ≤
        E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t := by
      have h1m2 : 0 ≤ 1 - 2 / (M : ℝ) := by norm_num [M]
      have hmid_nn : 0 ≤ (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
        have : 0 ≤ 1 - T / 2 + t := by linarith
        positivity
      have ha : (X0_lo : ℝ) * (1 - 2 / (M : ℝ)) ≤ E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) :=
        mul_le_mul hX_lo hexp_m2 h1m2 (Real.exp_pos _).le
      exact mul_le_mul ha hexp_mid hmid_nn (by positivity)
    have hcoeff : (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) ≤ ((840 * M * 2 : ℕ) : ℝ) := by
      push_cast; nlinarith only [hMpos, hrate_le2]
    rw [hexp_prev] at hprev_ge
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have h2u := mul_le_mul_of_nonneg_right h2 hu_nn
    have hlin := mul_le_mul_of_nonneg_left hprod_ge
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) by positivity)
    have hprev_mul := mul_le_mul_of_nonneg_left hprev_ge
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) by positivity)
    have hprev_rate : (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) * (x_prev : ℝ) ≤
        (840 * M : ℝ) * ((x_prev : ℝ) + (x_prev : ℝ) / ((8400 : ℝ) * Real.log (x_prev : ℝ))) := by
      have hx_eq : (x_prev : ℝ) + (x_prev : ℝ) / ((8400 : ℝ) * Real.log (x_prev : ℝ)) =
          (1 + 1 / ((8400 : ℝ) * Real.log (x_prev : ℝ))) * (x_prev : ℝ) := by ring
      rw [hx_eq]
      have hm := mul_le_mul_of_nonneg_right hrate_le (by positivity : (0 : ℝ) ≤ (x_prev : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (840 * M : ℝ))
      linarith
    have hassoc : (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) * (X0_lo : ℝ) *
        (1 - 2 / (M : ℝ)) * (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) *
          ((X0_lo : ℝ) * (1 - 2 / (M : ℝ)) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t))) := by ring
    have hmul_sub : (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) *
        (E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t - 1) =
        (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) *
          (E0 * Real.exp (-(2 : ℝ) / (M : ℝ)) * Real.exp t) -
        (840 * M : ℝ) * (1 + (M : ℝ) / (4200 * (L_end_num : ℝ))) := by ring
    linarith [h1, h2u, hcomb, hassoc, hlin, hprev_mul, hmul_sub, hprev_rate, hcoeff]
  have hterm2 :
      let sHi := Nat.sqrt Xend_hi + 1;
      let cHi := icbrtHi Xend_hi;
      -((cdiv (840 * M * 398295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_end_num : ℕ) : ℝ) ≤
      (840 * M : ℝ) * ((988 / 1000 : ℝ) * Real.sqrt (x_cur : ℝ)) -
      (840 * M : ℝ) * (Real.log 4 * Real.sqrt (x_prev : ℝ) +
        2 * (x_prev : ℝ) ^ (1 / 3 : ℝ) * Real.log (x_prev : ℝ) + 3 * Real.log (x_prev : ℝ)) := by
    dsimp only
    let sHi := Nat.sqrt Xend_hi + 1
    let cHi := icbrtHi Xend_hi
    have hs_cur : Real.sqrt (x_cur : ℝ) ≤ (sHi : ℝ) := sqrt_le_succ_sqrt hcur_end
    have hs_prev_le : Real.sqrt (x_prev : ℝ) ≤ Real.sqrt (x_cur : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hprev_le_cur)
    have hc_le := cbrt_le_icbrtHi hprev_end
    have hlog4 := log_four_le_rat
    have hlog4_ge : (988 / 1000 : ℝ) ≤ Real.log 4 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_gt_d9]
    have h1 : Real.log 4 * Real.sqrt (x_prev : ℝ) - (988 / 1000 : ℝ) * Real.sqrt (x_cur : ℝ) ≤
        (398295 / 1000000 : ℝ) * (sHi : ℝ) := by
      have h1a : Real.log 4 * Real.sqrt (x_prev : ℝ) ≤ Real.log 4 * Real.sqrt (x_cur : ℝ) :=
        mul_le_mul_of_nonneg_left hs_prev_le (Real.log_nonneg (by norm_num))
      have h1b : (Real.log 4 - (988 / 1000 : ℝ)) * Real.sqrt (x_cur : ℝ) ≤
          (398295 / 1000000 : ℝ) * (sHi : ℝ) :=
        mul_le_mul (by linarith) hs_cur (Real.sqrt_nonneg _) (by positivity)
      linarith
    have h2 : (2 * (x_prev : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_prev : ℝ) ≤
        ((2 * (cHi : ℝ) + 3)) * ((L_end_num : ℝ) / (2 * (M : ℝ))) :=
      mul_le_mul (by linarith) hlog_prev_le hlog_prev_pos.le (by positivity)
    have h3 : (840 * M : ℝ) * ((398295 / 1000000 : ℝ) * (sHi : ℝ) +
        (2 * (cHi : ℝ) + 3) * ((L_end_num : ℝ) / (2 * (M : ℝ)))) =
        ((840 * M * 398295 * sHi : ℕ) : ℝ) / (1000000 : ℝ) +
          ((420 * (2 * cHi + 3) * L_end_num : ℕ) : ℝ) := by
      push_cast; field_simp [hMpos.ne']; ring
    have hcdiv := M847f.TileBound.le_cdiv_real (a := 840 * M * 398295 * sHi) (b := 1000000) (by decide)
    have h12 : Real.log 4 * Real.sqrt (x_prev : ℝ) - (988 / 1000 : ℝ) * Real.sqrt (x_cur : ℝ) +
        (2 * (x_prev : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_prev : ℝ) ≤
        (398295 / 1000000 : ℝ) * (sHi : ℝ) +
        ((2 * (cHi : ℝ) + 3)) * ((L_end_num : ℝ) / (2 * (M : ℝ))) := by linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 840 * M)
    rw [Nat.cast_add]; linarith [hmul, h3, hcdiv]
  have hterm3 :
      let L0_num := 2 * j0 + 1 - 2 * M;
      let den3_c := 11573306655157 * Q56 * 2;
      let num3_s := L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2);
      let den3_s := 11573306655157 * Q56 * M ^ 3;
      -((cdiv (840 * 1605264998400 * H_hi * X0_hi * L0_num) den3_c : ℕ) : ℝ) +
        (-((cdiv (840 * 1605264998400 * H_hi * X0_hi * num3_s) den3_s : ℕ) : ℝ)) * (u : ℝ) ≤
      (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) := by
    dsimp only
    let L0_num := 2 * j0 + 1 - 2 * M
    have hL0_eq : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) - 1 = (L0_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [L0_num]; rw [Nat.cast_sub hj0]; push_cast; field_simp [hMpos.ne']
    have hlog1 : Real.log (x_cur : ℝ) - 1 ≤ (L0_num : ℝ) / (2 * (M : ℝ)) + t := by linarith
    have hexpt_sec : Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := exp_le_secant ht0 htT hT_small
    have hexpT_ub : Real.exp t ≤ 1 + T + T ^ 2 :=
      (Real.exp_le_exp.mpr htT).trans (exp_le_quad hT0 hT_small)
    have hprod_cur : (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) ≤
        (X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t) := by
      rw [hexp_cur] at hcur_le
      have hxub : (x_cur : ℝ) ≤ (X0_hi : ℝ) * Real.exp t :=
        hcur_le.trans (mul_le_mul_of_nonneg_right hX_hi (Real.exp_pos _).le)
      have hxnn : (0 : ℝ) ≤ (x_cur : ℝ) := by positivity
      have h1 : (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) ≤
          (x_cur : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) :=
        mul_le_mul_of_nonneg_left hlog1 hxnn
      have h2 : (x_cur : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) ≤
          (X0_hi : ℝ) * Real.exp t * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) :=
        mul_le_mul_of_nonneg_right hxub (by positivity)
      have h3 : Real.exp t * ((L0_num : ℝ) / (2 * (M : ℝ)) + t) ≤
          (1 + (1 + T / 2 + T ^ 2 / 4) * t) * ((L0_num : ℝ) / (2 * (M : ℝ))) + (1 + T + T ^ 2) * t := by
        have ha := mul_le_mul_of_nonneg_right hexpt_sec (show (0 : ℝ) ≤ (L0_num : ℝ) / (2 * (M : ℝ)) by positivity)
        have hb := mul_le_mul_of_nonneg_right hexpT_ub ht0
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (X0_hi : ℝ) by positivity)
      linarith
    have hH_mul : (840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r ≤
        (840 * M : ℝ) * alpha47 * ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) *
          ((H_hi : ℝ) / (Q56 : ℝ)) := by
      have ha_pos : (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 := by unfold alpha47; positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_cur ha_pos) hH_nn
      have h2 := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 *
        ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) by positivity)
      linarith
    have hc3c := M847f.TileBound.le_cdiv_real (a := 840 * 1605264998400 * H_hi * X0_hi * L0_num)
      (b := 11573306655157 * Q56 * 2) (by decide)
    have hc3s := M847f.TileBound.le_cdiv_real
      (a := 840 * 1605264998400 * H_hi * X0_hi *
        (L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)))
      (b := 11573306655157 * Q56 * M ^ 3) (by decide)
    have hrat_eq :
        (840 * M : ℝ) * alpha47 * ((X0_hi : ℝ) * ((L0_num : ℝ) / (2 * (M : ℝ)) +
          (((L0_num : ℝ) / (2 * (M : ℝ))) * (1 + T / 2 + T ^ 2 / 4) + (1 + T + T ^ 2)) * t)) *
          ((H_hi : ℝ) / (Q56 : ℝ)) =
        ((840 * 1605264998400 * H_hi * X0_hi * L0_num : ℕ) : ℝ) / ((11573306655157 * Q56 * 2 : ℕ) : ℝ) +
        ((840 * 1605264998400 * H_hi * X0_hi *
          (L0_num * (M ^ 2 + M * km + km ^ 2) + 2 * M * (M ^ 2 + 2 * M * km + 4 * km ^ 2)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * M ^ 3 : ℕ) : ℝ) * (u : ℝ) := by
      unfold alpha47; dsimp [T, t]; push_cast
      field_simp [hMpos.ne', hQ56pos.ne']; ring
    have hc3s_u := mul_le_mul_of_nonneg_right hc3s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    have hrhs : (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) =
        -((840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) := by ring
    linarith [hH_mul, hrat_eq, hc3c, hc3s_u, hrhs]
  have hterm4 :
      (((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) / (11573306655157 : ℤ) : ℤ) : ℝ) +
      (((((840 * M * wcB : ℕ) : ℤ) * L_lo) / (Q56 : ℤ) : ℤ) : ℝ) ≤
      (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r + (wcB : ℝ) * L_r) := by
    have h4a := int_ediv_le_real (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) (b := 11573306655157) (by decide)
    have h4b := int_ediv_le_real (((840 * M * wcB : ℕ) : ℤ) * L_lo) (b := Q56) (by decide)
    have heq4a : ((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int : ℤ) : ℝ) / (11573306655157 : ℝ) =
        (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r) := by
      rw [hM]; unfold alpha47; push_cast; ring
    have heq4b : ((((840 * M * wcB : ℕ) : ℤ) * L_lo : ℤ) : ℝ) / (Q56 : ℝ) ≤
        (840 * M : ℝ) * ((wcB : ℝ) * L_r) := by
      have h1 : ((((840 * M * wcB : ℕ) : ℤ) * L_lo : ℤ) : ℝ) / (Q56 : ℝ) =
          (840 * M : ℝ) * (wcB : ℝ) * ((L_lo : ℝ) / (Q56 : ℝ)) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (840 * M : ℝ) * (wcB : ℝ) by positivity)
      linarith
    linarith [h4a, h4b, heq4a, heq4b]
  have hterm5 :
      (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) -
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℝ) ≤
      (840 * M : ℝ) * (-err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r) -
        15 * Real.log (x_cur : ℝ)) := by
    have h5neg : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
        (840 * M : ℝ) * err47 * (Real.log (B : ℝ) * A_r + AL_r) := by
      have hd : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
          ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h1 : ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
          (840 * M : ℝ) * err47 * (((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ)) := by
        unfold err47; push_cast; field_simp [hQ56pos.ne']
      have h2 : ((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ) ≤
          Real.log (B : ℝ) * A_r + AL_r := by
        rw [hA]
        have := mul_le_mul_of_nonneg_right hlogB (show (0 : ℝ) ≤ (A_int : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    have h5pos : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r) + 15 * Real.log (x_cur : ℝ)) ≤
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 + 420 * 15 * L_end_num : ℕ) : ℝ) := by
      have hc := M847f.TileBound.le_cdiv_real (a := 840 * 34816 * L_end_num * A_int) (b := 25) (by decide)
      have h1 : (840 * M : ℝ) * err47 * (2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ)) =
          ((840 * 34816 * L_end_num * A_int : ℕ) : ℝ) / (25 : ℝ) := by
        unfold err47; push_cast; field_simp [hMpos.ne']; ring
      have h2 : (840 * M : ℝ) * (15 * ((L_end_num : ℝ) / (2 * (M : ℝ)))) =
          ((420 * 15 * L_end_num : ℕ) : ℝ) := by
        push_cast; field_simp [hMpos.ne']; ring
      have h3 : 2 * Real.log (x_cur : ℝ) * A_r ≤ 2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ) := by
        rw [hA]; exact mul_le_mul_of_nonneg_right (by linarith [hlog_end]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_end (by norm_num : (0 : ℝ) ≤ 15))
        (show (0 : ℝ) ≤ (840 * M : ℝ) by positivity)
      simp only [Nat.cast_ofNat] at hc
      rw [Nat.cast_add]
      have hlhs : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r) + 15 * Real.log (x_cur : ℝ)) =
          (840 * M : ℝ) * err47 * (2 * Real.log (x_cur : ℝ) * A_r) +
            (840 * M : ℝ) * (15 * Real.log (x_cur : ℝ)) := by ring
      linarith [hc, h1, h2, h4, h5, hlhs]
    linarith [h5neg, h5pos]
  dsimp only [tileAffineBoundsUpTheta]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  dsimp only [km, L_end_num] at hterm1 hterm2 hterm3 hterm4 hterm5
  unfold thetaBudget
  linarith [hterm1, hterm2, hterm3, hterm4, hterm5]

def tileAffineBoundsLoTheta (j0 K X0_lo X0_hi Xnext_end_hi H_lo : ℕ) (M_int L_hi : ℤ)
    (A_int AL_lo wcB logBLo56 : ℕ) : ℤ × ℤ :=
  let km := K - 1
  let L_next_num := 2 * j0 + 5 + 4 * km
  let rateLo := 4200 * L_next_num - M
  let poly1 := M ^ 2 + 2 * M + 4
  let c1_const : ℤ := ((cdiv (rateLo * X0_hi * poly1) (5 * L_next_num * M) : ℕ) : ℤ)
  let c1_slope : ℤ := ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (5 * L_next_num * M ^ 4) : ℕ) : ℤ)
  let sHi := Nat.sqrt Xnext_end_hi + 1
  let cHi := icbrtHi Xnext_end_hi
  let eLo : ℤ := ((cdiv (840 * M * 2409295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_next_num : ℕ) : ℤ)
  let L0_lo_num := 4 * j0 + 1 - 4 * M
  let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
  let c3_const : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℤ) +
    ((840 * M * 40 : ℕ) : ℤ)
  let c3_slope : ℤ :=
    -(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℤ)
  let c4_const : ℤ :=
    (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) +
    (((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ)
  let L_end_num := 2 * j0 + 1 + 4 * km
  let c5_pos : ℤ := ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℤ)
  let c5_neg : ℤ := (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℤ)
  let c5_const : ℤ := c5_pos - c5_neg
  (c1_const + eLo + c3_const + c4_const + c5_const, c1_slope + c3_slope)

set_option maxHeartbeats 800000 in
theorem tileAffineBoundsLoTheta_spec
    {j0 K X0_lo X0_hi Xnext_end_hi H_lo : ℕ} {M_int L_hi : ℤ} {A_int AL_lo wcB logBLo56 : ℕ}
    {H_r M_r L_r A_r AL_r : ℝ}
    (hj0_lo : 4 * M ≤ 4 * j0 + 1) (hj0_hi : j0 ≤ jMax)
    (hK1 : 1 ≤ K) (hKmax : K ≤ 1024)
    (hX_lo : (X0_lo : ℝ) ≤ Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)))
    (hX_hi : Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ)) ≤ (X0_hi : ℝ))
    (hH_lo : (H_lo : ℝ) / (Q56 : ℝ) ≤ H_r)
    (hH_ub : (H_lo : ℝ) / (Q56 : ℝ) ≤ 2)
    (hM : M_r = (M_int : ℝ))
    (hL : L_r ≤ (L_hi : ℝ) / (Q56 : ℝ))
    (hA : A_r = (A_int : ℝ))
    (hAL : (AL_lo : ℝ) / (Q56 : ℝ) ≤ AL_r)
    (hlogB : (logBLo56 : ℝ) / (Q56 : ℝ) ≤ Real.log (B : ℝ))
    (u : ℕ) (hu : u < K)
    {x_cur x_next : ℕ}
    (hcur_ge : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) - 1 ≤ (x_cur : ℝ))
    (hcur_le : (x_cur : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)))
    (hcur_pos : 0 < x_cur)
    (hlog_cur_ge : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) ≤ Real.log (x_cur : ℝ))
    (hnext_gt1 : 1 < x_next)
    (hnext_end : x_next ≤ Xnext_end_hi)
    (hnext_le : (x_next : ℝ) ≤ Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ))) :
    let ab := tileAffineBoundsLoTheta j0 K X0_lo X0_hi Xnext_end_hi H_lo M_int L_hi A_int AL_lo wcB logBLo56
    (840 * M : ℝ) * (
      ((x_next : ℝ) - (thetaBudget (x_next : ℝ) - (1023 / 1000 : ℝ) * Real.sqrt (x_next : ℝ)))
      - alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r
      - alpha47 * (B : ℝ) * M_r
      + (wcB : ℝ) * L_r
      + err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
    (ab.1 : ℝ) + (ab.2 : ℝ) * (u : ℝ) := by
  let km := K - 1
  let E0 := Real.exp (((j0 : ℝ) + 1 / 2) / (M : ℝ))
  let t : ℝ := (2 * (u : ℝ)) / (M : ℝ)
  let T : ℝ := (2 * (km : ℝ)) / (M : ℝ)
  let L_next_num : ℕ := 2 * j0 + 5 + 4 * km
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hQ56pos : (0 : ℝ) < (Q56 : ℝ) := by norm_num [Q56]
  have hkm_lt : km < 1024 := by dsimp [km]; omega
  have hu_le : u ≤ km := by dsimp [km]; omega
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    dsimp [t, T]
    apply div_le_div_of_nonneg_right _ hMpos.le
    have : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
    linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hT_small : T ≤ 1 / 100 := by
    dsimp [T]
    have hkmR : (km : ℝ) ≤ 1024 := by exact_mod_cast (show km ≤ 1024 by omega)
    have hMval : (M : ℝ) = 11599872 := by norm_num [M]
    rw [hMval]; linarith
  have hLnext_pos : (0 : ℝ) < (L_next_num : ℝ) := by dsimp [L_next_num]; positivity
  have hM_le_4200L : M ≤ 4200 * L_next_num := by dsimp [L_next_num]; omega
  have hexp_cur : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ)) = E0 * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hexp_next : Real.exp (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) =
      E0 * Real.exp ((2 : ℝ) / (M : ℝ)) * Real.exp t := by
    dsimp [E0, t]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hlog_next_pos : 0 < Real.log (x_next : ℝ) := Real.log_pos (by exact_mod_cast hnext_gt1)
  have hlog_next_le : Real.log (x_next : ℝ) ≤ (L_next_num : ℝ) / (2 * (M : ℝ)) := by
    have hxpos : (0 : ℝ) < x_next := by exact_mod_cast (lt_trans Nat.zero_lt_one hnext_gt1)
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hnext_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ) ≤
        (L_next_num : ℝ) / (2 * (M : ℝ)) := by
      dsimp [L_next_num]
      have hu' : (u : ℝ) ≤ (km : ℝ) := by exact_mod_cast hu_le
      rw [le_div_iff₀ (by positivity)]
      have hL : (((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) + (2 : ℝ) / (M : ℝ)) * (2 * (M : ℝ)) =
          2 * (j0 : ℝ) + 4 * (u : ℝ) + 5 := by push_cast; field_simp [hMpos.ne']; ring
      rw [hL]; push_cast; linarith only [hu']
    linarith
  have hrate_lo : 1 - 1 / ((8400 : ℝ) * Real.log (x_next : ℝ)) ≤
      1 - (M : ℝ) / (4200 * (L_next_num : ℝ)) := by
    have hinv : (M : ℝ) / (4200 * (L_next_num : ℝ)) ≤ 1 / ((8400 : ℝ) * Real.log (x_next : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hlog_next_le (by norm_num : (0 : ℝ) ≤ 8400 * (M : ℝ))
      have h2 : 8400 * (M : ℝ) * ((L_next_num : ℝ) / (2 * (M : ℝ))) = 4200 * (L_next_num : ℝ) := by
        field_simp [hMpos.ne']; ring
      linarith
    linarith
  have hterm1 :
      let rateLo := 4200 * L_next_num - M
      let poly1 := M ^ 2 + 2 * M + 4
      (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ))) ≤
      ((cdiv (rateLo * X0_hi * poly1) (5 * L_next_num * M) : ℕ) : ℝ) +
      ((cdiv (rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2) (5 * L_next_num * M ^ 4) : ℕ) : ℝ) * (u : ℝ) := by
    dsimp only
    let rateLo := 4200 * L_next_num - M
    let poly1 := M ^ 2 + 2 * M + 4
    have hexp2 : Real.exp ((2 : ℝ) / (M : ℝ)) ≤ 1 + 2 / (M : ℝ) + 4 / (M : ℝ) ^ 2 := by
      have h := exp_le_quad (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ)) (by norm_num [M])
      have hsq : ((2 : ℝ) / (M : ℝ)) ^ 2 = 4 / (M : ℝ) ^ 2 := by ring
      linarith
    have hexp2_eq : 1 + 2 / (M : ℝ) + 4 / (M : ℝ) ^ 2 = (poly1 : ℝ) / (M : ℝ) ^ 2 := by
      dsimp [poly1]; push_cast; field_simp [hMpos.ne']
    have hexpt_sec : Real.exp t ≤ 1 + (1 + T / 2 + T ^ 2 / 4) * t := exp_le_secant ht0 htT hT_small
    rw [hexp_next] at hnext_le
    have hxn_ub : (x_next : ℝ) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t) := by
      have h1 : E0 * Real.exp ((2 : ℝ) / (M : ℝ)) ≤ (X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) := by
        rw [← hexp2_eq]
        exact mul_le_mul hX_hi hexp2 (Real.exp_pos _).le (by positivity)
      have h2 := mul_le_mul h1 hexpt_sec (Real.exp_pos _).le (by positivity)
      exact hnext_le.trans h2
    have hrate_nn : (0 : ℝ) ≤ 1 - (M : ℝ) / (4200 * (L_next_num : ℝ)) := by
      have h1 : (M : ℝ) ≤ 4200 * (L_next_num : ℝ) := by exact_mod_cast hM_le_4200L
      have h2 : (M : ℝ) / (4200 * (L_next_num : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have hstep1 : (840 * M : ℝ) * ((x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ))) ≤
        (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) * (x_next : ℝ) := by
      have hx_eq : (x_next : ℝ) - (x_next : ℝ) / ((8400 : ℝ) * Real.log (x_next : ℝ)) =
          (1 - 1 / ((8400 : ℝ) * Real.log (x_next : ℝ))) * (x_next : ℝ) := by ring
      rw [hx_eq]
      have hm := mul_le_mul_of_nonneg_right hrate_lo (by positivity : (0 : ℝ) ≤ (x_next : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (840 * M : ℝ))
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hxn_ub
      (show (0 : ℝ) ≤ (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) by positivity)
    have hrat_eq :
        (840 * M : ℝ) * (1 - (M : ℝ) / (4200 * (L_next_num : ℝ))) *
          ((X0_hi : ℝ) * ((poly1 : ℝ) / (M : ℝ) ^ 2) * (1 + (1 + T / 2 + T ^ 2 / 4) * t)) =
        ((rateLo * X0_hi * poly1 : ℕ) : ℝ) / ((5 * L_next_num * M : ℕ) : ℝ) +
        ((rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2 : ℕ) : ℝ) / ((5 * L_next_num * M ^ 4 : ℕ) : ℝ) * (u : ℝ) := by
      dsimp [rateLo, poly1, T, t]
      push_cast [Nat.cast_sub hM_le_4200L]
      field_simp [hMpos.ne', hLnext_pos.ne']; ring
    have hc1c := M847f.TileBound.le_cdiv_real (a := rateLo * X0_hi * poly1) (b := 5 * L_next_num * M)
      (by dsimp [L_next_num, M]; positivity)
    have hc1s := M847f.TileBound.le_cdiv_real (a := rateLo * X0_hi * poly1 * (M ^ 2 + M * km + km ^ 2) * 2)
      (b := 5 * L_next_num * M ^ 4) (by dsimp [L_next_num, M]; positivity)
    have hc1s_u := mul_le_mul_of_nonneg_right hc1s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hstep1, hstep2, hrat_eq, hc1c, hc1s_u]
  have hterm2 :
      let sHi := Nat.sqrt Xnext_end_hi + 1
      let cHi := icbrtHi Xnext_end_hi
      (840 * M : ℝ) * ((Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) +
        2 * (x_next : ℝ) ^ (1 / 3 : ℝ) * Real.log (x_next : ℝ) + 3 * Real.log (x_next : ℝ)) ≤
      ((cdiv (840 * M * 2409295 * sHi) 1000000 + 420 * (2 * cHi + 3) * L_next_num : ℕ) : ℝ) := by
    dsimp only
    let sHi := Nat.sqrt Xnext_end_hi + 1
    let cHi := icbrtHi Xnext_end_hi
    have hs_le := sqrt_le_succ_sqrt hnext_end
    have hc_le := cbrt_le_icbrtHi hnext_end
    have hlog4 := log_four_le_rat
    have h1 : (Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) ≤ (2409295 / 1000000 : ℝ) * (sHi : ℝ) :=
      mul_le_mul (by linarith) hs_le (Real.sqrt_nonneg _) (by positivity)
    have h2 : (2 * (x_next : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_next : ℝ) ≤
        ((2 * (cHi : ℝ) + 3)) * ((L_next_num : ℝ) / (2 * (M : ℝ))) :=
      mul_le_mul (by linarith) hlog_next_le hlog_next_pos.le (by positivity)
    have h3 : (840 * M : ℝ) * ((2409295 / 1000000 : ℝ) * (sHi : ℝ) +
        (2 * (cHi : ℝ) + 3) * ((L_next_num : ℝ) / (2 * (M : ℝ)))) =
        ((840 * M * 2409295 * sHi : ℕ) : ℝ) / (1000000 : ℝ) +
          ((420 * (2 * cHi + 3) * L_next_num : ℕ) : ℝ) := by
      push_cast; field_simp [hMpos.ne']; ring
    have hcdiv := M847f.TileBound.le_cdiv_real (a := 840 * M * 2409295 * sHi) (b := 1000000) (by decide)
    have h12 : (Real.log 4 + (1023 / 1000 : ℝ)) * Real.sqrt (x_next : ℝ) +
        (2 * (x_next : ℝ) ^ (1 / 3 : ℝ) + 3) * Real.log (x_next : ℝ) ≤
        (2409295 / 1000000 : ℝ) * (sHi : ℝ) +
        ((2 * (cHi : ℝ) + 3)) * ((L_next_num : ℝ) / (2 * (M : ℝ))) := by linarith [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 840 * M)
    rw [Nat.cast_add]; linarith [hmul, h3, hcdiv]
  have hterm3 :
      let L0_lo_num := 4 * j0 + 1 - 4 * M
      let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
      (840 * M : ℝ) * (-alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r) ≤
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) / (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) +
        ((840 * M * 40 : ℕ) : ℝ)) +
      (-(((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) / (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ)) * (u : ℝ) := by
    dsimp only
    let L0_lo_num := 4 * j0 + 1 - 4 * M
    let midPoly := 2 * M ^ 2 + 2 * M * km + km ^ 2
    have hMkm : km ≤ M := by dsimp [M]; omega
    have hL0_eq : ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) - 1 = (L0_lo_num : ℝ) / (4 * (M : ℝ)) := by
      dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast; field_simp [hMpos.ne']
    have hlog1_ge : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ Real.log (x_cur : ℝ) - 1 := by
      have h1 : (((j0 + 2 * u : ℕ) : ℝ) + 1 / 4) / (M : ℝ) = ((4 * j0 + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) + t := by
        dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur_ge, h1, hL0_eq]
    have hlog1_nn : 0 ≤ (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t := by positivity
    have hlog_cur_ub : (L0_lo_num : ℝ) / (4 * (M : ℝ)) + t ≤ 40 := by
      have h1 : (L0_lo_num : ℝ) ≤ 4 * (jMax : ℝ) + 1 := by
        dsimp [L0_lo_num]; rw [Nat.cast_sub hj0_lo]; push_cast
        have : (j0 : ℝ) ≤ (jMax : ℝ) := by exact_mod_cast hj0_hi
        linarith
      have h2 : (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) ≤ 33 := by norm_num [jMax, M]
      have h3 : (L0_lo_num : ℝ) / (4 * (M : ℝ)) ≤ (4 * (jMax : ℝ) + 1) / (4 * (M : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      linarith [htT, hT_small]
    have hexp_mid : (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) ≤ Real.exp t := exp_ge_midpoint hT0
    have hmid_nn : 0 ≤ (1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t) := by
      have : 0 ≤ 1 - T / 2 + t := by linarith
      positivity
    rw [hexp_cur] at hcur_ge
    have hx_ge : (X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1 ≤ (x_cur : ℝ) := by
      have h1 := mul_le_mul hX_lo hexp_mid hmid_nn (Real.exp_pos _).le
      linarith
    have hH_nn : 0 ≤ (H_lo : ℝ) / (Q56 : ℝ) := by positivity
    have hHr_nn : 0 ≤ H_r := hH_nn.trans hH_lo
    have hprod_ge : ((X0_lo : ℝ) * ((1 + T / 2 + T ^ 2 / 8) * (1 - T / 2 + t)) - 1) *
        ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) ≤ (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hx_ge hlog1_nn
      have h2 := mul_le_mul_of_nonneg_left hlog1_ge (show (0 : ℝ) ≤ (x_cur : ℝ) by positivity)
      linarith
    have hdrop_t2 : ((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t ≤
        (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) := by
      have hEq : (1 - T / 2 + t) * ((L0_lo_num : ℝ) / (4 * (M : ℝ)) + t) -
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) = t ^ 2 := by ring
      linarith only [hEq, sq_nonneg t]
    have hlin_ge : (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
        (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t) - 40 ≤
        (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hdrop_t2
        (show (0 : ℝ) ≤ (X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) by positivity)
      linarith [hprod_ge, hlog_cur_ub]
    have hA_mul : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
        ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
          (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) -
        ((840 * M * 40 : ℕ) : ℝ) ≤
        (840 * M : ℝ) * alpha47 * (x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1) * H_r := by
      have ha_nn : (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 := by unfold alpha47; positivity
      have ha_le1 : alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) ≤ 1 := by
        have ha1 : alpha47 ≤ 1 / 2 := by unfold alpha47; norm_num
        nlinarith only [ha1, hH_ub, hH_nn]
      have h40 : (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) * 40 ≤ ((840 * M * 40 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hMpos, ha_le1]
      have hstep1 := mul_le_mul_of_nonneg_left hlin_ge
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) by positivity)
      have hstep2 := mul_le_mul_of_nonneg_left hH_lo
        (show (0 : ℝ) ≤ (840 * M : ℝ) * alpha47 * ((x_cur : ℝ) * (Real.log (x_cur : ℝ) - 1)) by
          have : 0 ≤ Real.log (x_cur : ℝ) - 1 := hlog1_nn.trans hlog1_ge
          positivity)
      linarith
    have hrat_eq :
        (840 * M : ℝ) * alpha47 * ((H_lo : ℝ) / (Q56 : ℝ)) *
          ((X0_lo : ℝ) * (1 + T / 2 + T ^ 2 / 8) *
            (((L0_lo_num : ℝ) / (4 * (M : ℝ))) * (1 - T / 2) +
              (((L0_lo_num : ℝ) / (4 * (M : ℝ))) + (1 - T / 2)) * t)) =
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) +
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) * (u : ℝ) := by
      unfold alpha47; dsimp [midPoly, T, t]
      push_cast [Nat.cast_sub hMkm]
      field_simp [hMpos.ne', hQ56pos.ne']; ring
    have hd3c : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num) /
        (11573306655157 * Q56 * 8 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (M - km) * L0_lo_num : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 8 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s : (((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km))) /
        (11573306655157 * Q56 * 4 * M ^ 3) : ℕ) : ℝ) ≤
        ((840 * 1605264998400 * H_lo * X0_lo * midPoly * (L0_lo_num + 4 * (M - km)) : ℕ) : ℝ) /
          ((11573306655157 * Q56 * 4 * M ^ 3 : ℕ) : ℝ) := Nat.cast_div_le
    have hd3s_u := mul_le_mul_of_nonneg_right hd3s (show (0 : ℝ) ≤ (u : ℝ) by positivity)
    linarith [hA_mul, hrat_eq, hd3c, hd3s_u]
  have hterm4 :
      (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r + (wcB : ℝ) * L_r) ≤
      ((((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int + 11573306655156) / (11573306655157 : ℤ) : ℤ) : ℝ)) +
      (((((840 * M * wcB : ℕ) : ℤ) * L_hi + ((Q56 - 1 : ℕ) : ℤ)) / (Q56 : ℤ) : ℤ) : ℝ) := by
    have h4a := real_le_int_cdiv (-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int) (b := 11573306655157) (by decide)
    have h4b := real_le_int_cdiv (((840 * M * wcB : ℕ) : ℤ) * L_hi) (b := Q56) (by decide)
    have heq4a : ((-((840 * M * 1605264998400 * B : ℕ) : ℤ) * M_int : ℤ) : ℝ) / (11573306655157 : ℝ) =
        (840 * M : ℝ) * (-alpha47 * (B : ℝ) * M_r) := by
      rw [hM]; unfold alpha47; push_cast; ring
    have heq4b : (840 * M : ℝ) * ((wcB : ℝ) * L_r) ≤
        ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) := by
      have h1 : ((((840 * M * wcB : ℕ) : ℤ) * L_hi : ℤ) : ℝ) / (Q56 : ℝ) =
          (840 * M : ℝ) * (wcB : ℝ) * ((L_hi : ℝ) / (Q56 : ℝ)) := by push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (840 * M : ℝ) * (wcB : ℝ) by positivity)
      linarith
    linarith [h4a, h4b, heq4a, heq4b]
  have hlog_cur : Real.log (x_cur : ℝ) ≤ ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
    have hxpos : (0 : ℝ) < x_cur := by exact_mod_cast hcur_pos
    have h1 := (Real.log_le_iff_le_exp hxpos).mpr hcur_le
    have h2 : ((j0 + 2 * u : ℕ) : ℝ) / (M : ℝ) + (1 / 2 : ℝ) / (M : ℝ) =
        ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + t := by
      dsimp [t]; push_cast; field_simp [hMpos.ne']; ring
    linarith
  have hterm5 :
      let L_end_num := 2 * j0 + 1 + 4 * km
      (840 * M : ℝ) * (err47 * ((2 * Real.log (x_cur : ℝ) - Real.log (B : ℝ)) * A_r - AL_r)) ≤
      ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) -
        (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) := by
    dsimp only
    let L_end_num := 2 * j0 + 1 + 4 * km
    have hlog_end : Real.log (x_cur : ℝ) ≤ (L_end_num : ℝ) / (2 * (M : ℝ)) := by
      have : ((2 * j0 + 1 : ℕ) : ℝ) / (2 * (M : ℝ)) + T = (L_end_num : ℝ) / (2 * (M : ℝ)) := by
        dsimp [T, L_end_num]; push_cast; field_simp [hMpos.ne']; ring
      linarith [hlog_cur, htT]
    have h5neg : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
        (840 * M : ℝ) * err47 * (Real.log (B : ℝ) * A_r + AL_r) := by
      have hd : (((840 * M * 34816 * (logBLo56 * A_int + AL_lo)) / (25 * Q56) : ℕ) : ℝ) ≤
          ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h1 : ((840 * M * 34816 * (logBLo56 * A_int + AL_lo) : ℕ) : ℝ) / ((25 * Q56 : ℕ) : ℝ) =
          (840 * M : ℝ) * err47 * (((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ)) := by
        unfold err47; push_cast; field_simp [hQ56pos.ne']
      have h2 : ((logBLo56 : ℝ) / (Q56 : ℝ)) * (A_int : ℝ) + (AL_lo : ℝ) / (Q56 : ℝ) ≤
          Real.log (B : ℝ) * A_r + AL_r := by
        rw [hA]
        have := mul_le_mul_of_nonneg_right hlogB (show (0 : ℝ) ≤ (A_int : ℝ) by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    have h5pos : (840 * M : ℝ) * (err47 * (2 * Real.log (x_cur : ℝ) * A_r)) ≤
        ((cdiv (840 * 34816 * L_end_num * A_int) 25 : ℕ) : ℝ) := by
      have hc := M847f.TileBound.le_cdiv_real (a := 840 * 34816 * L_end_num * A_int) (b := 25) (by decide)
      have h1 : (840 * M : ℝ) * err47 * (2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ)) =
          ((840 * 34816 * L_end_num * A_int : ℕ) : ℝ) / (25 : ℝ) := by
        unfold err47; push_cast; field_simp [hMpos.ne']; ring
      have h3 : 2 * Real.log (x_cur : ℝ) * A_r ≤ 2 * ((L_end_num : ℝ) / (2 * (M : ℝ))) * (A_int : ℝ) := by
        rw [hA]; exact mul_le_mul_of_nonneg_right (by linarith [hlog_end]) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (840 * M : ℝ) * err47 by unfold err47; positivity)
      linarith
    linarith [h5neg, h5pos]
  dsimp only [tileAffineBoundsLoTheta]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
  dsimp only [km, L_next_num] at hterm1 hterm2 hterm3 hterm4 hterm5
  unfold thetaBudget
  linarith [hterm1, hterm2, hterm3, hterm4, hterm5]

end M69c.ThetaCommon
end
