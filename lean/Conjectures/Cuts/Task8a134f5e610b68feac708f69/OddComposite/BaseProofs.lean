import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BP09

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BaseProofs at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
namespace Stream
noncomputable section
open Finset PackedWord HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
theorem verifyModSplit_sound {sp : ModSpec} (hsv : SpecValid sp) (hnp : ¬sp.q.Prime)
    (hqW9 : sp.q ∣ W9 ^ 3)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {kcs : List KnotChunk} (hkcs : buildKnotChunks sp.st0 = some kcs)
    {w1 w2 w3 w4 w5 w6 w7 : ℕ} {l1 l2 l3 l4 l5 l6 l7 : List LevelSum}
    (he1 : LvlBatchOk sp 1 w1 l1) (he2 : LvlBatchOk sp 2 w2 l2)
    (he3 : LvlBatchOk sp 3 w3 l3) (he4 : LvlBatchOk sp 4 w4 l4)
    (he5 : LvlBatchOk sp 5 w5 l5) (he6 : LvlBatchOk sp 6 w6 l6)
    (he7 : LvlBatchOk sp 7 w7 l7)
    (hcls : ∀ c < sp.phi,
      checkOneClass sp (mkModMasks sp w2 w3 w4 w5 w6 w7) kcs (kcs.map (mkChunkPrep sp logDs)) logDs (mkH1Totals sp l1)
        l1 l2 l3 l4 l5 l6 l7 c = true) :
    ∀ a x : ℕ, a < sp.q → a.Coprime sp.q → XLO ≤ x → x ≤ XHI →
      |psiMod x sp.q a - (x : ℝ) / (sp.q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hst0 := sv_st0 hsv
  obtain ⟨hkcs_len, hkcs_v, hXHI⟩ := buildKnotChunks_sound hst0 hkcs
  have hgetD_eq : ∀ {k : ℕ} {l : List LevelSum} (hll : l.length = sp.phi) (c : ℕ) (hc : c < sp.phi) (d : LevelSum),
      l.getD c emptyLevelSum = l.getD c d := fun hll c hc d => by
    rw [List.getD_eq_getElem _ _ (hll.symm ▸ hc), List.getD_eq_getElem _ _ (hll.symm ▸ hc)]
  have h1spec : ∀ c < sp.phi,
      (l1.getD c emptyLevelSum).cbL = ∑ s ∈ range (totalLenQ (shOf sp 1)), cntK sp c 1 (origQ (shOf sp 1) + s) ∧
      ∀ m, jloQ (shOf sp 1) - 1 ≤ m →
        (∑ i ∈ range (m + 1), cntK sp c 1 i) = (l1.getD c emptyLevelSum).cbL ∧
        (∑ i ∈ range (m + 1), i * cntK sp c 1 i) = (l1.getD c emptyLevelSum).w0L := fun c hc => by
    obtain ⟨hlen1, hw1, _, hg1⟩ := he1
    obtain ⟨heq1, hbd1⟩ := hg1 c hc
    have hs := summarizeLevel1_spec (q := sp.q) (a := elemIdx sp c) (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1 hw1 sp.st0
      (fun s hs => by simpa [lenK] using hbd1 s (by simpa [lenK] using hs))
    rw [hgetD_eq (k := 1) hlen1 c hc (summarizeLevel sp.st0 1 (shOf sp 1) w1 0), heq1]
    dsimp only at hs; simp only [lenK, ↓reduceIte, one_mul]; exact hs
  have h1len : (mkH1Totals sp l1).length = sp.phi := by simp [mkH1Totals]
  have h1get : ∀ c (hc : c < sp.phi), (mkH1Totals sp l1)[c]'(h1len ▸ hc) = wheelCountQ W9 sp.q (elemIdx sp c) BCUT := fun c hc => by
    simp only [mkH1Totals, List.getElem_map, List.getElem_range]
    rw [(h1spec c hc).1]
    have he := sv_elem_prop hsv c hc
    have hwc := sum_countQ1_eq_wheelCountQ (q := sp.q) (sh := shOf sp 1) (a := elemIdx sp c)
      (by have := hsv.1; omega) he.2.1 (sv_sh_ok hsv (k := 1) (by decide) (by decide)).2.1
    dsimp [cntK]; rw [hwc]; by_cases h1 : elemIdx sp c = 1 <;> simp [h1]
  have hK_mk : ∀ {k w : ℕ} {l : List LevelSum} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) (c : ℕ) (hc : c < sp.phi),
      LvlBatchOk sp k w l →
      let sh := shOf sp k; let st := sp.st0 >>> sh
      let ls := l.getD c emptyLevelSum
      ls.cbL = ∑ i ∈ range (jloQ sh - st + 1 - k), gTruncK sp c k i ∧
      ls.w0L = ∑ i ∈ range (jloQ sh - st + 1 - k), i * gTruncK sp c k i ∧
      ls.cbU = ∑ i ∈ range (jloQ sh - st + 1), gTruncK sp c k i ∧
      ls.w0U = ∑ i ∈ range (jloQ sh - st + 1), i * gTruncK sp c k i ∧
      ls.prevK0 = word (2 ^ w) k (fun t => gTruncK sp c k (jloQ sh - st + 1 - k + t)) ∧
      ls.chunks.length = nChunkW sp.st0 ∧
      (∀ ch < nChunkW sp.st0,
        ls.chunks.getD ch 0 = word (2 ^ w) (st * KW) (fun u => gTruncK sp c k (jloQ sh - st + 1 + st * KW * ch + u))) ∧
      (∀ i, gTruncK sp c k i < 2 ^ w) := by
    intro k w l hk2 hk7 c hc ⟨hll, hw1, _, hgl⟩
    obtain ⟨heq, hbd⟩ := hgl c hc
    have hsh := (sv_sh_ok hsv (by omega) hk7).2.1
    have hdvd := (sv_sh_ok hsv (by omega) hk7).2.2
    have hspec := summarizeLevelK_spec (q := sp.q) (a := elemIdx sp c) hst0 hk2 hk7 hsh hdvd (hst_le8 k hk2 hk7) hw1 hbd
    dsimp only
    rw [hgetD_eq (k := k) hll c hc (summarizeLevel sp.st0 k (shOf sp k) w 0), heq]
    have hjlo_le : jloQ (shOf sp k) ≤ jhiQ (shOf sp k) := by
      unfold jloQ jhiQ jlo0Const jhi0Const; interval_cases (shOf sp k) <;> decide
    have hst1 : 1 ≤ sp.st0 >>> shOf sp k := by
      rw [Nat.shiftRight_eq_div_pow]
      rcases hst0 with h | h | h | h <;> rw [h] at hdvd ⊢ <;> interval_cases (shOf sp k) <;> first | omega | decide
    have hlo_eq : ∀ i, i < jloQ (shOf sp k) - (sp.st0 >>> shOf sp k) + 1 →
        countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) i = gTruncK sp c k i := fun i hi => by
      dsimp [gTruncK, cntK]; rw [ite_eq_left (by omega)]
    have hlenK : lenK (shOf sp k) k = jhiQ (shOf sp k) - k * origQ (shOf sp k) + 1 := by
      unfold lenK; rw [ite_eq_right (by omega)]
    refine ⟨hspec.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (by have := mem_range.mp hi; omega)),
      hspec.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (by have := mem_range.mp hi; omega)]),
      hspec.2.2.1.trans (Finset.sum_congr rfl fun i hi => hlo_eq i (mem_range.mp hi)),
      hspec.2.2.2.1.trans (Finset.sum_congr rfl fun i hi => by dsimp only; rw [hlo_eq i (mem_range.mp hi)]),
      hspec.2.2.2.2.1.trans (word_congr fun t ht => hlo_eq _ (by
        have h16 : 16 ≤ jloQ (shOf sp k) := by unfold jloQ jlo0Const; interval_cases (shOf sp k) <;> decide
        have hst8 : sp.st0 >>> shOf sp k ≤ 8 := hst_le8 k hk2 hk7
        omega)),
      hspec.2.2.2.2.2.1,
      fun ch hch => (hspec.2.2.2.2.2.2.1 ch hch).trans (word_congr fun u _ => by
        dsimp only [gTruncK, cntK]
        exact congrArg (fun idx => if idx ≤ jhiQ (shOf sp k) then countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) idx else 0) (by ring)),
      fun i => by
        dsimp [gTruncK, cntK]; split_ifs with hi
        · by_cases hge : k * origQ (shOf sp k) ≤ i
          · simpa only [show k * origQ (shOf sp k) + (i - k * origQ (shOf sp k)) = i by omega] using
              hbd (i - k * origQ (shOf sp k)) (by rw [hlenK]; omega)
          · rw [countQ_zero_below (by omega)]; exact Nat.two_pow_pos _
        · exact Nat.two_pow_pos _⟩
  intro a x ha hacop hxlo hxhi
  obtain ⟨c, hc, hca⟩ := sv_elem_surj hsv a ha hacop
  rw [← hca, hsv.2.2.2.1]
  obtain ⟨hlo_k, hhi_k⟩ := checkOneClass_sound hsv hnp hqW9 hwheel hst_le8 hLog hkcs_len hkcs_v h1len h1get
    ⟨he2.2.1, he2.2.2.1, he3.2.1, he3.2.2.1, he4.2.1, he4.2.2.1,
     he5.2.1, he5.2.2.1, he6.2.1, he6.2.2.1, he7.2.1, he7.2.2.1⟩
    hc (h1spec c hc).2
    (fun k w ls hcases => by
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hK_mk (by decide) (by decide) c hc he2
      · exact hK_mk (by decide) (by decide) c hc he3
      · exact hK_mk (by decide) (by decide) c hc he4
      · exact hK_mk (by decide) (by decide) c hc he5
      · exact hK_mk (by decide) (by decide) c hc he6
      · exact hK_mk (by decide) (by decide) c hc he7)
    (hcls c hc)
  let xOf := fun r => MicroGrid.node0 (jlo0Const + sp.st0 * r)
  have hmono_x : ∀ r, r + 1 < nKnotsOf sp.st0 → xOf r ≤ xOf (r + 1) := fun r hr => by
    let ch := (r + 1) / KW; let u := (r + 1) % KW
    have hch : ch < nChunkW sp.st0 := by dsimp [ch]; unfold nChunkW KW; omega
    have hkv := hkcs_v ch hch
    have hru : KW * ch + u = r + 1 := Nat.div_add_mod (r + 1) KW
    have hu : u < (kcs.getD ch ⟨0, 0, 0, 0, 0, 0⟩).validCnt := by
      rw [hkv.1]; exact lt_min (by omega) (Nat.mod_lt _ (by decide))
    have hm := (hkv.2.2.2.2.2.2.2 u hu).1; dsimp only at hm
    rw [hru, ite_eq_right (by omega), Nat.add_sub_cancel] at hm; exact hm
  have hx0_le : xOf 0 ≤ x := by dsimp [xOf]; simpa using kKnotAnchor.down.2.1.trans hxlo
  have hphi_pos : (0 : ℝ) < (sp.phi : ℝ) := by exact_mod_cast sv_phi_pos hsv
  have hN_ge2 : 2 ≤ nKnotsOf sp.st0 := by
    unfold nKnotsOf jhi0Const jlo0Const; rcases hst0 with h | h | h | h <;> rw [h] <;> decide
  have hex : ∃ r, r < nKnotsOf sp.st0 ∧ x ≤ xOf r := ⟨nKnotsOf sp.st0 - 1, by omega, hxhi.trans hXHI⟩
  classical
  let r := Nat.find hex
  obtain ⟨hr_lt, hx_le_r⟩ := Nat.find_spec hex
  by_cases hr0 : r = 0
  · have hxeq : x = xOf 0 := le_antisymm (hr0 ▸ hx_le_r) hx0_le
    rw [hxeq]
    have h01 : xOf 0 ≤ xOf 1 := hmono_x 0 (by omega)
    have hL := hlo_k 0 (by omega)
    have hU := (psiMod_mono sp.q (elemIdx sp c) h01).trans (hhi_k 1 le_rfl (by omega))
    have hdiv_le : (xOf 0 : ℝ) / (sp.phi : ℝ) ≤ (xOf 1 : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h01) hphi_pos.le
    simp only [Nat.sub_self] at hU
    exact abs_le.mpr ⟨by linarith only [hL, hdiv_le], by linarith only [hU]⟩
  · have hrm1_lt : xOf (r - 1) < x := by
      by_contra! hge; exact Nat.find_min hex (show r - 1 < r by omega) ⟨by omega, hge⟩
    have hL1 := (hlo_k (r - 1) (by omega)).trans (psiMod_mono sp.q (elemIdx sp c) hrm1_lt.le)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hL1
    have hU1 := (psiMod_mono sp.q (elemIdx sp c) hx_le_r).trans (hhi_k r (by omega) hr_lt)
    have hsq_le : √(xOf (r - 1) : ℝ) ≤ √(x : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrm1_lt.le)
    have hd_lo : (x : ℝ) / (sp.phi : ℝ) ≤ (xOf r : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hx_le_r) hphi_pos.le
    have hd_hi : (xOf (r - 1) : ℝ) / (sp.phi : ℝ) ≤ (x : ℝ) / (sp.phi : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrm1_lt.le) hphi_pos.le
    exact abs_le.mpr ⟨by linarith only [hL1, hsq_le, hd_lo], by linarith only [hU1, hsq_le, hd_hi]⟩

theorem uTail_summarizeTail (st0 k sh w Hk : ℕ) :
    uTail st0 sh w (summarizeTail st0 k sh w Hk) = summarizeLevel st0 k sh w Hk := by
  unfold summarizeTail summarizeLevel
  split_ifs <;> rfl

theorem lookupTail_mem {st0 sh w k : ℕ} {rs : List (ℕ × List (List ℕ))} {out : List LevelSum}
    (h : lookupTail st0 sh w k (rs.map fun p => [p.1] :: p.2) = some out) :
    ∃ xs, (k, xs) ∈ rs ∧ out = xs.map (uTail st0 sh w) := by
  induction rs with
  | nil => simp [lookupTail] at h
  | cons p tl ih =>
    simp only [List.map_cons, lookupTail] at h
    split_ifs at h with he
    · cases h; subst he; exact ⟨p.2, List.mem_cons_self .., rfl⟩
    · obtain ⟨xs, hm, ho⟩ := ih h; exact ⟨xs, List.mem_cons_of_mem _ hm, ho⟩

theorem lvlBatchOk_of_tail {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 3) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t ≤ w)
    (hinc1 : inc1 = true → sh = sp.shMin)
    {packed : List (List (List ℕ))} (hp : packed = runBatchTail sp rows sh w ks inc1)
    {k : ℕ} (hsome : (lookupTail sp.st0 sh w k packed).isSome = true) :
    LvlBatchOk sp k w ((lookupTail sp.st0 sh w k packed).getD []) := by
  cases hl : lookupTail sp.st0 sh w k packed with
  | none => simp [hl] at hsome
  | some l =>
    simp only [Option.getD_some]
    rw [hp] at hl
    obtain ⟨xs, hmem, rfl⟩ := lookupTail_mem hl
    have he := evalModBatch_sound hsv hqW9 hmono hlen hrows hub hsh_ge hsh3 hw16 hw20 hks_ok hinc1
      (summarizeTail sp.st0) k xs hmem
    obtain ⟨_, _, hsheq, hll, hw1, hw2, hget⟩ := he
    refine ⟨by simp [hll], hw1, hw2, fun c hc => ?_⟩
    obtain ⟨hg, hbd⟩ := hget c hc
    rw [← hsheq] at hg hbd
    refine ⟨?_, hbd⟩
    rw [List.getD_eq_getElem _ _ (by simp [hll]; exact hc), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by omega)] at hg
    rw [hg, ← hsheq, uTail_summarizeTail]

theorem verifyModAuto_sound {sp : ModSpec} (hsv : SpecValid sp) (hnp : ¬sp.q.Prime)
    (hqW9 : sp.q ∣ W9 ^ 3)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    (hst_le8 : ∀ k, 2 ≤ k → k ≤ 7 → sp.st0 >>> shOf sp k ≤ 8)
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} (hLog : buildLogD = some logDs)
    {w1 w2 w3 w4 w5 w6 w7 : ℕ} {l1 l2 l3 l4 l5 l6 l7 : List LevelSum}
    (he1 : LvlBatchOk sp 1 w1 l1) (he2 : LvlBatchOk sp 2 w2 l2)
    (he3 : LvlBatchOk sp 3 w3 l3) (he4 : LvlBatchOk sp 4 w4 l4)
    (he5 : LvlBatchOk sp 5 w5 l5) (he6 : LvlBatchOk sp 6 w6 l6)
    (he7 : LvlBatchOk sp 7 w7 l7)
    (hranges : ∀ c < sp.phi, ∃ lo cnt, lo ≤ c ∧ c < lo + cnt ∧
      checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true) :
    ∀ a x : ℕ, a < sp.q → a.Coprime sp.q → XLO ≤ x → x ≤ XHI →
      |psiMod x sp.q a - (x : ℝ) / (sp.q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have hphi_pos := sv_phi_pos hsv
  obtain ⟨lo0, cnt0, _, _, hr0⟩ := hranges 0 hphi_pos
  unfold checkClassRangeAuto at hr0
  cases hkcs : buildKnotChunks sp.st0 with
  | none => simp [hkcs] at hr0
  | some kcs =>
    refine verifyModSplit_sound hsv hnp hqW9 hwheel hst_le8 hLog hkcs he1 he2 he3 he4 he5 he6 he7 fun c hc => ?_
    obtain ⟨lo, cnt, hlo, hhi, hrc⟩ := hranges c hc
    unfold checkClassRangeAuto at hrc; rw [hkcs] at hrc
    exact checkClassRange_sound hrc c hlo hhi

theorem runC2TailHalfH1_eq (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (ks : List ℕ)
    (isOdd inc1 : Bool) :
    runC2TailHalfH1 sp (FastUnpack.buildAllH1Fast sp rows sh w) sh w ks isOdd inc1 =
      runC2TailHalf sp rows sh w ks isOdd inc1 := rfl

theorem word_butterfly {W M : ℕ} {e o b x : ℕ → ℕ}
    (hrel : ∀ i < M, e i + o i = b i + 2 * x i) :
    (word (2 ^ W) M e + word (2 ^ W) M o - word (2 ^ W) M b) >>> 1 = word (2 ^ W) M x := by
  have hsum : word (2 ^ W) M e + word (2 ^ W) M o = word (2 ^ W) M b + 2 * word (2 ^ W) M x := by
    rw [word_add, word_mul_left, word_add]; exact word_congr hrel
  rw [hsum, Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by decide)]

theorem tail_geom_ok {st k sh : ℕ} (hsh : sh ≤ 3) (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (hst1 : 1 ≤ st) (hst8 : st ≤ 8) :
    k * origQ sh + k ≤ jloQ sh - st + 1 ∧
    jloQ sh - st + 1 ≤ k * origQ sh + lenK sh k ∧
    jloQ sh - st + 1 - k - k * origQ sh ≤ 12071936 := by
  interval_cases sh <;> interval_cases k <;> (
    dsimp [origQ, jloQ, lenK, jhiQ, jlo0Const, jhi0Const, baseOrigin]; omega)

theorem tail_pad_ok {st0 k sh : ℕ}
    (hst0 : st0 = 4 ∨ st0 = 8 ∨ st0 = 16 ∨ st0 = 32)
    (hsh : sh ≤ 3) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst1 : 1 ≤ st0 >>> sh) (hst8 : st0 >>> sh ≤ 8) :
    lenK sh k - (jloQ sh - (st0 >>> sh) + 1 - k - k * origQ sh) - k ≤
      nChunkW st0 * ((st0 >>> sh) * KW) := by
  rcases hst0 with rfl | rfl | rfl | rfl <;> interval_cases sh <;> (
    dsimp [nChunkW, nKnotsOf, KW] at *; try omega) <;>
    interval_cases k <;> (
      dsimp [origQ, jloQ, lenK, jhiQ, jlo0Const, jhi0Const, baseOrigin]; omega)

theorem summarizeTail_eval {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 3)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst1 : 1 ≤ st0 >>> sh) (hst8 : st0 >>> sh ≤ 8)
    (f : ℕ → ℕ) (hf : ∀ s < lenK sh k, f s < 2 ^ w) :
    let st := st0 >>> sh
    let sLoU := jloQ sh - st + 1
    let sLoL := sLoU - k
    let sOff := k * origQ sh
    let pre := sLoL - sOff
    summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) f) =
      [∑ i ∈ range pre, f i,
       sOff * (∑ i ∈ range pre, f i) + ∑ i ∈ range pre, i * f i,
       (∑ i ∈ range pre, f i) + ∑ t ∈ range k, f (pre + t),
       (sOff * (∑ i ∈ range pre, f i) + ∑ i ∈ range pre, i * f i) + ∑ t ∈ range k, (sLoL + t) * f (pre + t),
       word (2 ^ w) k (fun t => f (pre + t)),
       word (2 ^ w) (lenK sh k - pre - k) (fun t => f (pre + k + t))] := by
  have hg := tail_geom_ok hsh hk2 hk6 hst1 hst8
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  have hs1 := word_split (2 ^ w) (lenK sh k) pre (by omega) (f := f)
  have hlt1 : word (2 ^ w) pre f < 2 ^ (w * pre) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => hf i (by omega)
  have hPre : word (2 ^ w) (lenK sh k) f &&& (((1 : ℕ) <<< (w * pre)) - 1) = word (2 ^ w) pre f := by
    rw [hs1, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
  have hAft : word (2 ^ w) (lenK sh k) f >>> (w * pre) = word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) := by
    rw [hs1, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt1, zero_add]
  have hs2 := word_split (2 ^ w) (lenK sh k - pre) k (by omega) (f := fun t => f (pre + t))
  have hlt2 : word (2 ^ w) k (fun t => f (pre + t)) < 2 ^ (w * k) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun t ht => hf _ (by omega)
  have hPk : word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) &&& (((1 : ℕ) <<< (w * k)) - 1) =
      word (2 ^ w) k (fun t => f (pre + t)) := by
    rw [hs2, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  have hTl : word (2 ^ w) (lenK sh k - pre) (fun t => f (pre + t)) >>> (w * k) =
      word (2 ^ w) (lenK sh k - pre - k) (fun t => f (pre + k + t)) := by
    rw [hs2, Nat.shiftRight_eq_div_pow, ← pow_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt2, zero_add]
    exact word_congr fun t _ => by simp only [Nat.add_assoc]
  have hsw := sumAndWeighted4W_word hw16 hg.2.2 f (fun i hi => hf i (by omega))
  have hsm := sumSmallLanes_spec w k sLoL (fun t => f (pre + t)) (fun t ht => hf _ (by omega))
  unfold summarizeTail; simp only [show k ≠ 1 by omega, hk6, ↓reduceIte]
  rw [hPre, hAft, hPk, hTl, hsw.1, hsw.2, hsm.1, hsm.2]

theorem tailBiasRow_eq {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 3)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst : st0 >>> sh ≤ 8) (hstp : 1 ≤ st0 >>> sh) :
    tailBiasRow st0 k sh w = summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun _ => 2 ^ (w - 1))) := by
  set B := 2 ^ (w - 1)
  have hBlt : B < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun _ => B) (fun _ _ => hBlt)]
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  have hs1 : ∑ _i ∈ range pre, B = B * pre := by simp [mul_comm]
  have hs2 : ∑ i ∈ range pre, i * B = B * (pre * (pre - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_range_id, mul_comm]
  have hs3 : ∑ _t ∈ range k, B = B * k := by simp [mul_comm]
  have hs4 : ∑ t ∈ range k, (sLoL + t) * B = B * (k * sLoL + k * (k - 1) / 2) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, Finset.sum_range_id, mul_comm]
  unfold tailBiasRow; dsimp only
  rw [Nat.one_shiftLeft, hs1, hs2, hs3, hs4,
      repW_eq w k B (by omega), repW_eq w (lenK sh k - pre - k) B (by omega)]

theorem combC2Row_6 (isHi : Bool) (b0 b1 b2 b3 b4 b5 e0 e1 e2 e3 e4 e5 o0 o1 o2 o3 o4 o5 : ℕ) :
    combC2Row isHi [b0, b1, b2, b3, b4, b5] [e0, e1, e2, e3, e4, e5] [o0, o1, o2, o3, o4, o5] =
      let g := fun b e o => if isHi then (e + b - o) >>> 1 else (e + o - b) >>> 1
      [g b0 e0 o0, g b1 e1 o1, g b2 e2 o2, g b3 e3 o3, g b4 e4 o4, g b5 e5 o5] := by
  unfold combC2Row; rfl

theorem summarizeTail_butterfly {st0 k sh w : ℕ} (hw16 : 16 ≤ w) (hsh : sh ≤ 3)
    (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst : st0 >>> sh ≤ 8) (hstp : 1 ≤ st0 >>> sh)
    {fa fb : ℕ → ℕ}
    (ha : ∀ s < lenK sh k, fa s < 2 ^ (w - 1))
    (hb : ∀ s < lenK sh k, fb s < 2 ^ (w - 1)) (isHi : Bool) :
    let B := 2 ^ (w - 1)
    combC2Row isHi
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun _ => B)))
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun s => fa s + fb s)))
      (summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (fun s => B + fa s - fb s))) =
    summarizeTail st0 k sh w (word (2 ^ w) (lenK sh k) (if isHi then fb else fa)) := by
  have h2w : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    have : 2 ^ w = 2 ^ (w - 1 + 1) := by congr 1; omega
    rw [this, pow_succ]; ring
  set B := 2 ^ (w - 1)
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hg := tail_geom_ok hsh hk2 hk6 hstp hst
  set st := st0 >>> sh; set sLoU := jloQ sh - st + 1; set sLoL := sLoU - k
  set sOff := k * origQ sh; set pre := sLoL - sOff
  dsimp only
  rw [summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun _ => B) (fun _ _ => by omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun s => fa s + fb s) (fun s hs => by have := ha s hs; have := hb s hs; omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (fun s => B + fa s - fb s) (fun s hs => by have := ha s hs; have := hb s hs; omega),
      summarizeTail_eval hw16 hsh hk2 hk6 hstp hst (if isHi then fb else fa) (fun s hs => by
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := ha s hs; omega
        · have := hb s hs; omega)]
  rw [combC2Row_6]
  have hlin : ∀ (n : ℕ) (wt : ℕ → ℕ) (off : ℕ), off + n ≤ lenK sh k →
      (if isHi then (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + (∑ i ∈ range n, wt i * B) -
          ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))
       else (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) -
          ∑ i ∈ range n, wt i * B) = 2 * ∑ i ∈ range n, wt i * (if isHi then fb else fa) (off + i) := by
    intro n wt off hoff
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have heq : (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) +
          (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) =
          (∑ i ∈ range n, wt i * B) + 2 * ∑ i ∈ range n, wt i * fa (off + i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          have := hb (off + i) (by have := mem_range.mp hi; omega)
          zify [show fb (off + i) ≤ B + fa (off + i) by omega]; ring
      omega
    · have heq : (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) +
          (∑ i ∈ range n, wt i * B) =
          (∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) + 2 * ∑ i ∈ range n, wt i * fb (off + i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => by
          have := hb (off + i) (by have := mem_range.mp hi; omega)
          zify [show fb (off + i) ≤ B + fa (off + i) by omega]; ring
      omega
  have hc1 := hlin pre (fun _ => 1) 0 (by omega); simp only [one_mul, zero_add] at hc1
  have hw1 := hlin pre id 0 (by omega); simp only [id_eq, zero_add] at hw1
  have hc2 := hlin k (fun _ => 1) pre (by omega); simp only [one_mul] at hc2
  have hw2 := hlin k (fun t => sLoL + t) pre (by omega)
  have hle_b : ∀ (n : ℕ) (wt : ℕ → ℕ) (off : ℕ), off + n ≤ lenK sh k →
      (if isHi then ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i)) ≤
          (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + ∑ i ∈ range n, wt i * B
       else ∑ i ∈ range n, wt i * B ≤
          (∑ i ∈ range n, wt i * (fa (off + i) + fb (off + i))) + ∑ i ∈ range n, wt i * (B + fa (off + i) - fb (off + i))) := by
    intro n wt off hoff; cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro i hi;
       have := hb (off + i) (by have := mem_range.mp hi; omega);
       zify [show fb (off + i) ≤ B + fa (off + i) by omega]; nlinarith)
  have lb1 := hle_b pre (fun _ => 1) 0 (by omega); simp only [one_mul, zero_add] at lb1
  have lbw1 := hle_b pre id 0 (by omega); simp only [id_eq, zero_add] at lbw1
  have lb2 := hle_b k (fun _ => 1) pre (by omega); simp only [one_mul] at lb2
  have lbw2 := hle_b k (fun t => sLoL + t) pre (by omega)
  dsimp only; simp only [List.cons.injEq, and_true]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hp_r : jloQ sh - st0 >>> sh + 1 - k - k * origQ sh = pre := rfl
  have hsl_r : jloQ sh - st0 >>> sh + 1 - k = sLoL := rfl
  have hso_r : k * origQ sh = sOff := rfl
  have hdiv2 : ∀ {p q r : ℕ}, p = q + 2 * r → (p - q) >>> 1 = r := fun h => by
    rw [h, Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow, pow_one, Nat.mul_div_right _ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 lb1 ⊢ <;> exact hdiv2 (by omega)
  · rw [hp_r, hso_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hw1 lb1 lbw1 ⊢ <;>
      (have hc' : _ := Nat.eq_add_of_sub_eq lb1 hc1;
       have hw' : _ := Nat.eq_add_of_sub_eq lbw1 hw1;
       have hm := congrArg (sOff * ·) hc';
       simp only [Nat.mul_add, Nat.mul_left_comm sOff 2] at hm;
       exact hdiv2 (by omega))
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 lb1 lb2 ⊢ <;> exact hdiv2 (by omega)
  · rw [hp_r, hsl_r, hso_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hw1 hw2 lb1 lbw1 lbw2 ⊢ <;>
      (have hc' : _ := Nat.eq_add_of_sub_eq lb1 hc1;
       have hw' : _ := Nat.eq_add_of_sub_eq lbw1 hw1;
       have hw2' : _ := Nat.eq_add_of_sub_eq lbw2 hw2;
       have hm := congrArg (sOff * ·) hc';
       simp only [Nat.mul_add, Nat.mul_left_comm sOff 2] at hm;
       exact hdiv2 (by omega))
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact word_butterfly fun t ht => by have := hb (pre + t) (by omega); omega
  · rw [hp_r]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact word_butterfly fun t ht => by have := hb (pre + k + t) (by omega); omega

theorem repackSmall_word (wFrom wTo : ℕ) (hle : wTo ≤ wFrom) :
    ∀ (k : ℕ) (f : ℕ → ℕ), (∀ t < k, f t < 2 ^ wTo) →
      repackSmall wFrom wTo k (word (2 ^ wFrom) k f) = word (2 ^ wTo) k f
  | 0, _, _ => by simp [repackSmall, word]
  | k + 1, f, hf => by
    have hf0 : f 0 < 2 ^ wFrom := (hf 0 (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hle)
    rw [word_split (2 ^ wFrom) (k + 1) 1 (by omega), word_split (2 ^ wTo) (k + 1) 1 (by omega)]
    simp only [Nat.add_sub_cancel, pow_one]
    have h0a : word (2 ^ wFrom) 1 f = f 0 := by unfold word; simp
    have h0b : word (2 ^ wTo) 1 f = f 0 := by unfold word; simp
    rw [h0a, h0b]; unfold repackSmall
    have hlo : (f 0 + 2 ^ wFrom * word (2 ^ wFrom) k (fun r => f (1 + r))) &&& (((1 : ℕ) <<< wTo) - 1) = f 0 := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hle
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    have hhi : (f 0 + 2 ^ wFrom * word (2 ^ wFrom) k (fun r => f (1 + r))) >>> wFrom =
        word (2 ^ wFrom) k (fun r => f (1 + r)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hf0, zero_add]
    rw [hlo, hhi, repackSmall_word wFrom wTo hle k (fun r => f (1 + r)) (fun r hr => hf (1 + r) (by omega)),
        Nat.shiftLeft_eq, mul_comm (2 ^ wTo)]

theorem splitRaw_repack (w wOut d M : ℕ) (hwO : 0 < wOut) (hle : wOut ≤ w)
    (hM : M = 2 ^ d) (hd : 0 < d) :
    ∀ (fuel n : ℕ) (f : ℕ → ℕ), n ≤ 2 ^ fuel → (∀ i < n * M, f i < 2 ^ wOut) →
      (splitRaw (w * M) fuel n (word (2 ^ w) (n * M) f)).map
        (compactWithMasks w wOut 0 (mkCompactMasks w wOut M 0 d)) =
      splitRaw (wOut * M) fuel n (word (2 ^ wOut) (n * M) f)
  | 0, n, f, hn, hf => by
    simp only [pow_zero] at hn; unfold splitRaw
    by_cases h0 : n = 0
    · simp [h0]
    · have h1 : n = 1 := by omega
      subst h1; simp only [one_mul] at hf ⊢
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hbw : word (2 ^ w) M f < 2 ^ (w * M) := by
        rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle)
      have hbo : word (2 ^ wOut) M f < 2 ^ (wOut * M) := by
        rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos wOut) hf
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbw,
          Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbo,
          hM, compactWithMasks_zero]
      exact compactN_word hwO hle hd f (fun i hi => hf i (hM ▸ hi))
  | fuel + 1, n, f, hn, hf => by
    unfold splitRaw
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · subst h1; simp only [one_mul] at hf ⊢
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        have hbw : word (2 ^ w) M f < 2 ^ (w * M) := by
          rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle)
        have hbo : word (2 ^ wOut) M f < 2 ^ (wOut * M) := by
          rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos wOut) hf
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbw,
            Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbo,
            hM, compactWithMasks_zero]
        exact compactN_word hwO hle hd f (fun i hi => hf i (hM ▸ hi))
      · simp only [h0, h1, ↓reduceIte, List.map_append]
        set h := n / 2
        have hhm : h * M ≤ n * M := Nat.mul_le_mul_right M (Nat.div_le_self n 2)
        have hsp : ∀ (W : ℕ) (hfW : ∀ i < n * M, f i < 2 ^ W),
            word (2 ^ W) (n * M) f &&& (((1 : ℕ) <<< (W * M * h)) - 1) = word (2 ^ W) (h * M) f ∧
            word (2 ^ W) (n * M) f >>> (W * M * h) = word (2 ^ W) ((n - h) * M) (fun r => f (h * M + r)) := by
          intro W hfW
          have hws := word_split (2 ^ W) (n * M) (h * M) hhm (f := f)
          have hlt : word (2 ^ W) (h * M) f < 2 ^ (W * (h * M)) := by
            rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos W) fun i hi => hfW i (lt_of_lt_of_le hi hhm)
          rw [show W * M * h = W * (h * M) by ring, hws, show n * M - h * M = (n - h) * M from (Nat.sub_mul ..).symm,
              Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow,
              Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
          exact ⟨rfl, rfl⟩
        have s1 := hsp w (fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hle))
        have s2 := hsp wOut hf
        rw [s1.1, s1.2, s2.1, s2.2]; rw [pow_succ] at hn
        rw [splitRaw_repack w wOut d M hwO hle hM hd fuel h f (by omega) (fun i hi => hf i (lt_of_lt_of_le hi hhm)),
            splitRaw_repack w wOut d M hwO hle hM hd fuel (n - h) (fun r => f (h * M + r)) (by omega)
              (fun r hr => hf _ (by rw [Nat.sub_mul] at hr; omega))]

theorem lookupRawGrp_mem {k : ℕ} {rs : List (ℕ × List (List ℕ))} {out : List (List ℕ)}
    (f : ℕ → List (List ℕ) → List (List ℕ))
    (h : lookupRawGrp k (rs.map fun p => [p.1] :: f p.1 p.2) = some out) :
    ∃ xs, (k, xs) ∈ rs ∧ out = f k xs := by
  induction rs with
  | nil => simp [lookupRawGrp] at h
  | cons p tl ih =>
    simp only [List.map_cons, lookupRawGrp] at h
    split_ifs at h with he
    · cases h; subst he; exact ⟨p.2, List.mem_cons_self .., rfl⟩
    · obtain ⟨xs, hm, ho⟩ := ih h; exact ⟨xs, List.mem_cons_of_mem _ hm, ho⟩

theorem lvlBatchOk_of_c2tailHalf_k1 {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {isOdd inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 3) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t + 1 ≤ w)
    (hinc1 : inc1 = true → sh = sp.shMin)
    {packed : List (List (List ℕ))} (hp : packed = runC2TailHalf sp rows sh w ks isOdd inc1)
    (hsome : (lookupTail sp.st0 sh w 1 packed).isSome = true) :
    LvlBatchOk sp 1 w ((lookupTail sp.st0 sh w 1 packed).getD []) := by
  cases hl : lookupTail sp.st0 sh w 1 packed with
  | none => simp [hl] at hsome
  | some l =>
    simp only [Option.getD_some]; rw [hp] at hl
    obtain ⟨xs, hmem, rfl⟩ := lookupTail_mem hl
    have he := (evalModC2HalfOn_sound hsv hqW9 hmono hlen hrows hub hsh_ge hsh3 hw16 hks_ok hinc1
      (summarizeTail sp.st0)).1 xs hmem
    obtain ⟨hsheq, hll, hget⟩ := he
    refine ⟨by simp [hll], hw16, hw20, fun c hc => ?_⟩
    obtain ⟨hg, hbd⟩ := hget c hc
    have hlen1 : lenK sh 1 = totalLenQ sh := rfl
    refine ⟨?_, fun s hs => by rw [hsheq, hlen1] at hs; rw [hsheq, Nat.one_mul]; exact hbd s hs⟩
    rw [List.getD_eq_getElem _ _ (by simp [hll]; exact hc), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (hll.symm ▸ hc)] at hg
    rw [hg, uTail_summarizeTail, hsheq, hlen1]
    exact congrArg (summarizeLevel sp.st0 1 sh w) (word_congr fun s _ => by rw [Nat.one_mul])

theorem word_pad_zero (W L M : ℕ) (hLM : L ≤ M) (f : ℕ → ℕ) :
    word (2 ^ W) L f = word (2 ^ W) M (fun t => if t < L then f t else 0) := by
  rw [word_split (2 ^ W) M L hLM]
  have hz : word (2 ^ W) (M - L) (fun r => if L + r < L then f (L + r) else 0) = 0 := by
    unfold word; exact Finset.sum_eq_zero fun r _ => by simp [show ¬(L + r < L) by omega]
  rw [hz, mul_zero, add_zero]; exact word_congr fun t ht => by simp [ht]

theorem lvlBatchOk_of_c2tailHalf {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w wOut : ℕ} {ks : List ℕ} {incE incO : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 3) (hw16 : 16 ≤ wOut) (hw20 : wOut ≤ 20)
    (hw_rel : wOut = w ∨ wOut + 1 = w)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t + 1 ≤ w)
    (hincE : incE = true → sh = sp.shMin) (hincO : incO = true → sh = sp.shMin)
    {evP odP : List (List (List ℕ))}
    (hev : evP = runC2TailHalf sp rows sh w ks false incE)
    (hod : odP = runC2TailHalf sp rows sh w ks true incO)
    {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hst_le8 : sp.st0 >>> sh ≤ 8) (hst_ge1 : 1 ≤ sp.st0 >>> sh)
    (hse : (lookupRawGrp k evP).isSome = true) (hso : (lookupRawGrp k odP).isSome = true) :
    LvlBatchOk sp k wOut (combC2Tail sp.st0 k sh w wOut evP odP) := by
  cases hle : lookupRawGrp k evP with
  | none => simp [hle] at hse
  | some evs =>
    cases hlo : lookupRawGrp k odP with
    | none => simp [hlo] at hso
    | some ods =>
      rw [hev] at hle; rw [hod] at hlo
      obtain ⟨evs', hme, hev_eq⟩ := lookupRawGrp_mem (fun _ xs => xs) hle
      obtain ⟨ods', hmo, hod_eq⟩ := lookupRawGrp_mem (fun _ xs => xs) hlo
      subst evs; subst ods
      have hw16' : 16 ≤ w := by omega
      have hse' := (evalModC2HalfOn_sound hsv hqW9 hmono hlen hrows hub hsh_ge hsh3 hw16' hks_ok hincE
        (summarizeTail sp.st0)).2 k evs' hk2 hme
      have hso' := (evalModC2HalfOn_sound hsv hqW9 hmono hlen hrows hub hsh_ge hsh3 hw16' hks_ok hincO
        (summarizeTail sp.st0)).2 k ods' hk2 hmo
      obtain ⟨_, _, hsheq, hlenE, hbd, hgetE⟩ := hse'
      obtain ⟨_, _, _, hlenO, _, hgetO⟩ := hso'
      have hlenEq : evs'.length = ods'.length := by omega
      set half := evs'.length
      have hzipLen : (evs'.zip ods').length = half := by simp [List.length_zip, hlenEq, half]
      have hcomb_eq : combC2Tail sp.st0 k sh w wOut evP odP =
          ((evs'.zip ods').map fun p => uTailRepack sp.st0 k sh w wOut
            (if w = wOut then [] else mkCompactMasks w wOut ((sp.st0 >>> sh) * KW) 0 (KPOW + stPowOf (sp.st0 >>> sh)))
            (combC2Row false (tailBiasRow sp.st0 k sh w) p.1 p.2)) ++
          ((evs'.zip ods').map fun p => uTailRepack sp.st0 k sh w wOut
            (if w = wOut then [] else mkCompactMasks w wOut ((sp.st0 >>> sh) * KW) 0 (KPOW + stPowOf (sp.st0 >>> sh)))
            (combC2Row true (tailBiasRow sp.st0 k sh w) p.1 p.2)) := by
        unfold combC2Tail; rw [hev, hod, hle, hlo]; rfl
      rw [hcomb_eq]
      refine ⟨by simp [List.length_append, hzipLen]; omega, hw16, hw20, fun c hc => ?_⟩
      have hbdc : ∀ s < lenK (shOf sp k) k,
          countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) (k * origQ (shOf sp k) + s) < 2 ^ wOut := fun s hs => by
        rw [hsheq] at hs ⊢
        exact (hbd c hc s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨?_, hbdc⟩
      have hbr := tailBiasRow_eq hw16' hsh3 hk2 hk6 hst_le8 hst_ge1
      have hrepack : ∀ (f : ℕ → ℕ), (∀ s < lenK sh k, f s < 2 ^ wOut) →
          uTailRepack sp.st0 k sh w wOut
            (if w = wOut then [] else mkCompactMasks w wOut ((sp.st0 >>> sh) * KW) 0 (KPOW + stPowOf (sp.st0 >>> sh)))
            (summarizeTail sp.st0 k sh w (word (2 ^ w) (lenK sh k) f)) =
          summarizeLevel sp.st0 k sh wOut (word (2 ^ wOut) (lenK sh k) f) := by
        intro f hf
        by_cases hew : w = wOut
        · subst hew; unfold uTailRepack; simp [uTail_summarizeTail]
        · have hle_w : wOut ≤ w := by omega
          have hst_pow : sp.st0 >>> sh = 2 ^ stPowOf (sp.st0 >>> sh) := by
            rcases sv_st0 hsv with hs | hs | hs | hs <;> rw [hs] at hst_le8 hst_ge1 ⊢ <;>
              interval_cases sh <;> simp_all [stPowOf]
          have hM_eq : (sp.st0 >>> sh) * KW = 2 ^ (KPOW + stPowOf (sp.st0 >>> sh)) := by
            conv_lhs => rw [hst_pow, show KW = 2 ^ KPOW by rfl]
            rw [← pow_add, Nat.add_comm]
          have hnc : nChunkW sp.st0 ≤ 2 ^ 9 := by
            rcases sv_st0 hsv with hs | hs | hs | hs <;> rw [hs] <;> decide
          have hg := tail_geom_ok hsh3 hk2 hk6 hst_ge1 hst_le8
          have hpad_le := tail_pad_ok (sv_st0 hsv) hsh3 hk2 hk6 hst_ge1 hst_le8
          rw [← uTail_summarizeTail,
              summarizeTail_eval hw16' hsh3 hk2 hk6 hst_ge1 hst_le8 f (fun s hs => (hf s hs).trans_le (Nat.pow_le_pow_right (by decide) hle_w)),
              summarizeTail_eval hw16 hsh3 hk2 hk6 hst_ge1 hst_le8 f hf]
          unfold uTailRepack uTail; simp only [hew, ↓reduceIte, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          congr 1
          · exact repackSmall_word w wOut hle_w k _ fun t ht => hf _ (by omega)
          · rw [word_pad_zero w _ (nChunkW sp.st0 * ((sp.st0 >>> sh) * KW)) hpad_le,
                word_pad_zero wOut _ (nChunkW sp.st0 * ((sp.st0 >>> sh) * KW)) hpad_le]
            exact splitRaw_repack w wOut (KPOW + stPowOf (sp.st0 >>> sh)) ((sp.st0 >>> sh) * KW)
              (by omega) hle_w hM_eq (by unfold KPOW; omega) 9 (nChunkW sp.st0) _ hnc
              (fun t _ => by split_ifs with ht <;> [exact hf _ (by omega); exact Nat.two_pow_pos wOut])
      rw [hsheq]
      by_cases hlt : c < half
      · rw [List.getD_eq_getElem _ _ (by simp [List.length_append, hzipLen]; omega),
            List.getElem_append_left (by simp [hzipLen]; exact hlt), List.getElem_map, List.getElem_zip]
        have hge := hgetE c hlt; have hgo := hgetO c (by omega)
        rw [List.getD_eq_getElem _ _ hlt] at hge; rw [List.getD_eq_getElem _ _ (by omega)] at hgo
        dsimp only; rw [hge, hgo, hbr]
        have hbt := summarizeTail_butterfly (st0 := sp.st0) (k := k) (sh := sh) (w := w)
          hw16' hsh3 hk2 hk6 hst_le8 hst_ge1 (hbd c (by omega)) (hbd (half + c) (by omega)) false
        simp only [Bool.false_eq_true, ↓reduceIte] at hbt
        simp only [show ods'.length = half from hlenEq.symm]
        simpa only [Bool.false_eq_true, ↓reduceIte] using (congrArg _ hbt).trans (hrepack _ fun s hs => by simpa [hsheq] using hbdc s (by rwa [hsheq]))
      · set j := c - half
        have hj : j < half := by omega
        have hcj : half + j = c := by omega
        rw [List.getD_eq_getElem _ _ (by simp [List.length_append, hzipLen]; omega),
            List.getElem_append_right (by simp [hzipLen]; omega), List.getElem_map, List.getElem_zip]
        simp only [List.length_map, hzipLen]
        have hge := hgetE j hj; have hgo := hgetO j (by omega)
        rw [List.getD_eq_getElem _ _ hj] at hge; rw [List.getD_eq_getElem _ _ (by omega)] at hgo
        simp only [show c - half = j from rfl]
        rw [hge, hgo, hbr]
        have hbt := summarizeTail_butterfly (st0 := sp.st0) (k := k) (sh := sh) (w := w)
          hw16' hsh3 hk2 hk6 hst_le8 hst_ge1 (hbd j (by omega)) (hbd (half + j) (by omega)) true
        simp only [↓reduceIte] at hbt
        simp only [show evs'.length = half from rfl, show ods'.length = half from hlenEq.symm, hcj] at hbt ⊢
        exact (congrArg _ hbt).trans (hrepack _ fun s hs => by simpa [hsheq] using hbdc s (by rwa [hsheq]))

end
end Stream
end EvenEightA524

namespace EvenEightA524
namespace CompSlice
open HistSieve RowSieve FastUnpack PowerEngine Stream Comp

theorem getD_eq_getElem {α : Type _} (xs : List α) (i : ℕ) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_map {α β : Type _} (f : α → β) (xs : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (h : i < xs.length) :
    (xs.map f).getD i d₂ = f (xs.getD i d₁) := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_zip {α β : Type _} (xs : List α) (ys : List β) (i : ℕ) (d₁ : α) (d₂ : β)
    (hx : i < xs.length) (hy : i < ys.length) :
    (xs.zip ys).getD i (d₁, d₂) = (xs.getD i d₁, ys.getD i d₂) := by
  have hz : i < (xs.zip ys).length := by simp; omega
  simp [List.getD_eq_getElem?_getD, hx, hy, hz]

theorem transposeSegs_length : ∀ (n : ℕ) (xss : List (List ℕ)),
    (transposeSegs n xss).length = n
  | 0, _ => rfl
  | n + 1, xss => by simp [transposeSegs, transposeSegs_length]

theorem transposeSegs_getD : ∀ (n : ℕ) (xss : List (List ℕ)) (i : ℕ), i < n →
    (transposeSegs n xss).getD i [] = xss.map (fun xs => xs.getD i 0)
  | 0, _, _, hi => by omega
  | n + 1, xss, 0, _ => by
    simp only [transposeSegs, List.getD_cons_zero]
    congr 1; funext xs; cases xs <;> rfl
  | n + 1, xss, i + 1, hi => by
    simp only [transposeSegs, List.getD_cons_succ]
    rw [transposeSegs_getD n (xss.map List.tail) i (by omega), List.map_map]
    congr 1; funext xs; cases xs <;> simp [List.getD_eq_getElem?_getD]

theorem mem_addUniqNat_of_mem {x y : ℕ} {xs : List ℕ} (h : y ∈ xs) :
    y ∈ addUniqNat x xs := by
  unfold addUniqNat
  split
  · exact h
  · exact List.mem_cons_of_mem x h

theorem mem_addUniqNat_self {x : ℕ} {xs : List ℕ} (hx : x ≠ 0) :
    x ∈ addUniqNat x xs := by
  unfold addUniqNat
  have h1 : Nat.beq x 0 = false := by cases x with | zero => exact (hx rfl).elim | succ _ => rfl
  simp only [h1, Bool.false_or]
  by_cases h2 : xs.contains x = true
  · simp only [h2, ↓reduceIte]; exact List.contains_iff_mem.mp h2
  · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or]

theorem mem_uniqDbs7_acc : ∀ (es : List CEnt7) (a : List ℕ) (y : ℕ),
    y ∈ a → y ∈ uniqDbs7 es a
  | [], _, _, hy => hy
  | .z :: r, a, y, hy => mem_uniqDbs7_acc r a y hy
  | .lo db _ :: r, a, y, hy => mem_uniqDbs7_acc r (addUniqNat db a) y (mem_addUniqNat_of_mem hy)
  | .loR2 db _ _ _ :: r, a, y, hy => mem_uniqDbs7_acc r (addUniqNat db a) y (mem_addUniqNat_of_mem hy)
  | .full h _ _ _ _ _ :: r, a, y, hy => mem_uniqDbs7_acc r (addUniqNat (h &&& 0x3f) a) y (mem_addUniqNat_of_mem hy)

theorem mem_uniqDbs7_lo : ∀ (es : List CEnt7) (a : List ℕ) (db lo : ℕ),
    db ≠ 0 → CEnt7.lo db lo ∈ es → db ∈ uniqDbs7 es a
  | [], _, _, _, _, h => by cases h
  | e :: r, a, db, lo, hdb, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact mem_uniqDbs7_acc r (addUniqNat db a) db (mem_addUniqNat_self hdb)
    · cases e with
      | z => exact mem_uniqDbs7_lo r a db lo hdb hmem'
      | lo db' _ => exact mem_uniqDbs7_lo r (addUniqNat db' a) db lo hdb hmem'
      | loR2 db' _ _ _ => exact mem_uniqDbs7_lo r (addUniqNat db' a) db lo hdb hmem'
      | full h' _ _ _ _ _ => exact mem_uniqDbs7_lo r (addUniqNat (h' &&& 0x3f) a) db lo hdb hmem'

theorem mem_uniqDbs7_loR2 : ∀ (es : List CEnt7) (a : List ℕ) (db lo m2 p2 : ℕ),
    db ≠ 0 → CEnt7.loR2 db lo m2 p2 ∈ es → db ∈ uniqDbs7 es a
  | [], _, _, _, _, _, _, h => by cases h
  | e :: r, a, db, lo, m2, p2, hdb, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact mem_uniqDbs7_acc r (addUniqNat db a) db (mem_addUniqNat_self hdb)
    · cases e with
      | z => exact mem_uniqDbs7_loR2 r a db lo m2 p2 hdb hmem'
      | lo db' _ => exact mem_uniqDbs7_loR2 r (addUniqNat db' a) db lo m2 p2 hdb hmem'
      | loR2 db' _ _ _ => exact mem_uniqDbs7_loR2 r (addUniqNat db' a) db lo m2 p2 hdb hmem'
      | full h' _ _ _ _ _ => exact mem_uniqDbs7_loR2 r (addUniqNat (h' &&& 0x3f) a) db lo m2 p2 hdb hmem'

theorem mem_uniqDbs7_full : ∀ (es : List CEnt7) (a : List ℕ) (h lo m2 p2 pH pR : ℕ),
    (h &&& 0x3f) ≠ 0 → CEnt7.full h lo m2 p2 pH pR ∈ es → (h &&& 0x3f) ∈ uniqDbs7 es a
  | [], _, _, _, _, _, _, _, _, hm => by cases hm
  | e :: r, a, h, lo, m2, p2, pH, pR, hdb, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact mem_uniqDbs7_acc r (addUniqNat (h &&& 0x3f) a) (h &&& 0x3f) (mem_addUniqNat_self hdb)
    · cases e with
      | z => exact mem_uniqDbs7_full r a h lo m2 p2 pH pR hdb hmem'
      | lo db' _ => exact mem_uniqDbs7_full r (addUniqNat db' a) h lo m2 p2 pH pR hdb hmem'
      | loR2 db' _ _ _ => exact mem_uniqDbs7_full r (addUniqNat db' a) h lo m2 p2 pH pR hdb hmem'
      | full h' _ _ _ _ _ => exact mem_uniqDbs7_full r (addUniqNat (h' &&& 0x3f) a) h lo m2 p2 pH pR hdb hmem'

theorem getEmH_map_of_mem (f : ℕ → List (ℕ × ℕ × ℕ)) :
    ∀ (dbs : List ℕ) (db : ℕ), db ∈ dbs → getEmH db (dbs.map fun d => (d, f d)) = f db
  | [], _, h => by cases h
  | d :: r, db, h => by
    simp only [List.map_cons, getEmH]
    by_cases heq : Nat.beq d db = true
    · have : d = db := Nat.eq_of_beq_eq_true heq
      subst this; simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hr
      · exact (heq (Nat.beq_refl _)).elim
      · exact getEmH_map_of_mem f r db hr

theorem decSeg7_noR2_em1 (w ds D0 bsh phi : ℕ) (em1a em1b : List (ℕ × ℕ × ℕ)) (seg : CSeg7)
    (hno : ∀ hdr rminC es, seg = .seg hdr rminC es → ∀ e ∈ es, ∀ db lo m2 p2, e ≠ .loR2 db lo m2 p2) :
    decSeg7 w ds D0 0 bsh phi em1a seg = decSeg7 w ds D0 0 bsh phi em1b seg := by
  cases seg with
  | zero => rfl
  | seg hdr rminC es =>
    simp only [decSeg7]
    apply List.map_congr_left
    intro e he
    cases e with
    | z => rfl
    | lo db lo => rfl
    | loR2 db lo m2 p2 => exact (hno hdr rminC es rfl _ he db lo m2 p2 rfl).elim
    | full h lo m2 p2 pH pR => rfl

theorem decSeg7Idx_getD (idxs : List ℕ) (w ds D0 useR2 bsh phi : ℕ) (em1 : List (ℕ × ℕ × ℕ))
    (seg : CSeg7) (hlen : cSegLenOk phi seg = true) (j : ℕ) (hj : j < idxs.length)
    (hi : idxs.getD j 0 < phi) :
    (decSeg7Idx idxs w ds D0 useR2 bsh phi em1 seg).getD j 0 =
      (decSeg7 w ds D0 useR2 bsh phi em1 seg).getD (idxs.getD j 0) 0 := by
  cases seg with
  | zero =>
    simp [decSeg7Idx, decSeg7, List.getD_eq_getElem?_getD, hj, hi]
  | seg hdr rminC es =>
    have hes : es.length = phi := Nat.eq_of_beq_eq_true hlen
    have hi_es : idxs.getD j 0 < es.length := by omega
    set es' : List CEnt7 := idxs.map (fun i => es.getD i .z)
    have hj_es' : j < es'.length := by simp [es', hj]
    have hget_es' : es'.getD j .z = es.getD (idxs.getD j 0) .z := by
      simp [es', List.getD_eq_getElem?_getD, hj]
    have hmem_es : es.getD (idxs.getD j 0) .z ∈ es := by
      rw [getD_eq_getElem es _ _ hi_es]; exact List.getElem_mem hi_es
    have hmem_es' : es.getD (idxs.getD j 0) .z ∈ es' := by
      rw [← hget_es', getD_eq_getElem es' _ _ hj_es']; exact List.getElem_mem hj_es'
    simp only [decSeg7Idx, decSeg7]
    rw [getD_map _ es' j .z 0 hj_es', getD_map _ es (idxs.getD j 0) .z 0 hi_es, hget_es']
    set e := es.getD (idxs.getD j 0) .z
    set f : ℕ → List (ℕ × ℕ × ℕ) := fun db => if Nat.ble w db then [] else mkExpHF w db 20 ds 1
    cases he : e with
    | z => rfl
    | lo db lo =>
      by_cases hdb0 : Nat.beq db 0 = true
      · simp [hdb0]
      · have hdb : db ≠ 0 := fun h0 => by subst h0; simp at hdb0
        have hm1 : db ∈ uniqDbs7 es' [] := mem_uniqDbs7_lo es' [] db lo hdb (he ▸ hmem_es')
        have hm2 : db ∈ uniqDbs7 es [] := mem_uniqDbs7_lo es [] db lo hdb (he ▸ hmem_es)
        simp only [hdb0, Bool.false_eq_true, ↓reduceIte]
        rw [getEmH_map_of_mem f _ db hm1, getEmH_map_of_mem f _ db hm2]
    | loR2 db lo m2 p2 =>
      by_cases hdb0 : Nat.beq db 0 = true
      · simp [hdb0]
      · have hdb : db ≠ 0 := fun h0 => by subst h0; simp at hdb0
        have hm1 : db ∈ uniqDbs7 es' [] := mem_uniqDbs7_loR2 es' [] db lo m2 p2 hdb (he ▸ hmem_es')
        have hm2 : db ∈ uniqDbs7 es [] := mem_uniqDbs7_loR2 es [] db lo m2 p2 hdb (he ▸ hmem_es)
        simp only [hdb0, Bool.false_eq_true, ↓reduceIte]
        rw [getEmH_map_of_mem f _ db hm1, getEmH_map_of_mem f _ db hm2]
    | full h lo m2 p2 pH pR =>
      by_cases hdb0 : Nat.beq (h &&& 0x3f) 0 = true
      · simp [hdb0]
      · have hdb : (h &&& 0x3f) ≠ 0 := fun h0 => by rw [h0] at hdb0; simp at hdb0
        have hm1 : (h &&& 0x3f) ∈ uniqDbs7 es' [] := mem_uniqDbs7_full es' [] h lo m2 p2 pH pR hdb (he ▸ hmem_es')
        have hm2 : (h &&& 0x3f) ∈ uniqDbs7 es [] := mem_uniqDbs7_full es [] h lo m2 p2 pH pR hdb (he ▸ hmem_es)
        simp only [hdb0, Bool.false_eq_true, ↓reduceIte]
        rw [getEmH_map_of_mem f _ (h &&& 0x3f) hm1, getEmH_map_of_mem f _ (h &&& 0x3f) hm2]

theorem decWL7Idx_length (idxs : List ℕ) (w ds D0 ur2 bsh : ℕ) (em1 : List (ℕ × ℕ × ℕ))
    (c : ℕ × List CSeg7) :
    (decWL7Idx idxs w ds D0 ur2 bsh em1 c).length = idxs.length := by
  rcases c with ⟨phi, segs⟩
  simp [decWL7Idx, transposeSegs_length]

theorem decWL7_length (w ds D0 ur2 bsh : ℕ) (em1 : List (ℕ × ℕ × ℕ)) (c : ℕ × List CSeg7) :
    (decWL7 w ds D0 ur2 bsh em1 c).length = c.1 := by
  rcases c with ⟨phi, segs⟩
  simp [decWL7, transposeSegs_length]

theorem decWL7Idx_getD (idxs : List ℕ) (w ds D0 ur2 bsh phi : ℕ) (em1 : List (ℕ × ℕ × ℕ))
    (c : ℕ × List CSeg7) (hok : cWLLenOk phi c = true) (j : ℕ) (hj : j < idxs.length)
    (hi : idxs.getD j 0 < phi) :
    (decWL7Idx idxs w ds D0 ur2 bsh em1 c).getD j 0 =
      (decWL7 w ds D0 ur2 bsh em1 c).getD (idxs.getD j 0) 0 := by
  rcases c with ⟨phi', segs⟩
  simp only [cWLLenOk, Bool.and_eq_true] at hok
  have hphi : phi' = phi := Nat.eq_of_beq_eq_true hok.1
  subst hphi
  have hall : ∀ s ∈ segs, cSegLenOk phi' s = true := List.all_eq_true.mp hok.2
  simp only [decWL7Idx, decWL7]
  have h1 : j < (transposeSegs idxs.length (segs.map (decSeg7Idx idxs w ds D0 ur2 bsh phi' em1))).length := by
    rw [transposeSegs_length]; exact hj
  have h2 : idxs.getD j 0 < (transposeSegs phi' (segs.map (decSeg7 w ds D0 ur2 bsh phi' em1))).length := by
    rw [transposeSegs_length]; exact hi
  rw [getD_map _ _ j [] 0 h1, getD_map _ _ (idxs.getD j 0) [] 0 h2]
  rw [transposeSegs_getD _ _ j hj, transposeSegs_getD _ _ (idxs.getD j 0) hi]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro s hs
  exact decSeg7Idx_getD idxs w ds D0 ur2 bsh phi' em1 s (hall s hs) j hj hi

theorem decTail7LvlIdx_length (idxs : List ℕ) (w k phi : ℕ) :
    ∀ (cs : List CTail7), tail7LenOk k phi cs = true →
      (decTail7LvlIdx idxs w k cs).length = idxs.length
  | [], h => by simp [tail7LenOk] at h
  | (k0, D0, ds, ur2, bsh, hdrs, cw) :: rest, h => by
    simp only [tail7LenOk] at h
    simp only [decTail7LvlIdx]
    by_cases hk : Nat.beq k0 k = true
    · simp only [hk, ↓reduceIte] at h ⊢
      by_cases h1 : Nat.beq k0 1 = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h6 : Nat.ble k0 6 = true
          · simp [h6, decWL7Idx_length]
          · simp [h6, decWL7Idx_length]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        exact decTail7LvlIdx_length idxs w k phi rest h

theorem lookupRawGrp_decTail7_length (w k phi : ℕ) :
    ∀ (cs : List CTail7), tail7LenOk k phi cs = true →
      ((lookupRawGrp k (decTail7 w cs)).getD []).length = phi
  | [], h => by simp [tail7LenOk] at h
  | (k0, D0, ds, ur2, bsh, hdrs, cw) :: rest, h => by
    simp only [tail7LenOk] at h
    simp only [decTail7, List.map_cons]
    by_cases hk : Nat.beq k0 k = true
    · have hk_eq : k0 = k := Nat.eq_of_beq_eq_true hk
      subst hk_eq
      simp only [hk, ↓reduceIte] at h
      by_cases h1 : Nat.beq k0 1 = true
      · simp only [h1, ↓reduceIte] at h ⊢
        have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
        subst h1_eq
        simp [lookupRawGrp, Nat.eq_of_beq_eq_true h]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h6 : Nat.ble k0 6 = true
          · simp only [h6, ↓reduceIte, Bool.and_eq_true] at h ⊢
            have hhl : hdrs.length = phi := Nat.eq_of_beq_eq_true h.1
            have hcl : cw.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h.2).1
            simp [lookupRawGrp, decWL7_length, hhl, hcl]
          · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hcl : cw.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
            simp [lookupRawGrp, decWL7_length, hcl]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have hne : k0 ≠ k := fun heq => hk (heq ▸ Nat.beq_refl _)
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : Nat.beq k0 1 = true
        · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
          subst h1_eq
          simp only [h1, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact lookupRawGrp_decTail7_length w k phi rest h
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte]
          by_cases h6 : Nat.ble k0 6 = true
          · simp only [h6, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
            exact lookupRawGrp_decTail7_length w k phi rest h
          · simp only [h6, Bool.false_eq_true, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
            exact lookupRawGrp_decTail7_length w k phi rest h

theorem decTail7LvlIdx_getD (idxs : List ℕ) (w k phi : ℕ) :
    ∀ (cs : List CTail7), tail7LenOk k phi cs = true →
      ∀ j, j < idxs.length → idxs.getD j 0 < phi →
        (decTail7LvlIdx idxs w k cs).getD j [] =
          ((lookupRawGrp k (decTail7 w cs)).getD []).getD (idxs.getD j 0) []
  | [], h, _, _, _ => by simp [tail7LenOk] at h
  | (k0, D0, ds, ur2, bsh, hdrs, cw) :: rest, h, j, hj, hi => by
    simp only [tail7LenOk] at h
    simp only [decTail7LvlIdx, decTail7, List.map_cons]
    by_cases hk : Nat.beq k0 k = true
    · have hk_eq : k0 = k := Nat.eq_of_beq_eq_true hk
      subst hk_eq
      simp only [hk, ↓reduceIte] at h ⊢
      by_cases h1 : Nat.beq k0 1 = true
      · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
        subst h1_eq
        simp only [h1, ↓reduceIte, lookupRawGrp] at h ⊢
        exact getD_map (fun i => hdrs.getD i []) idxs j 0 [] hj
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          set em1 := if Nat.beq ur2 0 then [] else mkExpHF w 1 20 ds 1
          by_cases h6 : Nat.ble k0 6 = true
          · simp only [h6, ↓reduceIte, Bool.and_eq_true, lookupRawGrp] at h ⊢
            have hhl : hdrs.length = phi := Nat.eq_of_beq_eq_true h.1
            have hcl : cw.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h.2).1
            have hwl1 : j < (decWL7Idx idxs w ds D0 ur2 bsh em1 cw).length := by
              rw [decWL7Idx_length]; exact hj
            have hwl2 : idxs.getD j 0 < (decWL7 w ds D0 ur2 bsh em1 cw).length := by
              rw [decWL7_length, hcl]; exact hi
            have hz1 : j < (idxs.zip (decWL7Idx idxs w ds D0 ur2 bsh em1 cw)).length := by
              simp [decWL7Idx_length]; omega
            have hz2 : idxs.getD j 0 < (hdrs.zip (decWL7 w ds D0 ur2 bsh em1 cw)).length := by
              rw [List.length_zip, hhl, decWL7_length, hcl, min_self]; exact hi
            simp only [Option.getD_some]
            rw [getD_map _ _ j (0, 0) [] hz1, getD_map _ _ (idxs.getD j 0) ([], 0) [] hz2]
            rw [getD_zip idxs _ j 0 0 hj hwl1, getD_zip hdrs _ (idxs.getD j 0) [] 0 (by omega) hwl2]
            rw [decWL7Idx_getD idxs w ds D0 ur2 bsh phi em1 cw h.2 j hj hi]
          · simp only [h6, Bool.false_eq_true, ↓reduceIte, lookupRawGrp] at h ⊢
            have hcl : cw.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
            have hwl1 : j < (decWL7Idx idxs w ds D0 ur2 bsh em1 cw).length := by
              rw [decWL7Idx_length]; exact hj
            have hwl2 : idxs.getD j 0 < (decWL7 w ds D0 ur2 bsh em1 cw).length := by
              rw [decWL7_length, hcl]; exact hi
            simp only [Option.getD_some]
            rw [getD_map _ _ j 0 [] hwl1, getD_map _ _ (idxs.getD j 0) 0 [] hwl2]
            rw [decWL7Idx_getD idxs w ds D0 ur2 bsh phi em1 cw h j hj hi]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hne : k0 ≠ k := fun heq => hk (heq ▸ Nat.beq_refl _)
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : Nat.beq k0 1 = true
        · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
          subst h1_eq
          simp only [h1, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact decTail7LvlIdx_getD idxs w k phi rest h j hj hi
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte]
          by_cases h6 : Nat.ble k0 6 = true
          · simp only [h6, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
            exact decTail7LvlIdx_getD idxs w k phi rest h j hj hi
          · simp only [h6, Bool.false_eq_true, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
            exact decTail7LvlIdx_getD idxs w k phi rest h j hj hi

theorem decFBT7LvlIdxAux_length (k prevMask : ℕ) (hdrs : List (List ℕ)) :
    ∀ (is bS bW tS tW : List ℕ),
      bS.length = is.length → bW.length = is.length → tS.length = is.length → tW.length = is.length →
      (decFBT7LvlIdxAux k prevMask hdrs is bS bW tS tW).length = is.length
  | [], [], [], [], [], _, _, _, _ => rfl
  | _ :: ir, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4 => by
    simp only [decFBT7LvlIdxAux, List.length_cons]
    exact congrArg (· + 1) (decFBT7LvlIdxAux_length k prevMask hdrs ir bSr bWr tSr tWr
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))
  | [], _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by simp at h4

theorem decFBT7LvlIdxAux_getD (k prevMask : ℕ) (hdrs : List (List ℕ)) :
    ∀ (is bS bW tS tW : List ℕ),
      bS.length = is.length → bW.length = is.length → tS.length = is.length → tW.length = is.length →
      ∀ j, j < is.length →
        (decFBT7LvlIdxAux k prevMask hdrs is bS bW tS tW).getD j [] =
          let h := hdrs.getD (is.getD j 0) []
          let v1 := bS.getD j 0
          let v2 := bW.getD j 0
          let v3 := tS.getD j 0
          let v4 := tW.getD j 0
          let tSp := h.getD 4 0 + ((v3 &&& prevMask) <<< 25)
          let tWp := h.getD 5 0 + ((v4 &&& prevMask) <<< 25)
          h.take 4 ++ [v1 + v3, k * v1 + v2 + v4, tSp + v1, (8 - k) * tSp + tWp + v2]
  | [], [], [], [], [], _, _, _, _, _, hj => by simp at hj
  | _ :: ir, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4, 0, _ => by
    simp [decFBT7LvlIdxAux]
  | _ :: ir, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4, j + 1, hj => by
    simp only [decFBT7LvlIdxAux, List.getD_cons_succ]
    exact decFBT7LvlIdxAux_getD k prevMask hdrs ir bSr bWr tSr tWr
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      j (by simpa using hj)
  | [], _ :: _, _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _, _, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4, _, _ => by simp at h4

theorem decFBT7_go_length (k prevMask : ℕ) :
    ∀ (hdrs : List (List ℕ)) (bS bW tS tW : List ℕ),
      bS.length = hdrs.length → bW.length = hdrs.length → tS.length = hdrs.length → tW.length = hdrs.length →
      (decFBT7.go prevMask k hdrs bS bW tS tW).length = hdrs.length
  | [], [], [], [], [], _, _, _, _ => rfl
  | _ :: hs, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4 => by
    simp only [decFBT7.go, List.length_cons]
    exact congrArg (· + 1) (decFBT7_go_length k prevMask hs bSr bWr tSr tWr
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4))
  | [], _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4 => by simp at h4

theorem decFBT7_go_getD (k prevMask : ℕ) :
    ∀ (hdrs : List (List ℕ)) (bS bW tS tW : List ℕ),
      bS.length = hdrs.length → bW.length = hdrs.length → tS.length = hdrs.length → tW.length = hdrs.length →
      ∀ i, i < hdrs.length →
        (decFBT7.go prevMask k hdrs bS bW tS tW).getD i [] =
          let h := hdrs.getD i []
          let v1 := bS.getD i 0
          let v2 := bW.getD i 0
          let v3 := tS.getD i 0
          let v4 := tW.getD i 0
          let tSp := h.getD 4 0 + ((v3 &&& prevMask) <<< 25)
          let tWp := h.getD 5 0 + ((v4 &&& prevMask) <<< 25)
          h.take 4 ++ [v1 + v3, k * v1 + v2 + v4, tSp + v1, (8 - k) * tSp + tWp + v2]
  | [], [], [], [], [], _, _, _, _, _, hi => by simp at hi
  | _ :: hs, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4, 0, _ => by
    simp [decFBT7.go]
  | _ :: hs, _ :: bSr, _ :: bWr, _ :: tSr, _ :: tWr, h1, h2, h3, h4, i + 1, hi => by
    simp only [decFBT7.go, List.getD_cons_succ]
    exact decFBT7_go_getD k prevMask hs bSr bWr tSr tWr
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
      i (by simpa using hi)
  | [], _ :: _, _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3, _, _, _ => by simp at h3
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, h4, _, _ => by simp at h4

theorem decFBT7LvlIdx_length (idxs : List ℕ) (st0 ds k phi : ℕ) :
    ∀ (cs : List CFold7), fbt7LenOk k phi cs = true →
      (decFBT7LvlIdx idxs st0 ds k cs).length = idxs.length
  | [], h => by simp [fbt7LenOk] at h
  | (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) :: rest, h => by
    simp only [fbt7LenOk] at h
    simp only [decFBT7LvlIdx]
    by_cases hk : Nat.beq k0 k = true
    · simp only [hk, ↓reduceIte] at h ⊢
      by_cases h1 : Nat.beq k0 1 = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact decFBT7LvlIdxAux_length _ _ _ _ _ _ _ _
            (decWL7Idx_length _ _ _ _ _ _ _ _) (decWL7Idx_length _ _ _ _ _ _ _ _)
            (decWL7Idx_length _ _ _ _ _ _ _ _) (decWL7Idx_length _ _ _ _ _ _ _ _)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        exact decFBT7LvlIdx_length idxs st0 ds k phi rest h

theorem fbt7_all_no_r2 (cs : List CFold7) (h : cs.all (fun t => Nat.beq t.2.2.1 0) = true) :
    (cs.any fun t => !(Nat.beq t.2.2.1 0)) = false := by
  induction cs with
  | nil => rfl
  | cons a r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.any_cons, h.1, ih h.2]

theorem lookupRawGrp_decFBT7_length_aux (st0 ds k phi : ℕ) (em1 : List (ℕ × ℕ × ℕ)) :
    ∀ (cs : List CFold7), fbt7LenOk k phi cs = true →
      ((lookupRawGrp k (cs.map fun (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) =>
        if Nat.beq k0 1 then [1] :: hdrs
        else if Nat.beq k0 0 then hdrs
        else
          let d := decWL7 25 ds D0 ur2 bsh em1
          [k0] :: decFBT7.go (((1 : ℕ) <<< (25 * (nChunkW st0 * KW - 1))) - 1) k0 hdrs (d ebS) (d ebW) (d etS) (d etW)
      )).getD []).length = phi
  | [], h => by simp [fbt7LenOk] at h
  | (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) :: rest, h => by
    simp only [fbt7LenOk] at h
    simp only [List.map_cons]
    by_cases hk : Nat.beq k0 k = true
    · have hk_eq : k0 = k := Nat.eq_of_beq_eq_true hk
      subst hk_eq
      simp only [hk, ↓reduceIte] at h
      by_cases h1 : Nat.beq k0 1 = true
      · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
        subst h1_eq
        simp only [h1, ↓reduceIte, lookupRawGrp] at h ⊢
        exact Nat.eq_of_beq_eq_true h
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, lookupRawGrp] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨_, hhl⟩, h1l⟩, h2l⟩, h3l⟩, h4l⟩
          have hl : hdrs.length = phi := Nat.eq_of_beq_eq_true hhl
          have c1 : ebS.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h1l).1
          have c2 : ebW.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h2l).1
          have c3 : etS.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h3l).1
          have c4 : etW.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h4l).1
          rw [Option.getD_some, decFBT7_go_length _ _ _ _ _ _ _
            (by rw [decWL7_length, c1, hl]) (by rw [decWL7_length, c2, hl])
            (by rw [decWL7_length, c3, hl]) (by rw [decWL7_length, c4, hl])]
          exact hl
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have hne : k0 ≠ k := fun heq => hk (heq ▸ Nat.beq_refl _)
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : Nat.beq k0 1 = true
        · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
          subst h1_eq
          simp only [h1, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact lookupRawGrp_decFBT7_length_aux st0 ds k phi em1 rest h
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact lookupRawGrp_decFBT7_length_aux st0 ds k phi em1 rest h

theorem decFBT7LvlIdx_getD_aux (idxs : List ℕ) (st0 ds k phi : ℕ) :
    ∀ (cs : List CFold7), fbt7LenOk k phi cs = true →
      ∀ j, j < idxs.length → idxs.getD j 0 < phi →
        (decFBT7LvlIdx idxs st0 ds k cs).getD j [] =
          ((lookupRawGrp k (cs.map fun (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) =>
            if Nat.beq k0 1 then [1] :: hdrs
            else if Nat.beq k0 0 then hdrs
            else
              let d := decWL7 25 ds D0 ur2 bsh []
              [k0] :: decFBT7.go (((1 : ℕ) <<< (25 * (nChunkW st0 * KW - 1))) - 1) k0 hdrs (d ebS) (d ebW) (d etS) (d etW)
          )).getD []).getD (idxs.getD j 0) []
  | [], h, _, _, _ => by simp [fbt7LenOk] at h
  | (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) :: rest, h, j, hj, hi => by
    simp only [fbt7LenOk] at h
    simp only [decFBT7LvlIdx, List.map_cons]
    by_cases hk : Nat.beq k0 k = true
    · have hk_eq : k0 = k := Nat.eq_of_beq_eq_true hk
      subst hk_eq
      simp only [hk, ↓reduceIte] at h ⊢
      by_cases h1 : Nat.beq k0 1 = true
      · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
        subst h1_eq
        simp only [h1, ↓reduceIte, lookupRawGrp] at h ⊢
        exact getD_map (fun i => hdrs.getD i []) idxs j 0 [] hj
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h0 : Nat.beq k0 0 = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, lookupRawGrp] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨_, hhl⟩, h1l⟩, h2l⟩, h3l⟩, h4l⟩
          have hl : hdrs.length = phi := Nat.eq_of_beq_eq_true hhl
          have c1 : ebS.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h1l).1
          have c2 : ebW.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h2l).1
          have c3 : etS.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h3l).1
          have c4 : etW.1 = phi := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h4l).1
          rw [Option.getD_some]
          rw [decFBT7LvlIdxAux_getD _ _ _ _ _ _ _ _
            (decWL7Idx_length _ _ _ _ _ _ _ _) (decWL7Idx_length _ _ _ _ _ _ _ _)
            (decWL7Idx_length _ _ _ _ _ _ _ _) (decWL7Idx_length _ _ _ _ _ _ _ _) j hj]
          rw [decFBT7_go_getD _ _ _ _ _ _ _
            (by rw [decWL7_length, c1, hl]) (by rw [decWL7_length, c2, hl])
            (by rw [decWL7_length, c3, hl]) (by rw [decWL7_length, c4, hl])
            (idxs.getD j 0) (by omega)]
          rw [decWL7Idx_getD idxs 25 ds D0 ur2 bsh phi [] ebS h1l j hj hi,
              decWL7Idx_getD idxs 25 ds D0 ur2 bsh phi [] ebW h2l j hj hi,
              decWL7Idx_getD idxs 25 ds D0 ur2 bsh phi [] etS h3l j hj hi,
              decWL7Idx_getD idxs 25 ds D0 ur2 bsh phi [] etW h4l j hj hi]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hne : k0 ≠ k := fun heq => hk (heq ▸ Nat.beq_refl _)
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : Nat.beq k0 1 = true
        · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
          subst h1_eq
          simp only [h1, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact decFBT7LvlIdx_getD_aux idxs st0 ds k phi rest h j hj hi
        · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte, lookupRawGrp, hne, ↓reduceIte]
          exact decFBT7LvlIdx_getD_aux idxs st0 ds k phi rest h j hj hi

theorem decFBT7LvlIdx_getD (idxs : List ℕ) (st0 ds k phi : ℕ) (cs : List CFold7)
    (hnor2 : cs.all (fun t => Nat.beq t.2.2.1 0) = true) (hok : fbt7LenOk k phi cs = true)
    (j : ℕ) (hj : j < idxs.length) (hi : idxs.getD j 0 < phi) :
    (decFBT7LvlIdx idxs st0 ds k cs).getD j [] =
      ((lookupRawGrp k (decFBT7 st0 ds cs)).getD []).getD (idxs.getD j 0) [] := by
  have h1 := decFBT7LvlIdx_getD_aux idxs st0 ds k phi cs hok j hj hi
  simpa [decFBT7, fbt7_all_no_r2 cs hnor2] using h1

theorem lookupRawGrp_decFBT7_length (st0 ds k phi : ℕ) (cs : List CFold7)
    (hnor2 : cs.all (fun t => Nat.beq t.2.2.1 0) = true) (hok : fbt7LenOk k phi cs = true) :
    ((lookupRawGrp k (decFBT7 st0 ds cs)).getD []).length = phi := by
  have h1 := lookupRawGrp_decFBT7_length_aux st0 ds k phi [] cs hok
  simpa [decFBT7, fbt7_all_no_r2 cs hnor2] using h1

theorem lookupTail_eq_map_lookupRawGrp (st0 sh w k : ℕ) :
    ∀ (xs : List (List (List ℕ))),
      (lookupTail st0 sh w k xs).getD [] = ((lookupRawGrp k xs).getD []).map (uTail st0 sh w)
  | [] => rfl
  | ([] :: rest) => lookupTail_eq_map_lookupRawGrp st0 sh w k rest
  | ((h :: rows) :: rest) => by
    cases h with
    | nil => exact lookupTail_eq_map_lookupRawGrp st0 sh w k rest
    | cons k0 kt =>
      cases kt with
      | nil =>
        simp only [lookupTail, lookupRawGrp]
        split <;> [rfl; exact lookupTail_eq_map_lookupRawGrp st0 sh w k rest]
      | cons _ _ => exact lookupTail_eq_map_lookupRawGrp st0 sh w k rest

theorem lookupTailIdx_getD (idxs : List ℕ) (st0 sh w k phi : ℕ) (cs : List CTail7)
    (hok : tail7LenOk k phi cs = true) (j : ℕ) (hj : j < idxs.length) (hi : idxs.getD j 0 < phi) :
    (lookupTailIdx idxs st0 sh w k cs).getD j emptyLevelSum =
      ((lookupTail st0 sh w k (decTail7 w cs)).getD []).getD (idxs.getD j 0) emptyLevelSum := by
  rw [lookupTail_eq_map_lookupRawGrp]
  unfold lookupTailIdx
  have h1 : j < (decTail7LvlIdx idxs w k cs).length := by
    rw [decTail7LvlIdx_length idxs w k phi cs hok]; exact hj
  have h2 : idxs.getD j 0 < ((lookupRawGrp k (decTail7 w cs)).getD []).length := by
    rw [lookupRawGrp_decTail7_length w k phi cs hok]; exact hi
  rw [getD_map _ _ j [] emptyLevelSum h1, getD_map _ _ (idxs.getD j 0) [] emptyLevelSum h2]
  rw [decTail7LvlIdx_getD idxs w k phi cs hok j hj hi]

theorem getD_append_left {α : Type _} (xs ys : List α) (i : ℕ) (d : α) (h : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type _} (xs ys : List α) (i : ℕ) (d : α) (h : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem combC2TailIdx_getD_lo (idxs0 : List ℕ) (st0 k sh w wOut half : ℕ) (evC odC : List CTail7)
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (j : ℕ) (hj : j < idxs0.length) (hi : idxs0.getD j 0 < half) :
    (combC2TailIdx idxs0 st0 k sh w wOut evC odC).getD j emptyLevelSum =
      (combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).getD (idxs0.getD j 0) emptyLevelSum := by
  unfold combC2TailIdx combC2Tail
  dsimp only
  have hl_ev1 : (decTail7LvlIdx idxs0 w k evC).length = idxs0.length := decTail7LvlIdx_length _ _ _ _ _ hev
  have hl_od1 : (decTail7LvlIdx idxs0 w k odC).length = idxs0.length := decTail7LvlIdx_length _ _ _ _ _ hod
  have hl_ev2 : ((lookupRawGrp k (decTail7 w evC)).getD []).length = half := lookupRawGrp_decTail7_length _ _ _ _ hev
  have hl_od2 : ((lookupRawGrp k (decTail7 w odC)).getD []).length = half := lookupRawGrp_decTail7_length _ _ _ _ hod
  have hz1 : j < ((decTail7LvlIdx idxs0 w k evC).zip (decTail7LvlIdx idxs0 w k odC)).length := by
    simp [hl_ev1, hl_od1]; omega
  have hz2 : idxs0.getD j 0 < (((lookupRawGrp k (decTail7 w evC)).getD []).zip ((lookupRawGrp k (decTail7 w odC)).getD [])).length := by
    rw [List.length_zip, hl_ev2, hl_od2, min_self]; exact hi
  rw [getD_append_left _ _ j emptyLevelSum (by simp [hl_ev1, hl_od1]; omega)]
  rw [getD_append_left _ _ (idxs0.getD j 0) emptyLevelSum (by rw [List.length_map, List.length_zip, hl_ev2, hl_od2, min_self]; exact hi)]
  rw [getD_map _ _ j ([], []) emptyLevelSum hz1, getD_map _ _ (idxs0.getD j 0) ([], []) emptyLevelSum hz2]
  rw [getD_zip _ _ j [] [] (by omega) (by omega), getD_zip _ _ (idxs0.getD j 0) [] [] (by omega) (by omega)]
  rw [decTail7LvlIdx_getD idxs0 w k half evC hev j hj hi, decTail7LvlIdx_getD idxs0 w k half odC hod j hj hi]

theorem combC2TailIdx_getD_hi (idxs0 : List ℕ) (st0 k sh w wOut half : ℕ) (evC odC : List CTail7)
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (j : ℕ) (hj : j < idxs0.length) (hi : idxs0.getD j 0 < half) :
    (combC2TailIdx idxs0 st0 k sh w wOut evC odC).getD (idxs0.length + j) emptyLevelSum =
      (combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).getD (half + idxs0.getD j 0) emptyLevelSum := by
  unfold combC2TailIdx combC2Tail
  dsimp only
  have hl_ev1 : (decTail7LvlIdx idxs0 w k evC).length = idxs0.length := decTail7LvlIdx_length _ _ _ _ _ hev
  have hl_od1 : (decTail7LvlIdx idxs0 w k odC).length = idxs0.length := decTail7LvlIdx_length _ _ _ _ _ hod
  have hl_ev2 : ((lookupRawGrp k (decTail7 w evC)).getD []).length = half := lookupRawGrp_decTail7_length _ _ _ _ hev
  have hl_od2 : ((lookupRawGrp k (decTail7 w odC)).getD []).length = half := lookupRawGrp_decTail7_length _ _ _ _ hod
  have hml1 : (((decTail7LvlIdx idxs0 w k evC).zip (decTail7LvlIdx idxs0 w k odC)).map (fun p => uTailRepack st0 k sh w wOut (if w = wOut then [] else mkCompactMasks w wOut ((st0 >>> sh) * KW) 0 (KPOW + stPowOf (st0 >>> sh))) (combC2Row false (tailBiasRow st0 k sh w) p.1 p.2))).length = idxs0.length := by
    simp [hl_ev1, hl_od1]
  have hml2 : ((((lookupRawGrp k (decTail7 w evC)).getD []).zip ((lookupRawGrp k (decTail7 w odC)).getD [])).map (fun p => uTailRepack st0 k sh w wOut (if w = wOut then [] else mkCompactMasks w wOut ((st0 >>> sh) * KW) 0 (KPOW + stPowOf (st0 >>> sh))) (combC2Row false (tailBiasRow st0 k sh w) p.1 p.2))).length = half := by
    simp [hl_ev2, hl_od2]
  have hz1 : j < ((decTail7LvlIdx idxs0 w k evC).zip (decTail7LvlIdx idxs0 w k odC)).length := by
    simp [hl_ev1, hl_od1]; omega
  have hz2 : idxs0.getD j 0 < (((lookupRawGrp k (decTail7 w evC)).getD []).zip ((lookupRawGrp k (decTail7 w odC)).getD [])).length := by
    rw [List.length_zip, hl_ev2, hl_od2, min_self]; exact hi
  rw [getD_append_right _ _ (idxs0.length + j) emptyLevelSum (by omega), hml1, Nat.add_sub_cancel_left]
  rw [getD_append_right _ _ (half + idxs0.getD j 0) emptyLevelSum (by omega), hml2, Nat.add_sub_cancel_left]
  rw [getD_map _ _ j ([], []) emptyLevelSum hz1, getD_map _ _ (idxs0.getD j 0) ([], []) emptyLevelSum hz2]
  rw [getD_zip _ _ j [] [] (by omega) (by omega), getD_zip _ _ (idxs0.getD j 0) [] [] (by omega) (by omega)]
  rw [decTail7LvlIdx_getD idxs0 w k half evC hev j hj hi, decTail7LvlIdx_getD idxs0 w k half odC hod j hj hi]

theorem combC2Fold8Idx_getD_lo (idxs0 : List ℕ) (st0 k sh w ds half : ℕ) (evC odC : List CFold7)
    (hevR : evC.all (fun t => Nat.beq t.2.2.1 0) = true) (hodR : odC.all (fun t => Nat.beq t.2.2.1 0) = true)
    (hev : fbt7LenOk k half evC = true) (hod : fbt7LenOk k half odC = true)
    (j : ℕ) (hj : j < idxs0.length) (hi : idxs0.getD j 0 < half) :
    (combC2Fold8Idx idxs0 st0 k sh w ds evC odC).getD j emptyFoldSum =
      (combC2Fold8 st0 k sh w (decFBT7 st0 ds evC) (decFBT7 st0 ds odC)).getD (idxs0.getD j 0) emptyFoldSum := by
  unfold combC2Fold8Idx combC2Fold8
  dsimp only
  have hl_ev1 : (decFBT7LvlIdx idxs0 st0 ds k evC).length = idxs0.length := decFBT7LvlIdx_length _ _ _ _ _ _ hev
  have hl_od1 : (decFBT7LvlIdx idxs0 st0 ds k odC).length = idxs0.length := decFBT7LvlIdx_length _ _ _ _ _ _ hod
  have hl_ev2 : ((lookupRawGrp k (decFBT7 st0 ds evC)).getD []).length = half := lookupRawGrp_decFBT7_length _ _ _ _ _ hevR hev
  have hl_od2 : ((lookupRawGrp k (decFBT7 st0 ds odC)).getD []).length = half := lookupRawGrp_decFBT7_length _ _ _ _ _ hodR hod
  have hz1 : j < ((decFBT7LvlIdx idxs0 st0 ds k evC).zip (decFBT7LvlIdx idxs0 st0 ds k odC)).length := by
    simp [hl_ev1, hl_od1]; omega
  have hz2 : idxs0.getD j 0 < (((lookupRawGrp k (decFBT7 st0 ds evC)).getD []).zip ((lookupRawGrp k (decFBT7 st0 ds odC)).getD [])).length := by
    rw [List.length_zip, hl_ev2, hl_od2, min_self]; exact hi
  rw [getD_append_left _ _ j emptyFoldSum (by simp [hl_ev1, hl_od1]; omega)]
  rw [getD_append_left _ _ (idxs0.getD j 0) emptyFoldSum (by rw [List.length_map, List.length_zip, hl_ev2, hl_od2, min_self]; exact hi)]
  rw [getD_map _ _ j ([], []) emptyFoldSum hz1, getD_map _ _ (idxs0.getD j 0) ([], []) emptyFoldSum hz2]
  rw [getD_zip _ _ j [] [] (by omega) (by omega), getD_zip _ _ (idxs0.getD j 0) [] [] (by omega) (by omega)]
  rw [decFBT7LvlIdx_getD idxs0 st0 ds k half evC hevR hev j hj hi,
      decFBT7LvlIdx_getD idxs0 st0 ds k half odC hodR hod j hj hi]

theorem combC2Fold8Idx_getD_hi (idxs0 : List ℕ) (st0 k sh w ds half : ℕ) (evC odC : List CFold7)
    (hevR : evC.all (fun t => Nat.beq t.2.2.1 0) = true) (hodR : odC.all (fun t => Nat.beq t.2.2.1 0) = true)
    (hev : fbt7LenOk k half evC = true) (hod : fbt7LenOk k half odC = true)
    (j : ℕ) (hj : j < idxs0.length) (hi : idxs0.getD j 0 < half) :
    (combC2Fold8Idx idxs0 st0 k sh w ds evC odC).getD (idxs0.length + j) emptyFoldSum =
      (combC2Fold8 st0 k sh w (decFBT7 st0 ds evC) (decFBT7 st0 ds odC)).getD (half + idxs0.getD j 0) emptyFoldSum := by
  unfold combC2Fold8Idx combC2Fold8
  dsimp only
  have hl_ev1 : (decFBT7LvlIdx idxs0 st0 ds k evC).length = idxs0.length := decFBT7LvlIdx_length _ _ _ _ _ _ hev
  have hl_od1 : (decFBT7LvlIdx idxs0 st0 ds k odC).length = idxs0.length := decFBT7LvlIdx_length _ _ _ _ _ _ hod
  have hl_ev2 : ((lookupRawGrp k (decFBT7 st0 ds evC)).getD []).length = half := lookupRawGrp_decFBT7_length _ _ _ _ _ hevR hev
  have hl_od2 : ((lookupRawGrp k (decFBT7 st0 ds odC)).getD []).length = half := lookupRawGrp_decFBT7_length _ _ _ _ _ hodR hod
  have hml1 : (((decFBT7LvlIdx idxs0 st0 ds k evC).zip (decFBT7LvlIdx idxs0 st0 ds k odC)).map (fun p => uFold8 st0 (combC2Row false (fold8Row st0 k w (repW (8 * w) KW (((1 : ℕ) <<< w) - 1)) (mkCompactMasks (8 * w) 25 KW 0 KPOW) (tailBiasRow st0 k sh w)) p.1 p.2))).length = idxs0.length := by
    simp [hl_ev1, hl_od1]
  have hml2 : ((((lookupRawGrp k (decFBT7 st0 ds evC)).getD []).zip ((lookupRawGrp k (decFBT7 st0 ds odC)).getD [])).map (fun p => uFold8 st0 (combC2Row false (fold8Row st0 k w (repW (8 * w) KW (((1 : ℕ) <<< w) - 1)) (mkCompactMasks (8 * w) 25 KW 0 KPOW) (tailBiasRow st0 k sh w)) p.1 p.2))).length = half := by
    simp [hl_ev2, hl_od2]
  have hz1 : j < ((decFBT7LvlIdx idxs0 st0 ds k evC).zip (decFBT7LvlIdx idxs0 st0 ds k odC)).length := by
    simp [hl_ev1, hl_od1]; omega
  have hz2 : idxs0.getD j 0 < (((lookupRawGrp k (decFBT7 st0 ds evC)).getD []).zip ((lookupRawGrp k (decFBT7 st0 ds odC)).getD [])).length := by
    rw [List.length_zip, hl_ev2, hl_od2, min_self]; exact hi
  rw [getD_append_right _ _ (idxs0.length + j) emptyFoldSum (by omega), hml1, Nat.add_sub_cancel_left]
  rw [getD_append_right _ _ (half + idxs0.getD j 0) emptyFoldSum (by omega), hml2, Nat.add_sub_cancel_left]
  rw [getD_map _ _ j ([], []) emptyFoldSum hz1, getD_map _ _ (idxs0.getD j 0) ([], []) emptyFoldSum hz2]
  rw [getD_zip _ _ j [] [] (by omega) (by omega), getD_zip _ _ (idxs0.getD j 0) [] [] (by omega) (by omega)]
  rw [decFBT7LvlIdx_getD idxs0 st0 ds k half evC hevR hev j hj hi,
      decFBT7LvlIdx_getD idxs0 st0 ds k half odC hodR hod j hj hi]


end CompSlice
end EvenEightA524

namespace EvenEightA524
namespace CompSlice
open HistSieve RowSieve FastUnpack PowerEngine Stream Comp

theorem checkClassSliceLoop_append (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk)
    (preps : List ChunkPrep) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (h1Totals : List ℕ) (l1 : List LevelSum)
    (s2 s3 s4 s5 s6 s7 : List LevelSum) :
    ∀ (xs ys : List ℕ) (j : ℕ),
      checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 (xs ++ ys) j = true →
      checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 xs j = true ∧
      checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 ys (j + xs.length) = true
  | [], ys, j, h => by simpa [checkClassSliceLoop] using h
  | c :: cs, ys, j, h => by
    simp only [List.cons_append, checkClassSliceLoop] at h ⊢
    split at h
    · rename_i h1
      simp only [h1, ↓reduceIte]
      have ⟨ha, hb⟩ := checkClassSliceLoop_append sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 cs ys (j + 1) h
      exact ⟨ha, by simpa [Nat.add_assoc, Nat.add_comm 1] using hb⟩
    · simp at h

theorem checkClassSliceLoop_range (sp : ModSpec) (cm : ClassMasks6) (kcs : List KnotChunk)
    (preps : List ChunkPrep) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (h1Totals : List ℕ)
    (l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 : List LevelSum) :
    ∀ (cnt lo j : ℕ),
      (∀ t < cnt, s2.getD (j + t) emptyLevelSum = l2.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s3.getD (j + t) emptyLevelSum = l3.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s4.getD (j + t) emptyLevelSum = l4.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s5.getD (j + t) emptyLevelSum = l5.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s6.getD (j + t) emptyLevelSum = l6.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s7.getD (j + t) emptyLevelSum = l7.getD (lo + t) emptyLevelSum) →
      checkClassSliceLoop sp cm kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 (List.range' lo cnt) j = true →
      checkClassLoop sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo cnt = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | cnt + 1, lo, j, h2, h3, h4, h5, h6, h7, hloop => by
    simp only [List.range'_succ, checkClassSliceLoop, checkClassLoop] at hloop ⊢
    have e2 := h2 0 (by omega); have e3 := h3 0 (by omega); have e4 := h4 0 (by omega)
    have e5 := h5 0 (by omega); have e6 := h6 0 (by omega); have e7 := h7 0 (by omega)
    simp only [Nat.add_zero] at e2 e3 e4 e5 e6 e7
    have h1eq : checkOneClassAt sp cm kcs preps logDs h1Totals (l1.getD lo emptyLevelSum)
        (s2.getD j emptyLevelSum) (s3.getD j emptyLevelSum) (s4.getD j emptyLevelSum)
        (s5.getD j emptyLevelSum) (s6.getD j emptyLevelSum) (s7.getD j emptyLevelSum) lo =
      checkOneClass sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 lo := by
      rw [e2, e3, e4, e5, e6, e7]; rfl
    rw [h1eq] at hloop
    split at hloop
    · rename_i hok
      simp only [hok, ↓reduceIte]
      exact checkClassSliceLoop_range sp cm kcs preps logDs h1Totals l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7
        cnt (lo + 1) (j + 1)
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h2 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h3 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h4 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h5 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h6 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h7 (t + 1) (by omega))
        hloop
    · simp at hloop

theorem checkClassSliceAuto_of_opt {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {kcsOpt : Option (List KnotChunk)} {logDs : List (ℕ × ℤ × ℕ × ℕ)}
    {l1 s2 s3 s4 s5 s6 s7 : List LevelSum} {idxs : List ℕ}
    (hkcs : kcsOpt = buildKnotChunks sp.st0)
    (h : checkClassSliceOpt sp w2 w3 w4 w5 w6 w7 kcsOpt logDs l1 s2 s3 s4 s5 s6 s7 idxs = true) :
    checkClassSliceAuto sp w2 w3 w4 w5 w6 w7 logDs l1 s2 s3 s4 s5 s6 s7 idxs = true := by
  unfold checkClassSliceAuto; rw [← hkcs]; exact h

theorem checkClassSliceAuto_range {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 : List LevelSum}
    {lo cnt : ℕ}
    (h2 : ∀ t < cnt, s2.getD t emptyLevelSum = l2.getD (lo + t) emptyLevelSum)
    (h3 : ∀ t < cnt, s3.getD t emptyLevelSum = l3.getD (lo + t) emptyLevelSum)
    (h4 : ∀ t < cnt, s4.getD t emptyLevelSum = l4.getD (lo + t) emptyLevelSum)
    (h5 : ∀ t < cnt, s5.getD t emptyLevelSum = l5.getD (lo + t) emptyLevelSum)
    (h6 : ∀ t < cnt, s6.getD t emptyLevelSum = l6.getD (lo + t) emptyLevelSum)
    (h7 : ∀ t < cnt, s7.getD t emptyLevelSum = l7.getD (lo + t) emptyLevelSum)
    (h : checkClassSliceAuto sp w2 w3 w4 w5 w6 w7 logDs l1 s2 s3 s4 s5 s6 s7 (List.range' lo cnt) = true) :
    checkClassRangeAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo cnt = true := by
  unfold checkClassSliceAuto checkClassSliceOpt at h
  unfold checkClassRangeAuto checkClassRange
  cases hk : buildKnotChunks sp.st0 with
  | none => simp [hk] at h
  | some kcs =>
    simp only [hk] at h ⊢
    exact checkClassSliceLoop_range sp _ kcs _ logDs _ l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 cnt lo 0
      (fun t ht => by simpa using h2 t ht) (fun t ht => by simpa using h3 t ht)
      (fun t ht => by simpa using h4 t ht) (fun t ht => by simpa using h5 t ht)
      (fun t ht => by simpa using h6 t ht) (fun t ht => by simpa using h7 t ht) h

theorem checkClassSliceAuto_pair {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 : List LevelSum}
    {lo0 cnt0 lo1 cnt1 : ℕ}
    (h2a : ∀ t < cnt0, s2.getD t emptyLevelSum = l2.getD (lo0 + t) emptyLevelSum)
    (h2b : ∀ t < cnt1, s2.getD (cnt0 + t) emptyLevelSum = l2.getD (lo1 + t) emptyLevelSum)
    (h3a : ∀ t < cnt0, s3.getD t emptyLevelSum = l3.getD (lo0 + t) emptyLevelSum)
    (h3b : ∀ t < cnt1, s3.getD (cnt0 + t) emptyLevelSum = l3.getD (lo1 + t) emptyLevelSum)
    (h4a : ∀ t < cnt0, s4.getD t emptyLevelSum = l4.getD (lo0 + t) emptyLevelSum)
    (h4b : ∀ t < cnt1, s4.getD (cnt0 + t) emptyLevelSum = l4.getD (lo1 + t) emptyLevelSum)
    (h5a : ∀ t < cnt0, s5.getD t emptyLevelSum = l5.getD (lo0 + t) emptyLevelSum)
    (h5b : ∀ t < cnt1, s5.getD (cnt0 + t) emptyLevelSum = l5.getD (lo1 + t) emptyLevelSum)
    (h6a : ∀ t < cnt0, s6.getD t emptyLevelSum = l6.getD (lo0 + t) emptyLevelSum)
    (h6b : ∀ t < cnt1, s6.getD (cnt0 + t) emptyLevelSum = l6.getD (lo1 + t) emptyLevelSum)
    (h7a : ∀ t < cnt0, s7.getD t emptyLevelSum = l7.getD (lo0 + t) emptyLevelSum)
    (h7b : ∀ t < cnt1, s7.getD (cnt0 + t) emptyLevelSum = l7.getD (lo1 + t) emptyLevelSum)
    (h : checkClassSliceAuto sp w2 w3 w4 w5 w6 w7 logDs l1 s2 s3 s4 s5 s6 s7
      (List.range' lo0 cnt0 ++ List.range' lo1 cnt1) = true) :
    checkClassPairAuto sp w2 w3 w4 w5 w6 w7 logDs l1 l2 l3 l4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true := by
  unfold checkClassSliceAuto checkClassSliceOpt at h
  unfold checkClassPairAuto
  cases hk : buildKnotChunks sp.st0 with
  | none => simp [hk] at h
  | some kcs =>
    simp only [hk, Bool.and_eq_true] at h ⊢
    have ⟨ha, hb⟩ := checkClassSliceLoop_append sp _ kcs _ logDs _ l1 s2 s3 s4 s5 s6 s7
      (List.range' lo0 cnt0) (List.range' lo1 cnt1) 0 h
    simp only [List.length_range', Nat.zero_add] at hb
    refine ⟨
      checkClassSliceLoop_range sp _ kcs _ logDs _ l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 cnt0 lo0 0
        (fun t ht => by simpa using h2a t ht) (fun t ht => by simpa using h3a t ht)
        (fun t ht => by simpa using h4a t ht) (fun t ht => by simpa using h5a t ht)
        (fun t ht => by simpa using h6a t ht) (fun t ht => by simpa using h7a t ht) ha,
      checkClassSliceLoop_range sp _ kcs _ logDs _ l1 l2 l3 l4 l5 l6 l7 s2 s3 s4 s5 s6 s7 cnt1 lo1 cnt0
        h2b h3b h4b h5b h6b h7b hb⟩

theorem checkClassSliceLoopF8_append (sp : ModSpec) (cm : ClassMasks6) (e25 : List ℕ)
    (kcs : List KnotChunk) (preps : List ChunkPrep) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (h1Totals : List ℕ)
    (l1 : List LevelSum) (s2 s3 s4 : List FoldSum) (s5 s6 s7 : List LevelSum) :
    ∀ (xs ys : List ℕ) (j : ℕ),
      checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 (xs ++ ys) j = true →
      checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 xs j = true ∧
      checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 ys (j + xs.length) = true
  | [], ys, j, h => by simpa [checkClassSliceLoopF8] using h
  | c :: cs, ys, j, h => by
    simp only [List.cons_append, checkClassSliceLoopF8] at h ⊢
    split at h
    · rename_i h1
      simp only [h1, ↓reduceIte]
      have ⟨ha, hb⟩ := checkClassSliceLoopF8_append sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 cs ys (j + 1) h
      exact ⟨ha, by simpa [Nat.add_assoc, Nat.add_comm 1] using hb⟩
    · simp at h

theorem checkClassSliceLoopF8_range (sp : ModSpec) (cm : ClassMasks6) (e25 : List ℕ)
    (kcs : List KnotChunk) (preps : List ChunkPrep) (logDs : List (ℕ × ℤ × ℕ × ℕ)) (h1Totals : List ℕ)
    (l1 : List LevelSum) (fl2 fl3 fl4 : List FoldSum) (l5 l6 l7 : List LevelSum)
    (s2 s3 s4 : List FoldSum) (s5 s6 s7 : List LevelSum) :
    ∀ (cnt lo j : ℕ),
      (∀ t < cnt, s2.getD (j + t) emptyFoldSum = fl2.getD (lo + t) emptyFoldSum) →
      (∀ t < cnt, s3.getD (j + t) emptyFoldSum = fl3.getD (lo + t) emptyFoldSum) →
      (∀ t < cnt, s4.getD (j + t) emptyFoldSum = fl4.getD (lo + t) emptyFoldSum) →
      (∀ t < cnt, s5.getD (j + t) emptyLevelSum = l5.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s6.getD (j + t) emptyLevelSum = l6.getD (lo + t) emptyLevelSum) →
      (∀ t < cnt, s7.getD (j + t) emptyLevelSum = l7.getD (lo + t) emptyLevelSum) →
      checkClassSliceLoopF8 sp cm e25 kcs preps logDs h1Totals l1 s2 s3 s4 s5 s6 s7 (List.range' lo cnt) j = true →
      checkClassLoopF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 lo cnt = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | cnt + 1, lo, j, h2, h3, h4, h5, h6, h7, hloop => by
    simp only [List.range'_succ, checkClassSliceLoopF8, checkClassLoopF8] at hloop ⊢
    have e2 := h2 0 (by omega); have e3 := h3 0 (by omega); have e4 := h4 0 (by omega)
    have e5 := h5 0 (by omega); have e6 := h6 0 (by omega); have e7 := h7 0 (by omega)
    simp only [Nat.add_zero] at e2 e3 e4 e5 e6 e7
    have h1eq : checkOneClassF8At sp cm e25 kcs preps logDs h1Totals (l1.getD lo emptyLevelSum)
        (s2.getD j emptyFoldSum) (s3.getD j emptyFoldSum) (s4.getD j emptyFoldSum)
        (s5.getD j emptyLevelSum) (s6.getD j emptyLevelSum) (s7.getD j emptyLevelSum) lo =
      checkOneClassF8 sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7 lo := by
      rw [e2, e3, e4, e5, e6, e7]; rfl
    rw [h1eq] at hloop
    split at hloop
    · rename_i hok
      simp only [hok, ↓reduceIte]
      exact checkClassSliceLoopF8_range sp cm e25 kcs preps logDs h1Totals l1 fl2 fl3 fl4 l5 l6 l7
        s2 s3 s4 s5 s6 s7 cnt (lo + 1) (j + 1)
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h2 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h3 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h4 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h5 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h6 (t + 1) (by omega))
        (fun t ht => by simpa [Nat.add_assoc, Nat.add_comm 1] using h7 (t + 1) (by omega))
        hloop
    · simp at hloop

theorem checkClassSliceAutoF8_pair {sp : ModSpec} {w2 w3 w4 w5 w6 w7 : ℕ}
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {l1 : List LevelSum}
    {fl2 fl3 fl4 : List FoldSum} {l5 l6 l7 : List LevelSum}
    {s2 s3 s4 : List FoldSum} {s5 s6 s7 : List LevelSum}
    {lo0 cnt0 lo1 cnt1 : ℕ}
    (h2a : ∀ t < cnt0, s2.getD t emptyFoldSum = fl2.getD (lo0 + t) emptyFoldSum)
    (h2b : ∀ t < cnt1, s2.getD (cnt0 + t) emptyFoldSum = fl2.getD (lo1 + t) emptyFoldSum)
    (h3a : ∀ t < cnt0, s3.getD t emptyFoldSum = fl3.getD (lo0 + t) emptyFoldSum)
    (h3b : ∀ t < cnt1, s3.getD (cnt0 + t) emptyFoldSum = fl3.getD (lo1 + t) emptyFoldSum)
    (h4a : ∀ t < cnt0, s4.getD t emptyFoldSum = fl4.getD (lo0 + t) emptyFoldSum)
    (h4b : ∀ t < cnt1, s4.getD (cnt0 + t) emptyFoldSum = fl4.getD (lo1 + t) emptyFoldSum)
    (h5a : ∀ t < cnt0, s5.getD t emptyLevelSum = l5.getD (lo0 + t) emptyLevelSum)
    (h5b : ∀ t < cnt1, s5.getD (cnt0 + t) emptyLevelSum = l5.getD (lo1 + t) emptyLevelSum)
    (h6a : ∀ t < cnt0, s6.getD t emptyLevelSum = l6.getD (lo0 + t) emptyLevelSum)
    (h6b : ∀ t < cnt1, s6.getD (cnt0 + t) emptyLevelSum = l6.getD (lo1 + t) emptyLevelSum)
    (h7a : ∀ t < cnt0, s7.getD t emptyLevelSum = l7.getD (lo0 + t) emptyLevelSum)
    (h7b : ∀ t < cnt1, s7.getD (cnt0 + t) emptyLevelSum = l7.getD (lo1 + t) emptyLevelSum)
    (h : checkClassSliceAutoF8 sp w2 w3 w4 w5 w6 w7 logDs l1 s2 s3 s4 s5 s6 s7
      (List.range' lo0 cnt0 ++ List.range' lo1 cnt1) = true) :
    checkClassPairAutoF8 sp w2 w3 w4 w5 w6 w7 logDs l1 fl2 fl3 fl4 l5 l6 l7 lo0 cnt0 lo1 cnt1 = true := by
  unfold checkClassSliceAutoF8 at h
  unfold checkClassPairAutoF8
  cases hk : buildKnotChunks sp.st0 with
  | none => simp [hk] at h
  | some kcs =>
    simp only [hk, Bool.and_eq_true] at h ⊢
    have ⟨ha, hb⟩ := checkClassSliceLoopF8_append sp _ _ kcs _ logDs _ l1 s2 s3 s4 s5 s6 s7
      (List.range' lo0 cnt0) (List.range' lo1 cnt1) 0 h
    simp only [List.length_range', Nat.zero_add] at hb
    refine ⟨
      checkClassSliceLoopF8_range sp _ _ kcs _ logDs _ l1 fl2 fl3 fl4 l5 l6 l7 s2 s3 s4 s5 s6 s7 cnt0 lo0 0
        (fun t ht => by simpa using h2a t ht) (fun t ht => by simpa using h3a t ht)
        (fun t ht => by simpa using h4a t ht) (fun t ht => by simpa using h5a t ht)
        (fun t ht => by simpa using h6a t ht) (fun t ht => by simpa using h7a t ht) ha,
      checkClassSliceLoopF8_range sp _ _ kcs _ logDs _ l1 fl2 fl3 fl4 l5 l6 l7 s2 s3 s4 s5 s6 s7 cnt1 lo1 cnt0
        h2b h3b h4b h5b h6b h7b hb⟩

theorem map_raw_getD {xs ys : List LevelSum} {j i : ℕ}
    (hx : j < xs.length) (hy : i < ys.length)
    (heq : xs.getD j emptyLevelSum = ys.getD i emptyLevelSum) :
    (xs.map FoldSum.raw).getD j emptyFoldSum = (ys.map FoldSum.raw).getD i emptyFoldSum := by
  rw [getD_map _ _ j emptyLevelSum emptyFoldSum hx, getD_map _ _ i emptyLevelSum emptyFoldSum hy, heq]

theorem combC2TailIdx_length (idxs0 : List ℕ) (st0 k sh w wOut half : ℕ) (evC odC : List CTail7)
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true) :
    (combC2TailIdx idxs0 st0 k sh w wOut evC odC).length = 2 * idxs0.length := by
  unfold combC2TailIdx
  simp [decTail7LvlIdx_length idxs0 w k half evC hev, decTail7LvlIdx_length idxs0 w k half odC hod]
  omega

theorem combC2Tail_length (st0 k sh w wOut half : ℕ) (evC odC : List CTail7)
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true) :
    (combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).length = 2 * half := by
  unfold combC2Tail
  simp [lookupRawGrp_decTail7_length w k half evC hev, lookupRawGrp_decTail7_length w k half odC hod]
  omega

theorem range'_getD (lo cnt t : ℕ) (ht : t < cnt) :
    (List.range' lo cnt).getD t 0 = lo + t := by
  simp [List.getD_eq_getElem?_getD, ht]

theorem lookupTailIdx_range_getD {lo cnt st0 sh w k phi : ℕ} {cs : List CTail7}
    (hok : tail7LenOk k phi cs = true) (hhi : lo + cnt ≤ phi) (t : ℕ) (ht : t < cnt) :
    (lookupTailIdx (List.range' lo cnt) st0 sh w k cs).getD t emptyLevelSum =
      ((lookupTail st0 sh w k (decTail7 w cs)).getD []).getD (lo + t) emptyLevelSum := by
  have hj : t < (List.range' lo cnt).length := by simp [ht]
  have hget : (List.range' lo cnt).getD t 0 = lo + t := range'_getD lo cnt t ht
  rw [← hget]
  exact lookupTailIdx_getD (List.range' lo cnt) st0 sh w k phi cs hok t hj (by omega)

theorem lookupTailIdx_pair_getD_lo {lo0 cnt0 lo1 cnt1 st0 sh w k phi : ℕ} {cs : List CTail7}
    (hok : tail7LenOk k phi cs = true) (hhi : lo0 + cnt0 ≤ phi) (t : ℕ) (ht : t < cnt0) :
    (lookupTailIdx (List.range' lo0 cnt0 ++ List.range' lo1 cnt1) st0 sh w k cs).getD t emptyLevelSum =
      ((lookupTail st0 sh w k (decTail7 w cs)).getD []).getD (lo0 + t) emptyLevelSum := by
  have hj : t < (List.range' lo0 cnt0 ++ List.range' lo1 cnt1).length := by simp; omega
  have hget : (List.range' lo0 cnt0 ++ List.range' lo1 cnt1).getD t 0 = lo0 + t := by
    rw [getD_append_left _ _ t 0 (by simp [ht])]; exact range'_getD lo0 cnt0 t ht
  rw [← hget]
  exact lookupTailIdx_getD _ st0 sh w k phi cs hok t hj (by omega)

theorem lookupTailIdx_pair_getD_hi {lo0 cnt0 lo1 cnt1 st0 sh w k phi : ℕ} {cs : List CTail7}
    (hok : tail7LenOk k phi cs = true) (hhi : lo1 + cnt1 ≤ phi) (t : ℕ) (ht : t < cnt1) :
    (lookupTailIdx (List.range' lo0 cnt0 ++ List.range' lo1 cnt1) st0 sh w k cs).getD (cnt0 + t) emptyLevelSum =
      ((lookupTail st0 sh w k (decTail7 w cs)).getD []).getD (lo1 + t) emptyLevelSum := by
  have hj : cnt0 + t < (List.range' lo0 cnt0 ++ List.range' lo1 cnt1).length := by simp; omega
  have hget : (List.range' lo0 cnt0 ++ List.range' lo1 cnt1).getD (cnt0 + t) 0 = lo1 + t := by
    rw [getD_append_right _ _ (cnt0 + t) 0 (by simp)]; simp only [List.length_range', Nat.add_sub_cancel_left]
    exact range'_getD lo1 cnt1 t ht
  rw [← hget]
  exact lookupTailIdx_getD _ st0 sh w k phi cs hok (cnt0 + t) hj (by omega)

theorem combC2TailIdx_range_getD_lo {lo0 cnt0 st0 k sh w wOut half : ℕ} {evC odC : List CTail7}
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    (combC2TailIdx (List.range' lo0 cnt0) st0 k sh w wOut evC odC).getD t emptyLevelSum =
      (combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).getD (lo0 + t) emptyLevelSum := by
  have hj : t < (List.range' lo0 cnt0).length := by simp [ht]
  have hget : (List.range' lo0 cnt0).getD t 0 = lo0 + t := range'_getD lo0 cnt0 t ht
  rw [← hget]
  exact combC2TailIdx_getD_lo (List.range' lo0 cnt0) st0 k sh w wOut half evC odC hev hod t hj (by omega)

theorem combC2TailIdx_range_getD_hi {lo0 cnt0 st0 k sh w wOut half : ℕ} {evC odC : List CTail7}
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    (combC2TailIdx (List.range' lo0 cnt0) st0 k sh w wOut evC odC).getD (cnt0 + t) emptyLevelSum =
      (combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).getD ((half + lo0) + t) emptyLevelSum := by
  have hj : t < (List.range' lo0 cnt0).length := by simp [ht]
  have hget : (List.range' lo0 cnt0).getD t 0 = lo0 + t := range'_getD lo0 cnt0 t ht
  have h := combC2TailIdx_getD_hi (List.range' lo0 cnt0) st0 k sh w wOut half evC odC hev hod t hj (by omega)
  rw [List.length_range', hget, ← Nat.add_assoc] at h
  exact h

theorem combC2TailIdx_raw_getD_lo {lo0 cnt0 st0 k sh w wOut half : ℕ} {evC odC : List CTail7}
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    ((combC2TailIdx (List.range' lo0 cnt0) st0 k sh w wOut evC odC).map FoldSum.raw).getD t emptyFoldSum =
      ((combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).map FoldSum.raw).getD (lo0 + t) emptyFoldSum := by
  exact map_raw_getD (by rw [combC2TailIdx_length _ _ _ _ _ _ half _ _ hev hod]; simp; omega)
    (by rw [combC2Tail_length _ _ _ _ _ half _ _ hev hod]; omega)
    (combC2TailIdx_range_getD_lo hev hod hhi t ht)

theorem combC2TailIdx_raw_getD_hi {lo0 cnt0 st0 k sh w wOut half : ℕ} {evC odC : List CTail7}
    (hev : tail7LenOk k half evC = true) (hod : tail7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    ((combC2TailIdx (List.range' lo0 cnt0) st0 k sh w wOut evC odC).map FoldSum.raw).getD (cnt0 + t) emptyFoldSum =
      ((combC2Tail st0 k sh w wOut (decTail7 w evC) (decTail7 w odC)).map FoldSum.raw).getD ((half + lo0) + t) emptyFoldSum := by
  exact map_raw_getD (by rw [combC2TailIdx_length _ _ _ _ _ _ half _ _ hev hod]; simp; omega)
    (by rw [combC2Tail_length _ _ _ _ _ half _ _ hev hod]; omega)
    (combC2TailIdx_range_getD_hi hev hod hhi t ht)

theorem combC2Fold8Idx_range_getD_lo {lo0 cnt0 st0 k sh w ds half : ℕ} {evC odC : List CFold7}
    (hevR : evC.all (fun t => Nat.beq t.2.2.1 0) = true) (hodR : odC.all (fun t => Nat.beq t.2.2.1 0) = true)
    (hev : fbt7LenOk k half evC = true) (hod : fbt7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    (combC2Fold8Idx (List.range' lo0 cnt0) st0 k sh w ds evC odC).getD t emptyFoldSum =
      (combC2Fold8 st0 k sh w (decFBT7 st0 ds evC) (decFBT7 st0 ds odC)).getD (lo0 + t) emptyFoldSum := by
  have hj : t < (List.range' lo0 cnt0).length := by simp [ht]
  have hget : (List.range' lo0 cnt0).getD t 0 = lo0 + t := range'_getD lo0 cnt0 t ht
  rw [← hget]
  exact combC2Fold8Idx_getD_lo (List.range' lo0 cnt0) st0 k sh w ds half evC odC hevR hodR hev hod t hj (by omega)

theorem combC2Fold8Idx_range_getD_hi {lo0 cnt0 st0 k sh w ds half : ℕ} {evC odC : List CFold7}
    (hevR : evC.all (fun t => Nat.beq t.2.2.1 0) = true) (hodR : odC.all (fun t => Nat.beq t.2.2.1 0) = true)
    (hev : fbt7LenOk k half evC = true) (hod : fbt7LenOk k half odC = true)
    (hhi : lo0 + cnt0 ≤ half) (t : ℕ) (ht : t < cnt0) :
    (combC2Fold8Idx (List.range' lo0 cnt0) st0 k sh w ds evC odC).getD (cnt0 + t) emptyFoldSum =
      (combC2Fold8 st0 k sh w (decFBT7 st0 ds evC) (decFBT7 st0 ds odC)).getD ((half + lo0) + t) emptyFoldSum := by
  have hj : t < (List.range' lo0 cnt0).length := by simp [ht]
  have hget : (List.range' lo0 cnt0).getD t 0 = lo0 + t := range'_getD lo0 cnt0 t ht
  have h := combC2Fold8Idx_getD_hi (List.range' lo0 cnt0) st0 k sh w ds half evC odC hevR hodR hev hod t hj (by omega)
  rw [List.length_range', hget, ← Nat.add_assoc] at h
  exact h

theorem decRowOpt_len (b B : ℕ) (x : Option (List (List ZCell))) :
    ((decRowOpt b B x).getD []).length = optZLen x := by
  cases x <;> simp [decRowOpt, optZLen]

theorem decRowOptAt_eq (b B qi : ℕ) (x : Option (List (List ZCell))) :
    decRowOptAt b B qi x = ((decRowOpt b B x).getD []).getD qi [] := by
  cases x with
  | none => rfl
  | some rss =>
    simp only [decRowOptAt, decRowOpt, Option.getD_some, List.getD_eq_getElem?_getD,
               List.getElem?_map]
    cases rss[qi]? <;> rfl

theorem decRowOpt2At_eq (b B qi : ℕ) (x0 x1 : Option (List (List ZCell))) :
    decRowOpt2At b B qi x0 x1 = (((decRowOpt b B x0).getD [] ++ (decRowOpt b B x1).getD []).getD qi []) := by
  unfold decRowOpt2At
  dsimp only
  split
  · rename_i h
    rw [getD_append_left _ _ qi [] (by rw [decRowOpt_len]; exact h), decRowOptAt_eq]
  · rename_i h
    rw [getD_append_right _ _ qi [] (by rw [decRowOpt_len]; omega), decRowOpt_len, decRowOptAt_eq]

theorem decRowOpt4At_eq (b B qi : ℕ) (x0 x1 x2 x3 : Option (List (List ZCell))) :
    decRowOpt4At b B qi x0 x1 x2 x3 =
      ((decRowOpt b B x0).getD [] ++ (decRowOpt b B x1).getD [] ++
        (decRowOpt b B x2).getD [] ++ (decRowOpt b B x3).getD []).getD qi [] := by
  unfold decRowOpt4At
  have l0 := decRowOpt_len b B x0
  have l1 := decRowOpt_len b B x1
  have l2 := decRowOpt_len b B x2
  dsimp only
  simp only [List.append_assoc]
  split
  · rename_i h0
    rw [getD_append_left _ _ qi [] (by omega), decRowOptAt_eq]
  · rename_i h0
    rw [getD_append_right _ _ qi [] (by omega), l0]
    split
    · rename_i h1
      rw [getD_append_left _ _ (qi - optZLen x0) [] (by omega), decRowOptAt_eq]
    · rename_i h1
      rw [getD_append_right _ _ (qi - optZLen x0) [] (by omega), l1]
      split
      · rename_i h2
        rw [getD_append_left _ _ (qi - optZLen x0 - optZLen x1) [] (by omega), decRowOptAt_eq]
      · rename_i h2
        rw [getD_append_right _ _ (qi - optZLen x0 - optZLen x1) [] (by omega), l2, decRowOptAt_eq]

theorem lookupTail_eq_map (st0 sh w k : ℕ) :
    ∀ xs : List (List (List ℕ)),
      lookupTail st0 sh w k xs = (lookupRawGrp k xs).map (List.map (uTail st0 sh w))
  | [] => rfl
  | ([k0] :: rs) :: rest => by
    simp only [lookupTail, lookupRawGrp]
    split <;> simp [lookupTail_eq_map]
  | [] :: rest => by simp only [lookupTail, lookupRawGrp]; exact lookupTail_eq_map st0 sh w k rest
  | ([] :: _) :: rest => by simp only [lookupTail, lookupRawGrp]; exact lookupTail_eq_map st0 sh w k rest
  | ((_ :: _ :: _) :: _) :: rest => by simp only [lookupTail, lookupRawGrp]; exact lookupTail_eq_map st0 sh w k rest

theorem lookupRawGrp_decTail7_isSome {w k phi : ℕ} {cs : List CTail7}
    (hphi : 0 < phi) (h : tail7LenOk k phi cs = true) :
    (lookupRawGrp k (decTail7 w cs)).isSome = true := by
  have hl := lookupRawGrp_decTail7_length w k phi cs h
  cases hlr : lookupRawGrp k (decTail7 w cs) with
  | none => simp [hlr] at hl; omega
  | some _ => rfl

theorem lookupTail_decTail7_isSome {st0 sh w k phi : ℕ} {cs : List CTail7}
    (hphi : 0 < phi) (h : tail7LenOk k phi cs = true) :
    (lookupTail st0 sh w k (decTail7 w cs)).isSome = true := by
  rw [lookupTail_eq_map, Option.isSome_map]
  exact lookupRawGrp_decTail7_isSome hphi h

theorem lookupRawGrp_decFBT7_isSome {st0 ds k phi : ℕ} {cs : List CFold7}
    (hphi : 0 < phi) (hnor2 : cs.all (fun t => Nat.beq t.2.2.1 0) = true) (h : fbt7LenOk k phi cs = true) :
    (lookupRawGrp k (decFBT7 st0 ds cs)).isSome = true := by
  have hl := lookupRawGrp_decFBT7_length st0 ds k phi cs hnor2 h
  cases hlr : lookupRawGrp k (decFBT7 st0 ds cs) with
  | none => simp [hlr] at hl; omega
  | some _ => rfl

theorem lookupTail_decFBT7_isSome {st0 ds sh w k phi : ℕ} {cs : List CFold7}
    (hphi : 0 < phi) (hnor2 : cs.all (fun t => Nat.beq t.2.2.1 0) = true) (h : fbt7LenOk k phi cs = true) :
    (lookupTail st0 sh w k (decFBT7 st0 ds cs)).isSome = true := by
  rw [lookupTail_eq_map, Option.isSome_map]
  exact lookupRawGrp_decFBT7_isSome hphi hnor2 h

theorem findTail7Lvl1_eq {st0 sh w phi : ℕ} :
    ∀ {cs : List CTail7}, tail7LenOk 1 phi cs = true →
      findTail7Lvl1 st0 sh w cs = (lookupTail st0 sh w 1 (decTail7 w cs)).getD []
  | [], h => by simp [tail7LenOk] at h
  | (k0, D0, ds, ur2, bsh, hdrs, cw) :: rest, h => by
    simp only [tail7LenOk] at h
    simp only [findTail7Lvl1, decTail7, List.map_cons]
    by_cases h1 : Nat.beq k0 1 = true
    · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
      subst h1_eq
      simp only [h1, ↓reduceIte, lookupTail, Option.getD_some]
    · have hne : k0 ≠ 1 := fun heq => h1 (heq ▸ Nat.beq_refl _)
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h6 : Nat.ble k0 6 = true
        · simp only [h6, ↓reduceIte, lookupTail, hne, ↓reduceIte]
          exact findTail7Lvl1_eq h
        · simp only [h6, Bool.false_eq_true, ↓reduceIte, lookupTail, hne, ↓reduceIte]
          exact findTail7Lvl1_eq h

theorem findFBT7Lvl1_eq_aux (st0 ds sh w phi : ℕ) :
    ∀ (cs : List CFold7), fbt7LenOk 1 phi cs = true →
      findFBT7Lvl1 st0 sh w cs =
        (lookupTail st0 sh w 1 (cs.map fun (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) =>
          if Nat.beq k0 1 then [1] :: hdrs
          else if Nat.beq k0 0 then hdrs
          else
            let d := decWL7 25 ds D0 ur2 bsh []
            [k0] :: decFBT7.go (((1 : ℕ) <<< (25 * (nChunkW st0 * KW - 1))) - 1) k0 hdrs (d ebS) (d ebW) (d etS) (d etW)
        )).getD []
  | [], h => by simp [fbt7LenOk] at h
  | (k0, D0, ur2, bsh, hdrs, ebS, ebW, etS, etW) :: rest, h => by
    simp only [fbt7LenOk] at h
    simp only [findFBT7Lvl1, List.map_cons]
    by_cases h1 : Nat.beq k0 1 = true
    · have h1_eq : k0 = 1 := Nat.eq_of_beq_eq_true h1
      subst h1_eq
      simp only [h1, ↓reduceIte, lookupTail, Option.getD_some]
    · have hne : k0 ≠ 1 := fun heq => h1 (heq ▸ Nat.beq_refl _)
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h0 : Nat.beq k0 0 = true
      · simp [h0] at h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        simp only [lookupTail, hne, ↓reduceIte]
        exact findFBT7Lvl1_eq_aux st0 ds sh w phi rest h

theorem findFBT7Lvl1_eq {st0 ds sh w phi : ℕ} {cs : List CFold7}
    (hnor2 : cs.all (fun t => Nat.beq t.2.2.1 0) = true) (h : fbt7LenOk 1 phi cs = true) :
    findFBT7Lvl1 st0 sh w cs = (lookupTail st0 sh w 1 (decFBT7 st0 ds cs)).getD [] := by
  have h1 := findFBT7Lvl1_eq_aux st0 ds sh w phi cs h
  simpa [decFBT7, fbt7_all_no_r2 cs hnor2] using h1

end CompSlice
end EvenEightA524
