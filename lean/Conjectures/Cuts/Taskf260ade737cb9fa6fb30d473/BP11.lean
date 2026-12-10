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
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP10

open scoped BigOperators
noncomputable section

namespace F260
namespace Stream
noncomputable section
open Finset PackedWord WheelCert HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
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


theorem lvlBatchOk_of_c2tailHalf_k1 {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBitsOf sp r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {isOdd inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 4) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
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
    have he := (evalModC2HalfOn_sound hsv hmono hlen hrows hub hsh_ge hsh3 hw16 hks_ok hinc1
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


theorem lvlBatchOk_of_c2tailHalf {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBitsOf sp r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w wOut : ℕ} {ks : List ℕ} {incE incO : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 4) (hw16 : 16 ≤ wOut) (hw20 : wOut ≤ 20)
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
      have hse' := (evalModC2HalfOn_sound hsv hmono hlen hrows hub hsh_ge hsh3 hw16' hks_ok hincE
        (summarizeTail sp.st0)).2 k evs' hk2 hme
      have hso' := (evalModC2HalfOn_sound hsv hmono hlen hrows hub hsh_ge hsh3 hw16' hks_ok hincO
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
            rcases sv_st0 hsv with hs | hs | hs | hs | hs | hs <;> rw [hs] at hst_le8 hst_ge1 ⊢ <;>
              interval_cases sh <;> simp_all [stPowOf]
          have hM_eq : (sp.st0 >>> sh) * KW = 2 ^ (KPOW + stPowOf (sp.st0 >>> sh)) := by
            conv_lhs => rw [hst_pow, show KW = 2 ^ KPOW by rfl]
            rw [← pow_add, Nat.add_comm]
          have hnc : nChunkW sp.st0 ≤ 2 ^ 10 := by
            rcases sv_st0 hsv with hs | hs | hs | hs | hs | hs <;> rw [hs] <;> decide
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
              (by omega) hle_w hM_eq (by unfold KPOW; omega) 10 (nChunkW sp.st0) _ hnc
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
end F260

namespace F260
namespace Fine35
open Finset PackedWord MicroGrid ZModEngine HistSieve RowSieve UBound FastUnpack PowerEngine F260.Stream
noncomputable section
noncomputable def polyF (r : ℝ) : ℝ := 1 + r + r ^ 2 / 2


theorem local_boundsF {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ 1 / 2048) :
    Real.exp (r - (1 / 2048 : ℝ) ^ 3 / 4) ≤ polyF r ∧ polyF r ≤ Real.exp r := by
  constructor
  · have h0 : 0 ≤ r := hr
    have hv : r ≤ 1 / 2048 := hR
    have e := Real.exp_bound (x := r) (n := 3) (by rw [abs_of_nonneg h0]; linarith) (by decide)
    have r0 := Real.add_one_le_exp (-((1 / 2048 : ℝ) ^ 3 / 4))
    have e2 : Real.exp r ≤ polyF r + r ^ 3 * 2 / 9 := by
      have h1 := (abs_le.mp e).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h1
      have ha : |r| ^ 3 = r ^ 3 := by rw [abs_of_nonneg h0]
      rw [ha] at h1
      dsimp [polyF]; linarith
    have hepos : 0 < Real.exp r := Real.exp_pos r
    rw [sub_eq_add_neg, Real.exp_add]
    have hprod := mul_le_mul_of_nonneg_left r0 hepos.le
    have hneg : Real.exp (-((1 / 2048 : ℝ) ^ 3 / 4)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have h1 := Real.exp_bound (x := r - (1 / 2048 : ℝ) ^ 3 / 4) (n := 3)
      (by rw [abs_le]; constructor <;> linarith) (by decide)
    have h1' := (abs_le.mp h1).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h1'
    have hab : |r - (1 / 2048 : ℝ) ^ 3 / 4| ≤ 1 / 2048 := by
      rw [abs_le]; constructor <;> linarith
    have hab3 : |r - (1 / 2048 : ℝ) ^ 3 / 4| ^ 3 ≤ (1 / 2048 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hab 3
    have hsq : r ^ 2 ≤ (1 / 2048 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hv 2
    dsimp [polyF]
    rw [← Real.exp_add, ← sub_eq_add_neg]
    nlinarith [h1', hab3, hsq]
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg hr 3)
    norm_num [polyF, Finset.sum_range_succ, Nat.factorial]


noncomputable def edgeValF (d b s : ℕ) : ℝ :=
  ((anchor b / 2 ^ 49 : ℕ) : ℝ) / 2 ^ 31 * polyF ((s : ℝ) / (Mf d : ℝ))

theorem Mf_sq_mul (d : ℕ) : (2 : ℝ) ^ 31 * (2 * (Mf d : ℝ) ^ 2) = (2 : ℝ) ^ (70 + 2 * d) := by
  unfold Mf
  have h1 : ((524288 * 2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ 19 * (2 : ℝ) ^ d := by push_cast; norm_num
  have h2 : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
  rw [h1, mul_pow, h2, pow_add]; ring

theorem edgeValF_eq (d b s : ℕ) :
    edgeValF d b s =
      ((((anchor b / 2 ^ 49) * (2 * Mf d ^ 2 + 2 * Mf d * s + s ^ 2) : ℕ) : ℝ)) /
        (2 : ℝ) ^ (70 + 2 * d) := by
  have hM : (Mf d : ℝ) ≠ 0 := by unfold Mf; positivity
  have hden := Mf_sq_mul d
  dsimp [edgeValF, polyF]
  rw [← hden]
  push_cast
  field_simp [hM]


theorem edgeValF_bounds (d b s : ℕ) (hb : b ≤ 59000) (hs : s ≤ Bf d) :
    Real.exp (((b : ℝ) * (Bf d : ℝ) + s) / (Mf d : ℝ) - 1 / 2684354560) ≤ edgeValF d b s + 1 / 2 ^ 30 ∧
      edgeValF d b s ≤ Real.exp (((b : ℝ) * (Bf d : ℝ) + s) / (Mf d : ℝ)) := by
  let a := anchor b
  let z := ((a / 2 ^ 49 : ℕ) : ℝ) / 2 ^ 31
  let r := (s : ℝ) / (Mf d : ℝ)
  have hMpos : (0 : ℝ) < (Mf d : ℝ) := by unfold Mf; positivity
  have hBdivM : (Bf d : ℝ) / (Mf d : ℝ) = 1 / 2048 := by
    unfold Bf Mf; push_cast; field_simp; ring
  have hsR : (s : ℝ) ≤ (Bf d : ℝ) := by exact_mod_cast hs
  have hbR : (b : ℝ) ≤ 59000 := by exact_mod_cast hb
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hR : r ≤ 1 / 2048 := by
    dsimp [r]
    calc (s : ℝ) / (Mf d : ℝ) ≤ (Bf d : ℝ) / (Mf d : ℝ) := div_le_div_of_nonneg_right hsR hMpos.le
      _ = 1 / 2048 := hBdivM
  have floorhi : ((a / 2 ^ 49 : ℕ) : ℝ) * (2 : ℝ) ^ 49 ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a (2 ^ 49)
  have floorlo : (a : ℝ) < (2 : ℝ) ^ 49 * (((a / 2 ^ 49 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ a (by decide : 0 < (2 : ℕ) ^ 49))
  have anch := anchor_interval b
  change (Q : ℝ) * _ ≤ (a : ℝ) ∧ (a : ℝ) ≤ (Q : ℝ) * _ at anch
  rw [show (Q : ℝ) = (2 : ℝ) ^ 80 by norm_num [Q]] at anch
  have al : Real.exp ((b : ℝ) * (1 / 2048 - (1 / 2048) ^ 4 / 16)) ≤ z + 1 / 2 ^ 31 := by
    dsimp [z]; linarith only [anch.1, floorlo]
  have ah : z ≤ Real.exp ((b : ℝ) / 2048) := by dsimp [z]; linarith only [anch.2, floorhi]
  have pol := local_boundsF hr hR
  have p0 : 0 ≤ polyF r := (Real.exp_pos _).le.trans pol.1
  have p2 : polyF r ≤ 2 := by
    have hsq := pow_le_pow_left₀ hr hR 2; dsimp [polyF]; linarith only [hR, hsq]
  change _ ≤ z * polyF r + _ ∧ z * polyF r ≤ _
  have expadd : ((b : ℝ) * (Bf d : ℝ) + s) / (Mf d : ℝ) = (b : ℝ) / 2048 + r := by
    dsimp [r]; rw [add_div, mul_div_assoc, hBdivM]; ring
  rw [expadd]
  constructor
  · have lt : (b : ℝ) / 2048 + r - 1 / 2684354560 ≤
        (b : ℝ) * (1 / 2048 - (1 / 2048) ^ 4 / 16) + (r - (1 / 2048) ^ 3 / 4) := by linarith only [hbR]
    refine (Real.exp_le_exp.mpr lt).trans ?_
    rw [Real.exp_add]
    have hprod := mul_le_mul al pol.1 (Real.exp_pos _).le (by dsimp [z]; positivity)
    linarith only [hprod, p2]
  · rw [Real.exp_add]
    exact mul_le_mul ah pol.2 p0 (Real.exp_pos _).le


set_option maxRecDepth 4096 in
theorem log_above_edgeF (d b s n : ℕ) (hb : b ≤ 59000) (hs : s ≤ Bf d)
    (hn : 29 ≤ n) (lo : edgeF d b s < n) :
    ((b : ℝ) * (Bf d : ℝ) + s - (2 ^ d : ℝ) / 4096) / (Mf d : ℝ) ≤ Real.log n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nn : (29 : ℝ) ≤ n := by exact_mod_cast hn
  have lo' : (anchor b / 2 ^ 49) * (2 * Mf d ^ 2 + 2 * Mf d * s + s ^ 2) < n * 2 ^ (70 + 2 * d) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (70 + 2 * d))).mp lo
  have hv : edgeValF d b s < (n : ℝ) := by
    rw [edgeValF_eq, div_lt_iff₀ (by positivity)]; exact_mod_cast lo'
  have err := Real.add_one_le_exp ((1 : ℝ) / 2 ^ 34)
  have adj : (n : ℝ) + 1 / 2 ^ 30 ≤ Real.exp (Real.log n + 1 / 2 ^ 34) := by
    rw [Real.exp_add, Real.exp_log hpos]
    linarith only [nn, mul_le_mul_of_nonneg_left err hpos.le]
  have hl := Real.exp_le_exp.mp ((edgeValF_bounds d b s hb hs).1.trans (le_trans (add_le_add_left hv.le _) adj))
  have hslack : (1 : ℝ) / 2684354560 + 1 / 2 ^ 34 ≤ ((2 ^ d : ℝ) / 4096) / (Mf d : ℝ) := by
    have h2 : ((2 ^ d : ℝ) / 4096) / (Mf d : ℝ) = 1 / (4096 * 524288) := by
      unfold Mf; push_cast; field_simp
    rw [h2]; norm_num
  have hdiv : ((b : ℝ) * (Bf d : ℝ) + s - (2 ^ d : ℝ) / 4096) / (Mf d : ℝ) =
      ((b : ℝ) * (Bf d : ℝ) + s) / (Mf d : ℝ) - ((2 ^ d : ℝ) / 4096) / (Mf d : ℝ) := sub_div ..
  linarith only [hl, hslack, hdiv]


set_option maxRecDepth 4096 in
theorem log_below_edgeF (d b s n : ℕ) (hb : b ≤ 59000) (hs : s ≤ Bf d)
    (hn : 0 < n) (hi : n ≤ edgeF d b s) :
    Real.log n ≤ ((b : ℝ) * (Bf d : ℝ) + s) / (Mf d : ℝ) := by
  apply (Real.log_le_iff_le_exp (show (0 : ℝ) < n by exact_mod_cast hn)).2
  refine le_trans ?_ (edgeValF_bounds d b s hb hs).2
  rw [edgeValF_eq, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le (Nat.two_pow_pos (70 + 2 * d))).mp hi

theorem edgeF_coarse (d b s : ℕ) : edgeF d b (2 ^ d * s) = edge b s := by
  unfold edgeF edge Mf
  have h2 : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  have hnum : 2 * (524288 * 2 ^ d) ^ 2 + 2 * (524288 * 2 ^ d) * (2 ^ d * s) + (2 ^ d * s) ^ 2 =
      (2 * 524288 ^ 2 + 2 * 524288 * s + s ^ 2) * 2 ^ (2 * d) := by
    rw [mul_pow, mul_pow, ← h2]; ring
  rw [hnum, ← mul_assoc, pow_add]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (2 * d))


theorem rawEdgeF_coarse (d j : ℕ) : rawEdgeF d (2 ^ d * j + (2 ^ d - 1)) = rawEdge j := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  have hB : Bf d = 2 ^ d * 256 := by unfold Bf; ring
  have hdiv : (2 ^ d * j + (2 ^ d - 1)) / Bf d = j / 256 := by
    rw [hB, ← Nat.div_div_eq_div_mul]
    have h1 : (2 ^ d * j + (2 ^ d - 1)) / 2 ^ d = j := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1]
  have hmod : (2 ^ d * j + (2 ^ d - 1)) % Bf d + 1 = 2 ^ d * (j % 256 + 1) := by
    have hq := Nat.div_add_mod (2 ^ d * j + (2 ^ d - 1)) (Bf d)
    have hq0 := Nat.div_add_mod j 256
    rw [hdiv] at hq
    have : 2 ^ d * 256 * (j / 256) + (2 ^ d * j + (2 ^ d - 1)) % Bf d =
        2 ^ d * 256 * (j / 256) + 2 ^ d * (j % 256) + (2 ^ d - 1) := by
      calc 2 ^ d * 256 * (j / 256) + (2 ^ d * j + (2 ^ d - 1)) % Bf d
          = Bf d * (j / 256) + (2 ^ d * j + (2 ^ d - 1)) % Bf d := by rw [hB]
        _ = 2 ^ d * j + (2 ^ d - 1) := hq
        _ = 2 ^ d * (256 * (j / 256) + j % 256) + (2 ^ d - 1) := by rw [hq0]
        _ = _ := by ring
    have hmul : 2 ^ d * (j % 256 + 1) = 2 ^ d * (j % 256) + 2 ^ d := by ring
    omega
  unfold rawEdgeF rawEdge
  rw [hdiv, hmod, edgeF_coarse]; rfl


theorem reachesF {d m : ℕ} (hm : m ≤ BCUT) : ∃ j, m ≤ endpointF d j :=
  ⟨lastF d, by
    unfold endpointF
    rw [rawEdgeF_coarse]
    exact le_min hm (hm.trans kEdgeLast.down)⟩

noncomputable def binF (d m : ℕ) : ℕ :=
  if h : m ≤ BCUT then Nat.find (reachesF (d := d) h) else lastF d

theorem binF_within {d m : ℕ} (hm : m ≤ BCUT) : m ≤ endpointF d (binF d m) := by
  simpa only [binF, dite_eq_left hm] using Nat.find_spec (reachesF (d := d) hm)

theorem binF_minimal {d m j : ℕ} (hm : m ≤ BCUT) (h : m ≤ endpointF d j) : binF d m ≤ j := by
  simpa only [binF, dite_eq_left hm] using Nat.find_min' (reachesF (d := d) hm) h

theorem binF_le_lastF {d m : ℕ} (hm : m ≤ BCUT) : binF d m ≤ lastF d :=
  binF_minimal hm (by unfold endpointF; rw [rawEdgeF_coarse]; exact le_min hm (hm.trans kEdgeLast.down))


theorem pos_indexF (d j : ℕ) :
    ((j / Bf d : ℕ) : ℝ) * (Bf d : ℝ) + ((j % Bf d + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
  have h : j / Bf d * Bf d + j % Bf d = j := Nat.div_add_mod' j (Bf d)
  exact_mod_cast (show j / Bf d * Bf d + (j % Bf d + 1) = j + 1 by omega)

theorem endpointF_upper {d j m : ℕ} (hj : j / Bf d ≤ 59000) (hm : 0 < m) (h : m ≤ endpointF d j) :
    Real.log m ≤ ((j : ℝ) + 1) / (Mf d : ℝ) := by
  have hp : m ≤ rawEdgeF d j := h.trans (min_le_right ..)
  have hBpos : 0 < Bf d := by unfold Bf; positivity
  have hmod : j % Bf d < Bf d := Nat.mod_lt j hBpos
  have he := log_below_edgeF d _ _ _ hj (by omega) hm hp
  rwa [pos_indexF d j] at he


theorem endpointF_lower {d j m : ℕ} (hj : j / Bf d ≤ 59000)
    (hm : 29 ≤ m) (ht : m ≤ BCUT) (h : endpointF d j < m) :
    ((j : ℝ) + 1 - (2 ^ d : ℝ) / 4096) / (Mf d : ℝ) ≤ Real.log m := by
  have hp : rawEdgeF d j < m := by unfold endpointF at h; omega
  have hBpos : 0 < Bf d := by unfold Bf; positivity
  have hmod : j % Bf d < Bf d := Nat.mod_lt j hBpos
  have he := log_above_edgeF d _ _ _ hj (by omega) hm hp
  rwa [pos_indexF d j] at he

theorem rawEdgeF_first_lt (d : ℕ) (hd : d ≤ 2) : rawEdgeF d (firstF d - 1) < 29 := by
  have h1 : firstF d - 1 = 2 ^ d * (first0 - 1) + (2 ^ d - 1) := by
    unfold firstF first0; interval_cases d <;> decide
  rw [h1, rawEdgeF_coarse]
  exact MicroGrid.kEdgeFirstLo.down


theorem binF_ge_firstF {d m : ℕ} (hd : d ≤ 2) (hl : 29 ≤ m) (ht : m ≤ BCUT) :
    firstF d ≤ binF d m := by
  by_contra! h
  have hBdiv : binF d m / Bf d ≤ 59000 := by
    unfold firstF first0 at h; unfold Bf; interval_cases d <;> omega
  have hlog_m := endpointF_upper hBdiv (by omega) (binF_within (d := d) ht)
  have hfirst_lt : endpointF d (firstF d - 1) < 29 :=
    lt_of_le_of_lt (min_le_right ..) (rawEdgeF_first_lt d hd)
  have hBdivF : (firstF d - 1) / Bf d ≤ 59000 := by
    unfold firstF first0 Bf; interval_cases d <;> decide
  have hlog_29 := endpointF_lower hBdivF (m := 29) (by decide) (by decide) hfirst_lt
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 29) (show (29 : ℝ) ≤ m by exact_mod_cast hl)
  have hstrict : ((binF d m : ℝ) + 1) ≤ ((firstF d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show binF d m + 1 ≤ firstF d - 1 by
      by_cases heq : binF d m = firstF d - 1
      · exfalso
        have hw := binF_within (d := d) ht
        rw [heq] at hw
        omega
      · unfold firstF first0 at h heq ⊢; interval_cases d <;> omega)
  have hMpos : (0 : ℝ) < (Mf d : ℝ) := by unfold Mf; positivity
  have h2d_le : (2 ^ d : ℝ) / 4096 < 1 := by interval_cases d <;> norm_num
  have hlt : ((binF d m : ℝ) + 1) / (Mf d : ℝ) < ((firstF d - 1 : ℕ) + 1 - (2 ^ d : ℝ) / 4096) / (Mf d : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hMpos
  linarith only [hlog_m, hlog_29, hmono, hlt]


theorem binF_bounds {d m : ℕ} (hd : d ≤ 2) (hl : 29 ≤ m) (ht : m ≤ BCUT) :
    ((binF d m : ℝ) - (2 ^ d : ℝ) / 4096) / (Mf d : ℝ) ≤ Real.log m ∧
      Real.log m ≤ ((binF d m : ℝ) + 1) / (Mf d : ℝ) := by
  have hge := binF_ge_firstF hd hl ht
  have hle := binF_le_lastF (d := d) ht
  have hp : 0 < binF d m := by unfold firstF first0 at hge; interval_cases d <;> omega
  have hprev : endpointF d (binF d m - 1) < m := by
    by_contra! h
    have := binF_minimal ht h
    omega
  have hdiv1 : (binF d m - 1) / Bf d ≤ 59000 := by
    unfold lastF last0 at hle; unfold Bf; interval_cases d <;> omega
  have hdiv2 : binF d m / Bf d ≤ 59000 := by
    unfold lastF last0 at hle; unfold Bf; interval_cases d <;> omega
  have lo := endpointF_lower hdiv1 hl ht hprev
  have hcast : ((binF d m - 1 : ℕ) : ℝ) + 1 = (binF d m : ℝ) := by
    exact_mod_cast (show binF d m - 1 + 1 = binF d m by omega)
  rw [hcast] at lo
  exact ⟨lo, endpointF_upper hdiv2 (by omega) (binF_within ht)⟩


noncomputable def lowWeightF (d k i : ℕ) : ℝ := ((i : ℝ) - (k : ℝ) * (2 ^ d : ℝ) / 4096) / (Mf d : ℝ)

noncomputable def highWeightF (d k i : ℕ) : ℝ := ((i : ℝ) + (k : ℝ)) / (Mf d : ℝ)


theorem tuple_log_boundsF {d k : ℕ} (hd : d ≤ 2) (t : Tuple BCUT k) :
    lowWeightF d k (tindex (binF d) t) ≤ Real.log (tprod t) ∧
      Real.log (tprod t) ≤ highWeightF d k (tindex (binF d) t) := by
  have hlog : Real.log (tprod t) = ∑ i, Real.log (aval (t i)) := by
    simp only [tprod, Nat.cast_prod]
    rw [Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (aval_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s := univ) (fun i _ => (binF_bounds hd (aval_ge29 (t i)) (aval_le (t i))).1)
  have hi := Finset.sum_le_sum (s := univ) (fun i _ => (binF_bounds hd (aval_ge29 (t i)) (aval_le (t i))).2)
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeightF, highWeightF, tindex, Nat.cast_sum, div_eq_mul_inv]
  constructor <;> linarith


theorem mkG20_eq (n : ℕ) : mkG20 n = word (2 ^ 128) n gLane20 := by
  induction n with
  | zero => simp [mkG20, word]
  | succ n ih => simp only [mkG20, ih, word, Finset.sum_range_succ, Nat.shiftLeft_eq, pow_mul]

theorem mkG21_eq (n : ℕ) : mkG21 n = word (2 ^ 128) n gLane21 := by
  induction n with
  | zero => simp [mkG21, word]
  | succ n ih => simp only [mkG21, ih, word, Finset.sum_range_succ, Nat.shiftLeft_eq, pow_mul]

theorem microMask512_eq : microMask512 = word (2 ^ 128) 512 (fun _ => 2 ^ 28 - 1) := by
  unfold microMask512 rad128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, show 512 * 128 = 128 * 512 by ring, pow_mul,
    ones 512 (2 ^ 128) (by decide), word_scale]
  exact word_congr fun _ _ => one_mul _


theorem microMask1024_eq : microMask1024 = word (2 ^ 128) 1024 (fun _ => 2 ^ 28 - 1) := by
  unfold microMask1024 rad128
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, show 1024 * 128 = 128 * 1024 by ring, pow_mul,
    ones 1024 (2 ^ 128) (by decide), word_scale]
  exact word_congr fun _ _ => one_mul _


theorem micro128_20_eq {b : ℕ} (hb : anchor b < 2 ^ 107) :
    micro128_20 (anchor b) = word (2 ^ 128) 512 (fun s => edgeF 1 b (s + 1)) := by
  have ha : anchor b >>> 49 < 2 ^ 58 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (hb.trans_le (by decide))
  have hg : ∀ s < 512, gLane20 s < 2 ^ 42 := fun s hs => by
    unfold gLane20
    have h1 : (s + 1) ^ 2 ≤ 512 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hprod : ∀ s < 512, gLane20 s * (anchor b >>> 49) < 2 ^ 128 := fun s hs =>
    (Nat.mul_lt_mul'' (hg s hs) ha).trans_le (by decide)
  have hedge_lt : ∀ s < 512, edgeF 1 b (s + 1) < 2 ^ 28 := fun s hs => by
    unfold edgeF Mf
    have h2 : (anchor b / 2 ^ 49) * gLane20 s < 2 ^ 58 * 2 ^ 42 := by
      rw [← Nat.shiftRight_eq_div_pow]; exact Nat.mul_lt_mul'' ha (hg s hs)
    change (anchor b / 2 ^ 49) * gLane20 s / 2 ^ 72 < 2 ^ 28
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 72)).2 (h2.trans_le (by decide))
  unfold micro128_20 g128_20
  rw [mkG20_eq 512, microMask512_eq, word_scale, word_shift_mask _ hprod (by decide : 28 + 72 ≤ 128)]
  refine word_congr fun s hs => ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_comm (gLane20 s)]
  change edgeF 1 b (s + 1) % 2 ^ 28 = edgeF 1 b (s + 1)
  exact Nat.mod_eq_of_lt (hedge_lt s hs)


theorem micro128_21_eq {b : ℕ} (hb : anchor b < 2 ^ 107) :
    micro128_21 (anchor b) = word (2 ^ 128) 1024 (fun s => edgeF 2 b (s + 1)) := by
  have ha : anchor b >>> 49 < 2 ^ 58 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (hb.trans_le (by decide))
  have hg : ∀ s < 1024, gLane21 s < 2 ^ 44 := fun s hs => by
    unfold gLane21
    have h1 : (s + 1) ^ 2 ≤ 1024 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hprod : ∀ s < 1024, gLane21 s * (anchor b >>> 49) < 2 ^ 128 := fun s hs =>
    (Nat.mul_lt_mul'' (hg s hs) ha).trans_le (by decide)
  have hedge_lt : ∀ s < 1024, edgeF 2 b (s + 1) < 2 ^ 28 := fun s hs => by
    unfold edgeF Mf
    have h2 : (anchor b / 2 ^ 49) * gLane21 s < 2 ^ 58 * 2 ^ 44 := by
      rw [← Nat.shiftRight_eq_div_pow]; exact Nat.mul_lt_mul'' ha (hg s hs)
    change (anchor b / 2 ^ 49) * gLane21 s / 2 ^ 74 < 2 ^ 28
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 74)).2 (h2.trans_le (by decide))
  unfold micro128_21 g128_21
  rw [mkG21_eq 1024, microMask1024_eq, word_scale, word_shift_mask _ hprod (by decide : 28 + 74 ≤ 128)]
  refine word_congr fun s hs => ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_comm (gLane21 s)]
  change edgeF 2 b (s + 1) % 2 ^ 28 = edgeF 2 b (s + 1)
  exact Nat.mod_eq_of_lt (hedge_lt s hs)


theorem block128_20_eq (d b0 : ℕ) (hb : ∀ t < 2 ^ d, anchor (b0 + t) < 2 ^ 107) :
    (block128_20 d (anchor b0)).1 = anchor (b0 + 2 ^ d) ∧
    (block128_20 d (anchor b0)).2 =
      word (2 ^ 128) (512 * 2 ^ d) (fun i => rawEdgeF 1 (512 * b0 + i)) := by
  induction d generalizing b0 with
  | zero =>
    simp only [block128_20, pow_zero, mul_one]
    constructor
    · simp [anchor]
    · rw [micro128_20_eq (by simpa using hb 0 (by decide))]
      refine word_congr fun s hs => ?_
      unfold rawEdgeF Bf
      have hdiv : (512 * b0 + s) / (256 * 2 ^ 1) = b0 := by omega
      have hmod : (512 * b0 + s) % (256 * 2 ^ 1) = s := by omega
      rw [hdiv, hmod]
  | succ d ih =>
    have hL := ih b0 (fun t ht => hb t (by rw [pow_succ]; omega))
    have hR := ih (b0 + 2 ^ d) (fun t ht => by
      rw [Nat.add_assoc]; exact hb (2 ^ d + t) (by rw [pow_succ]; omega))
    simp only [block128_20]
    rw [hL.1, hL.2, hR.1, hR.2]
    constructor
    · rw [Nat.add_assoc, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
    · unfold word
      rw [Nat.shiftLeft_eq, show 512 * 2 ^ (d + 1) = 512 * 2 ^ d + 512 * 2 ^ d by ring,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [show 512 * (b0 + 2 ^ d) + j = 512 * b0 + (512 * 2 ^ d + j) by ring, pow_add, mul_assoc]
      congr 1
      rw [← pow_mul (2 : ℕ) 128 (512 * 2 ^ d), show 128 * (512 * 2 ^ d) = 128 * 512 * 2 ^ d by ring]
      ring


theorem block128_21_eq (d b0 : ℕ) (hb : ∀ t < 2 ^ d, anchor (b0 + t) < 2 ^ 107) :
    (block128_21 d (anchor b0)).1 = anchor (b0 + 2 ^ d) ∧
    (block128_21 d (anchor b0)).2 =
      word (2 ^ 128) (1024 * 2 ^ d) (fun i => rawEdgeF 2 (1024 * b0 + i)) := by
  induction d generalizing b0 with
  | zero =>
    simp only [block128_21, pow_zero, mul_one]
    constructor
    · simp [anchor]
    · rw [micro128_21_eq (by simpa using hb 0 (by decide))]
      refine word_congr fun s hs => ?_
      unfold rawEdgeF Bf
      have hdiv : (1024 * b0 + s) / (256 * 2 ^ 2) = b0 := by omega
      have hmod : (1024 * b0 + s) % (256 * 2 ^ 2) = s := by omega
      rw [hdiv, hmod]
  | succ d ih =>
    have hL := ih b0 (fun t ht => hb t (by rw [pow_succ]; omega))
    have hR := ih (b0 + 2 ^ d) (fun t ht => by
      rw [Nat.add_assoc]; exact hb (2 ^ d + t) (by rw [pow_succ]; omega))
    simp only [block128_21]
    rw [hL.1, hL.2, hR.1, hR.2]
    constructor
    · rw [Nat.add_assoc, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
    · unfold word
      rw [Nat.shiftLeft_eq, show 1024 * 2 ^ (d + 1) = 1024 * 2 ^ d + 1024 * 2 ^ d by ring,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [show 1024 * (b0 + 2 ^ d) + j = 1024 * b0 + (1024 * 2 ^ d + j) by ring, pow_add, mul_assoc]
      congr 1
      rw [← pow_mul (2 : ℕ) 128 (1024 * 2 ^ d), show 128 * (1024 * 2 ^ d) = 128 * 1024 * 2 ^ d by ring]
      ring


theorem prevWord_eq_f {e : ℕ → ℕ} (he : Valid128 e) (prev : ℕ) (hprev : prev < 2 ^ 128) :
    ((W128 e <<< 128) % cap128) + prev = W128 (fun i => if i = 0 then prev else e (i - 1)) := by
  unfold W128 cap128
  rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, show 128 * NROW = 128 * (NROW - 1) + 128 by decide,
      word_split (2 ^ 128) NROW (NROW - 1) (by decide) e]
  have hlt : word (2 ^ 128) (NROW - 1) e * 2 ^ 128 < 2 ^ (128 * (NROW - 1) + 128) := by
    have hb := word_bound (2 ^ 128) (NROW - 1) e (Nat.two_pow_pos 128) (fun i hi => he i (by omega))
    rw [← pow_mul] at hb
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos 128)
  have hmul : (word (2 ^ 128) (NROW - 1) e + (2 ^ 128) ^ (NROW - 1) * word (2 ^ 128) (NROW - (NROW - 1)) (fun j => e (NROW - 1 + j))) * 2 ^ 128 =
      word (2 ^ 128) (NROW - 1) e * 2 ^ 128 +
      2 ^ (128 * (NROW - 1) + 128) * word (2 ^ 128) (NROW - (NROW - 1)) (fun j => e (NROW - 1 + j)) := by
    rw [add_mul, ← pow_mul, pow_add]; ring
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  unfold word
  conv_rhs => rw [show NROW = 1 + (NROW - 1) by decide, Finset.sum_range_add]
  simp only [Finset.sum_range_one, pow_zero, mul_one, ↓reduceIte, add_comm prev]
  refine congrArg (· + prev) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_right (by omega), show 1 + j - 1 = j by omega, pow_add, pow_one]; ring


theorem allLe128_sound_f {f g : ℕ → ℕ}
    (hf : ∀ i < NROW, f i < 2 ^ 127) (hg : ∀ i < NROW, g i < 2 ^ 127)
    (h : allLe128 (W128 f) (W128 g) = true) : ∀ i < NROW, f i ≤ g i := by
  unfold allLe128 at h; rw [beq_iff_eq, grd128_eq] at h
  exact all_le 127 NROW f g hf hg h

theorem ones128_mul_eq_f (c : ℕ) : ones128 * c = W128 (fun _ => c) := by
  rw [ones128_eq]; unfold W128; rw [word_scale]; exact word_congr fun _ _ => one_mul _


theorem word_pad_zero {B L M : ℕ} (hLM : L ≤ M) (f : ℕ → ℕ) :
    word B L f = word B M (fun t => if t < L then f t else 0) := by
  unfold word
  conv_rhs => rw [show M = L + (M - L) by omega, Finset.sum_range_add]
  have h1 : (∑ t ∈ range L, (if t < L then f t else 0) * B ^ t) = ∑ t ∈ range L, f t * B ^ t :=
    Finset.sum_congr rfl fun t ht => by rw [ite_eq_left (mem_range.mp ht)]
  have h2 : (∑ t ∈ range (M - L), (if L + t < L then f (L + t) else 0) * B ^ (L + t)) = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [ite_eq_right (by omega), zero_mul]
  rw [h1, h2, add_zero]


theorem sum_tuple1_eq_f (B : ℕ) (f : ℕ → ℕ) :
    (∑ t : Tuple B 1, f (aval (t 0))) =
      ∑ m ∈ (Icc 2 B).filter (fun m => m.Coprime W9), f m := by
  refine Finset.sum_bij (fun t _ => aval (t 0)) ?_ ?_ ?_ ?_
  · intro t _; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(t 0).prop.1, aval_le (t 0)⟩, (t 0).prop.2⟩
  · intro t1 _ t2 _ h; funext i; fin_cases i; exact Subtype.ext (Fin.ext h)
  · intro m hm
    obtain ⟨hI, hcop⟩ := mem_filter.mp hm
    obtain ⟨h2, hB⟩ := mem_Icc.mp hI
    exact ⟨fun _ => ⟨⟨m, Nat.lt_succ_of_le hB⟩, Nat.lt_of_lt_of_le Nat.one_lt_two h2, hcop⟩, mem_univ _, rfl⟩
  · intro _ _; rfl

theorem cntW9_cell_lt16_fine {q l e a : ℕ} (hq : 3 ≤ q) (hodd : Odd q) (hw : e - l ≤ 14 * q) :
    cntW9 q l e a < 16 := by
  have hp := cntW9_le_pigeon (q := q) (l := l) (e := e) (a := a) (by omega) hodd
  have hdiv : (e - l + 2 * q - 1) / (2 * q) ≤ 8 := Nat.div_le_of_le_mul (by omega)
  omega


theorem rawEdgeF_lt_28 {d j : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hj : anchor (j / Bf d) < 2 ^ 107) : rawEdgeF d j < 2 ^ 28 := by
  have ha : anchor (j / Bf d) / 2 ^ 49 < 2 ^ 58 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (hj.trans_le (by decide))
  have hs : j % Bf d + 1 ≤ Bf d := Nat.mod_lt j (by unfold Bf; positivity)
  unfold rawEdgeF edgeF
  interval_cases d
  · unfold Mf; unfold Bf at hs ⊢
    have hg : 2 * (524288 * 2 ^ 1) ^ 2 + 2 * (524288 * 2 ^ 1) * (j % (256 * 2 ^ 1) + 1) +
        (j % (256 * 2 ^ 1) + 1) ^ 2 < 2 ^ 42 := by
      have hsq : (j % (256 * 2 ^ 1) + 1) ^ 2 ≤ (256 * 2 ^ 1) ^ 2 := Nat.pow_le_pow_left hs 2
      nlinarith
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (70 + 2 * 1))).2 ((Nat.mul_lt_mul'' ha hg).trans_le (by decide))
  · unfold Mf; unfold Bf at hs ⊢
    have hg : 2 * (524288 * 2 ^ 2) ^ 2 + 2 * (524288 * 2 ^ 2) * (j % (256 * 2 ^ 2) + 1) +
        (j % (256 * 2 ^ 2) + 1) ^ 2 < 2 ^ 44 := by
      have hsq : (j % (256 * 2 ^ 2) + 1) ^ 2 ≤ (256 * 2 ^ 2) ^ 2 := Nat.pow_le_pow_left hs 2
      nlinarith
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (70 + 2 * 2))).2 ((Nat.mul_lt_mul'' ha hg).trans_le (by decide))


theorem endpointF_coarse (d j : ℕ) : endpointF d (2 ^ d * j + (2 ^ d - 1)) = endpoint0 j := by
  unfold endpointF endpoint0; rw [rawEdgeF_coarse]


theorem binF_eq_iff_Ioc {d m j : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    (hm1 : 29 ≤ m) (hm2 : m ≤ BCUT)
    (hj1 : origF d ≤ j) (hj2 : j < origF d + nRowsF d * NROW) :
    binF d m = j ↔ leftF d j < m ∧ m ≤ endpointF d j := by
  have hmono_le : ∀ u v, origF d - 1 ≤ u → u ≤ v → v < origF d + nRowsF d * NROW →
      endpointF d u ≤ endpointF d v := by
    intro u v hu huv hv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega) (by omega))
  have hjne : j ≠ 0 := by unfold origF baseOrigin at hj1; interval_cases d <;> omega
  constructor
  · intro heq
    have hw := binF_within (d := d) hm2
    rw [heq] at hw
    refine ⟨?_, hw⟩
    unfold leftF; rw [ite_eq_right hjne]
    by_contra! h
    have hm' := binF_minimal (d := d) hm2 h
    omega
  · rintro ⟨hl, hu⟩
    unfold leftF at hl; rw [ite_eq_right hjne] at hl
    have hle := binF_minimal (d := d) hm2 hu
    by_contra hne
    have hge_first := binF_ge_firstF hd2 hm1 hm2
    have hge_base : origF d - 1 ≤ binF d m := by
      unfold origF firstF baseOrigin first0 at *; interval_cases d <;> omega
    have h1 := hmono_le (binF d m) (j - 1) hge_base (by omega) (by omega)
    have h2 := binF_within (d := d) hm2
    omega


theorem cntW9_eq_countQ1F {d q a j : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    (ha : a < q) (hj1 : origF d ≤ j) (hj2 : j < origF d + nRowsF d * NROW) :
    cntW9 q (leftF d j) (endpointF d j) a = countQ q BCUT (binF d) 1 a j := by
  have hmono_le : ∀ u v, origF d - 1 ≤ u → u ≤ v → v < origF d + nRowsF d * NROW →
      endpointF d u ≤ endpointF d v := by
    intro u v hu huv hv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega) (by omega))
  have h28 : 28 ≤ leftF d j := by
    unfold leftF
    have hne : j ≠ 0 := by unfold origF baseOrigin at hj1; interval_cases d <;> omega
    rw [ite_eq_right hne]
    have h0 : endpointF d (origF d - 1) = 28 := by
      have hidx : origF d - 1 = 2 ^ d * (baseOrigin - 1) + (2 ^ d - 1) := by
        unfold origF baseOrigin; interval_cases d <;> decide
      rw [hidx, endpointF_coarse]
      have hr0 := (rowAnc_spec 0 (by decide)).2.1
      simp only [zero_mul, add_zero, rowAnc] at hr0
      unfold endpoint0; rw [← hr0]; decide
    rw [← h0]; exact hmono_le (origF d - 1) (j - 1) le_rfl (by omega) (by omega)
  unfold cntW9 countQ
  have hRHS : (∑ t : Tuple BCUT 1, if tindex (binF d) t = j ∧ Nat.mod (tprod t) q = Nat.mod a q then 1 else 0) =
      ∑ m ∈ (Icc 2 BCUT).filter (fun m => m.Coprime W9), if binF d m = j ∧ m % q = a then 1 else 0 := by
    rw [← sum_tuple1_eq_f BCUT]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tindex, tprod, Fin.sum_univ_one, Fin.prod_univ_one]
    change (if binF d (aval (t 0)) = j ∧ aval (t 0) % q = a % q then 1 else 0) = _
    simp only [Nat.mod_eq_of_lt ha]
  rw [hRHS, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  refine congrArg Finset.card (Finset.ext fun m => ?_)
  simp only [mem_filter, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hcop, hmod⟩
    have hm29 : 29 ≤ m := by omega
    have hmB : m ≤ BCUT := hu.trans (min_le_left _ _)
    exact ⟨⟨by omega, hmB⟩, hcop, (binF_eq_iff_Ioc hd1 hd2 hmono hm29 hmB hj1 hj2).mpr ⟨hl, hu⟩, hmod⟩
  · rintro ⟨⟨h2, hB⟩, hcop, hbin, hmod⟩
    have hm29 : 29 ≤ m := min_rough_W9 (by omega) hcop
    exact ⟨(binF_eq_iff_Ioc hd1 hd2 hmono hm29 hB hj1 hj2).mp hbin, hcop, hmod⟩


theorem binF_div_eq_bin0 {d m : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    (hm1 : 29 ≤ m) (hm2 : m ≤ BCUT) :
    binF d m / 2 ^ d = bin0 m := by
  have hmono_le : ∀ u v, origF d - 1 ≤ u → u ≤ v → v < origF d + nRowsF d * NROW →
      endpointF d u ≤ endpointF d v := by
    intro u v hu huv hv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega) (by omega))
  have hge := binF_ge_firstF hd2 hm1 hm2
  have hle := binF_le_lastF (d := d) hm2
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  have htop : binF d m ≤ 2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1) := by
    have := Nat.div_add_mod (binF d m) (2 ^ d)
    have := Nat.mod_lt (binF d m) hp
    omega
  have htop_lt : 2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1) < origF d + nRowsF d * NROW := by
    have hdiv_le : binF d m / 2 ^ d ≤ last0 := by
      apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
      unfold lastF at hle; linarith
    have : 2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1) ≤ lastF d := by
      unfold lastF; nlinarith
    have hlt_last : lastF d < origF d + nRowsF d * NROW := by
      unfold lastF origF nRowsF last0 baseOrigin NROW; interval_cases d <;> decide
    omega
  have hge_orig : origF d - 1 ≤ binF d m := by
    unfold origF firstF baseOrigin first0 at *; interval_cases d <;> omega
  have hle1 : bin0 m ≤ binF d m / 2 ^ d := by
    apply bin0_minimal hm2
    calc m ≤ endpointF d (binF d m) := binF_within hm2
      _ ≤ endpointF d (2 ^ d * (binF d m / 2 ^ d) + (2 ^ d - 1)) := hmono_le _ _ hge_orig htop htop_lt
      _ = endpoint0 (binF d m / 2 ^ d) := endpointF_coarse d _
  have hle2 : binF d m / 2 ^ d ≤ bin0 m := by
    have hf : binF d m ≤ 2 ^ d * bin0 m + (2 ^ d - 1) := by
      apply binF_minimal hm2
      rw [endpointF_coarse]; exact bin0_within hm2
    exact (Nat.div_le_iff_le_mul_add_pred hp).mpr (by linarith)
  omega


theorem countQ_fine_lt {d q a k s : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hmono : ∀ j, origF d - 1 ≤ j → j + 1 < origF d + nRowsF d * NROW →
      endpointF d j ≤ endpointF d (j + 1))
    (hub0 : ∀ k', 1 ≤ k' → k' ≤ 4 → ∀ s' < lenK 0 k',
      countQ 1 BCUT (binQ 0) k' 0 (k' * origQ 0 + s') < 2 ^ ub 0 k')
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hs : s < lenF d k) :
    countQ q BCUT (binF d) k a (k * origF d + s) < 2 ^ fineW k := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  have hdiv_bin : ∀ t : Tuple BCUT k,
      2 ^ d * tindex (binQ 0) t ≤ tindex (binF d) t ∧
      tindex (binF d) t ≤ 2 ^ d * tindex (binQ 0) t + k * (2 ^ d - 1) := fun t => by
    unfold tindex
    have h1 : ∀ r : Fin k, 2 ^ d * binQ 0 (aval (t r)) ≤ binF d (aval (t r)) ∧
        binF d (aval (t r)) ≤ 2 ^ d * binQ 0 (aval (t r)) + (2 ^ d - 1) := fun r => by
      have hd := binF_div_eq_bin0 hd1 hd2 hmono (aval_ge29 (t r)) (aval_le (t r))
      have hq : binQ 0 (aval (t r)) = bin0 (aval (t r)) := by simp [binQ]
      rw [hq, ← hd]
      have hdm := Nat.div_add_mod (binF d (aval (t r))) (2 ^ d)
      have hml := Nat.mod_lt (binF d (aval (t r))) hp
      omega
    constructor
    · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => (h1 r).1
    · calc ∑ r : Fin k, binF d (aval (t r))
          ≤ ∑ r : Fin k, (2 ^ d * binQ 0 (aval (t r)) + (2 ^ d - 1)) := Finset.sum_le_sum fun r _ => (h1 r).2
        _ = 2 ^ d * (∑ r : Fin k, binQ 0 (aval (t r))) + k * (2 ^ d - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let b := k * baseOrigin + s / 2 ^ d
  have hle_sum : countQ q BCUT (binF d) k a (k * origF d + s) ≤
      ∑ r ∈ range (k + 1), countQ 1 BCUT (binQ 0) k 0 (b - r) := by
    unfold countQ
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h : tindex (binF d) t = k * origF d + s ∧ Nat.mod (tprod t) q = Nat.mod a q
    · rw [ite_eq_left h]
      have hdb := hdiv_bin t
      rw [h.1] at hdb
      have horig : k * origF d = 2 ^ d * (k * baseOrigin) := by unfold origF; ring
      have hb_ge : tindex (binQ 0) t ≤ b := by
        dsimp [b]
        have hdm := Nat.div_add_mod s (2 ^ d)
        have hml := Nat.mod_lt s hp
        rw [horig] at hdb
        have : 2 ^ d * tindex (binQ 0) t ≤ 2 ^ d * (k * baseOrigin + s / 2 ^ d) + s % 2 ^ d := by linarith
        nlinarith
      have hb_lo : b ≤ tindex (binQ 0) t + k := by
        dsimp [b]
        have hdm := Nat.div_add_mod s (2 ^ d)
        rw [horig] at hdb
        have h1 : k * (2 ^ d - 1) ≤ 2 ^ d * k := by
          calc k * (2 ^ d - 1) ≤ k * 2 ^ d := Nat.mul_le_mul_left k (Nat.sub_le ..)
            _ = 2 ^ d * k := mul_comm ..
        have h2 : 2 ^ d * (k * baseOrigin + s / 2 ^ d) ≤ 2 ^ d * (tindex (binQ 0) t + k) := by
          have : 2 ^ d * (k * baseOrigin + s / 2 ^ d) ≤ 2 ^ d * (k * baseOrigin) + s := by
            rw [mul_add]; omega
          nlinarith
        exact Nat.le_of_mul_le_mul_left h2 hp
      let r0 := b - tindex (binQ 0) t
      have hr0 : r0 ∈ range (k + 1) := mem_range.mpr (by omega)
      calc (1 : ℕ) = (if tindex (binQ 0) t = b - r0 ∧ Nat.mod (tprod t) 1 = Nat.mod 0 1 then 1 else 0) := by
            rw [ite_eq_left ⟨by omega, Nat.mod_one _⟩]
        _ ≤ ∑ r ∈ range (k + 1), if tindex (binQ 0) t = b - r ∧ Nat.mod (tprod t) 1 = Nat.mod 0 1 then 1 else 0 :=
            Finset.single_le_sum (f := fun r => if tindex (binQ 0) t = b - r ∧ Nat.mod (tprod t) 1 = Nat.mod 0 1 then 1 else 0)
              (fun _ _ => Nat.zero_le _) hr0
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have heach : ∀ r ∈ range (k + 1), countQ 1 BCUT (binQ 0) k 0 (b - r) ≤ 2 ^ ub 0 k - 1 := fun r hr => by
    have hr' := mem_range.mp hr
    by_cases hlo : k * origQ 0 ≤ b - r
    · have hs' : b - r - k * origQ 0 < lenK 0 k := by
        have hlen_lt : s / 2 ^ d ≤ jhi0Const - k * baseOrigin := by
          apply (Nat.div_le_iff_le_mul_add_pred hp).mpr
          unfold lenF origF at hs
          interval_cases d
          · have : k * (2 ^ 1 * baseOrigin) = 2 * (k * baseOrigin) := by ring
            omega
          · have : k * (2 ^ 2 * baseOrigin) = 4 * (k * baseOrigin) := by ring
            omega
        unfold lenK origQ jhiQ at *
        have hne : k ≠ 1 := by omega
        rw [ite_eq_right hne]
        simp only [Nat.shiftRight_zero] at hlo ⊢
        dsimp [b] at hlo ⊢
        have hk_le : k * baseOrigin ≤ jhi0Const := by unfold baseOrigin jhi0Const; interval_cases k <;> decide
        omega
      have hlt := hub0 k (by omega) hk4 (b - r - k * origQ 0) hs'
      rw [Nat.add_sub_cancel' hlo] at hlt; omega
    · have hzero : countQ 1 BCUT (binQ 0) k 0 (b - r) = 0 := by
        unfold countQ; apply Finset.sum_eq_zero; intro t _
        rw [ite_eq_right]; rintro ⟨heq, _⟩
        have hge : k * origQ 0 ≤ tindex (binQ 0) t := by
          unfold tindex
          calc k * origQ 0 = ∑ _i : Fin k, origQ 0 := by simp
            _ ≤ ∑ i : Fin k, binQ 0 (aval (t i)) := Finset.sum_le_sum fun i _ => by
              have := bin0_ge_first0 (aval_ge29 (t i)) (aval_le (t i))
              unfold origQ binQ baseOrigin first0 at *; simp only [Nat.shiftRight_zero]; omega
        omega
      omega
  have htot : (∑ r ∈ range (k + 1), countQ 1 BCUT (binQ 0) k 0 (b - r)) ≤ (k + 1) * (2 ^ ub 0 k - 1) := by
    calc _ ≤ ∑ _r ∈ range (k + 1), (2 ^ ub 0 k - 1) := Finset.sum_le_sum heach
      _ = (k + 1) * (2 ^ ub 0 k - 1) := by simp
  have hfin : (k + 1) * (2 ^ ub 0 k - 1) < 2 ^ fineW k := by
    interval_cases k <;> decide
  omega


noncomputable def FineRowValid (d r rw : ℕ) : Prop :=
  let sp := fineSpec d
  let b := bF d r
  let cls := fineClasses d
  let F (a i : ℕ) := cntW9 sp.q (leftF d (origF d + r * NROW + i))
    (endpointF d (origF d + r * NROW + i)) a
  rw = word (2 ^ (4 * b)) NROW (pack4Fn b (F cls.1) (F cls.2.1) (F cls.2.2.1) (F cls.2.2.2)) ∧
  ∀ i < NROW, F cls.1 i < 2 ^ b ∧ F cls.2.1 i < 2 ^ b ∧ F cls.2.2.1 i < 2 ^ b ∧ F cls.2.2.2 i < 2 ^ b

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
theorem fineClasses_eq_elemIdx {d c : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hc : c < (fineSpec d).phi) :
    (if c = 0 then (fineClasses d).1 else if c = 1 then (fineClasses d).2.1
     else if c = 2 then (fineClasses d).2.2.1 else (fineClasses d).2.2.2) = elemIdx (fineSpec d) c := by
  unfold fineSpec spec5F spec3F at hc
  unfold fineSpec fineClasses spec5F spec3F
  interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hc ⊢; interval_cases c <;> decide)


theorem mapFineRows_spec {d w sm2 sm4 : ℕ} {em2 em4 : List ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hw : 16 ≤ w)
    (hsm2 : sm2 = repW 8 NROW 3) (hsm4 : sm4 = repW 16 NROW 15)
    (hem2 : em2 = mkExpandMasks w 8 15 1) (hem4 : em4 = mkExpandMasks w 16 15 1)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0))
    {c : ℕ} (hc : c < (fineSpec d).phi) :
    let sp := fineSpec d
    let out := mapFineRows d w c sm2 sm4 em2 em4 0 rows
    ∃ hl : out.length = nRowsF d,
    ∀ r (hr : r < nRowsF d), out[r]'(hl.symm ▸ hr) =
      word (2 ^ w) NROW (fun j => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (r * NROW + j))) := by
  intro sp
  have hphi4 : (fineSpec d).phi ≤ 4 := by unfold fineSpec spec5F spec3F; interval_cases d <;> decide
  have hc4 : c < 4 := lt_of_lt_of_le hc hphi4
  have ha_lt : elemIdx sp c < sp.q := by
    dsimp [sp, fineSpec, spec5F, spec3F] at hc ⊢
    interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hc ⊢; interval_cases c <;> decide)
  have hgen : ∀ (base : ℕ) (ys : List ℕ),
      base + ys.length = nRowsF d →
      (∀ i (hi : i < ys.length), ys[i] = rows.getD (base + i) 0) →
      let out := mapFineRows d w c sm2 sm4 em2 em4 base ys
      ∃ hl : out.length = ys.length,
      ∀ i (hi : i < ys.length), out[i]'(hl.symm ▸ hi) =
        word (2 ^ w) NROW (fun j => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + ((base + i) * NROW + j))) := by
    intro base ys
    induction ys generalizing base with
    | nil => intro _ _; exact ⟨by simp [mapFineRows], fun _ h => by simp at h⟩
    | cons y rest ih =>
      intro hleny hgety
      obtain ⟨hrecl, hrecg⟩ := ih (base + 1) (by simp at hleny; omega) (fun i hi => by
        have h := hgety (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        rwa [show base + 1 + i = base + (i + 1) by omega])
      refine ⟨by simp [mapFineRows, hrecl], fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [mapFineRows, List.getElem_cons_zero, add_zero]
        have hy : y = rows.getD base 0 := by simpa using hgety 0 (Nat.zero_lt_succ _)
        rw [hy]
        obtain ⟨hrw_eq, hrw_lt⟩ := hrows base (by simp at hleny; omega)
        have hN15 : NROW = 2 ^ 15 := by decide
        have hN15s : NROW = 1 <<< 15 := by decide
        have hcnt_eq : ∀ j < NROW,
            cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j))
              (if c = 0 then (fineClasses d).1 else if c = 1 then (fineClasses d).2.1
               else if c = 2 then (fineClasses d).2.2.1 else (fineClasses d).2.2.2) =
            countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (base * NROW + j)) := fun j hj => by
          rw [fineClasses_eq_elemIdx hd1 hd2 hc, add_assoc]
          refine cntW9_eq_countQ1F hd1 hd2 hmono ha_lt (by omega) ?_
          have hbr : base + 1 ≤ nRowsF d := by simp at hleny; omega
          have : (base + 1) * NROW ≤ nRowsF d * NROW := Nat.mul_le_mul_right _ hbr
          rw [add_mul, one_mul] at this; omega
        by_cases hb2 : bF d base = 2
        · rw [ite_eq_left hb2, hrw_eq, hb2, hsm2, hem2]
          have h1 := unpackClassRow_spec (b := 2) (w := w) (d := 15) (t := c) (by decide) (by omega) (by omega)
            (f0 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).1)
            (f1 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.1)
            (f2 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.1)
            (f3 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.2)
            (fun j hj => by simpa only [hb2] using hrw_lt j (hN15.symm ▸ hj))
          rw [← hN15s, ← hN15] at h1
          exact h1.trans (word_congr fun j hj => by rw [← hcnt_eq j hj]; split_ifs <;> rfl)
        · have hb4 : bF d base = 4 := by unfold bF at hb2 ⊢; interval_cases d <;> split_ifs at hb2 ⊢ <;> omega
          rw [ite_eq_right hb2, hrw_eq, hb4, hsm4, hem4]
          have h1 := unpackClassRow_spec (b := 4) (w := w) (d := 15) (t := c) (by decide) (by omega) (by omega)
            (f0 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).1)
            (f1 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.1)
            (f2 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.1)
            (f3 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.2)
            (fun j hj => by simpa only [hb4] using hrw_lt j (hN15.symm ▸ hj))
          rw [← hN15s, ← hN15] at h1
          exact h1.trans (word_congr fun j hj => by rw [← hcnt_eq j hj]; split_ifs <;> rfl)
      | succ i' =>
        simp only [mapFineRows, List.getElem_cons_succ]
        rw [hrecg i' (by simp at hi; omega), show base + 1 + i' = base + (i' + 1) by omega]
  obtain ⟨hl, hg⟩ := hgen 0 rows (by omega) (fun i hi => by simp only [zero_add]; rw [List.getD_eq_getElem _ _ hi])
  exact ⟨hl.trans hlen, fun r hr => by simpa only [zero_add] using hg r (hlen.symm ▸ hr)⟩


theorem buildFineH1With_sound {d w sm2 sm4 : ℕ} {em2 em4 : List ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hw : 16 ≤ w)
    (hsm2 : sm2 = repW 8 NROW 3) (hsm4 : sm4 = repW 16 NROW 15)
    (hem2 : em2 = mkExpandMasks w 8 15 1) (hem4 : em4 = mkExpandMasks w 16 15 1)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    let sp := fineSpec d
    let hs := buildFineH1With d w sm2 sm4 em2 em4 rows
    hs.length = sp.phi ∧
    ∀ c < sp.phi,
      hs.getD c 0 = word (2 ^ w) (nRowsF d * NROW)
        (fun s => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s)) ∧
      ∀ s < nRowsF d * NROW, countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s) < 2 ^ w := by
  intro sp hs
  have hphi4 : sp.phi ≤ 4 := by dsimp [sp, fineSpec, spec5F, spec3F]; interval_cases d <;> decide
  have ha_lt : ∀ c < sp.phi, elemIdx sp c < sp.q := fun c hc => by
    dsimp [sp, fineSpec, spec5F, spec3F] at hc ⊢
    interval_cases d <;> (simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide] at hc ⊢; interval_cases c <;> decide)
  have hmap : ∀ c (hc : c < sp.phi) (base : ℕ) (ys : List ℕ),
      base + ys.length = nRowsF d →
      (∀ i (hi : i < ys.length), ys[i] = rows.getD (base + i) 0) →
      let out := mapFineRows d w c sm2 sm4 em2 em4 base ys
      ∃ hl : out.length = ys.length,
      ∀ i (hi : i < ys.length), out[i]'(hl.symm ▸ hi) =
        word (2 ^ w) NROW (fun j => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + ((base + i) * NROW + j))) := by
    intro c hc base ys
    induction ys generalizing base with
    | nil => intro _ _; exact ⟨by simp [mapFineRows], fun _ h => by simp at h⟩
    | cons y rest ih =>
      intro hleny hgety
      obtain ⟨hrecl, hrecg⟩ := ih (base + 1) (by simp at hleny; omega) (fun i hi => by
        have h := hgety (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        rwa [show base + 1 + i = base + (i + 1) by omega])
      refine ⟨by simp [mapFineRows, hrecl], fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [mapFineRows, List.getElem_cons_zero, add_zero]
        have hy : y = rows.getD base 0 := by simpa using hgety 0 (Nat.zero_lt_succ _)
        rw [hy]
        have hfv := hrows base (by simp at hleny; omega)
        obtain ⟨hrw_eq, hrw_lt⟩ := hfv
        have hN15 : NROW = 2 ^ 15 := by decide
        have hN15s : NROW = 1 <<< 15 := by decide
        have hcnt_eq : ∀ j < NROW,
            cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j))
              (if c = 0 then (fineClasses d).1 else if c = 1 then (fineClasses d).2.1
               else if c = 2 then (fineClasses d).2.2.1 else (fineClasses d).2.2.2) =
            countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + (base * NROW + j)) := fun j hj => by
          rw [fineClasses_eq_elemIdx hd1 hd2 hc, add_assoc]
          refine cntW9_eq_countQ1F hd1 hd2 hmono (ha_lt c hc) (by omega) ?_
          have hbr : base + 1 ≤ nRowsF d := by simp at hleny; omega
          have : (base + 1) * NROW ≤ nRowsF d * NROW := Nat.mul_le_mul_right _ hbr
          rw [add_mul, one_mul] at this; omega
        by_cases hb2 : bF d base = 2
        · rw [ite_eq_left hb2, hrw_eq, hb2, hsm2, hem2]
          have h1 := unpackClassRow_spec (b := 2) (w := w) (d := 15) (t := c) (by decide) (by omega) (by omega)
            (f0 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).1)
            (f1 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.1)
            (f2 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.1)
            (f3 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.2)
            (fun j hj => by simpa only [hb2] using hrw_lt j (hN15.symm ▸ hj))
          rw [← hN15s, ← hN15] at h1
          exact h1.trans (word_congr fun j hj => by rw [← hcnt_eq j hj]; split_ifs <;> rfl)
        · have hb4 : bF d base = 4 := by unfold bF at hb2 ⊢; interval_cases d <;> split_ifs at hb2 ⊢ <;> omega
          rw [ite_eq_right hb2, hrw_eq, hb4, hsm4, hem4]
          have h1 := unpackClassRow_spec (b := 4) (w := w) (d := 15) (t := c) (by decide) (by omega) (by omega)
            (f0 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).1)
            (f1 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.1)
            (f2 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.1)
            (f3 := fun j => cntW9 sp.q (leftF d (origF d + base * NROW + j)) (endpointF d (origF d + base * NROW + j)) (fineClasses d).2.2.2)
            (fun j hj => by simpa only [hb4] using hrw_lt j (hN15.symm ▸ hj))
          rw [← hN15s, ← hN15] at h1
          exact h1.trans (word_congr fun j hj => by rw [← hcnt_eq j hj]; split_ifs <;> rfl)
      | succ i' =>
        simp only [mapFineRows, List.getElem_cons_succ]
        rw [hrecg i' (by simp at hi; omega), show base + 1 + i' = base + (i' + 1) by omega]
  have hlen_hs : hs.length = sp.phi := by dsimp only [hs, sp, buildFineH1With]; simp
  refine ⟨hlen_hs, fun c hc => ?_⟩
  dsimp only [hs, buildFineH1With]
  rw [List.getD_eq_getElem _ _ (by simp; exact hc), List.getElem_map, List.getElem_range]
  obtain ⟨hml, hmg⟩ := hmap c hc 0 rows (by omega) (fun i hi => by simp only [zero_add]; rw [List.getD_eq_getElem _ _ hi])
  have hcat := catTree_spec w NROW
    (mapFineRows d w c sm2 sm4 em2 em4 0 rows)
    (fun s => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s))
    (fun r hr => by
      have hr' : r < rows.length := hml ▸ hr
      simpa only [zero_add] using hmg r hr')
  refine ⟨by rw [hcat.2, hml, hlen], fun s hs_lt => ?_⟩
  have hfv := hrows (s / NROW) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  have hlt16 : countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s) < 16 := by
    have hdm : s / NROW * NROW + s % NROW = s := by rw [mul_comm]; exact Nat.div_add_mod s NROW
    rw [← cntW9_eq_countQ1F hd1 hd2 hmono (ha_lt c hc) (by omega) (by omega), ← hdm, ← add_assoc]
    have h4 := hfv.2 (s % NROW) (Nat.mod_lt s (by decide))
    have hble : 2 ^ bF d (s / NROW) ≤ 16 := by unfold bF; interval_cases d <;> split_ifs <;> decide
    have hsel := fineClasses_eq_elemIdx hd1 hd2 hc
    rw [← hsel]
    dsimp only [sp] at h4 ⊢
    split_ifs <;> omega
  have h2w : 16 ≤ 2 ^ w := (by decide : 16 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right (by decide) hw)
  omega


theorem buildFineH1_sound {d w : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hw : 16 ≤ w)
    (hmono : ∀ k, origF d - 1 ≤ k → k + 1 < origF d + nRowsF d * NROW →
      endpointF d k ≤ endpointF d (k + 1))
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    let sp := fineSpec d
    let hs := buildFineH1 d w rows
    hs.length = sp.phi ∧
    ∀ c < sp.phi,
      hs.getD c 0 = word (2 ^ w) (nRowsF d * NROW)
        (fun s => countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s)) ∧
      ∀ s < nRowsF d * NROW, countQ sp.q BCUT (binF d) 1 (elemIdx sp c) (origF d + s) < 2 ^ w :=
  buildFineH1With_sound hd1 hd2 hw rfl rfl rfl rfl hmono hlen hrows

noncomputable def genNatF (d q w k a : ℕ) : ℕ :=
  ∑ t : Tuple BCUT k, if Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ (tindex (binF d) t - k * origF d) else 0


theorem tindexF_ge_orig {d k : ℕ} (hd2 : d ≤ 2) (t : Tuple BCUT k) :
    k * origF d ≤ tindex (binF d) t := by
  unfold tindex
  calc k * origF d = ∑ _r : Fin k, origF d := by simp
    _ ≤ ∑ r : Fin k, binF d (aval (t r)) := Finset.sum_le_sum fun r _ => by
      have hge := binF_ge_firstF hd2 (aval_ge29 (t r)) (aval_le (t r))
      unfold origF firstF baseOrigin first0 at *; interval_cases d <;> omega


theorem genNatF_one_eq {d q w a : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    genNatF d q w 1 a =
      word (2 ^ w) (nRowsF d * NROW) (fun s => countQ q BCUT (binF d) 1 a (origF d + s)) := by
  unfold genNatF word countQ
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hge := binF_ge_firstF hd2 (aval_ge29 (t 0)) (aval_le (t 0))
  have hle := binF_le_lastF (d := d) (aval_le (t 0))
  have hlt : binF d (aval (t 0)) - origF d < nRowsF d * NROW := by
    have h1 : firstF d ≥ origF d ∧ lastF d < origF d + nRowsF d * NROW := by
      unfold origF firstF lastF nRowsF baseOrigin first0 last0 NROW; interval_cases d <;> decide
    omega
  have hge_o : origF d ≤ binF d (aval (t 0)) := by
    have h1 : origF d ≤ firstF d := by unfold origF firstF baseOrigin first0; interval_cases d <;> decide
    omega
  simp only [tindex, Fin.sum_univ_one, one_mul]
  by_cases hm : Nat.mod (tprod t) q = Nat.mod a q
  · rw [ite_eq_left hm, Finset.sum_eq_single_of_mem (binF d (aval (t 0)) - origF d) (mem_range.mpr hlt)]
    · rw [ite_eq_left ⟨by omega, hm⟩]
    · intro s _ hne; rw [ite_eq_right (fun h => hne (by omega))]
  · rw [ite_eq_right hm]; exact (Finset.sum_eq_zero fun s _ => by rw [ite_eq_right]; rintro ⟨_, h2⟩; exact hm h2).symm


theorem genNatF_mul_cyclic {d q g phi w k1 k2 : ℕ} (hd2 : d ≤ 2)
    (hq : 1 < q) (hphi : 0 < phi)
    (hpow_one : g ^ phi % q = 1)
    (hcop_g : ∀ m < phi, (g ^ m % q).Coprime q)
    (hsurj : ∀ a < q, a.Coprime q → ∃ m < phi, g ^ m % q = a)
    (hinj : ∀ m1 < phi, ∀ m2 < phi, g ^ m1 % q = g ^ m2 % q → m1 = m2)
    (m : ℕ) (hm : m < phi) :
    (∑ m1 ∈ range phi, genNatF d q w k1 (g ^ m1 % q) * genNatF d q w k2 (g ^ ((m + phi - m1) % phi) % q)) =
      genNatF d q w (k1 + k2) (g ^ m % q) := by
  have hpow_mod : ∀ e : ℕ, g ^ (e % phi) % q = g ^ e % q := fun e => by
    have hdm := Nat.div_add_mod e phi
    conv_rhs => rw [← hdm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow_one, one_pow, Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod]
  unfold genNatF
  simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := range phi) (t := (univ : Finset (Tuple BCUT k2)))]
  let splitT : Tuple BCUT (k1 + k2) → Tuple BCUT k1 × Tuple BCUT k2 := fun t =>
    (fun r => t ⟨r.val, by omega⟩, fun r => t ⟨k1 + r.val, by omega⟩)
  let joinT : Tuple BCUT k1 × Tuple BCUT k2 → Tuple BCUT (k1 + k2) := fun p r =>
    if h : r.val < k1 then p.1 ⟨r.val, h⟩ else p.2 ⟨r.val - k1, by omega⟩
  have hbij : (∑ t : Tuple BCUT (k1 + k2),
        if Nat.mod (tprod t) q = Nat.mod (g ^ m % q) q then (2 ^ w) ^ (tindex (binF d) t - (k1 + k2) * origF d) else 0) =
      ∑ t1 : Tuple BCUT k1, ∑ t2 : Tuple BCUT k2,
        if Nat.mod (tprod t1 * tprod t2) q = Nat.mod (g ^ m % q) q then
          (2 ^ w) ^ (tindex (binF d) t1 - k1 * origF d) * (2 ^ w) ^ (tindex (binF d) t2 - k2 * origF d)
        else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun t _ => splitT t) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro t1 _ t2 _ h; funext r
      by_cases hr : r.val < k1
      · exact congrFun (congrArg Prod.fst h) ⟨r.val, hr⟩
      · have he := congrFun (congrArg Prod.snd h) ⟨r.val - k1, by omega⟩
        simpa [splitT, show k1 + (r.val - k1) = r.val by omega] using he
    · intro p _; refine ⟨joinT p, mem_univ _, Prod.ext ?_ ?_⟩
      · funext r; simp [splitT, joinT, r.isLt]
      · funext r; simp [splitT, joinT]
    · intro t _
      have hpr : tprod t = tprod (splitT t).1 * tprod (splitT t).2 := by
        unfold tprod splitT; exact Fin.prod_univ_add _
      have hid : tindex (binF d) t = tindex (binF d) (splitT t).1 + tindex (binF d) (splitT t).2 := by
        unfold tindex splitT; exact Fin.sum_univ_add _
      have hge1 := tindexF_ge_orig hd2 (splitT t).1
      have hge2 := tindexF_ge_orig hd2 (splitT t).2
      rw [hpr, hid, ← pow_add, show tindex (binF d) (splitT t).1 + tindex (binF d) (splitT t).2 - (k1 + k2) * origF d =
          (tindex (binF d) (splitT t).1 - k1 * origF d) + (tindex (binF d) (splitT t).2 - k2 * origF d) by
        rw [add_mul]; omega]
  rw [hbij]
  refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  have hmod_nat : ∀ x y : ℕ, Nat.mod x y = x % y := fun _ _ => rfl
  simp only [hmod_nat, Nat.mod_mod]
  by_cases hc1 : (tprod t1 % q).Coprime q
  · by_cases hc2 : (tprod t2 % q).Coprime q
    · obtain ⟨a1, ha1, h1⟩ := hsurj (tprod t1 % q) (Nat.mod_lt _ (by omega)) hc1
      obtain ⟨a2, ha2, h2⟩ := hsurj (tprod t2 % q) (Nat.mod_lt _ (by omega)) hc2
      have hprod_eq : tprod t1 * tprod t2 % q = g ^ ((a1 + a2) % phi) % q := by
        rw [Nat.mul_mod, ← h1, ← h2, ← Nat.mul_mod, ← pow_add, hpow_mod]
      by_cases hsum : (a1 + a2) % phi = m
      · rw [Finset.sum_eq_single_of_mem a1 (mem_range.mpr ha1)]
        · have hm2 : (m + phi - a1) % phi = a2 := by
            have := Nat.div_add_mod (a1 + a2) phi
            have hq_lt : (a1 + a2) / phi < 2 := Nat.div_lt_of_lt_mul (by omega)
            have hq_le : (a1 + a2) / phi ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with h0 | h1'
            · rw [h0, mul_zero, zero_add] at this
              rw [show m + phi - a1 = phi + a2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt ha2]
            · rw [h1', mul_one] at this
              rw [show m + phi - a1 = a2 by omega, Nat.mod_eq_of_lt ha2]
          rw [hm2, h1, h2, hprod_eq, hsum]; simp
        · intro m1 hm1 hne
          rw [ite_eq_right (fun heq => hne (hinj m1 (mem_range.mp hm1) a1 ha1 (heq.symm.trans h1.symm)))]; simp
      · rw [hprod_eq, ite_eq_right (fun heq => hsum (hinj _ (Nat.mod_lt _ hphi) m hm heq))]
        refine Finset.sum_eq_zero fun m1 hm1 => ?_
        split_ifs with he1 he2
        · exfalso
          have hm1_eq : m1 = a1 := hinj m1 (mem_range.mp hm1) a1 ha1 (he1.symm.trans h1.symm)
          have hm2_eq : (m + phi - m1) % phi = a2 := hinj _ (Nat.mod_lt _ hphi) a2 ha2 (he2.symm.trans h2.symm)
          subst hm1_eq; apply hsum
          have : (m1 + (m + phi - m1) % phi) % phi = m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m1 + (m + phi - m1) = m + phi by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hm]
          rw [← hm2_eq]; exact this
        · simp
        · simp
        · rfl
    · rw [ite_eq_right (fun heq => by
        have hcp := hcop_g m hm; rw [← heq] at hcp
        have hcp' : (tprod t1 * tprod t2).Coprime q := by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; exact hcp
        exact hc2 (by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact (Nat.coprime_mul_iff_left.mp hcp').2))]
      refine Finset.sum_eq_zero fun m1 _ => ?_
      split_ifs with _ he2
      · exfalso; rw [he2] at hc2; exact hc2 (hcop_g _ (Nat.mod_lt _ hphi))
      · simp
      · simp
      · rfl
  · rw [ite_eq_right (fun heq => by
      have hcp := hcop_g m hm; rw [← heq] at hcp
      have hcp' : (tprod t1 * tprod t2).Coprime q := by rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]; exact hcp
      exact hc1 (by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact (Nat.coprime_mul_iff_left.mp hcp').1))]
    refine Finset.sum_eq_zero fun m1 hm1 => ?_
    rw [ite_eq_right (fun he1 => by rw [he1] at hc1; exact hc1 (hcop_g m1 (mem_range.mp hm1)))]; simp


theorem unscaleN_genNatF {d q w k a L s2 sO y : ℕ} (hd2 : d ≤ 2)
    (hsO_pos : 0 < sO) (hsO_odd : sO.Coprime 2)
    (hcnt : ∀ s < L, countQ q BCUT (binF d) k a (k * origF d + s) < 2 ^ w)
    (hyN : y < 2 ^ (w * L + s2))
    (hy : (y : ZMod (2 ^ (w * L + s2))) =
      ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ (w * L + s2))) * (genNatF d q w k a : ZMod (2 ^ (w * L + s2)))) :
    unscaleN (2 ^ (w * L + s2)) s2 sO y =
      word (2 ^ w) L (fun s => countQ q BCUT (binF d) k a (k * origF d + s)) := by
  let T := word (2 ^ w) L (fun s => countQ q BCUT (binF d) k a (k * origF d + s))
  let Q := ∑ t ∈ univ.filter (fun t : Tuple BCUT k => L ≤ tindex (binF d) t - k * origF d),
    if Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ (tindex (binF d) t - k * origF d - L) else 0
  have hsplit : genNatF d q w k a = T + 2 ^ (w * L) * Q := by
    unfold genNatF
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : Tuple BCUT k => tindex (binF d) t - k * origF d < L)]
    refine congrArg₂ (· + ·) ?_ ?_
    · dsimp only [T]; unfold word countQ
      simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not univ (fun t : Tuple BCUT k => tindex (binF d) t - k * origF d < L)]
      have hz : ∑ t ∈ univ.filter (fun t : Tuple BCUT k => ¬tindex (binF d) t - k * origF d < L),
          ∑ s ∈ range L, (if tindex (binF d) t = k * origF d + s ∧ Nat.mod (tprod t) q = Nat.mod a q then (2 ^ w) ^ s else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun s hs => ite_eq_right (by
          rintro ⟨he, _⟩; have hnt := (mem_filter.mp ht).2; have := mem_range.mp hs; omega)
      rw [hz, add_zero]; symm
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : tindex (binF d) t - k * origF d < L := (mem_filter.mp ht).2
      have hge := tindexF_ge_orig hd2 t
      by_cases hm : Nat.mod (tprod t) q = Nat.mod a q
      · rw [ite_eq_left hm, Finset.sum_eq_single_of_mem (tindex (binF d) t - k * origF d) (mem_range.mpr hlt)]
        · rw [ite_eq_left ⟨by omega, hm⟩]
        · intro s _ hne; rw [ite_eq_right (by rintro ⟨he, _⟩; apply hne; omega)]
      · rw [ite_eq_right hm]; exact Finset.sum_eq_zero fun s _ => ite_eq_right (by rintro ⟨_, h⟩; exact hm h)
    · dsimp only [Q]; rw [Finset.mul_sum, show univ.filter (fun t : Tuple BCUT k => ¬tindex (binF d) t - k * origF d < L) =
        univ.filter (fun t : Tuple BCUT k => L ≤ tindex (binF d) t - k * origF d) by ext; simp]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hle : L ≤ tindex (binF d) t - k * origF d := (mem_filter.mp ht).2
      split_ifs
      · rw [pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
      · simp
  have hhy : (y : ZMod (2 ^ (w * L + s2))) = (((2 ^ s2 * sO) * T : ℕ) : ZMod (2 ^ (w * L + s2))) := by
    rw [hy, ← Nat.cast_mul, hsplit, mul_add]
    have hkill : ((2 ^ s2 * sO * (2 ^ (w * L) * Q) : ℕ) : ZMod (2 ^ (w * L + s2))) = 0 := by
      rw [show 2 ^ s2 * sO * (2 ^ (w * L) * Q) = 2 ^ (w * L + s2) * (sO * Q) by rw [pow_add]; ring,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_add, hkill, add_zero]
  have hT_lt : 2 ^ s2 * T < 2 ^ (w * L + s2) := by
    have hb : T < (2 ^ w) ^ L := word_bound (2 ^ w) L _ (Nat.two_pow_pos w) hcnt
    rw [← pow_mul] at hb
    rw [pow_add, mul_comm (2 ^ (w * L))]
    exact Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos s2)
  exact unscaleN_eq hsO_pos hsO_odd hhy hyN hT_lt


theorem sqNT_eq_mulNT (N a : ℕ) : sqNT N a = mulNT N a a := by
  unfold sqNT mulNT; dsimp only
  have h : ((a &&& ((1 : ℕ) <<< ((N + 1) >>> 1) - 1)) * (a >>> ((N + 1) >>> 1))) <<< 1 =
      (a &&& ((1 : ℕ) <<< ((N + 1) >>> 1) - 1)) * (a >>> ((N + 1) >>> 1)) +
      (a >>> ((N + 1) >>> 1)) * (a &&& ((1 : ℕ) <<< ((N + 1) >>> 1) - 1)) := by
    rw [Nat.shiftLeft_eq, pow_one, mul_two, mul_comm (a >>> ((N + 1) >>> 1))]
  rw [h]

theorem mulNT_lt {N a b : ℕ} : mulNT N a b < 2 ^ N := by
  unfold mulNT; dsimp only
  simp only [Nat.one_shiftLeft]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos N)


theorem mulNT_cast {N a b : ℕ} :
    ((mulNT N a b : ℕ) : ZMod (2 ^ N)) = (a : ZMod (2 ^ N)) * (b : ZMod (2 ^ N)) := by
  unfold mulNT; dsimp only
  set H := (N + 1) >>> 1
  have hH_le : H ≤ N := by dsimp only [H]; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  have h2H_ge : N ≤ 2 * H := by dsimp only [H]; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
  simp only [Nat.one_shiftLeft]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  rw [ZMod.natCast_mod]
  set a0 := a % 2 ^ H; set a1 := a / 2 ^ H
  set b0 := b % 2 ^ H; set b1 := b / 2 ^ H
  set x := a0 * b1 + a1 * b0
  have ha : a = a0 + 2 ^ H * a1 := (Nat.mod_add_div a (2 ^ H)).symm
  have hb : b = b0 + 2 ^ H * b1 := (Nat.mod_add_div b (2 ^ H)).symm
  have hmid : (((x % 2 ^ (N - H)) * 2 ^ H : ℕ) : ZMod (2 ^ N)) = ((x * 2 ^ H : ℕ) : ZMod (2 ^ N)) := by
    have hx := (Nat.mod_add_div x (2 ^ (N - H))).symm
    have hmul : x * 2 ^ H = (x % 2 ^ (N - H)) * 2 ^ H + 2 ^ N * (x / 2 ^ (N - H)) := by
      calc x * 2 ^ H = (x % 2 ^ (N - H) + 2 ^ (N - H) * (x / 2 ^ (N - H))) * 2 ^ H := by rw [← hx]
        _ = (x % 2 ^ (N - H)) * 2 ^ H + (2 ^ (N - H) * 2 ^ H) * (x / 2 ^ (N - H)) := by ring
        _ = (x % 2 ^ (N - H)) * 2 ^ H + 2 ^ N * (x / 2 ^ (N - H)) := by
          rw [← pow_add, Nat.sub_add_cancel hH_le]
    have hc := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) hmul
    rw [Nat.cast_add, Nat.cast_mul (2 ^ N), ZMod.natCast_self, zero_mul, add_zero] at hc
    exact hc.symm
  have hhi : ((a1 * b1 * (2 ^ H * 2 ^ H) : ℕ) : ZMod (2 ^ N)) = 0 := by
    rw [← pow_add, show H + H = N + (2 * H - N) by omega, pow_add,
        show a1 * b1 * (2 ^ N * 2 ^ (2 * H - N)) = 2 ^ N * (a1 * b1 * 2 ^ (2 * H - N)) by ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Nat.cast_add, hmid, ha, hb]
  have hprod : ((a0 + 2 ^ H * a1 : ℕ) : ZMod (2 ^ N)) * ((b0 + 2 ^ H * b1 : ℕ) : ZMod (2 ^ N)) =
      ((a0 * b0 : ℕ) : ZMod (2 ^ N)) + ((x * 2 ^ H : ℕ) : ZMod (2 ^ N)) +
      ((a1 * b1 * (2 ^ H * 2 ^ H) : ℕ) : ZMod (2 ^ N)) := by
    dsimp only [x]; push_cast; ring
  rw [hprod, hhi, add_zero]


noncomputable def grUnitTSpec (N : ℕ) : GRSpec N (fun _ : Unit => True) mulUnit (grUnitT N) where
  valid x := x < 2 ^ N
  rep x F := (x : ZMod (2 ^ N)) = F ()
  rep_congr h hx := hx.trans (h ())
  okAdd hx hy hrx hry := by
    dsimp only [grUnitT]; rw [Nat.one_shiftLeft]
    exact ⟨addN_lt hx hy, by rw [addN_cast hx hy, hrx, hry]⟩
  okSub hx hy hrx hry := by
    dsimp only [grUnitT]; rw [Nat.one_shiftLeft]
    exact ⟨subN_lt hx hy, by rw [subN_cast hx hy, hrx, hry]⟩
  okMul _ _ hrx hry := ⟨mulNT_lt, by dsimp [grUnitT]; rw [mulNT_cast, hrx, hry]; rfl⟩
  okSq _ hrx := ⟨by dsimp [grUnitT]; rw [sqNT_eq_mulNT]; exact mulNT_lt,
    by dsimp [grUnitT]; rw [sqNT_eq_mulNT, mulNT_cast, hrx]; rfl⟩
  scaleO_pos := Nat.one_pos
  scaleO_odd := Nat.coprime_one_left 2
  fwd_ok hf := hf () trivial
  inv_ok hx hr _ := ⟨hx, by simp [grUnitT, hr]⟩


noncomputable def famUnitTSpec : GRFamSpec (fun _ : Unit => True) (fun _ => mulUnit) famUnitT where
  spec N := grUnitTSpec N
  hs2 _ := rfl
  hsO _ := rfl
  mask_ok := by intro N' N h x F _ hrx; dsimp [grUnitTSpec, famUnitT] at hrx ⊢; exact ⟨maskNat_lt, by rw [maskNat_cast h, hrx]⟩


noncomputable def FineLevelValid (d c k w : ℕ) (ls : LevelSum) : Prop :=
  let sp := fineSpec d
  let st0 := if d = 1 then 4 else 2
  let cnt := fun i => countQ sp.q BCUT (binF d) k (elemIdx sp c) i
  let jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  let sLoU := jloF - 7
  let sLoL := sLoU - (k + 1)
  ls.cbL = ∑ i ∈ range sLoL, cnt i ∧
  ls.w0L = ∑ i ∈ range sLoL, i * cnt i ∧
  ls.cbU = ∑ i ∈ range sLoU, cnt i ∧
  ls.w0U = ∑ i ∈ range sLoU, i * cnt i ∧
  ls.prevK0 = word (2 ^ w) (k + 1) (fun t => cnt (sLoL + t)) ∧
  ls.chunks.length = nChunkW st0 ∧
  (∀ ch < nChunkW st0,
    ls.chunks.getD ch 0 = word (2 ^ w) (8 * KW)
      (fun t => if sLoU + ch * (8 * KW) + t < k * origF d + lenF d k then cnt (sLoU + ch * (8 * KW) + t) else 0)) ∧
  (∀ s < lenF d k, cnt (k * origF d + s) < 2 ^ w)


theorem summarizeFine_sound {d c k w : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hw : 16 ≤ w)
    (hcnt : ∀ s < lenF d k, countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) (k * origF d + s) < 2 ^ w) :
    FineLevelValid d c k w (summarizeFine d k w
      (word (2 ^ w) (lenF d k) (fun s => countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) (k * origF d + s)))) := by
  set sp := fineSpec d
  set cnt := fun i => countQ sp.q BCUT (binF d) k (elemIdx sp c) i
  set st0 := if d = 1 then 4 else 2
  set jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  set sLoU := jloF - 7
  set sLoL := sLoU - (k + 1)
  set sOff := k * origF d
  set pre := sLoL - sOff
  have hgeom : sOff ≤ sLoL ∧ sLoL + (k + 1) = sLoU ∧ pre + (k + 1) ≤ lenF d k ∧ pre ≤ 49000000 ∧
      nChunkW st0 ≤ 2 ^ 10 ∧ nChunkW st0 * (8 * KW) ≥ lenF d k - pre - (k + 1) := by
    dsimp only [sOff, sLoL, sLoU, jloF, pre, st0]
    unfold origF lenF jlo0Const jhi0Const baseOrigin nChunkW nKnotsOf KW
    interval_cases d <;> interval_cases k <;> decide
  have hzero_lo : ∀ i < sOff, cnt i = 0 := fun i hi => by
    unfold cnt countQ; apply Finset.sum_eq_zero; intro t _
    rw [ite_eq_right]; rintro ⟨heq, _⟩
    have := tindexF_ge_orig hd2 t; omega
  have hsplit1 := word_split (2 ^ w) (lenF d k) pre (by omega) (fun s => cnt (sOff + s))
  have hpre_lt : word (2 ^ w) pre (fun s => cnt (sOff + s)) < 2 ^ (w * pre) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun s hs => hcnt s (by omega)
  have hpfx : word (2 ^ w) (lenF d k) (fun s => cnt (sOff + s)) &&& (((1 : ℕ) <<< (w * pre)) - 1) =
      word (2 ^ w) pre (fun s => cnt (sOff + s)) := by
    rw [hsplit1, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpre_lt]
  have hrest : word (2 ^ w) (lenF d k) (fun s => cnt (sOff + s)) >>> (w * pre) =
      word (2 ^ w) (lenF d k - pre) (fun t => cnt (sLoL + t)) := by
    rw [hsplit1, Nat.shiftRight_eq_div_pow, ← pow_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpre_lt, zero_add]
    exact word_congr fun t _ => congrArg cnt (by omega)
  have hsplit2 := word_split (2 ^ w) (lenF d k - pre) (k + 1) (by omega) (fun t => cnt (sLoL + t))
  have hpk_lt : word (2 ^ w) (k + 1) (fun t => cnt (sLoL + t)) < 2 ^ (w * (k + 1)) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fun t ht => by
      have := hcnt (pre + t) (by omega); rwa [show sOff + (pre + t) = sLoL + t by omega] at this
  have hprevK0 : word (2 ^ w) (lenF d k - pre) (fun t => cnt (sLoL + t)) &&& (((1 : ℕ) <<< (w * (k + 1))) - 1) =
      word (2 ^ w) (k + 1) (fun t => cnt (sLoL + t)) := by
    rw [hsplit2, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpk_lt]
  have htailU : word (2 ^ w) (lenF d k - pre) (fun t => cnt (sLoL + t)) >>> (w * (k + 1)) =
      word (2 ^ w) (lenF d k - pre - (k + 1)) (fun t => cnt (sLoU + t)) := by
    rw [hsplit2, Nat.shiftRight_eq_div_pow, ← pow_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hpk_lt, zero_add]
    exact word_congr fun t _ => congrArg cnt (by omega)
  have hsw := sumAndWeighted4W_word hw hgeom.2.2.2.1 (fun s => cnt (sOff + s)) (fun s hs => hcnt s (by omega))
  have hsm := sumSmallLanes_spec w (k + 1) sLoL (fun t => cnt (sLoL + t)) (fun t ht => by
    have := hcnt (pre + t) (by omega); rwa [show sOff + (pre + t) = sLoL + t by omega] at this)
  have hcbL : (∑ s ∈ range pre, cnt (sOff + s)) = ∑ i ∈ range sLoL, cnt i := by
    conv_rhs => rw [show sLoL = sOff + pre by omega, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun i hi => hzero_lo i (mem_range.mp hi)), zero_add]
  have hw0L : sOff * (∑ s ∈ range pre, cnt (sOff + s)) + (∑ s ∈ range pre, s * cnt (sOff + s)) =
      ∑ i ∈ range sLoL, i * cnt i := by
    conv_rhs =>
      rw [show sLoL = sOff + pre by omega, Finset.sum_range_add,
          Finset.sum_eq_zero (fun i hi => by rw [hzero_lo i (mem_range.mp hi), mul_zero]), zero_add]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hcbU : (∑ i ∈ range sLoL, cnt i) + (∑ t ∈ range (k + 1), cnt (sLoL + t)) = ∑ i ∈ range sLoU, cnt i := by
    conv_rhs => rw [show sLoU = sLoL + (k + 1) by omega, Finset.sum_range_add]
  have hw0U : (∑ i ∈ range sLoL, i * cnt i) + (∑ t ∈ range (k + 1), (sLoL + t) * cnt (sLoL + t)) =
      ∑ i ∈ range sLoU, i * cnt i := by
    conv_rhs => rw [show sLoU = sLoL + (k + 1) by omega, Finset.sum_range_add]
  have hpad : word (2 ^ w) (lenF d k - pre - (k + 1)) (fun t => cnt (sLoU + t)) =
      word (2 ^ w) (8 * KW * nChunkW st0) (fun t => if t < lenF d k - pre - (k + 1) then cnt (sLoU + t) else 0) :=
    word_pad_zero (by rw [mul_comm]; exact hgeom.2.2.2.2.2) _
  obtain ⟨hsplen, hspget⟩ := splitRaw_spec w (8 * KW) 10 (nChunkW st0) (8 * KW * nChunkW st0)
    (fun t => if t < lenF d k - pre - (k + 1) then cnt (sLoU + t) else 0)
    hgeom.2.2.2.2.1 le_rfl (fun t _ => by
      split_ifs with ht
      · have := hcnt (pre + (k + 1) + t) (by omega); rwa [show sOff + (pre + (k + 1) + t) = sLoU + t by omega] at this
      · exact Nat.two_pow_pos w)
  unfold summarizeFine FineLevelValid; dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hpfx, hrest, hprevK0, htailU, hsw.1, hsw.2, hsm.1, hsm.2]
  change (∑ s ∈ range pre, cnt (sOff + s)) = (∑ i ∈ range sLoL, cnt i) ∧
    (sOff * (∑ s ∈ range pre, cnt (sOff + s)) + ∑ s ∈ range pre, s * cnt (sOff + s)) = (∑ i ∈ range sLoL, i * cnt i) ∧
    ((∑ s ∈ range pre, cnt (sOff + s)) + ∑ t ∈ range (k + 1), cnt (sLoL + t)) = (∑ i ∈ range sLoU, cnt i) ∧
    ((sOff * (∑ s ∈ range pre, cnt (sOff + s)) + ∑ s ∈ range pre, s * cnt (sOff + s)) +
      ∑ t ∈ range (k + 1), (sLoL + t) * cnt (sLoL + t)) = (∑ i ∈ range sLoU, i * cnt i) ∧
    (word (2 ^ w) (k + 1) fun t => cnt (sLoL + t)) = (word (2 ^ w) (k + 1) fun t => cnt (sLoL + t)) ∧
    (splitRaw (w * (8 * KW)) 10 (nChunkW st0) (word (2 ^ w) (lenF d k - pre - (k + 1)) fun t => cnt (sLoU + t))).length = nChunkW st0 ∧
    (∀ ch < nChunkW st0, (splitRaw (w * (8 * KW)) 10 (nChunkW st0) (word (2 ^ w) (lenF d k - pre - (k + 1)) fun t => cnt (sLoU + t))).getD ch 0 =
      word (2 ^ w) (8 * KW) fun t => if sLoU + ch * (8 * KW) + t < sOff + lenF d k then cnt (sLoU + ch * (8 * KW) + t) else 0) ∧
    ∀ s < lenF d k, cnt (sOff + s) < 2 ^ w
  rw [hw0L, hcbL, hcbU, hw0U, hpad]
  refine ⟨rfl, rfl, rfl, rfl, rfl, hsplen, fun ch hch => ?_, hcnt⟩
  rw [List.getD_eq_getElem _ _ (hsplen.symm ▸ hch), hspget ch hch]
  refine word_congr fun t _ => ?_
  have hcm : 8 * KW * ch = ch * (8 * KW) := mul_comm _ _
  by_cases hlt : 8 * KW * ch + t < lenF d k - pre - (k + 1)
  · rw [ite_eq_left hlt, ite_eq_left (by omega)]; congr 1; ring
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]


theorem pow234_ok {α ι : Type} {N k : ℕ} {dom : ι → Prop}
    {M : (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    {G : GroupRing α ι} (gs : GRSpec N dom M G) {x1 : α} {Fk : ℕ → ι → ZMod (2 ^ N)}
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hx1 : gs.valid x1 ∧ gs.rep x1 (Fk 1))
    (hconv : ∀ k1 k2 i, M (Fk k1) (Fk k2) i = Fk (k1 + k2) i) :
    let xk := if k = 2 then G.ops.sq x1 else if k = 3 then G.ops.mul (G.ops.sq x1) x1 else G.ops.sq (G.ops.sq x1)
    gs.valid xk ∧ gs.rep xk (Fk k) := by
  have hx2 := gs.okSq hx1.1 hx1.2
  have hx2' : gs.rep (G.ops.sq x1) (Fk 2) := gs.rep_congr (fun i => hconv 1 1 i) hx2.2
  interval_cases k
  · exact ⟨hx2.1, hx2'⟩
  · have hx3 := gs.okMul hx2.1 hx1.1 hx2' hx1.2
    exact ⟨hx3.1, gs.rep_congr (fun i => hconv 2 1 i) hx3.2⟩
  · have hx4 := gs.okSq hx2.1 hx2'
    exact ⟨hx4.1, gs.rep_congr (fun i => hconv 2 2 i) hx4.2⟩


theorem evalFineKWithN_sound {d k N : ℕ} {h1s : List ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hN : N = fineW k * lenF d k + (if d = 1 then (famC4 famUnit).s2 else (famC2 famUnit).s2))
    (hmono : ∀ j, origF d - 1 ≤ j → j + 1 < origF d + nRowsF d * NROW →
      endpointF d j ≤ endpointF d (j + 1))
    (hub0 : ∀ k', 1 ≤ k' → k' ≤ 4 → ∀ s' < lenK 0 k',
      countQ 1 BCUT (binQ 0) k' 0 (k' * origQ 0 + s') < 2 ^ ub 0 k')
    (h1 : h1s.length = (fineSpec d).phi ∧
      ∀ c < (fineSpec d).phi,
        h1s.getD c 0 = word (2 ^ fineW k) (nRowsF d * NROW)
          (fun s => countQ (fineSpec d).q BCUT (binF d) 1 (elemIdx (fineSpec d) c) (origF d + s)) ∧
        ∀ s < nRowsF d * NROW, countQ (fineSpec d).q BCUT (binF d) 1 (elemIdx (fineSpec d) c) (origF d + s) < 2 ^ fineW k) :
    let ls := evalFineKWithN d k N h1s
    ls.length = (fineSpec d).phi ∧
    ∀ c < (fineSpec d).phi, FineLevelValid d c k (fineW k) (ls.getD c emptyLevelSum) := by
  have hw16 : 16 ≤ fineW k := by unfold fineW; split_ifs <;> decide
  have hcnt_all : ∀ c < (fineSpec d).phi, ∀ s < lenF d k,
      countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) (k * origF d + s) < 2 ^ fineW k :=
    fun c _ s hs => countQ_fine_lt hd1 hd2 hmono hub0 hk2 hk4 hs
  interval_cases d
  · -- d = 1 (q = 5, C4 = famC4 famUnit, g = 2, phi = 4)
    have hsp5 : fineSpec 1 = spec5F := rfl
    have hphi5 : (fineSpec 1).phi = 4 := rfl
    have helem5 : ∀ c < 4, elemIdx spec5F c = 2 ^ c % 5 := fun c hc => by interval_cases c <;> decide
    let f := famC4 famUnit
    have hN5 : N = fineW k * lenF 1 k + f.s2 := by simpa [f] using hN
    let fSpec := famC4Spec (fun _ => bilin_unit) famUnitSpec
    let gs := fSpec.spec N
    have h1_cast : ∀ (v : ℕ), v < 4 →
        ((h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1) : ℕ) : ZMod (2 ^ N)) =
        (genNatF 1 5 (fineW k) 1 (2 ^ v % 5) : ZMod (2 ^ N)) := fun v hv => by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod]
      have hgv := (h1.2 v (hphi5.symm ▸ hv)).1
      change h1s.getD v 0 = word (2 ^ fineW k) (nRowsF 1 * NROW)
        (fun s => countQ 5 BCUT (binF 1) 1 (elemIdx spec5F v) (origF 1 + s)) at hgv
      rw [helem5 v hv] at hgv
      rw [hgv, ← genNatF_one_eq (d := 1) (q := 5) (w := fineW k) (a := 2 ^ v % 5) (by decide) (by decide)]
    have h1_lt : ∀ (v : ℕ), v < 4 → (h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1)) < 2 ^ N := fun v _ => by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N)
    let Fk (kk : ℕ) : ℕ × Unit → ZMod (2 ^ N) := fun (v, _) => (genNatF 1 5 (fineW k) kk (2 ^ (v % 4) % 5) : ZMod (2 ^ N))
    have hconv5 : ∀ k1 k2 (i : ℕ × Unit),
        prodCyc 4 mulUnit (Fk k1) (Fk k2) i = Fk (k1 + k2) i := fun k1 k2 ⟨v, ⟨⟩⟩ => by
      have hgm := congrArg (fun n : ℕ => (n : ZMod (2 ^ N)))
        (genNatF_mul_cyclic (d := 1) (q := 5) (g := 2) (phi := 4) (w := fineW k) (k1 := k1) (k2 := k2)
          (by decide) (by decide) (by decide) (by decide)
          (fun m hm => by interval_cases m <;> decide)
          (fun a ha hc => by
            interval_cases a
            · exfalso; revert hc; decide
            · exact ⟨0, by decide, rfl⟩
            · exact ⟨1, by decide, rfl⟩
            · exact ⟨3, by decide, rfl⟩
            · exact ⟨2, by decide, rfl⟩)
          (fun m1 h1 m2 h2 heq => by interval_cases m1 <;> interval_cases m2 <;> first | rfl | (exfalso; revert heq; decide))
          (v % 4) (Nat.mod_lt v (by decide)))
      simp only [prodCyc, mulUnit, Fk, Nat.cast_sum, Nat.cast_mul] at hgm ⊢
      rw [← hgm]
      refine Finset.sum_congr rfl fun m1 hm1 => ?_
      have hm1' := mem_range.mp hm1
      have hmod1 : m1 % 4 = m1 := Nat.mod_eq_of_lt hm1'
      have hmod2 : (v + 4 - m1) % 4 % 4 = (v % 4 + 4 - m1) % 4 := by omega
      rw [hmod1, hmod2]
    let x1 := (f.mkG N).fwd (fun (v, _) => h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1))
    have hx1 : gs.valid x1 ∧ gs.rep x1 (Fk 1) :=
      gs.fwd_ok (f := fun (v, _) => h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1)) (F := Fk 1)
        (fun ⟨v, _⟩ ⟨hv, _⟩ => ⟨h1_lt v hv, by dsimp only [Fk]; rw [Nat.mod_eq_of_lt hv]; exact h1_cast v hv⟩)
    have hxk := pow234_ok gs hk2 hk4 hx1 hconv5
    refine ⟨by simp [evalFineKWithN, fineSpec, spec5F], fun c hc => ?_⟩
    have hc4 : c < 4 := by simpa [fineSpec, spec5F] using hc
    dsimp only [evalFineKWithN]; simp only [↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    have hinv := gs.inv_ok (i := (c, ())) hxk.1 hxk.2 ⟨hc4, trivial⟩
    have hunsc : unscaleN ((1 : ℕ) <<< N) f.s2 f.sO ((f.mkG N).inv
        (if k = 2 then (f.mkG N).ops.sq x1 else if k = 3 then (f.mkG N).ops.mul ((f.mkG N).ops.sq x1) x1 else (f.mkG N).ops.sq ((f.mkG N).ops.sq x1)) (c, ())) =
        word (2 ^ fineW k) (lenF 1 k) (fun s => countQ 5 BCUT (binF 1) k (elemIdx spec5F c) (k * origF 1 + s)) := by
      set y := (f.mkG N).inv (if k = 2 then (f.mkG N).ops.sq x1 else if k = 3 then (f.mkG N).ops.mul ((f.mkG N).ops.sq x1) x1 else (f.mkG N).ops.sq ((f.mkG N).ops.sq x1)) (c, ())
      have hinv1 : y < 2 ^ (fineW k * lenF 1 k + f.s2) := hN5 ▸ hinv.1
      have hinv2 : (y : ZMod (2 ^ (fineW k * lenF 1 k + f.s2))) =
          ((2 ^ f.s2 * f.sO : ℕ) : ZMod (2 ^ (fineW k * lenF 1 k + f.s2))) * (genNatF 1 5 (fineW k) k (elemIdx spec5F c) : ZMod (2 ^ (fineW k * lenF 1 k + f.s2))) := by
        have heq := hinv.2
        rw [fSpec.hs2 N, fSpec.hsO N] at heq
        dsimp only [Fk] at heq
        rw [Nat.mod_eq_of_lt hc4, ← helem5 c hc4] at heq
        exact hN5 ▸ heq
      rw [Nat.one_shiftLeft, hN5]
      exact unscaleN_genNatF (d := 1) (q := 5) (w := fineW k) (k := k) (a := elemIdx spec5F c) (L := lenF 1 k)
        (s2 := f.s2) (sO := f.sO) (by decide)
        (by rw [← fSpec.hsO N]; exact gs.scaleO_pos)
        (by rw [← fSpec.hsO N]; exact gs.scaleO_odd)
        (hcnt_all c hc) hinv1 hinv2
    rw [hunsc]
    exact summarizeFine_sound (d := 1) (by decide) (by decide) hk2 hk4 hw16 (hcnt_all c hc)
  · -- d = 2 (q = 3, C2 = famC2 famUnit, g = 2, phi = 2)
    have hsp3 : fineSpec 2 = spec3F := rfl
    have hphi3 : (fineSpec 2).phi = 2 := rfl
    have helem3 : ∀ c < 2, elemIdx spec3F c = 2 ^ c % 3 := fun c hc => by interval_cases c <;> decide
    let f := famC2 famUnitT
    have hN3 : N = fineW k * lenF 2 k + f.s2 := by simpa [f, famUnitT, famUnit, famC2] using hN
    let fSpec := famC2Spec (fun _ => bilin_unit) famUnitTSpec
    let gs := fSpec.spec N
    have h1_cast : ∀ (v : ℕ), v < 2 →
        ((h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1) : ℕ) : ZMod (2 ^ N)) =
        (genNatF 2 3 (fineW k) 1 (2 ^ v % 3) : ZMod (2 ^ N)) := fun v hv => by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod]
      have hgv := (h1.2 v (hphi3.symm ▸ hv)).1
      change h1s.getD v 0 = word (2 ^ fineW k) (nRowsF 2 * NROW)
        (fun s => countQ 3 BCUT (binF 2) 1 (elemIdx spec3F v) (origF 2 + s)) at hgv
      rw [helem3 v hv] at hgv
      rw [hgv, ← genNatF_one_eq (d := 2) (q := 3) (w := fineW k) (a := 2 ^ v % 3) (by decide) (by decide)]
    have h1_lt : ∀ (v : ℕ), v < 2 → (h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1)) < 2 ^ N := fun v _ => by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos N)
    let Fk (kk : ℕ) : ℕ × Unit → ZMod (2 ^ N) := fun (v, _) => (genNatF 2 3 (fineW k) kk (2 ^ (v % 2) % 3) : ZMod (2 ^ N))
    have hconv3 : ∀ k1 k2 (i : ℕ × Unit),
        prodCyc 2 mulUnit (Fk k1) (Fk k2) i = Fk (k1 + k2) i := fun k1 k2 ⟨v, ⟨⟩⟩ => by
      have hgm := congrArg (fun n : ℕ => (n : ZMod (2 ^ N)))
        (genNatF_mul_cyclic (d := 2) (q := 3) (g := 2) (phi := 2) (w := fineW k) (k1 := k1) (k2 := k2)
          (by decide) (by decide) (by decide) (by decide)
          (fun m hm => by interval_cases m <;> decide)
          (fun a ha hc => by
            interval_cases a
            · exfalso; revert hc; decide
            · exact ⟨0, by decide, rfl⟩
            · exact ⟨1, by decide, rfl⟩)
          (fun m1 h1 m2 h2 heq => by interval_cases m1 <;> interval_cases m2 <;> first | rfl | (exfalso; revert heq; decide))
          (v % 2) (Nat.mod_lt v (by decide)))
      simp only [prodCyc, mulUnit, Fk, Nat.cast_sum, Nat.cast_mul] at hgm ⊢
      rw [← hgm]
      refine Finset.sum_congr rfl fun m1 hm1 => ?_
      have hm1' := mem_range.mp hm1
      have hmod1 : m1 % 2 = m1 := Nat.mod_eq_of_lt hm1'
      have hmod2 : (v + 2 - m1) % 2 % 2 = (v % 2 + 2 - m1) % 2 := by omega
      rw [hmod1, hmod2]
    let x1 := (f.mkG N).fwd (fun (v, _) => h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1))
    have hx1 : gs.valid x1 ∧ gs.rep x1 (Fk 1) :=
      gs.fwd_ok (f := fun (v, _) => h1s.getD v 0 &&& (((1 : ℕ) <<< N) - 1)) (F := Fk 1)
        (fun ⟨v, _⟩ ⟨hv, _⟩ => ⟨h1_lt v hv, by dsimp only [Fk]; rw [Nat.mod_eq_of_lt hv]; exact h1_cast v hv⟩)
    have hxk := pow234_ok gs hk2 hk4 hx1 hconv3
    refine ⟨by simp [evalFineKWithN, fineSpec, spec3F], fun c hc => ?_⟩
    have hc2 : c < 2 := by simpa [fineSpec, spec3F] using hc
    dsimp only [evalFineKWithN]; simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    have hinv := gs.inv_ok (i := (c, ())) hxk.1 hxk.2 ⟨hc2, trivial⟩
    have hunsc : unscaleN ((1 : ℕ) <<< N) f.s2 f.sO ((f.mkG N).inv
        (if k = 2 then (f.mkG N).ops.sq x1 else if k = 3 then (f.mkG N).ops.mul ((f.mkG N).ops.sq x1) x1 else (f.mkG N).ops.sq ((f.mkG N).ops.sq x1)) (c, ())) =
        word (2 ^ fineW k) (lenF 2 k) (fun s => countQ 3 BCUT (binF 2) k (elemIdx spec3F c) (k * origF 2 + s)) := by
      set y := (f.mkG N).inv (if k = 2 then (f.mkG N).ops.sq x1 else if k = 3 then (f.mkG N).ops.mul ((f.mkG N).ops.sq x1) x1 else (f.mkG N).ops.sq ((f.mkG N).ops.sq x1)) (c, ())
      have hinv1 : y < 2 ^ (fineW k * lenF 2 k + f.s2) := hN3 ▸ hinv.1
      have hinv2 : (y : ZMod (2 ^ (fineW k * lenF 2 k + f.s2))) =
          ((2 ^ f.s2 * f.sO : ℕ) : ZMod (2 ^ (fineW k * lenF 2 k + f.s2))) * (genNatF 2 3 (fineW k) k (elemIdx spec3F c) : ZMod (2 ^ (fineW k * lenF 2 k + f.s2))) := by
        have heq := hinv.2
        rw [fSpec.hs2 N, fSpec.hsO N] at heq
        dsimp only [Fk] at heq
        rw [Nat.mod_eq_of_lt hc2, ← helem3 c hc2] at heq
        exact hN3 ▸ heq
      rw [Nat.one_shiftLeft, hN3]
      exact unscaleN_genNatF (d := 2) (q := 3) (w := fineW k) (k := k) (a := elemIdx spec3F c) (L := lenF 2 k)
        (s2 := f.s2) (sO := f.sO) (by decide)
        (by rw [← fSpec.hsO N]; exact gs.scaleO_pos)
        (by rw [← fSpec.hsO N]; exact gs.scaleO_odd)
        (hcnt_all c hc) hinv1 hinv2
    rw [hunsc]
    exact summarizeFine_sound (d := 2) (by decide) (by decide) hk2 hk4 hw16 (hcnt_all c hc)


theorem evalFineK_sound {d k : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hmono : ∀ j, origF d - 1 ≤ j → j + 1 < origF d + nRowsF d * NROW →
      endpointF d j ≤ endpointF d (j + 1))
    (hub0 : ∀ k', 1 ≤ k' → k' ≤ 4 → ∀ s' < lenK 0 k',
      countQ 1 BCUT (binQ 0) k' 0 (k' * origQ 0 + s') < 2 ^ ub 0 k')
    {rows : List ℕ} (hlen : rows.length = nRowsF d)
    (hrows : ∀ r < nRowsF d, FineRowValid d r (rows.getD r 0)) :
    let ls := evalFineK d k rows
    ls.length = (fineSpec d).phi ∧
    ∀ c < (fineSpec d).phi, FineLevelValid d c k (fineW k) (ls.getD c emptyLevelSum) :=
  evalFineKWithN_sound hd1 hd2 hk2 hk4 rfl hmono hub0
    (buildFineH1_sound hd1 hd2 (by unfold fineW; split_ifs <;> decide) hmono hlen hrows)


theorem weighted_power_boundsF {d q k a x jF : ℕ} (hd : d ≤ 2) (hx : 0 < x) (hk : k ≤ 4)
    (lo : ((jF : ℝ) - (2 ^ d : ℝ) / 512) / (Mf d : ℝ) ≤ Real.log x)
    (hi : Real.log x ≤ ((jF : ℝ) + (2 ^ d : ℝ) / 512) / (Mf d : ℝ)) :
    let mass := ∑ n ∈ residueRange x q a, Real.log n * (atoms BCUT ^ k) n
    (∑ i ∈ (range (jF + 1)).filter (fun i => i + (k + 1) ≤ jF),
        lowWeightF d k i * (countQ q BCUT (binF d) k a i : ℝ)) ≤ mass ∧
      mass ≤ ∑ i ∈ range (jF + 1), highWeightF d k i * (countQ q BCUT (binF d) k a i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples BCUT k x q a (by decide), weighted_countsQ, weighted_countsQ]
  have hMf_pos : (0 : ℝ) < (Mf d : ℝ) := by unfold Mf; positivity
  have h2d_le : (2 ^ d : ℝ) ≤ 4 := by
    have : 2 ^ d ≤ 4 := by interval_cases d <;> decide
    exact_mod_cast this
  have transfer (t : Tuple BCUT k) :
      (tindex (binF d) t + (k + 1) ≤ jF → tprod t ≤ x) ∧ (tprod t ≤ x → tindex (binF d) t ≤ jF) := by
    have hh := tuple_log_boundsF hd t
    have hp : (0 : ℝ) < tprod t := by exact_mod_cast Finset.prod_pos (fun i _ => aval_pos (t i))
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (tindex (binF d) t : ℝ) + (k : ℝ) + 1 ≤ (jF : ℝ) := by exact_mod_cast H
      have h1 : highWeightF d k (tindex (binF d) t) ≤ ((jF : ℝ) - (2 ^ d : ℝ) / 512) / (Mf d : ℝ) := by
        unfold highWeightF; exact div_le_div_of_nonneg_right (by linarith) hMf_pos.le
      exact_mod_cast (Real.log_le_log_iff hp hx').1 (hh.2.trans (h1.trans lo))
    · intro H
      have HL := Real.log_le_log hp (show (tprod t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (jF : ℝ) + 1 ≤ tindex (binF d) t := by exact_mod_cast (show jF + 1 ≤ tindex (binF d) t by omega)
      have hkr : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      have h2d_nn : (0 : ℝ) ≤ (2 ^ d : ℝ) := by positivity
      have hk2d : (k : ℝ) * (2 ^ d : ℝ) ≤ 16 := by nlinarith
      have h1 : ((jF : ℝ) + (2 ^ d : ℝ) / 512) / (Mf d : ℝ) < lowWeightF d k (tindex (binF d) t) := by
        unfold lowWeightF; exact div_lt_div_of_pos_right (by linarith) hMf_pos
      linarith only [hh.1, HL, hi, h1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : tindex (binF d) t + (k + 1) ≤ jF ∧ Nat.mod (tprod t) q = Nat.mod a q
    · rw [ite_eq_left ⟨⟨by omega, H.1⟩, H.2⟩, ite_eq_left ⟨(transfer t).1 H.1, H.2⟩]
      exact (tuple_log_boundsF hd t).1
    · rw [ite_eq_right (fun h => H ⟨h.1.2, h.2⟩)]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast Finset.prod_pos (fun i _ => aval_pos (t i)))
      · exact le_rfl
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (tuple_log_boundsF hd t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeightF; positivity
    · rfl


theorem level_real_bound_fine_div {d c k j0 : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hj15 : j0 ≤ 15000000) (hjlo : jlo0Const ≤ j0)
    (hx7 : 7000000000 ≤ MicroGrid.node0 j0) :
    let sp := fineSpec d
    let jF := 2 ^ d * j0 + 2 ^ (d - 1)
    let x := MicroGrid.node0 j0
    let cnt := fun i => countQ sp.q BCUT (binF d) k (elemIdx sp c) i
    let Cl := ∑ i ∈ range (jF - (k + 1) + 1), cnt i
    let Wl := ∑ i ∈ range (jF - (k + 1) + 1), i * cnt i
    let Cu := ∑ i ∈ range (jF + 1), cnt i
    let Wu := ∑ i ∈ range (jF + 1), i * cnt i
    let mass := ∑ n ∈ residueRange x sp.q (elemIdx sp c), Real.log n * (atoms BCUT ^ k) n
    (ckF d k : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ) ≤ (S0_0 : ℝ) * (1 / (k : ℝ) * mass) ∧
    (S0_0 : ℝ) * (1 / (k : ℝ) * mass) ≤ (ckF d k : ℝ) * (Wu : ℝ) + (uKF d : ℝ) * (Cu : ℝ) := by
  intro sp jF x cnt Cl Wl Cu Wu mass
  have hxpos : 0 < x := by omega
  have hlog0 := MicroGrid.node0_log_bounds j0 hj15 hx7
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have h2d_half : (2 ^ d : ℝ) * (1 / 2) = (2 ^ (d - 1) : ℝ) := by
    interval_cases d <;> norm_num
  have hMf_eq : (Mf d : ℝ) = (2 ^ d : ℝ) * (M0 : ℝ) := by
    unfold Mf M0; push_cast; ring
  have hlo : ((jF : ℝ) - (2 ^ d : ℝ) / 512) / (Mf d : ℝ) ≤ Real.log x := by
    have h1 : ((jF : ℝ) - (2 ^ d : ℝ) / 512) / (Mf d : ℝ) = ((j0 : ℝ) + 1 / 2 - 1 / 512) / (M0 : ℝ) := by
      dsimp only [jF]; rw [hMf_eq]; push_cast; rw [← h2d_half]; field_simp [h2d_pos.ne']
    rw [h1]; exact hlog0.1
  have hhi : Real.log x ≤ ((jF : ℝ) + (2 ^ d : ℝ) / 512) / (Mf d : ℝ) := by
    have h1 : ((jF : ℝ) + (2 ^ d : ℝ) / 512) / (Mf d : ℝ) = ((j0 : ℝ) + 1 / 2 + 1 / 512) / (M0 : ℝ) := by
      dsimp only [jF]; rw [hMf_eq]; push_cast; rw [← h2d_half]; field_simp [h2d_pos.ne']
    rw [h1]; exact hlog0.2
  have hwb := weighted_power_boundsF (d := d) (q := sp.q) (k := k) (a := elemIdx sp c) (x := x) (jF := jF)
    hd2 hxpos hk4 hlo hhi
  have hjF_ge : k + 1 ≤ jF := by
    dsimp only [jF]; unfold jlo0Const at hjlo; interval_cases d <;> omega
  have hfilt : (range (jF + 1)).filter (fun i => i + (k + 1) ≤ jF) = range (jF - (k + 1) + 1) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [hfilt] at hwb
  have hL_alg : (∑ i ∈ range (jF - (k + 1) + 1), lowWeightF d k i * (cnt i : ℝ)) =
      ((Wl : ℝ) - (k : ℝ) * (2 ^ d : ℝ) / 4096 * (Cl : ℝ)) / (Mf d : ℝ) := by
    dsimp only [lowWeightF, Wl, Cl]
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hU_alg : (∑ i ∈ range (jF + 1), highWeightF d k i * (cnt i : ℝ)) =
      ((Wu : ℝ) + (k : ℝ) * (Cu : ℝ)) / (Mf d : ℝ) := by
    dsimp only [highWeightF, Wu, Cu]
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hMf_ne : (Mf d : ℝ) ≠ 0 := by unfold Mf; positivity
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hck_eq : (ckF d k : ℝ) * ((k : ℝ) * (2 ^ d : ℝ)) = 1260 * 4096 := by
    have : ckF d k * (k * 2 ^ d) = 1260 * 4096 := by
      unfold ckF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hck_k : (ckF d k : ℝ) * (k : ℝ) = (uKF d : ℝ) := by
    have : ckF d k * k = uKF d := by
      unfold ckF uKF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hfact : (S0_0 : ℝ) * (1 / (k : ℝ)) / (Mf d : ℝ) = (ckF d k : ℝ) := by
    have hS0R : (S0_0 : ℝ) = 1260 * 4096 * (M0 : ℝ) := by unfold S0_0; simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hS0R, mul_one_div, div_div, div_eq_iff (mul_ne_zero hk_ne hMf_ne), hMf_eq]
    calc (1260 : ℝ) * 4096 * (M0 : ℝ)
        = ((ckF d k : ℝ) * ((k : ℝ) * (2 ^ d : ℝ))) * (M0 : ℝ) := by rw [hck_eq]
      _ = (ckF d k : ℝ) * ((k : ℝ) * ((2 ^ d : ℝ) * (M0 : ℝ))) := by ring
  have hpos_f : 0 ≤ (S0_0 : ℝ) * (1 / (k : ℝ)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (hL_alg ▸ hwb.1) hpos_f
  have h2 := mul_le_mul_of_nonneg_left (hU_alg ▸ hwb.2) hpos_f
  have hre1 : (S0_0 : ℝ) * (1 / (k : ℝ)) * (((Wl : ℝ) - (k : ℝ) * (2 ^ d : ℝ) / 4096 * (Cl : ℝ)) / (Mf d : ℝ)) =
      (ckF d k : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ) := by
    rw [← mul_div_assoc, mul_div_right_comm, hfact]
    have h1260 : (ckF d k : ℝ) * ((k : ℝ) * (2 ^ d : ℝ) / 4096) = 1260 := by linarith only [hck_eq]
    calc (ckF d k : ℝ) * ((Wl : ℝ) - (k : ℝ) * (2 ^ d : ℝ) / 4096 * (Cl : ℝ))
        = (ckF d k : ℝ) * (Wl : ℝ) - ((ckF d k : ℝ) * ((k : ℝ) * (2 ^ d : ℝ) / 4096)) * (Cl : ℝ) := by ring
      _ = (ckF d k : ℝ) * (Wl : ℝ) - 1260 * (Cl : ℝ) := by rw [h1260]
  have hre2 : (S0_0 : ℝ) * (1 / (k : ℝ)) * (((Wu : ℝ) + (k : ℝ) * (Cu : ℝ)) / (Mf d : ℝ)) =
      (ckF d k : ℝ) * (Wu : ℝ) + (uKF d : ℝ) * (Cu : ℝ) := by
    rw [← mul_div_assoc, mul_div_right_comm, hfact]
    calc (ckF d k : ℝ) * ((Wu : ℝ) + (k : ℝ) * (Cu : ℝ))
        = (ckF d k : ℝ) * (Wu : ℝ) + ((ckF d k : ℝ) * (k : ℝ)) * (Cu : ℝ) := by ring
      _ = (ckF d k : ℝ) * (Wu : ℝ) + (uKF d : ℝ) * (Cu : ℝ) := by rw [hck_k]
  rw [hre1, mul_assoc] at h1; rw [hre2, mul_assoc] at h2
  exact ⟨h1, h2⟩


theorem level_L_step_real_fine {d k m0 j0Base : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hm0 : 7 ≤ m0)
    (hm0_eq : m0 + (k + 1) = 2 ^ d * j0Base + 2 ^ (d - 1))
    (cnt : ℕ → ℕ) (u : ℕ) :
    let st0 := (fineSpec d).st0
    let ck := (1260 / k) * 4096
    let a := fun t => cnt (m0 - 7 + t)
    let dC := fun i => ∑ v ∈ range 8, a (8 * i + v)
    let dW := fun i => ∑ v ∈ range 8, (7 - v) * a (8 * i + v)
    let P1 := ∑ i ∈ range (u + 1), dC i
    let P2' := ∑ i ∈ range u, ∑ r ∈ range (i + 1), dC r
    let Q1 := ∑ i ∈ range (u + 1), dW i
    let C0 := ∑ i ∈ range (m0 - 7), cnt i
    let W0 := ∑ i ∈ range (m0 - 7), i * cnt i
    let C1 := ∑ i ∈ range (m0 + 8 * u + 1), cnt i
    let W1 := ∑ i ∈ range (m0 + 8 * u + 1), i * cnt i
    let j0u := j0Base + st0 * u
    (ckF d k : ℝ) * (W1 : ℝ) - 1260 * (C1 : ℝ) =
      ((ckF d k : ℝ) * (W0 : ℝ) - 1260 * (C0 : ℝ)) +
      (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) -
      (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) -
      ((cL_sub d k : ℝ) * (P1 : ℝ) + (ckF d k : ℝ) * (Q1 : ℝ)) := by
  intro st0 ck a dC dW P1 P2' Q1 C0 W0 C1 W1 j0u
  have hlen : m0 + 8 * u + 1 = (m0 - 7) + 8 * (u + 1) := by omega
  have hC_nat : C1 = C0 + P1 := by
    dsimp [C1, C0, P1, dC, a]; rw [hlen, Finset.sum_range_add, block_count_id]
  have hW_nat : W1 + 8 * P2' + Q1 = W0 + (m0 + 8 * u) * P1 := by
    dsimp only [W1, W0, P1, P2', Q1, dC, dW]; rw [hlen, Finset.sum_range_add]
    have hab := block_abel_id m0 8 a u hm0
    dsimp only [a] at hab ⊢
    simp only [show 8 - 1 = 7 by rfl] at hab
    omega
  have hCR : (C1 : ℝ) = (C0 : ℝ) + (P1 : ℝ) := by exact_mod_cast hC_nat
  have hWR : (W1 : ℝ) + 8 * (P2' : ℝ) + (Q1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + 8 * (u : ℝ)) * (P1 : ℝ) := by
    exact_mod_cast hW_nat
  have h2d_ck : (2 ^ d : ℝ) * (ckF d k : ℝ) = (ck : ℝ) := by
    have : 2 ^ d * ckF d k = ck := by dsimp [ck]; unfold ckF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hst0_ck : (st0 : ℝ) * (ck : ℝ) = 8 * (ckF d k : ℝ) := by
    have : st0 * ck = 8 * ckF d k := by
      dsimp [st0, ck]; unfold fineSpec spec5F spec3F ckF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hcL : (cL_sub d k : ℝ) = (((k + 1 : ℕ) : ℝ) - (2 ^ (d - 1) : ℝ)) * (ckF d k : ℝ) + 1260 := by
    have hle : 2 ^ (d - 1) ≤ k + 1 := by interval_cases d <;> omega
    unfold cL_sub; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle]; push_cast; ring
  have hm0R : (m0 : ℝ) + 8 * (u : ℝ) = (2 ^ d : ℝ) * (j0u : ℝ) - (((k + 1 : ℕ) : ℝ) - (2 ^ (d - 1) : ℝ)) := by
    have h8 : 2 ^ d * st0 = 8 := by dsimp [st0]; unfold fineSpec spec5F spec3F; interval_cases d <;> decide
    have h1 : (m0 : ℝ) + ((k + 1 : ℕ) : ℝ) = (2 ^ d : ℝ) * (j0Base : ℝ) + (2 ^ (d - 1) : ℝ) := by exact_mod_cast hm0_eq
    have h2 : (2 ^ d : ℝ) * (st0 : ℝ) = 8 := by exact_mod_cast h8
    dsimp [j0u]; push_cast at h1 ⊢
    calc (m0 : ℝ) + 8 * (u : ℝ) = (m0 : ℝ) + ((2 ^ d : ℝ) * (st0 : ℝ)) * (u : ℝ) := by rw [h2]
      _ = _ := by rw [mul_add]; linarith only [h1]
  rw [hCR, show (W1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + 8 * (u : ℝ)) * (P1 : ℝ) - 8 * (P2' : ℝ) - (Q1 : ℝ) by linarith only [hWR], hm0R, hcL]
  have hmul1 : (ckF d k : ℝ) * ((2 ^ d : ℝ) * (j0u : ℝ) * (P1 : ℝ)) = (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) := by
    calc _ = (j0u : ℝ) * (((2 ^ d : ℝ) * (ckF d k : ℝ)) * (P1 : ℝ)) := by ring
      _ = _ := by rw [h2d_ck]
  have hmul2 : (ckF d k : ℝ) * (8 * (P2' : ℝ)) = (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) := by
    calc _ = (8 * (ckF d k : ℝ)) * (P2' : ℝ) := by ring
      _ = ((st0 : ℝ) * (ck : ℝ)) * (P2' : ℝ) := by rw [← hst0_ck]
      _ = _ := by ring
  linarith only [hmul1, hmul2]


theorem level_U_step_real_fine {d k m0 j0Base : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hm0 : 7 ≤ m0)
    (hm0_eq : m0 = 2 ^ d * j0Base + 2 ^ (d - 1))
    (cnt : ℕ → ℕ) (u : ℕ) :
    let st0 := (fineSpec d).st0
    let ck := (1260 / k) * 4096
    let a := fun t => cnt (m0 - 7 + t)
    let dC := fun i => ∑ v ∈ range 8, a (8 * i + v)
    let dW := fun i => ∑ v ∈ range 8, (7 - v) * a (8 * i + v)
    let P1 := ∑ i ∈ range (u + 1), dC i
    let P2' := ∑ i ∈ range u, ∑ r ∈ range (i + 1), dC r
    let Q1 := ∑ i ∈ range (u + 1), dW i
    let C0 := ∑ i ∈ range (m0 - 7), cnt i
    let W0 := ∑ i ∈ range (m0 - 7), i * cnt i
    let C1 := ∑ i ∈ range (m0 + 8 * u + 1), cnt i
    let W1 := ∑ i ∈ range (m0 + 8 * u + 1), i * cnt i
    let j0u := j0Base + st0 * u
    (ckF d k : ℝ) * (W1 : ℝ) + (uKF d : ℝ) * (C1 : ℝ) =
      ((ckF d k : ℝ) * (W0 : ℝ) + (uKF d : ℝ) * (C0 : ℝ)) +
      (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) -
      (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) +
      (cU_add d k : ℝ) * (P1 : ℝ) -
      (ckF d k : ℝ) * (Q1 : ℝ) := by
  intro st0 ck a dC dW P1 P2' Q1 C0 W0 C1 W1 j0u
  have hlen : m0 + 8 * u + 1 = (m0 - 7) + 8 * (u + 1) := by omega
  have hC_nat : C1 = C0 + P1 := by
    dsimp [C1, C0, P1, dC, a]; rw [hlen, Finset.sum_range_add, block_count_id]
  have hW_nat : W1 + 8 * P2' + Q1 = W0 + (m0 + 8 * u) * P1 := by
    dsimp only [W1, W0, P1, P2', Q1, dC, dW]; rw [hlen, Finset.sum_range_add]
    have hab := block_abel_id m0 8 a u hm0
    dsimp only [a] at hab ⊢
    simp only [show 8 - 1 = 7 by rfl] at hab
    omega
  have hCR : (C1 : ℝ) = (C0 : ℝ) + (P1 : ℝ) := by exact_mod_cast hC_nat
  have hWR : (W1 : ℝ) + 8 * (P2' : ℝ) + (Q1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + 8 * (u : ℝ)) * (P1 : ℝ) := by
    exact_mod_cast hW_nat
  have h2d_ck : (2 ^ d : ℝ) * (ckF d k : ℝ) = (ck : ℝ) := by
    have : 2 ^ d * ckF d k = ck := by dsimp [ck]; unfold ckF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hst0_ck : (st0 : ℝ) * (ck : ℝ) = 8 * (ckF d k : ℝ) := by
    have : st0 * ck = 8 * ckF d k := by
      dsimp [st0, ck]; unfold fineSpec spec5F spec3F ckF; interval_cases d <;> interval_cases k <;> decide
    exact_mod_cast this
  have hcU : (cU_add d k : ℝ) = (2 ^ (d - 1) : ℝ) * (ckF d k : ℝ) + (uKF d : ℝ) := by
    unfold cU_add; push_cast; ring
  have hm0R : (m0 : ℝ) + 8 * (u : ℝ) = (2 ^ d : ℝ) * (j0u : ℝ) + (2 ^ (d - 1) : ℝ) := by
    have h8 : 2 ^ d * st0 = 8 := by dsimp [st0]; unfold fineSpec spec5F spec3F; interval_cases d <;> decide
    have h1 : (m0 : ℝ) = (2 ^ d : ℝ) * (j0Base : ℝ) + (2 ^ (d - 1) : ℝ) := by exact_mod_cast hm0_eq
    have h2 : (2 ^ d : ℝ) * (st0 : ℝ) = 8 := by exact_mod_cast h8
    dsimp [j0u]; push_cast at h1 ⊢
    calc (m0 : ℝ) + 8 * (u : ℝ) = (m0 : ℝ) + ((2 ^ d : ℝ) * (st0 : ℝ)) * (u : ℝ) := by rw [h2]
      _ = _ := by rw [mul_add]; linarith only [h1]
  rw [hCR, show (W1 : ℝ) = (W0 : ℝ) + ((m0 : ℝ) + 8 * (u : ℝ)) * (P1 : ℝ) - 8 * (P2' : ℝ) - (Q1 : ℝ) by linarith only [hWR], hm0R, hcU]
  have hmul1 : (ckF d k : ℝ) * ((2 ^ d : ℝ) * (j0u : ℝ) * (P1 : ℝ)) = (j0u : ℝ) * ((ck : ℝ) * (P1 : ℝ)) := by
    calc _ = (j0u : ℝ) * (((2 ^ d : ℝ) * (ckF d k : ℝ)) * (P1 : ℝ)) := by ring
      _ = _ := by rw [h2d_ck]
  have hmul2 : (ckF d k : ℝ) * (8 * (P2' : ℝ)) = (st0 : ℝ) * ((ck : ℝ) * (P2' : ℝ)) := by
    calc _ = (8 * (ckF d k : ℝ)) * (P2' : ℝ) := by ring
      _ = ((st0 : ℝ) * (ck : ℝ)) * (P2' : ℝ) := by rw [← hst0_ck]
      _ = _ := by ring
  linarith only [hmul1, hmul2]


noncomputable def cntC (sp : ModSpec) (c k i : ℕ) : ℕ :=
  countQ sp.q BCUT (MicroGrid.binQ (shOf sp k)) k (elemIdx sp c) i

noncomputable def gTruncC (sp : ModSpec) (c k i : ℕ) : ℕ :=
  if i ≤ jhiQ (shOf sp k) then cntC sp c k i else 0

noncomputable def baseLoC (sp : ModSpec) (c k ch : ℕ) : ℝ :=
  let sh := shOf sp k; let st := sp.st0 >>> sh
  let pk : ℝ := ((1 <<< sh : ℕ) : ℝ); let ck : ℝ := (((1260 / k) * 4096 : ℕ) : ℝ)
  let cut := jloQ sh - st + 1 - k + st * KW * ch
  pk * (ck * ((∑ i ∈ range cut, i * gTruncC sp c k i : ℕ) : ℝ) - 1260 * ((∑ i ∈ range cut, gTruncC sp c k i : ℕ) : ℝ))


noncomputable def baseHiC (sp : ModSpec) (c k ch : ℕ) : ℝ :=
  let sh := shOf sp k; let st := sp.st0 >>> sh
  let pk : ℝ := ((1 <<< sh : ℕ) : ℝ); let ck : ℝ := (((1260 / k) * 4096 : ℕ) : ℝ)
  let cut := jloQ sh - st + 1 + st * KW * ch
  pk * (ck * ((∑ i ∈ range cut, i * gTruncC sp c k i : ℕ) : ℝ) + (1260 * 4096 : ℝ) * ((∑ i ∈ range cut, gTruncC sp c k i : ℕ) : ℝ))

noncomputable def cntF (d c k i : ℕ) : ℕ :=
  countQ (fineSpec d).q BCUT (binF d) k (elemIdx (fineSpec d) c) i

noncomputable def gTruncF (d c k i : ℕ) : ℕ :=
  if i < k * origF d + lenF d k then cntF d c k i else 0

noncomputable def baseLoF (d c k ch : ℕ) : ℝ :=
  let jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  let cut := jloF - 7 - (k + 1) + 8 * KW * ch
  (ckF d k : ℝ) * ((∑ i ∈ range cut, i * gTruncF d c k i : ℕ) : ℝ) - 1260 * ((∑ i ∈ range cut, gTruncF d c k i : ℕ) : ℝ)


noncomputable def baseHiF (d c k ch : ℕ) : ℝ :=
  let jloF := 2 ^ d * jlo0Const + 2 ^ (d - 1)
  let cut := jloF - 7 + 8 * KW * ch
  (ckF d k : ℝ) * ((∑ i ∈ range cut, i * gTruncF d c k i : ℕ) : ℝ) + (uKF d : ℝ) * ((∑ i ∈ range cut, gTruncF d c k i : ℕ) : ℝ)

end
end Fine35
end F260

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve
noncomputable section

theorem word_shiftRight_lane {W N : ℕ} (hW : 0 < W) (g : ℕ → ℕ) (hg : ∀ i < N, g i < 2 ^ W) (s : ℕ) :
    word (2 ^ W) N g >>> (s * W) = word (2 ^ W) N (fun i => if i + s < N then g (i + s) else 0) := by
  have hg' : ∀ i < N, (if i + s < N then g (i + s) else 0) < 2 ^ W := fun i _ => by
    split_ifs with h; exact hg _ h; exact Nat.two_pow_pos W
  apply Nat.eq_of_testBit_eq; intro p
  rw [Nat.testBit_shiftRight]
  by_cases hp : p < W * N
  · set i := p / W; set j := p % W
    have hi : i < N := (Nat.div_lt_iff_lt_mul hW).2 (by simpa [mul_comm] using hp)
    have hj : j < W := Nat.mod_lt p hW
    have hp_eq : W * i + j = p := Nat.div_add_mod p W
    rw [← hp_eq, word_testBit hg' hi hj]
    have hidx : s * W + (W * i + j) = W * (i + s) + j := by ring
    rw [hidx]
    split_ifs with his
    · rw [word_testBit hg his hj]
    · rw [high_word g hg (by nlinarith), Nat.zero_testBit]
  · rw [high_word _ hg' (by omega), high_word g hg (by omega)]


theorem orAll_and_zero : ∀ {xs : List ℕ} {m : ℕ}, (orAll xs &&& m) = 0 → ∀ x ∈ xs, (x &&& m) = 0
  | [], _, _, _, hx => nomatch hx
  | a :: xs, m, h, x, hx => by
    unfold orAll at h
    have ha : a &&& m = 0 := Nat.eq_of_testBit_eq fun i => by
      have hb := congrArg (fun z : ℕ => z.testBit i) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb ⊢
      cases ha' : a.testBit i <;> cases hm' : m.testBit i <;> simp_all
    have hxs : orAll xs &&& m = 0 := Nat.eq_of_testBit_eq fun i => by
      have hb := congrArg (fun z : ℕ => z.testBit i) h
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hb ⊢
      cases hx' : (orAll xs).testBit i <;> cases hm' : m.testBit i <;> simp_all
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ha
    · exact orAll_and_zero hxs x hmem

theorem add_high128_and {L G m : ℕ} (hL : L < 2 ^ 128) (hm : m < 2 ^ 128) :
    (L + G * 2 ^ 128) &&& m = L &&& m := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases ht : t < 128
  · rw [show L + G * 2 ^ 128 = 2 ^ 128 * G + L by ring,
      Nat.testBit_two_pow_mul_add G hL, ite_eq_left ht]
  · rw [Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.and_false, Bool.and_false]

theorem foldNoMask1_word {P : ℕ → ℕ} (hP : ∀ i < NROW, P i < 2 ^ 97) :
    let Q1 := fun i => P i + if i + 1 < NROW then P (i + 1) else 0
    W128 P + (W128 P >>> 128) = W128 Q1 ∧ ∀ i < NROW, Q1 i < 2 ^ 98 := by
  have hP128 : ∀ i < NROW, P i < 2 ^ 128 := fun i hi => (hP i hi).trans (by decide)
  have hsh : word (2 ^ 128) NROW P >>> 128 = word (2 ^ 128) NROW (fun i => if i + 1 < NROW then P (i + 1) else 0) := by
    simpa [one_mul] using word_shiftRight_lane (W := 128) (N := NROW) (by decide) P hP128 1
  refine ⟨by unfold W128; rw [hsh, word_add], fun i hi => by
    dsimp only; split_ifs with h1
    · have := hP i hi; have := hP (i + 1) h1; omega
    · have := hP i hi; omega⟩

theorem foldNoMask2_word {Q1 : ℕ → ℕ} (hQ1 : ∀ i < NROW, Q1 i < 2 ^ 98) :
    let Q2 := fun i => Q1 i + if i + 2 < NROW then Q1 (i + 2) else 0
    W128 Q1 + (W128 Q1 >>> 256) = W128 Q2 ∧ ∀ i < NROW, Q2 i < 2 ^ 99 := by
  have hQ128 : ∀ i < NROW, Q1 i < 2 ^ 128 := fun i hi => (hQ1 i hi).trans (by decide)
  have hsh : word (2 ^ 128) NROW Q1 >>> 256 = word (2 ^ 128) NROW (fun i => if i + 2 < NROW then Q1 (i + 2) else 0) := by
    simpa using word_shiftRight_lane (W := 128) (N := NROW) (by decide) Q1 hQ128 2
  refine ⟨by unfold W128; rw [hsh, word_add], fun i hi => by
    dsimp only; split_ifs with h2
    · have := hQ1 i hi; have := hQ1 (i + 2) h2; omega
    · have := hQ1 i hi; omega⟩

theorem lane4_01_bit {d0 d1 d2 d3 v : ℕ} (h0 : d0 ≤ 1) (h1 : d1 ≤ 1) (h2 : d2 ≤ 1) (h3 : d3 ≤ 1) (hv : v < 128) :
    (d0 + d1 * 2 ^ 32 + d2 * 2 ^ 64 + d3 * 2 ^ 96).testBit v =
      decide (v % 32 = 0 ∧ (match v / 32 with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3) = 1) := by
  let f : ℕ → ℕ := fun m => match m with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3
  have hw : d0 + d1 * 2 ^ 32 + d2 * 2 ^ 64 + d3 * 2 ^ 96 = word (2 ^ 32) 4 f := by
    unfold word; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, f]; ring
  have hf : ∀ m < 4, f m < 2 ^ 32 := fun m hm => by
    interval_cases m <;> simp only [f] <;> omega
  have hfeq : v = 32 * (v / 32) + v % 32 := (Nat.div_add_mod v 32).symm
  conv_lhs => rw [hw, hfeq, word_testBit hf (by omega : v / 32 < 4) (Nat.mod_lt v (by decide))]
  have hfv : f (v / 32) ≤ 1 := by
    have : v / 32 < 4 := by omega
    interval_cases (v / 32) <;> simp only [f] <;> omega
  by_cases hm0 : v % 32 = 0
  · rw [hm0]
    have hbit : (f (v / 32)).testBit 0 = decide (f (v / 32) = 1) := by
      interval_cases h : f (v / 32) <;> decide
    rw [hbit]; simp only [f, true_and]
  · rw [decide_eq_false (by intro h; exact hm0 h.1)]
    exact Nat.testBit_lt_two_pow ((hfv.trans_lt (by decide : 1 < 2 ^ 1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem word_shiftLeft_small {S M s : ℕ} {F : ℕ → ℕ} :
    word (2 ^ S) M F <<< s = word (2 ^ S) M (fun q => F q <<< s) := by
  simp only [Nat.shiftLeft_eq]
  rw [mul_comm, word_mul_left]
  exact word_congr fun q _ => mul_comm _ _

theorem packShift4_bit {S M : ℕ} (hS : 156 ≤ S)
    {L0 L1 L2 L3 G : ℕ → ℕ → ℕ} :
    ∀ (xs : List ℕ) (off : ℕ), off + xs.length ≤ 8 →
      (∀ (t : ℕ) (ht : t < xs.length),
        xs[t] = word (2 ^ S) M (fun q => (L0 (off + t) q + L1 (off + t) q * 2 ^ 32 + L2 (off + t) q * 2 ^ 64 + L3 (off + t) q * 2 ^ 96) + G (off + t) q * 2 ^ 128) ∧
        ∀ q < M, L0 (off + t) q ≤ 1 ∧ L1 (off + t) q ≤ 1 ∧ L2 (off + t) q ≤ 1 ∧ L3 (off + t) q ≤ 1 ∧
          (L0 (off + t) q + L1 (off + t) q * 2 ^ 32 + L2 (off + t) q * 2 ^ 64 + L3 (off + t) q * 2 ^ 96) + G (off + t) q * 2 ^ 128 < 2 ^ (S - 28)) →
      ∀ q < M, ∀ u < 128,
        (packShift4 (4 * off) xs).testBit (S * q + u) =
          decide (u % 4 = 0 ∧ off ≤ (u % 32) / 4 ∧ (u % 32) / 4 < off + xs.length ∧
            (match u / 32 with | 0 => L0 | 1 => L1 | 2 => L2 | _ => L3) ((u % 32) / 4) q = 1)
  | [], off, _, _, q, _, u, _ => by
    simp only [packShift4, Nat.zero_testBit, List.length_nil, add_zero]
    rw [decide_eq_false]; omega
  | x :: xs, off, hlen, hxs, q, hq, u, hu => by
    simp only [packShift4, Nat.testBit_or]
    have h0 := hxs 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    have htail := packShift4_bit hS xs (off + 1) (by simp at hlen; omega) (fun t ht => by
      have h := hxs (t + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, show off + (t + 1) = off + 1 + t by omega] at h
      exact h) q hq u hu
    rw [show 4 * off + 4 = 4 * (off + 1) by ring, htail]
    have h4off : 4 * off ≤ 28 := by simp at hlen; omega
    have hlane_lt : ∀ q' < M, ((L0 off q' + L1 off q' * 2 ^ 32 + L2 off q' * 2 ^ 64 + L3 off q' * 2 ^ 96) + G off q' * 2 ^ 128) * 2 ^ (4 * off) < 2 ^ S := fun q' hq' => by
      have hb := (h0.2 q' hq').2.2.2.2
      calc _ < 2 ^ (S - 28) * 2 ^ (4 * off) := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
        _ = 2 ^ (S - 28 + 4 * off) := (pow_add ..).symm
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
    have hx_sh : x <<< (4 * off) = word (2 ^ S) M (fun q' =>
        ((L0 off q' + L1 off q' * 2 ^ 32 + L2 off q' * 2 ^ 64 + L3 off q' * 2 ^ 96) + G off q' * 2 ^ 128) <<< (4 * off)) := by
      rw [h0.1]; exact word_shiftLeft_small
    have hx_bit : (x <<< (4 * off)).testBit (S * q + u) =
        decide (u % 4 = 0 ∧ (u % 32) / 4 = off ∧
          (match u / 32 with | 0 => L0 | 1 => L1 | 2 => L2 | _ => L3) off q = 1) := by
      rw [hx_sh, word_testBit (fun q' hq' => by simpa [Nat.shiftLeft_eq] using hlane_lt q' hq') hq (by omega),
        Nat.testBit_shiftLeft]
      have hq0 := h0.2 q hq
      by_cases hle : 4 * off ≤ u
      · rw [decide_eq_true hle, Bool.true_and]
        have hL128 : L0 off q + L1 off q * 2 ^ 32 + L2 off q * 2 ^ 64 + L3 off q * 2 ^ 96 < 2 ^ 128 := by omega
        rw [show (L0 off q + L1 off q * 2 ^ 32 + L2 off q * 2 ^ 64 + L3 off q * 2 ^ 96) + G off q * 2 ^ 128 =
            2 ^ 128 * G off q + (L0 off q + L1 off q * 2 ^ 32 + L2 off q * 2 ^ 64 + L3 off q * 2 ^ 96) by ring,
          Nat.testBit_two_pow_mul_add _ hL128, ite_eq_left (by omega : u - 4 * off < 128),
          lane4_01_bit hq0.1 hq0.2.1 hq0.2.2.1 hq0.2.2.2.1 (by omega)]
        by_cases hcond : (u - 4 * off) % 32 = 0
        · have hmod4 : u % 4 = 0 := by omega
          have hdiv4 : (u % 32) / 4 = off := by omega
          have hdiv32 : (u - 4 * off) / 32 = u / 32 := by omega
          have hu32 : u / 32 < 4 := by omega
          rw [hdiv32]; simp only [hcond, hmod4, hdiv4, true_and]
          interval_cases (u / 32) <;> rfl
        · have hnot : ¬(u % 4 = 0 ∧ (u % 32) / 4 = off) := by omega
          rw [decide_eq_false (by tauto), decide_eq_false (by tauto)]
      · rw [decide_eq_false hle, Bool.false_and, decide_eq_false]
        intro ⟨h1, h2, _⟩; omega
    rw [hx_bit]
    simp only [List.length_cons]
    by_cases hmod4 : u % 4 = 0
    · by_cases heq : (u % 32) / 4 = off
      · simp [hmod4, heq]
      · simp only [hmod4, heq, false_and, true_and, decide_false, Bool.false_or]
        congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
          fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩
    · simp [hmod4]

end
end RowSieve
end F260
