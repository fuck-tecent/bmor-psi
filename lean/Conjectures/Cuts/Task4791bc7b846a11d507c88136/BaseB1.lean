import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseA2Tail2

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open scoped ArithmeticFunction.Moebius
abbrev tierCC (tk : ℕ) : ℕ := tierCellCount tk
def tierNC (tk : ℕ) : ℕ := tierCC tk + 1
def tierD : ℕ → ℕ
  | 0 => 20
  | 1 => 19
  | 2 => 18
  | _ => 18
def tierLens : ℕ → List ℕ
  | 0 => [78672, 82596, 78933, 80605, 84879, 80933, 80485, 66218]
  | 1 => [39336, 41298, 39467, 40302, 42440, 40466, 40243, 28344]
  | 2 => [19668, 20649, 19734, 20151, 21220, 20233, 20121, 12949]
  | _ => [19669, 20649, 19733, 20151, 21220, 20233, 20122, 12949]
def edgeFast (j : ℕ) : ℕ :=
  force (j / 512) fun b =>
  force (j % 512) fun r =>
  force (Task4791Edges.large (b / 128)).1 fun lg =>
  force (Task4791Edges.mid (b % 128)).1 fun md =>
  force ((lg * md) >>> 104) fun s1 =>
  force ((Task4791Edges.lower >>> (256 * r)) &&& ((1 <<< 256) - 1)) fun f1 =>
    (s1 * f1 + ((1 <<< 208) - 1)) >>> 208
private theorem edgeFast_eq {j : ℕ} (hj : j < 15826944) :
    edgeFast j = Task4791Edges.edge j := by
  unfold edgeFast Task4791Edges.edge Task4791Edges.ceilProd Task4791Edges.seed
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq]
  have hb : j / 512 < 30976 := by omega
  have hr : j % 512 < 512 := Nat.mod_lt j (by decide)
  have hblt : Nat.blt (j / 512) 30976 = true := Nat.blt_eq.mpr hb
  dsimp only [Task4791Edges.tileSize]
  rw [hblt, Bool.cond_true]
  unfold Low43.Edges.mul
  dsimp only [Task4791Edges.spec524k, Task4791Edges.scale524k]
  have hf : (Task4791Edges.lower >>> (256 * (j % 512))) &&& ((1 <<< 256) - 1) =
      (Low43.Edges.atIndex Task4791Edges.spec524k (Nat.mod j 512)).1 := by
    have hfit : ∀ r < 512, (Low43.Edges.atIndex Task4791Edges.spec524k r).1 < 2 ^ 256 := fun r hr' => by
      have h1 := Task4791Edges.ordered (Task4791Edges.atIndex_covers524k r)
      have h2 := Task4791Edges.micro_upper hr'
      have h3 : (2 : ℕ) ^ 105 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hl := Low43.Words.lane_word 256 512
      (fun r => (Low43.Edges.atIndex Task4791Edges.spec524k r).1) hfit hr
    rw [← Task4791Edges.lower_spec] at hl
    unfold Low43.Words.lane at hl
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    exact hl
  dsimp only [Task4791Edges.spec524k, Task4791Edges.scale524k] at hf
  rw [hf, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  rfl
def nodeFn (tk i : ℕ) : ℕ :=
  Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * i))
def nodeFnFast (tk i : ℕ) : ℕ :=
  edgeFast (2 ^ tk * (tierJ0 tk + tierStride tk * i))
def sqrtFn (tk i : ℕ) : ℕ :=
  Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * i) / 2 + 1)
private theorem pb_concat (w n1 n2 N : ℕ) (hN : n1 + n2 = N) (f : ℕ → ℕ) :
    packed w n1 f + (packed w n2 (fun i => f (n1 + i)) <<< (w * n1)) = packed w N f := by
  subst hN
  rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n1)]
  exact (Cyclo43.Words.split (2 ^ w) n1 n2 f).symm
private theorem pb_pack_sub (w n : ℕ) (g f : ℕ → ℕ) (hle : ∀ i < n, f i ≤ g i) :
    packed w n g - packed w n f = packed w n (fun i => g i - f i) := by
  have h : packed w n (fun i => g i - f i) + packed w n f = packed w n g := by
    rw [pack_add]
    exact pack_congr w n fun i hi => Nat.sub_add_cancel (hle i hi)
  omega
private theorem pb_low_packed (w n : ℕ) (f : ℕ → ℕ) :
    Low43.HistLanes.packed w n f = packed w n f := rfl
private theorem edge_log_ge {j : ℕ} (hj : j < 15826944) :
    (j : ℝ) / 524288 ≤ Real.log (Task4791Edges.edge j : ℝ) := by
  have hpos : 0 < Task4791Edges.edge j := by
    have h0 : Task4791Edges.edge 0 = 1 := by decide +kernel
    have hm := edge_mono (Nat.zero_le j) hj
    omega
  have hle := (le_index_all hj hpos).mp le_rfl
  have hb := logBin_bounds R524k hpos
  have h1 : (j : ℝ) / 524288 ≤ (logBin R524k (Task4791Edges.edge j) : ℝ) / 524288 := by
    apply div_le_div_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
  exact h1.trans (by simpa [R524k] using hb.1)
private theorem edge_pred_log_lt {j : ℕ} (hj : j < 15826944) (h2 : 2 ≤ Task4791Edges.edge j) :
    Real.log ((Task4791Edges.edge j - 1 : ℕ) : ℝ) < (j : ℝ) / 524288 := by
  have hpos : 0 < Task4791Edges.edge j - 1 := by omega
  have hnot : ¬ Task4791Edges.edge j ≤ Task4791Edges.edge j - 1 := by omega
  have hlt : logBin R524k (Task4791Edges.edge j - 1) < j := by
    by_contra hge
    exact hnot ((le_index_all hj hpos).mpr (by omega))
  have hb := (logBin_bounds R524k hpos).2
  have h1 : ((logBin R524k (Task4791Edges.edge j - 1) : ℝ) + 1) / 524288 ≤ (j : ℝ) / 524288 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show logBin R524k (Task4791Edges.edge j - 1) + 1 ≤ j by omega)
  exact lt_of_lt_of_le (by simpa [R524k] using hb) h1
private theorem edge_log_tight {j : ℕ} (hj : j < 15826944) (h2 : 2 ≤ Task4791Edges.edge j) :
    Real.log (Task4791Edges.edge j : ℝ) <
      (j : ℝ) / 524288 + 1 / ((Task4791Edges.edge j - 1 : ℕ) : ℝ) := by
  have hp := edge_pred_log_lt hj h2
  set e := Task4791Edges.edge j
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hem_pos : (0 : ℝ) < ((e - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < e - 1)
  have hsub : Real.log (e : ℝ) - Real.log ((e - 1 : ℕ) : ℝ) ≤ 1 / ((e - 1 : ℕ) : ℝ) := by
    rw [← Real.log_div he_pos.ne' hem_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos he_pos hem_pos)
    have h2' : (e : ℝ) / ((e - 1 : ℕ) : ℝ) - 1 = 1 / ((e - 1 : ℕ) : ℝ) := by
      have hcast : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one]
      rw [hcast]; field_simp [show (e : ℝ) - 1 ≠ 0 by linarith [hcast ▸ hem_pos]]; ring
    linarith
  linarith
theorem nodeIdx_lt {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    2 ^ tk * (tierJ0 tk + tierStride tk * i) < 15826944 := by
  interval_cases tk <;> simp only [tierJ0, tierStride, tierCC, tierCellCount] at hi ⊢ <;> omega
theorem nodeFnFast_eq {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    nodeFnFast tk i = nodeFn tk i :=
  edgeFast_eq (nodeIdx_lt htk hi)
private theorem nodeFn_bounds_check :
    (List.range 4).all (fun tk =>
      decide (900000000000 ≤ nodeFn tk 0 ∧ nodeFn tk (tierCC tk) ≤ 11200500000000 ∧
              sqrtFn tk (tierCC tk) ≤ 3350000)) = true := by
  decide +kernel
theorem nodeFn_ge_900B {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    900000000000 ≤ nodeFn tk i := by
  have hc := of_decide_eq_true (List.all_eq_true.mp nodeFn_bounds_check tk (List.mem_range.mpr htk))
  exact hc.1.trans (edge_mono (Nat.mul_le_mul_left _ (by omega)) (nodeIdx_lt htk hi))
theorem nodeFn_le_cap {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    nodeFn tk i ≤ 11200500000000 := by
  have hc := of_decide_eq_true (List.all_eq_true.mp nodeFn_bounds_check tk (List.mem_range.mpr htk))
  exact (edge_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _))
    (nodeIdx_lt htk le_rfl)).trans hc.2.1
theorem sqrtFn_le_cap {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    sqrtFn tk i ≤ 3350000 := by
  have hc := of_decide_eq_true (List.all_eq_true.mp nodeFn_bounds_check tk (List.mem_range.mpr htk))
  have h1 : 2 ^ tk * (tierJ0 tk + tierStride tk * i) / 2 + 1 ≤
      2 ^ tk * (tierJ0 tk + tierStride tk * tierCC tk) / 2 + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _))) 1
  have h2 : 2 ^ tk * (tierJ0 tk + tierStride tk * tierCC tk) / 2 + 1 < 15826944 := by
    have := nodeIdx_lt htk le_rfl; omega
  exact (edge_mono h1 h2).trans hc.2.2
theorem nodeFn_log_lo {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) ≤ Real.log (nodeFn tk i : ℝ) := by
  have h := edge_log_ge (nodeIdx_lt htk hi)
  have hmR : ((2 ^ tk : ℕ) : ℝ) * ((tierR tk : ℕ) : ℝ) = (524288 : ℝ) := by
    exact_mod_cast tierR_mul_pow tk htk
  have hm_pos : (0 : ℝ) < ((2 ^ tk : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos tk
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := by exact_mod_cast (tierR tk).2
  have heq : ((2 ^ tk * (tierJ0 tk + tierStride tk * i) : ℕ) : ℝ) / 524288 =
      ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← hmR]; field_simp [hm_pos.ne', hR_pos.ne']
  rw [heq] at h; exact h
theorem nodeFn_log_hi {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    Real.log (nodeFn tk i : ℝ) < (((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) + 1) / ((tierR tk : ℕ) : ℝ) := by
  have hge := nodeFn_ge_900B htk hi
  unfold nodeFn at hge ⊢
  have ht := edge_log_tight (nodeIdx_lt htk hi) (by omega)
  have hmR : ((2 ^ tk : ℕ) : ℝ) * ((tierR tk : ℕ) : ℝ) = (524288 : ℝ) := by
    exact_mod_cast tierR_mul_pow tk htk
  have hm_pos : (0 : ℝ) < ((2 ^ tk : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos tk
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := by exact_mod_cast (tierR tk).2
  have heq : ((2 ^ tk * (tierJ0 tk + tierStride tk * i) : ℕ) : ℝ) / 524288 =
      ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← hmR]; field_simp [hm_pos.ne', hR_pos.ne']
  have hinv : 1 / ((Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * i)) - 1 : ℕ) : ℝ) <
      1 / ((tierR tk : ℕ) : ℝ) := by
    apply one_div_lt_one_div_of_lt hR_pos
    have hlt : (tierR tk : ℕ) < Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * i)) - 1 := by
      have : (tierR tk : ℕ) ≤ 524288 := by interval_cases tk <;> decide
      omega
    exact_mod_cast hlt
  rw [heq] at ht
  rw [add_div]
  linarith
theorem nodeFn_sqrt_le {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    Real.sqrt (nodeFn tk i : ℝ) ≤ (sqrtFn tk i : ℝ) := by
  have hge := nodeFn_ge_900B htk hi
  unfold nodeFn at hge ⊢
  have ht := edge_log_tight (nodeIdx_lt htk hi) (by omega)
  have heven : 2 ∣ 2 ^ tk * (tierJ0 tk + tierStride tk * i) := by
    interval_cases tk <;> simp only [tierJ0, tierStride] <;> omega
  set j := 2 ^ tk * (tierJ0 tk + tierStride tk * i)
  set h := j / 2
  have hj2h : 2 * h = j := by omega
  have hinv : 1 / ((Task4791Edges.edge j - 1 : ℕ) : ℝ) < 1 / (524288 : ℝ) := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    exact_mod_cast (show 524288 < Task4791Edges.edge j - 1 by omega)
  have hlog : Real.log (Task4791Edges.edge j : ℝ) < ((2 * h + 1 : ℕ) : ℝ) / ((R524k : ℕ) : ℝ) := by
    have h524 : ((R524k : ℕ) : ℝ) = 524288 := by norm_num [R524k]
    rw [h524, Nat.cast_add, Nat.cast_one, add_div, show ((2 * h : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast hj2h]
    linarith
  have hs_idx : h + 1 < 15826944 := by have := nodeIdx_lt htk hi; omega
  have hs_pos : 0 < Task4791Edges.edge (h + 1) := by
    have h0 : Task4791Edges.edge 0 = 1 := by decide +kernel
    have := edge_mono (Nat.zero_le (h + 1)) hs_idx; omega
  have hs_exp : Real.exp (((h + (1 + 1) / 2 : ℕ) : ℝ) / ((R524k : ℕ) : ℝ)) ≤ (sqrtFn tk i : ℝ) := by
    have hlg := edge_log_ge hs_idx
    have h1 : Real.exp (((h + 1 : ℕ) : ℝ) / 524288) ≤ Real.exp (Real.log (Task4791Edges.edge (h + 1) : ℝ)) :=
      Real.exp_le_exp.mpr hlg
    rw [Real.exp_log (by exact_mod_cast hs_pos)] at h1
    simpa [sqrtFn, R524k, h, j] using h1
  exact sqrtEdge_hi (R := R524k) (k := 1) hlog hs_exp
def tileEven128 (rIn outM m512 : ℕ) (cm : List (ℕ × ℕ × ℕ)) (b : ℕ) : ℕ :=
  let x := (seed b).1
  force ((((lower * x + rIn) >>> 208) &&& outM) &&& m512) fun ev =>
    applyCompactMasks cm ev
def tileAll128 (rIn outM : ℕ) (cm : List (ℕ × ℕ × ℕ)) (b : ℕ) : ℕ :=
  let x := (seed b).1
  force (((lower * x + rIn) >>> 208) &&& outM) fun raw =>
    applyCompactMasks cm raw
private theorem tileEven128_eq {b : ℕ} (hb : b < 30912) :
    tileEven128 cRound.val cOutM.val (patMask 512 128 8) (mkCompactMasks 8 512 128) b =
      packed 128 256 (fun j => Task4791Edges.edge (512 * b + 2 * j)) := by
  unfold tileEven128
  rw [cRound.eq, cOutM.eq, force_eq]
  change applyCompactMasks (mkCompactMasks 8 512 128) (packedTile lower (seed b).1 &&& patMask 512 128 8) = _
  rw [packedTile_eq_packed hb, ← pb_low_packed, show (512 : ℕ) = 2 * 256 by decide,
    Low43.HistLanes.pairs 256 256, pb_low_packed, patMask_eq 512 128 8 (by decide)]
  have hedge_lt : ∀ i < 512, Task4791Edges.edge (512 * b + i) < 2 ^ 128 := fun i hi => by
    have hlt : Task4791Edges.edge (512 * b + i) ≤ Task4791Edges.edge 15826943 :=
      edge_mono (by omega) (by decide)
    have hc : Task4791Edges.edge 15826943 < 2 ^ 128 := by decide +kernel
    omega
  have hfit512 : Fits 512 (2 ^ 8) (fun j => Task4791Edges.edge (512 * b + 2 * j) +
      Task4791Edges.edge (512 * b + (2 * j + 1)) * 2 ^ 256) := fun j hj => by
    have h256 : (2 : ℕ) ^ 128 < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact pair_bound (w := 256) (h := 256) le_rfl
      ((hedge_lt (2 * j) (by omega)).trans h256)
      ((hedge_lt (2 * j + 1) (by omega)).trans h256)
  rw [show 2 * 256 = 512 by decide]
  have hlen8 : packed 512 256 = packed 512 (2 ^ 8) := rfl
  rw [hlen8, packed_and_mask (by decide) (by decide) _ hfit512]
  have hcongr : packed 512 (2 ^ 8)
      (fun j => (Task4791Edges.edge (512 * b + 2 * j) +
        Task4791Edges.edge (512 * b + (2 * j + 1)) * 2 ^ 256) % 2 ^ 128) =
      packed 512 (2 ^ 8) (fun j => Task4791Edges.edge (512 * b + 2 * j)) := by
    refine pack_congr 512 (2 ^ 8) fun j hj => ?_
    rw [show 2 ^ 256 = 2 ^ 128 * 2 ^ 128 by rw [← pow_add], ← Nat.mul_assoc,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hedge_lt (2 * j) (by omega))]
  rw [hcongr]
  exact applyCompactMasks_eq 8 512 128 (by decide) (by decide) _ (fun j hj => hedge_lt (2 * j) (by omega))
private theorem tileAll128_eq {b : ℕ} (hb : b < 30912) :
    tileAll128 cRound.val cOutM.val (mkCompactMasks 9 256 128) b =
      packed 128 512 (fun i => Task4791Edges.edge (512 * b + i)) := by
  unfold tileAll128
  rw [cRound.eq, cOutM.eq, force_eq]
  change applyCompactMasks (mkCompactMasks 9 256 128) (packedTile lower (seed b).1) = _
  rw [packedTile_eq_packed hb]
  have hedge_lt : ∀ i < 512, Task4791Edges.edge (512 * b + i) < 2 ^ 128 := fun i hi => by
    have hlt : Task4791Edges.edge (512 * b + i) ≤ Task4791Edges.edge 15826943 :=
      edge_mono (by omega) (by decide)
    have hc : Task4791Edges.edge 15826943 < 2 ^ 128 := by decide +kernel
    omega
  have h512 : (512 : ℕ) = 2 ^ 9 := by decide
  rw [h512]
  exact applyCompactMasks_eq 9 256 128 (by decide) (by decide) _ hedge_lt
def buildTileTree (tileBits : ℕ) (leaf : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, b0, 1 => leaf b0
  | 0, _, _ => 0
  | fuel + 1, b0, cnt =>
    let mid := cnt / 2
    force (buildTileTree tileBits leaf fuel b0 mid) fun lo =>
    force (buildTileTree tileBits leaf fuel (b0 + mid) (cnt - mid)) fun hi =>
      lo + (hi <<< (tileBits * mid))
private theorem buildTileTree_eq (w lanes : ℕ) (leaf : ℕ → ℕ) (f : ℕ → ℕ) :
    ∀ fuel b0 cnt, cnt ≤ 2 ^ fuel →
      (∀ b, b0 ≤ b → b < b0 + cnt → leaf b = packed w lanes (fun j => f (lanes * b + j))) →
      buildTileTree (w * lanes) leaf fuel b0 cnt =
        packed w (lanes * cnt) (fun i => f (lanes * b0 + i))
  | 0, b0, cnt, hle, hleaf => by
    have h1 : cnt = 0 ∨ cnt = 1 := by simp at hle; omega
    rcases h1 with rfl | rfl
    · simp [buildTileTree, packed, word]
    · simp only [buildTileTree, Nat.mul_one]; exact hleaf b0 le_rfl (by omega)
  | fuel + 1, b0, 0, _, _ => by simp [buildTileTree, packed, word]
  | fuel + 1, b0, 1, _, hleaf => by
    simp only [buildTileTree, Nat.mul_one]; exact hleaf b0 le_rfl (by omega)
  | fuel + 1, b0, cnt + 2, hle, hleaf => by
    rw [buildTileTree, force_eq, force_eq]
    · set mid := (cnt + 2) / 2
      have h2f : cnt + 2 ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hle
      have hmlt : mid ≤ 2 ^ fuel := by omega
      have hrmlt : cnt + 2 - mid ≤ 2 ^ fuel := by omega
      rw [buildTileTree_eq w lanes leaf f fuel b0 mid hmlt (fun b hlo hhi => hleaf b hlo (by omega)),
        buildTileTree_eq w lanes leaf f fuel (b0 + mid) (cnt + 2 - mid) hrmlt (fun b hlo hhi => hleaf b (by omega) (by omega))]
      have hR : packed w (lanes * (cnt + 2 - mid)) (fun i => f (lanes * (b0 + mid) + i)) =
          packed w (lanes * (cnt + 2 - mid)) (fun i => f (lanes * b0 + (lanes * mid + i))) :=
        pack_congr w _ fun i _ => by congr 1; ring
      rw [hR, Nat.mul_assoc w lanes mid]
      exact pb_concat w (lanes * mid) (lanes * (cnt + 2 - mid)) (lanes * (cnt + 2))
        (by rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]) (fun i => f (lanes * b0 + i))
    · omega
    · omega
noncomputable def computeNodes524k : ℕ :=
  force (patMask 512 128 8) fun m512 =>
  forceTripleList (mkCompactMasks 8 512 128) fun cm =>
  force (buildTileTree (128 * 256) (tileEven128 cRound.val cOutM.val m512 cm) 12 28294 2475) fun raw =>
    (raw >>> (128 * 42)) &&& ((1 <<< (128 * 633321)) - 1)
noncomputable def computeSqrt524k : ℕ :=
  forceTripleList (mkCompactMasks 9 256 128) fun cm =>
  force (buildTileTree (128 * 512) (tileAll128 cRound.val cOutM.val cm) 11 14147 1238) fun raw =>
    (raw >>> (128 * 43)) &&& ((1 <<< (128 * 633321)) - 1)
private theorem computeNodes524k_eq :
    computeNodes524k = packed 128 633321 (fun i => nodeFn 0 i) := by
  unfold computeNodes524k
  rw [force_eq, forceTripleList_eq, force_eq]
  have htree := buildTileTree_eq 128 256
    (tileEven128 cRound.val cOutM.val (patMask 512 128 8) (mkCompactMasks 8 512 128))
    (fun k => Task4791Edges.edge (2 * k)) 12 28294 2475 (by decide)
    (fun b _ hhi => by
      rw [tileEven128_eq (by omega)]
      exact pack_congr 128 256 fun j _ => by congr 1; ring)
  rw [htree]
  have hfit : Fits 128 (256 * 2475) (fun i => Task4791Edges.edge (2 * (256 * 28294 + i))) := fun i hi => by
    have hlt := edge_mono (j1 := 2 * (256 * 28294 + i)) (j2 := 15826943) (by omega) (by decide)
    have hc : Task4791Edges.edge 15826943 < 2 ^ 128 := by decide +kernel
    exact hlt.trans_lt hc
  rw [packed_slice_range (by decide) (by decide) _ hfit]
  refine pack_congr 128 633321 fun i _ => ?_
  change Task4791Edges.edge (2 * (256 * 28294 + (42 + i))) = Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * i))
  exact congrArg Task4791Edges.edge (by ring)
private theorem computeSqrt524k_eq :
    computeSqrt524k = packed 128 633321 (fun i => sqrtFn 0 i) := by
  unfold computeSqrt524k
  rw [forceTripleList_eq, force_eq]
  have htree := buildTileTree_eq 128 512
    (tileAll128 cRound.val cOutM.val (mkCompactMasks 9 256 128))
    Task4791Edges.edge 11 14147 1238 (by decide)
    (fun b _ hhi => tileAll128_eq (by omega))
  rw [htree]
  have hfit : Fits 128 (512 * 1238) (fun i => Task4791Edges.edge (512 * 14147 + i)) := fun i hi => by
    have hlt := edge_mono (j1 := 512 * 14147 + i) (j2 := 15826943) (by omega) (by decide)
    have hc : Task4791Edges.edge 15826943 < 2 ^ 128 := by decide +kernel
    exact hlt.trans_lt hc
  rw [packed_slice_range (by decide) (by decide) _ hfit]
  refine pack_congr 128 633321 fun i _ => ?_
  change Task4791Edges.edge (512 * 14147 + (43 + i)) = Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * i) / 2 + 1)
  exact congrArg Task4791Edges.edge (by omega)
def sub2Tree128 (mLo : ℕ) (cm : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then applyCompactMasks cm (x &&& mLo)
    else
      let mid := nc / 2
      force (x &&& ((1 <<< (256 * 16384 * mid)) - 1)) fun xL =>
      force (x >>> (256 * 16384 * mid)) fun xR =>
      force (sub2Tree128 mLo cm fuel mid xL) fun yL =>
      force (sub2Tree128 mLo cm fuel (nc - mid) xR) fun yR =>
        yL + (yR <<< (128 * 16384 * mid))
def subsample2_128 (outLen x : ℕ) : ℕ :=
  let nc := (outLen + 16383) / 16384
  force (x &&& ((1 <<< (128 * (2 * outLen))) - 1)) fun xTrim =>
  force (patMask 256 128 14) fun mLo =>
  forceTripleList (mkCompactMasks 14 256 128) fun cm =>
    sub2Tree128 mLo cm nc nc xTrim
private theorem sub2Tree128_eq :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 16384 * nc → Fits 128 (2 * len) f →
      sub2Tree128 (patMask 256 128 14) (mkCompactMasks 14 256 128) fuel nc (packed 128 (2 * len) f) =
        packed 128 len (fun i => f (2 * i))
  | 0, nc, len, _, hnf, hln, _ => by
    have h0 : nc = 0 := by omega
    subst h0; simp at hln; subst hln; simp [sub2Tree128, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit => by
    unfold sub2Tree128
    by_cases h0 : nc = 0
    · subst h0; simp at hln; subst hln; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1; rw [ite_eq_left rfl]
        let g : ℕ → ℕ := fun i => if i < len then f (2 * i) + f (2 * i + 1) * 2 ^ 128 else 0
        have hpairs : packed 128 (2 * len) f = packed 256 (2 ^ 14) g := by
          rw [← pb_low_packed, Low43.HistLanes.pairs 128 len f, pb_low_packed]
          unfold packed word
          have hsp : 2 ^ 14 = len + (2 ^ 14 - len) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz : ∑ x ∈ range (2 ^ 14 - len), g (len + x) * (2 ^ 256) ^ (len + x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [g, show ¬ len + x < len by omega]
          rw [hz, Nat.add_zero]
          exact sum_congr rfl fun i hi => by simp [g, mem_range.mp hi]
        have hg_fit : Fits 256 (2 ^ 14) g := fun i _ => by
          dsimp only [g]; split_ifs with hi
          · have a := hfit (2 * i) (by omega); have b := hfit (2 * i + 1) (by omega)
            have h256 : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by rw [← pow_add]
            nlinarith
          · exact Nat.two_pow_pos _
        rw [hpairs, patMask_eq 256 128 14 (by decide), packed_and_mask (by decide) (by decide) g hg_fit]
        have hcongr : packed 256 (2 ^ 14) (fun i => g i % 2 ^ 128) =
            packed 256 (2 ^ 14) (fun i => if i < len then f (2 * i) else 0) := by
          refine pack_congr 256 (2 ^ 14) fun i _ => ?_
          dsimp only [g]; split_ifs with hi
          · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hfit (2 * i) (by omega))]
          · simp
        rw [hcongr, applyCompactMasks_eq 14 256 128 (by decide) (by decide) _ (fun i _ => by
          split_ifs with hi; exact hfit (2 * i) (by omega); exact Nat.two_pow_pos _)]
        unfold packed word
        have hsp : 2 ^ 14 = len + (2 ^ 14 - len) := by omega
        conv_lhs => rw [hsp, Finset.sum_range_add]
        have hz : ∑ x ∈ range (2 ^ 14 - len), (if len + x < len then f (2 * (len + x)) else 0) * (2 ^ 128) ^ (len + x) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [show ¬ len + x < len by omega]
        rw [hz, Nat.add_zero]
        exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
      · rw [ite_eq_right h1, force_eq, force_eq, force_eq, force_eq]
        set mid := nc / 2
        have hmlt : mid ≤ fuel := by have := Nat.div_lt_self (by omega : 0 < nc) (by decide : 1 < 2); omega
        have hrmlt : nc - mid ≤ fuel := by have := Nat.div_pos (by omega : 2 ≤ nc) (by decide : 0 < 2); omega
        have hbits : 256 * 16384 * mid = 128 * (2 * (16384 * mid)) := by ring
        by_cases hle : 16384 * mid ≤ len
        · have hlo : packed 128 (2 * len) f &&& ((1 <<< (256 * 16384 * mid)) - 1) = packed 128 (2 * (16384 * mid)) f := by
            rw [hbits]
            simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
              packed_slice_range (w := 128) (N := 2 * len) (off := 0) (len := 2 * (16384 * mid)) (by decide) (by omega) f hfit
          have hhi : packed 128 (2 * len) f >>> (256 * 16384 * mid) =
              packed 128 (2 * (len - 16384 * mid)) (fun i => f (2 * (16384 * mid) + i)) := by
            rw [hbits]
            have hs := packed_slice_range (w := 128) (N := 2 * len) (off := 2 * (16384 * mid))
              (len := 2 * (len - 16384 * mid)) (by decide) (by omega) f hfit
            have hlt : packed 128 (2 * len) f >>> (128 * (2 * (16384 * mid))) < 2 ^ (128 * (2 * (len - 16384 * mid))) := by
              rw [Nat.shiftRight_eq_div_pow]
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              rw [← pow_add, show 128 * (2 * (len - 16384 * mid)) + 128 * (2 * (16384 * mid)) = 128 * (2 * len) by omega]
              exact packed_lt 128 (2 * len) f hfit
            rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
          rw [hlo, hhi,
            sub2Tree128_eq fuel mid (16384 * mid) f hmlt le_rfl (fun i hi => hfit i (by omega)),
            sub2Tree128_eq fuel (nc - mid) (len - 16384 * mid) (fun i => f (2 * (16384 * mid) + i)) hrmlt
              (by rw [Nat.mul_sub]; omega) (fun i hi => hfit _ (by omega))]
          have hR : packed 128 (len - 16384 * mid) (fun i => f (2 * (16384 * mid) + 2 * i)) =
              packed 128 (len - 16384 * mid) (fun i => f (2 * (16384 * mid + i))) :=
            pack_congr 128 _ fun i _ => by congr 1; ring
          rw [hR, Nat.mul_assoc 128 16384 mid]
          exact pb_concat 128 (16384 * mid) (len - 16384 * mid) len (by omega) (fun i => f (2 * i))
        · have hlt : packed 128 (2 * len) f < 2 ^ (256 * 16384 * mid) :=
            (packed_lt 128 (2 * len) f hfit).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          have hlo : packed 128 (2 * len) f &&& ((1 <<< (256 * 16384 * mid)) - 1) = packed 128 (2 * len) f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
          have hhi : packed 128 (2 * len) f >>> (256 * 16384 * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          have hz : (0 : ℕ) = packed 128 (2 * 0) (fun _ => 0) := by simp [packed, word]
          rw [hlo, hhi, sub2Tree128_eq fuel mid len f hmlt (by omega) hfit]
          conv_lhs => rw [hz, sub2Tree128_eq fuel (nc - mid) 0 (fun _ => 0) hrmlt (by omega) (fun _ h => by omega)]
          simp [packed, word]
private theorem subsample2_128_eq {N outLen : ℕ} (hbd : 2 * outLen ≤ N) (f : ℕ → ℕ) (hfit : Fits 128 N f) :
    subsample2_128 outLen (packed 128 N f) = packed 128 outLen (fun i => f (2 * i)) := by
  unfold subsample2_128
  dsimp only
  rw [force_eq, force_eq, forceTripleList_eq]
  have htr : packed 128 N f &&& ((1 <<< (128 * (2 * outLen))) - 1) = packed 128 (2 * outLen) f := by
    simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
      packed_slice_range (w := 128) (N := N) (off := 0) (len := 2 * outLen) (by decide) (by omega) f hfit
  rw [htr]
  have hnc : outLen ≤ 16384 * ((outLen + 16383) / 16384) := by
    have hdm := Nat.div_add_mod (outLen + 16383) 16384
    have hlt := Nat.mod_lt (outLen + 16383) (by decide : 0 < 16384)
    omega
  exact sub2Tree128_eq _ _ outLen f le_rfl hnc (fun i hi => hfit i (by omega))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNodes524k : Cache computeNodes524k := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNodes262k : Cache (subsample2_128 311896 cNodes524k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNodes131k : Cache (subsample2_128 154725 cNodes262k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cNodes65k : Cache (edgeFast 14486608 + (subsample2_128 154725 (subsample2_128 309450 (cNodes524k.val >>> 256)) <<< 128)) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSqrt524k : Cache computeSqrt524k := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSqrt262k : Cache (subsample2_128 311896 cSqrt524k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSqrt131k : Cache (subsample2_128 154725 cSqrt262k.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cSqrt65k : Cache (edgeFast 7243305 + (subsample2_128 154725 (subsample2_128 309450 (cSqrt524k.val >>> 256)) <<< 128)) := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def nodesValOf : ℕ → ℕ
  | 0 => cNodes524k.val
  | 1 => cNodes262k.val
  | 2 => cNodes131k.val
  | _ => cNodes65k.val
noncomputable def sqrtValOf : ℕ → ℕ
  | 0 => cSqrt524k.val
  | 1 => cSqrt262k.val
  | 2 => cSqrt131k.val
  | _ => cSqrt65k.val
private theorem packed_shr_off {w N off rem : ℕ} (hw : 0 < w) (hsum : off + rem = N)
    (f : ℕ → ℕ) (hfit : Fits w N f) :
    packed w N f >>> (w * off) = packed w rem (fun i => f (off + i)) := by
  have hs := packed_slice_range (w := w) (N := N) (off := off) (len := rem) hw (by omega) f hfit
  have hlt : packed w N f >>> (w * off) < 2 ^ (w * rem) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add, show w * rem + w * off = w * N by rw [← Nat.mul_add]; congr 1; omega]
    exact packed_lt w N f hfit
  rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
  exact hs
theorem nodesW_eq (tk : ℕ) (htk : tk < 4) :
    nodesValOf tk = packed 128 (tierNC tk) (nodeFn tk) := by
  have hfit0 : Fits 128 633321 (nodeFn 0) := fun i hi =>
    (nodeFn_le_cap (by decide) (show i ≤ tierCC 0 by change i ≤ 633320; omega)).trans_lt (by decide)
  have h0 : cNodes524k.val = packed 128 633321 (nodeFn 0) := by rw [cNodes524k.eq]; exact computeNodes524k_eq
  have h1 : cNodes262k.val = packed 128 311896 (nodeFn 1) := by
    rw [cNodes262k.eq, h0, subsample2_128_eq (by decide) _ hfit0]
    refine pack_congr 128 311896 fun i _ => ?_
    change Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * (2 * i))) = Task4791Edges.edge (2 ^ 1 * (7243306 + 2 * i))
    congr 1; ring
  have hfit1 : Fits 128 311896 (nodeFn 1) := fun i hi =>
    (nodeFn_le_cap (by decide) (show i ≤ tierCC 1 by change i ≤ 311895; omega)).trans_lt (by decide)
  have h2 : cNodes131k.val = packed 128 154725 (nodeFn 2) := by
    rw [cNodes131k.eq, h1, subsample2_128_eq (by decide) _ hfit1]
    refine pack_congr 128 154725 fun i _ => ?_
    change Task4791Edges.edge (2 ^ 1 * (7243306 + 2 * (2 * i))) = Task4791Edges.edge (2 ^ 2 * (3621653 + 2 * i))
    congr 1; ring
  have h3 : cNodes65k.val = packed 128 154726 (nodeFn 3) := by
    rw [cNodes65k.eq, h0, edgeFast_eq (by decide)]
    have hshr : packed 128 633321 (nodeFn 0) >>> 256 = packed 128 633319 (fun i => nodeFn 0 (2 + i)) := by
      simpa only [show 128 * 2 = 256 by decide] using
        packed_shr_off (w := 128) (N := 633321) (off := 2) (rem := 633319) (by decide) (by decide) _ hfit0
    have hfShr : Fits 128 633319 (fun i => nodeFn 0 (2 + i)) := fun i hi => hfit0 (2 + i) (by omega)
    have hfS2 : Fits 128 309450 (fun i => nodeFn 0 (2 + 2 * i)) := fun i hi => hfit0 (2 + 2 * i) (by omega)
    rw [hshr, subsample2_128_eq (by decide) _ hfShr, subsample2_128_eq (by decide) _ hfS2]
    have htail : packed 128 154725 (fun i => nodeFn 0 (2 + 2 * (2 * i))) =
        packed 128 154725 (fun i => nodeFn 3 (1 + i)) :=
      pack_congr 128 154725 fun i _ => by
        change Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * (2 + 2 * (2 * i)))) =
          Task4791Edges.edge (2 ^ 3 * (1810826 + 1 * (1 + i)))
        congr 1; ring
    have hhead : Task4791Edges.edge 14486608 = packed 128 1 (nodeFn 3) := by
      simp [packed, word, nodeFn, tierJ0, tierStride]
    rw [htail, hhead]
    simpa only [Nat.mul_one] using pb_concat 128 1 154725 154726 (by decide) (nodeFn 3)
  interval_cases tk
  · exact h0
  · exact h1
  · exact h2
  · exact h3
theorem sqrtW_eq (tk : ℕ) (htk : tk < 4) :
    sqrtValOf tk = packed 128 (tierNC tk) (sqrtFn tk) := by
  have hfit0 : Fits 128 633321 (sqrtFn 0) := fun i hi =>
    (sqrtFn_le_cap (by decide) (show i ≤ tierCC 0 by change i ≤ 633320; omega)).trans_lt (by decide)
  have h0 : cSqrt524k.val = packed 128 633321 (sqrtFn 0) := by rw [cSqrt524k.eq]; exact computeSqrt524k_eq
  have h1 : cSqrt262k.val = packed 128 311896 (sqrtFn 1) := by
    rw [cSqrt262k.eq, h0, subsample2_128_eq (by decide) _ hfit0]
    refine pack_congr 128 311896 fun i _ => ?_
    change Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * (2 * i)) / 2 + 1) =
      Task4791Edges.edge (2 ^ 1 * (7243306 + 2 * i) / 2 + 1)
    congr 1; omega
  have hfit1 : Fits 128 311896 (sqrtFn 1) := fun i hi =>
    (sqrtFn_le_cap (by decide) (show i ≤ tierCC 1 by change i ≤ 311895; omega)).trans_lt (by decide)
  have h2 : cSqrt131k.val = packed 128 154725 (sqrtFn 2) := by
    rw [cSqrt131k.eq, h1, subsample2_128_eq (by decide) _ hfit1]
    refine pack_congr 128 154725 fun i _ => ?_
    change Task4791Edges.edge (2 ^ 1 * (7243306 + 2 * (2 * i)) / 2 + 1) =
      Task4791Edges.edge (2 ^ 2 * (3621653 + 2 * i) / 2 + 1)
    congr 1; omega
  have h3 : cSqrt65k.val = packed 128 154726 (sqrtFn 3) := by
    rw [cSqrt65k.eq, h0, edgeFast_eq (by decide)]
    have hshr : packed 128 633321 (sqrtFn 0) >>> 256 = packed 128 633319 (fun i => sqrtFn 0 (2 + i)) := by
      simpa only [show 128 * 2 = 256 by decide] using
        packed_shr_off (w := 128) (N := 633321) (off := 2) (rem := 633319) (by decide) (by decide) _ hfit0
    have hfShr : Fits 128 633319 (fun i => sqrtFn 0 (2 + i)) := fun i hi => hfit0 (2 + i) (by omega)
    have hfS2 : Fits 128 309450 (fun i => sqrtFn 0 (2 + 2 * i)) := fun i hi => hfit0 (2 + 2 * i) (by omega)
    rw [hshr, subsample2_128_eq (by decide) _ hfShr, subsample2_128_eq (by decide) _ hfS2]
    have htail : packed 128 154725 (fun i => sqrtFn 0 (2 + 2 * (2 * i))) =
        packed 128 154725 (fun i => sqrtFn 3 (1 + i)) :=
      pack_congr 128 154725 fun i _ => by
        change Task4791Edges.edge (2 ^ 0 * (14486612 + 2 * (2 + 2 * (2 * i))) / 2 + 1) =
          Task4791Edges.edge (2 ^ 3 * (1810826 + 1 * (1 + i)) / 2 + 1)
        congr 1; omega
    have hhead : Task4791Edges.edge 7243305 = packed 128 1 (sqrtFn 3) := by
      simp [packed, word, sqrtFn, tierJ0, tierStride]
    rw [htail, hhead]
    simpa only [Nat.mul_one] using pb_concat 128 1 154725 154726 (by decide) (sqrtFn 3)
  interval_cases tk
  · exact h0
  · exact h1
  · exact h2
  · exact h3
abbrev PwItem := ℕ × ℕ × ℕ × ℕ × ℕ
def pwLen (it : PwItem) : ℕ := it.1
def pwItemsLen (L : List PwItem) : ℕ := (L.map pwLen).sum
def pwEvalFn (xFn : ℕ → ℕ) : List PwItem → ℕ → ℕ
  | [], _ => 0
  | (len, a, bias, cAdd, cSub) :: rest, i =>
    if i < len then ((a * xFn i + bias) >>> 48) + cAdd - cSub
    else pwEvalFn (fun j => xFn (len + j)) rest (i - len)
def pwAffineTree : ℕ → List PwItem → ℕ → ℕ
  | _, [], _ => 0
  | _, [(len, a, bias, cAdd, cSub)], x =>
    if len = 0 then 0
    else
      force (repeatBitsBin 20 128 len 1) fun o128 =>
      force (o128 * ((1 <<< 80) - 1)) fun m80 =>
      force ((((a * x + bias * o128) >>> 48) &&& m80) + cAdd * o128) fun pos =>
        pos - cSub * o128
  | 0, _, _ => 0
  | fuel + 1, items, x =>
    force (items.length / 2) fun mid =>
    let left := items.take mid
    let right := items.drop mid
    force (pwItemsLen left) fun lLen =>
    force (x &&& ((1 <<< (128 * lLen)) - 1)) fun xL =>
    force (x >>> (128 * lLen)) fun xR =>
    force (pwAffineTree fuel left xL) fun yL =>
    force (pwAffineTree fuel right xR) fun yR =>
      yL + (yR <<< (128 * lLen))
private theorem pwLeaf_eq (fuel len a bias cAdd cSub : ℕ) (xFn : ℕ → ℕ)
    (hlen20 : len < 2 ^ 20)
    (h0ok : ∀ j < len, a * xFn j + bias < 2 ^ 128 ∧ cSub ≤ ((a * xFn j + bias) >>> 48) + cAdd) :
    pwAffineTree fuel [(len, a, bias, cAdd, cSub)] (packed 128 len xFn) =
      packed 128 len (pwEvalFn xFn [(len, a, bias, cAdd, cSub)]) := by
  have hdef : pwAffineTree fuel [(len, a, bias, cAdd, cSub)] (packed 128 len xFn) =
      if len = 0 then 0
      else
        force (repeatBitsBin 20 128 len 1) fun o128 =>
        force (o128 * ((1 <<< 80) - 1)) fun m80 =>
        force ((((a * packed 128 len xFn + bias * o128) >>> 48) &&& m80) + cAdd * o128) fun pos =>
          pos - cSub * o128 := by cases fuel <;> rfl
  rw [hdef]
  by_cases h0 : len = 0
  · subst h0; simp [packed, word]
  · rw [ite_eq_right h0, force_eq, force_eq, force_eq]
    have ho : repeatBitsBin 20 128 len 1 = ones 128 len := by
      rw [repeatBitsBin_eq 20 128 len 1 (by decide) (by decide) hlen20, ones_eq 128 len (by decide)]
    rw [ho]
    have hax : a * packed 128 len xFn + bias * ones 128 len = packed 128 len (fun j => a * xFn j + bias) := by
      rw [scale_pack, Nat.mul_comm bias, constant_eq 128 len bias (by decide), pack_add]
    have hfitAx : Fits 128 len (fun j => a * xFn j + bias) := fun j hj => (h0ok j hj).1
    change (((a * packed 128 len xFn + bias * ones 128 len) >>> 48) &&& mask 128 len 80) +
        cAdd * ones 128 len - cSub * ones 128 len = _
    rw [hax, packed_shr_and_mask (by decide) (by decide) _ hfitAx,
      Nat.mul_comm cAdd, constant_eq 128 len cAdd (by decide), pack_add,
      Nat.mul_comm cSub, constant_eq 128 len cSub (by decide)]
    have hmod : ∀ j < len, ((a * xFn j + bias) >>> 48) % 2 ^ 80 = (a * xFn j + bias) >>> 48 := fun j hj => by
      apply Nat.mod_eq_of_lt
      rw [Nat.shiftRight_eq_div_pow]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 48)).mpr
      rw [← pow_add]; exact (h0ok j hj).1
    rw [pb_pack_sub 128 len _ _ (fun j hj => by rw [hmod j hj]; exact (h0ok j hj).2)]
    exact pack_congr 128 len fun j hj => by rw [hmod j hj]; simp [pwEvalFn, hj]
theorem pwAffineTree_eq :
    ∀ fuel (items : List PwItem) (xFn : ℕ → ℕ),
      items.length ≤ 2 ^ fuel →
      pwItemsLen items < 2 ^ 20 →
      Fits 128 (pwItemsLen items) xFn →
      (∀ k < items.length,
        let it := items.getD k (0, 0, 0, 0, 0)
        let off := pwItemsLen (items.take k)
        ∀ j < it.1,
          it.2.1 * xFn (off + j) + it.2.2.1 < 2 ^ 128 ∧
          it.2.2.2.2 ≤ ((it.2.1 * xFn (off + j) + it.2.2.1) >>> 48) + it.2.2.2.1) →
      pwAffineTree fuel items (packed 128 (pwItemsLen items) xFn) =
        packed 128 (pwItemsLen items) (pwEvalFn xFn items) := by
  intro fuel
  induction fuel with
  | zero =>
    intro items xFn hlen hlen20 hfit hok
    match items with
    | [] => simp [pwAffineTree, pwItemsLen, packed, word]
    | [(len, a, bias, cAdd, cSub)] =>
      have hlen1 : pwItemsLen [(len, a, bias, cAdd, cSub)] = len := by simp [pwItemsLen, pwLen]
      rw [hlen1] at hlen20 ⊢
      exact pwLeaf_eq 0 len a bias cAdd cSub xFn hlen20 (fun j hj => by
        simpa [pwItemsLen, List.getD] using hok 0 (by simp) j hj)
    | _ :: _ :: _ => simp at hlen
  | succ fuel ih =>
    intro items xFn hlen hlen20 hfit hok
    match items with
    | [] => simp [pwAffineTree, pwItemsLen, packed, word]
    | [(len, a, bias, cAdd, cSub)] =>
      have hlen1 : pwItemsLen [(len, a, bias, cAdd, cSub)] = len := by simp [pwItemsLen, pwLen]
      rw [hlen1] at hlen20 ⊢
      exact pwLeaf_eq (fuel + 1) len a bias cAdd cSub xFn hlen20 (fun j hj => by
        simpa [pwItemsLen, List.getD] using hok 0 (by simp) j hj)
    | i1 :: i2 :: rest =>
      set items := i1 :: i2 :: rest
      unfold pwAffineTree
      dsimp only
      rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq]
      set mid := items.length / 2
      set left := items.take mid
      set right := items.drop mid
      have hmid_le : mid ≤ items.length := Nat.div_le_self _ _
      have hleft_len : left.length = mid := List.length_take_of_le hmid_le
      have happ : left ++ right = items := List.take_append_drop mid items
      have hlenSum : pwItemsLen left + pwItemsLen right = pwItemsLen items := by
        unfold pwItemsLen; rw [← List.sum_append, ← List.map_append, happ]
      have hLlen : left.length ≤ 2 ^ fuel := by
        rw [hleft_len]; rw [pow_succ'] at hlen; omega
      have hRlen : right.length ≤ 2 ^ fuel := by
        have h1 : right.length = items.length - mid := List.length_drop
        rw [h1]; rw [pow_succ'] at hlen; omega
      have hlo : packed 128 (pwItemsLen items) xFn &&& ((1 <<< (128 * pwItemsLen left)) - 1) =
          packed 128 (pwItemsLen left) xFn := by
        simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
          packed_slice_range (w := 128) (N := pwItemsLen items) (off := 0) (len := pwItemsLen left)
            (by decide) (by omega) xFn hfit
      have hhi : packed 128 (pwItemsLen items) xFn >>> (128 * pwItemsLen left) =
          packed 128 (pwItemsLen right) (fun j => xFn (pwItemsLen left + j)) :=
        packed_shr_off (by decide) hlenSum xFn hfit
      have hokL : ∀ k < left.length,
          let it := left.getD k (0, 0, 0, 0, 0)
          let off := pwItemsLen (left.take k)
          ∀ j < it.1, it.2.1 * xFn (off + j) + it.2.2.1 < 2 ^ 128 ∧
            it.2.2.2.2 ≤ ((it.2.1 * xFn (off + j) + it.2.2.1) >>> 48) + it.2.2.2.1 := fun k hk => by
        have hkm : k < mid := by omega
        have hkI : k < items.length := by omega
        have hg : left.getD k (0, 0, 0, 0, 0) = items.getD k (0, 0, 0, 0, 0) := by
          rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkI]; exact List.getElem_take
        have ht : left.take k = items.take k := by rw [List.take_take, Nat.min_eq_left (by omega)]
        simpa only [hg, ht] using hok k hkI
      have hokR : ∀ k < right.length,
          let it := right.getD k (0, 0, 0, 0, 0)
          let off := pwItemsLen (right.take k)
          ∀ j < it.1, it.2.1 * xFn (pwItemsLen left + (off + j)) + it.2.2.1 < 2 ^ 128 ∧
            it.2.2.2.2 ≤ ((it.2.1 * xFn (pwItemsLen left + (off + j)) + it.2.2.1) >>> 48) + it.2.2.2.1 := fun k hk => by
        have hkI : mid + k < items.length := by rw [List.length_drop] at hk; omega
        have hg : right.getD k (0, 0, 0, 0, 0) = items.getD (mid + k) (0, 0, 0, 0, 0) := by
          rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkI]; exact List.getElem_drop
        have ht : items.take (mid + k) = left ++ right.take k := by
          conv_lhs => rw [← happ]
          rw [List.take_append, hleft_len, Nat.add_sub_cancel_left,
            List.take_of_length_le (by rw [hleft_len]; omega)]
        have hoff : pwItemsLen (items.take (mid + k)) = pwItemsLen left + pwItemsLen (right.take k) := by
          unfold pwItemsLen; rw [ht, List.map_append, List.sum_append]
        simpa only [hg, hoff, Nat.add_assoc] using hok (mid + k) hkI
      rw [hlo, hhi,
        ih left xFn hLlen (by omega) (fun j hj => hfit j (by omega)) hokL,
        ih right (fun j => xFn (pwItemsLen left + j)) hRlen (by omega) (fun j hj => hfit _ (by omega)) hokR]
      have hsplitEval : ∀ (L R : List PwItem) (g : ℕ → ℕ) (i : ℕ),
          pwEvalFn g (L ++ R) i =
            if i < pwItemsLen L then pwEvalFn g L i
            else pwEvalFn (fun j => g (pwItemsLen L + j)) R (i - pwItemsLen L) := by
        intro L
        induction L with
        | nil => intro R g i; simp [pwItemsLen, pwEvalFn]
        | cons it ts ihL =>
          rcases it with ⟨len, a, bias, cAdd, cSub⟩
          intro R g i
          have hpl : pwItemsLen ((len, a, bias, cAdd, cSub) :: ts) = len + pwItemsLen ts := by
            simp [pwItemsLen, pwLen]
          rw [List.cons_append, pwEvalFn, pwEvalFn, hpl]
          by_cases h1 : i < len
          · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h1]
          · rw [ite_eq_right h1, ihL R (fun j => g (len + j)) (i - len)]
            by_cases h2 : i < len + pwItemsLen ts
            · rw [ite_eq_left h2, ite_eq_left (by omega), ite_eq_right h1]
            · rw [ite_eq_right h2, ite_eq_right (by omega),
                show i - len - pwItemsLen ts = i - (len + pwItemsLen ts) by omega]
              congr 1
              funext j
              congr 1
              omega
      have hL_eq : packed 128 (pwItemsLen left) (pwEvalFn xFn left) =
          packed 128 (pwItemsLen left) (pwEvalFn xFn items) :=
        pack_congr 128 _ fun i hi => by
          conv_rhs => rw [← happ, hsplitEval left right xFn i]; simp [hi]
      have hR_eq : packed 128 (pwItemsLen right) (pwEvalFn (fun j => xFn (pwItemsLen left + j)) right) =
          packed 128 (pwItemsLen right) (fun i => pwEvalFn xFn items (pwItemsLen left + i)) :=
        pack_congr 128 _ fun i _ => by
          conv_rhs => rw [← happ, hsplitEval left right xFn (pwItemsLen left + i)]
          simp [show ¬ pwItemsLen left + i < pwItemsLen left by omega]
      rw [hL_eq, hR_eq]
      exact pb_concat 128 (pwItemsLen left) (pwItemsLen right) (pwItemsLen items) hlenSum (pwEvalFn xFn items)
theorem pwEvalFn_at : ∀ (items : List PwItem) (xFn : ℕ → ℕ) (i : ℕ),
    i < pwItemsLen items →
    ∃ k < items.length,
      let it := items.getD k (0, 0, 0, 0, 0)
      let off := pwItemsLen (items.take k)
      off ≤ i ∧ i < off + it.1 ∧
      pwEvalFn xFn items i = ((it.2.1 * xFn i + it.2.2.1) >>> 48) + it.2.2.2.1 - it.2.2.2.2
  | [], _, _, hi => by simp [pwItemsLen] at hi
  | (len, a, bias, cAdd, cSub) :: rest, xFn, i, hi => by
    by_cases h1 : i < len
    · exact ⟨0, by simp, by simp [pwItemsLen], by simp [pwItemsLen, List.getD, h1],
        by simp [pwEvalFn, List.getD, h1]⟩
    · have hpl : pwItemsLen ((len, a, bias, cAdd, cSub) :: rest) = len + pwItemsLen rest := by
        simp [pwItemsLen, pwLen]
      rw [hpl] at hi
      obtain ⟨k, hk, hlo, hhi, hev⟩ := pwEvalFn_at rest (fun j => xFn (len + j)) (i - len) (by omega)
      refine ⟨k + 1, by simp; omega, ?_, ?_, ?_⟩
      · change len + pwItemsLen (rest.take k) ≤ i; omega
      · change i < len + pwItemsLen (rest.take k) + (rest.getD k (0, 0, 0, 0, 0)).1; omega
      · change pwEvalFn xFn ((len, a, bias, cAdd, cSub) :: rest) i = _
        rw [pwEvalFn, ite_eq_right h1, hev, show len + (i - len) = i by omega]
        rfl
def kdTable : ℕ := 0xf05f93f05e1df05d04f05beaf05b2ef05ad1f058fbf0589df056c7f05669f05378f05142f050e4f05027f04c77f04b5bf04a9ef04866f04807f0462ef045cff043f4f042d8f0403ef03f80f03f21f03ce6f03bc8f039ebf038cdf037aff0374ff03631f033f3f03334f03214f031b5f02fd6f02f76f02c76f02c16f02a36f02915f026d4f02674f02553f02431f02371f0224ff0212ef020cdf01fabf01e89f01ca6f01b84f01a00f016f8f01574f0138ff0120af01023f00e9ef00cb6f00a0bf008e6f00823f006fdf0069cf004b2f00450f000def0001aeffe92effca6effc44effb80effa58eff931eff6e2eff558eff492eff1dfeff0b7efef8eefeec8efed3cefeb4defea24efe8faefe7d0efe76defe643efe519efe3eeefe1fdefe199efdfa7efde7cefdc25efdbc1efd96aefd83eefd775efd4b8efd3f0efd38cefd2c3efd069efced7efce0eefcda9efc8f1efc828efc694efc436efc23defbfdeefbe49efbd19efbbe8efbb1defbab8efb8bcefb726efb529efb4c3efb260efaf30efaecaefadfeefac65efab33efaa00efa933efa666efa532efa2caefa1fdef9f2def9df9ef9cc4ef9bf6ef9a59ef9924ef9856ef96b9ef95eaef94b4ef944cef9316ef9110ef8fdaef8ea3ef8d04ef8c34ef8afcef8a94ef8825ef861cef85b4ef847bef83abef8000ef7f97ef7ec6ef79dfef7976ef783bef762fef748bef727eef7142ef6d8eef6c52ef6be9ef69d9ef696fef6832ef66f5ef64e4ef63a7ef60c1ef5fedef5d70ef5d05ef5af2ef5a88ef59b3ef5948ef56c9ef5589ef54b4ef5234ef50f3ef4f47ef4e06ef4cc5ef4befef4aaeef482aef47bfef43f7ef42b5ef41ddef409aef3f57ef3e13ef3da8ef39dcef3903ef3753ef3535ef34c9ef3165ef2edaef2d94ef2b07ef2a9aef2953ef2879ef280cef2732ef24a3ef22eeef21a6ef1f83ef1c84ef19f2ef1916ef175fef1615ef13eeef1380ef1159ef0e55ef0d0aef0c2def0a72ef0926ef07daef06fdef068eef01c9ef015aef007cef000deefde0eefd71eefc23eef9f6eef8a7eef758eef4baeef44aeef2fbeeef0aeeee2aeeecdaeeec69eeeb89eee876eee795eee643eee5d3eee39feee1dceedfa8eedf37eede55eedd02eedb3deeda5beed9e9eed65eeed5edeed343eed1eeeecfb6eecf44eecdeeeecd0aeeca5eeec907eec895eec73eeec659eec5e7eec490eec3abeec253eebf30eebe4beebcf2eeb8e7eeb78eeeb4daeeb467eeb058eeaf70eeada2eeab5eeeaaebeeaa03eea98feea6d6eea41deea335eea2c0eea1d7eea07aeea006ee9dbfee9b02ee99a4ee992fee97d0ee9512ee92c7ee90f2ee9007ee8f92ee8ea7ee8b70ee87c1ee865fee84fdee81c2ee80d6ee805fee7e0fee7d99ee7b48ee7ad1ee796dee771bee76a4ee73daee72ecee7021ee6e44ee6d55ee6cddee6921ee6742ee65daee6473ee6383ee621aee5f49ee5de0ee5c77ee5a95ee592cee583aee5657ee5566ee5382ee5217ee4e4eee4ce2ee4c69ee4afcee4a09ee4990ee489dee45c3ee4549ee42e7ee426dee3e9dee3cb4ee3a50ee36f6ee3586ee3490ee3416ee31afee303eee2e52ee2d5bee2ce0ee2b6eee261fee2339ee21c5ee1fd5ee1e61ee1d69ee1a7fee1a03ee188dee1794ee161eee1045ee0fc8ee0eceee0d56ee0b61ee09e9ee0871ee0776ee0191edff9aedfe9dedfd23edf9afedf8b2edf834edf737edf3c0edf2c3edf146ededcdedec50edead2ede9d3ede954ede6d7ede657ede3d9ede1daeddf5aeddc59edda58edd957edd7d6edd452edd1ceedd04bedce47edccc4edcb40edc8b9edc6b3edc5b0edc52eedc42bedc3a9edc09eedbe14edbc8dedbc0bedb8fdedb4e9edb360edb1d8edb155edafccedad3dedacb9eda9a5eda589eda3feeda272eda1efed9ed6ed9dceed9c41ed9a30ed9715ed9587ed947eed90dbed8fd1ed8f4ced8e42ed8cb2ed890ced8801ed85eaed82c7ed8135ed7fa3ed7e11ed7957ed784aed7063ed6fdbed6ecded6d37ed6ba1ed6b19ed6874ed67eced66dced6545ed618ded607ded5e5bed5d4bed5bb1ed598fed587eed56e3ed565aed5325ed5189ed5077ed4ba2ed47deed46caed452ced438eed4304ed4165ed3fc6ed3eb1ed3e27ed3b72ed3ae7ed3831ed37a6ed3605ed34efed32c2ed3120ed3009ed2f7eed2cc4ed2a95ed28f1ed27d9ed274ded25a9ed2490ed1fa1ed1f14ed1d6eed187aed1410ed1268ed0d6ded0bc3ed098bed07e1ed06c4ed0636ed01c2ed0133ecfcbdecfc2eecf962ecf725ecf606ecf576ecf457ecf2a8eceebaece887ece645ece494ece372ece1c0ecdf7cecdca6ecdaf2ecda61ecd93eecd542ecd38decd0b3eccefcecce6aeccb8eecc944ecc2f5ecc261ecc0a8ecbd34ecbb79ecb9beecb51fecb48aecb1a5ecae2becaa19eca8f0eca69beca571eca31ceca15bec9e6fec9ddaec9caeec9aecec9894ec96d1ec950eec93e1ec921dec9187ec8e95ec8dfeec8cd0ec8521ec835aec822aec8063ec7fcbec7e03ec7c3aec7b09ec7777ec76deec7514ec7349ec6e80ec6c1bec6ae8ec6a4eec691bec6318ec6015ec5f7aec5c76ec5bdbec583aec5704ec5669ec4f21ec4de9ec4d4eec49a6ec4699ec44c4ec4428ec4119ec407cec3d6cec3b94ec39bdec37e5ec3747ec356fec3433ec3080ec2af0ec2739ec24beec1f26ec1de7ec1c09ec1b69ec198aec17aaec166aec15caec148aec1028ec0ee7ec0e46ec0c64ec0578ec04d7ec02f2ebffcaebfd42ebfbfeebf649ebf5a7ebf279ebefedebeea7ebecbeebe512ebe282ebdf4debdd60ebdb72ebd983ebd8dfebd6f0ebd3b6ebd1c6ebcf2febcd3eebcbf2ebcb4cebca00ebc95aebc61bebc574ebc18cebc03febbe4aebbc54ebbbadebb9b7ebb7c1ebb47aebae91ebabefebaa9eeba8a4eba600eba4aeeba405eb9c12eb98c0eb9816eb96c2eb94c3eb9218eb8ec2eb8e17eb8abfeb8812eb840beb80afeb8003eb7ca5eb7bf9eb7aa0eb7899eb75e6eb73deeb71d6eb707beb6e72eb6bbbeb659ceb643feb5e19eb5d6aeb5b5ceb573feb5530eb53d0eb51c0eb4ceeeb48c9eb4767eb4554eb407aeb3e65eb3d01eb38d4eb3822eb34a6eb33f3eb31daeb3074eb2e5beb2da8eb2b8eeb2a27eb25f0eb23d4eb2103eb1ee5eb1cc7eb193feb166aeb14ffeb144aeb10beeb0a57eb0833eb077deb060feb010eeafee8eafcc2eaf92beaf64beaf4daeaf2b1eaee5deaeda4eaea06eae94deae7daeae720eae5adeae380eae2c6eadcf4ead7d9ead144eacd99eacaa9eac931eac6fceac63feac4c6eabb2beab9b0eab776eab6b8eab243eab0c6eab008eaa951eaa7d3eaa713eaa4d5eaa055ea9c94ea9a52ea9992ea9810ea95cdea950cea9146ea9084ea8f01ea8cbbea89b3ea876cea8524ea82dcea782dea7769ea75e1ea7082ea6caaea680bea6746ea64f5ea62a3ea6117ea5c71ea5baaea5956ea54acea50c6ea4b4fea49beea48f6ea4764ea4054ea3b9bea3873ea3614ea3480ea3155ea2fbfea2a31ea27ceea256bea1e3cea1ca2ea1a3bea17d4ea156bea149eea0fcaea0d60ea0bc3ea061bea047dea013fe9fc60e9f84ee9f5dce9f50ce9f0f6e9f025e9edb1e9ec0de9e998e9e721e9e15fe9dfbae9dee7e9dac6e9d84be9d4fbe9d27ee9d0d5e9d001e9cb03e9c6d8e9c457e9c1d5e9bf52e9be7ce9b974e9b6eee9b2b9e9aa47e9a60be9a0f3e9a019e99e66e99949e9986fe995dfe99429e9934ee99198e9874ae9866ee983d8e9821fe97c12e97a57e977bde976dfe97523e96f0ce969d1e96492e961f1e95d8ee95cade95aebe95847e95766e954c0e952fde9521be94b06e94308e9405ce93db0e93a1de932f4e93042e92f5ce92adde929f7e91f20e91d50e91c68e91a97e917dee9117fe90cefe90c05e903c6e90105e8ff2ee8fe43e8fc6be8f9a8e8f156e8f069e8ead8e8e632e8e543e8e277e8da0ee8d55de8d28ce8cec8e8ca11e8c920e8c64ae8c465e8bae8e8b626e8b255e8af77e8aaade8a9b8e8a4ebe8a3f5e8a112e89c3fe89b48e89672e8957be890a1e88fa9e88cbee887e0e88204e8810ae87f14e87c24e8734ce87250e87057e8696ce86674e86478e8637ae85b86e85589e85289e85189e84f88e84b85e84881e84071e83d69e83c66e8313ee82e30e82d2be82a1ce8270be82500e823fae81dd3e8127fe80b42e80826e80612e7ffd4e7fec9e7fba8e7f991e7f885e7f562e7f349e7f023e7e9d4e7e59de7e380e7df45e7dc17e7d6c8e7d5b8e7d397e7cc20e7c6c6e7c5b4e7bc08e7b8cce7b6a4e7af11e7a9a4e7a88de7a660e7a54ae79946e795fce792b0e78e4ae78afbe788c6e7845ae78223e77ed0e77707e774cde773afe76cfae76401e760a1e75d3fe758bbe75556e75311e74faae74b1ee747b3e741fee740d9e73b1fe7343ae73314e72f9ee72d4fe729d8e728b0e72536e722e4e721bbe71beae7186be71168e70cb8e6ffc6e6fe97e6fc3ae6fb0be6f8ade6f3eee6ea68e6e937e6de71e6dad6e6d132e6cffde6c64ce6c515e6beffe6bdc7e6b673e6b400e6b052e6aca3e6ab68e6a7b6e6a53ee6a18ae69dd3e69a1be698dee68769e67fe2e67ea0e67c1ce67ad9e66f7ae66cf1e667dde66551e66038e65c63e654b3e65221e64e45e64688e6453de642a6e63990e631bee62b34e62746e625f5e61f62e6122ae60e2fe60b86e60387e5ff84e5f779e5f217e5ef65e5e5efe5e339e5ddc9e5d6f9e5d59ce5c266e5c105e5bce0e5b8b9e5b5f4e5ac38e5a3d7e59cd5e59735e592fae58ebee587a9e581fae5796ce57522e57244e56df6e56835e563e1e560fde556d8e54b30e549bae546cce54266e540efe5381ae53526e530b7e52653e52359e51d61e515e5e51464e50ce0e5085ae506d7e503d1e4fdc1e4f932e4f627e4f4a1e4f194e4ecfee4e866e4e241e4df2de4dda2e4d5e9e4cb0de4c1b2e4be91e4b84ce4abb3e4aa1ee4a09de48f11e48a41e488a6e483d3e48099e47a23e47207e4635ae45983e44df8e44aa8e445afe43f08e43503e42ffce42ca0e420d4e41bc0e416a9e40c71e40750e403e3e3febce3fd04e3f992e3f465e3e844e3e30ce3df8fe3da51e3d891e3d34ee3bfe7e3be21e3b375e3afe3e3aa86e3a524e39df2e39a57e39889e38a07e382bde37f15e37d40e36e8de36729e3619ae35de2e34773e33676e32edee32555e3236ce31f97e319d5e317e9e30876e30685e2fad8e2f111e2ef1ae2eb2de2e935e2dd5de2d76ae2cd77e2bf73e2b562e2b35de2a93ce2a322e29af8e296e0e294d3e290b8e28a8be28248e27c10e26519e262ffe2521de24fffe23cd1e23662e22fede222f5e21817e215e8e2118ae20f5ae20af8e20460e1f4e9e1e317e1da20e1cc99e1c142e1b391e1b147e1acb0e1a5c8e190efe189efe182eae17bdee1726fe16695e16434e155e0e149dbe14771e1429ce1255fe122eae11dfee11697e0fdb9e0f12ce0e99be0e714e0df79e0da63e0d7d7e0d02ee0cb0fe0b906e0b3d8e0a971e0a438e099bde091d7e08c8fe0849ce0749fe069e4e059b1e0495ce04125e03ba7e038e6e03362e0309ee022bee011f8e00987e006b5e0010edff5b3dfed24dfe76bdfe48ddfdecddfca8ddfbbf7dfa172df958cdf8c93df8391df4fc1df4679df435fdf30a7df2a60df273bdf20ecdf176ddf1441df0ab2df044ddf0119dee406ded3b1debfecdeb5f6deb2a2dea89cde9e8ade97ccde836fde75bfde6b6cde610bde4fa0de4196de2fe7de2c59de04d2ddf9e9ddeef0dde037ddd51bddc9efddc274ddbeb4ddb72edd94fcdd8975dd8599dd7234dd6e4edd5ab0dd4ed3dd4adbdd36e5dd32e1dd26c9dd1eafdd062edcf9d1dce938dcdcaedcd010dcc79cdca9bedc9ccfdc8fcadc8711dc7581dc5f57dc4d6fdc446cdc16c2dc0d80dc08dbdbff89dbde94dbd511dbd04bdbc6b6dba4d1db8c43db8750db7d62db7867db5f4edb5a3fdb3ba4db21c8dafd06daf266dadcfbdad230dac1e4daabf5daa0e7da9034da7f5fda68b6da4c07da34c9da175cd9ff83d9ed71d9e14ed9bc75d9b641d9a385d9909ed983ead97d89d95d55d93603d92f62d92210d90debd8f993d8f2bfd8de21d8c94dd8a61dd890b4d88984d873cfd85dddd838c3d8222cd7dce0d7d507d7a54ed78d05d77cabd75b91d74ad1d728e5d6f4efd6e351d6da73d6c89ad6a46fd688e2d6764ed65a1fd650a4d62090d616cfd5e557d5bce2d5a85ad57ea9d55ed3d54953d528a5d5076ed4da4bd4b7c7d4a070d494abd458c8d433fdd3db7bd3c179d3b459d399d6d33a3ed2f320d2e49ad2c73dd29a64d28b38d25d06d22dc2d1fd61d1aa1dd1990cd164fad14183d12f8cd10b23d099dbd021f0d00d40cfe33dcfcde8cf5fc6cf4904cf0331cebae7ce8940ce3c71cdeca4cdd155cd430ecd255fccc9a8cc8a25cb9af1cb5121cb2b34cadd2dcab504ca6242c9b1fac92309c8bde1c81c1cc7e338c76c76c6ac52c6680cc58c69c4965aa5c940
def moebiusRough43 (d : ℕ) : ℤ :=
  if d = 1 then 1
  else
    match [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103].find? (fun p => decide (p ∣ d)) with
    | none => -1
    | some p =>
      let q := d / p
      if q = 1 then -1
      else if q = p then 0
      else 1
private theorem prime_of_coprime_43_lt {n : ℕ} (h2 : 2 ≤ n) (hcop : n.Coprime wheel43)
    (hlt : n < 2209) : n.Prime := by
  by_contra hnp
  have hmf := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hlt47 : n.minFac < 47 := by nlinarith
  have hndvd : ¬ n.minFac ∣ wheel43 := fun h => by
    have hg := Nat.dvd_gcd hdvd h
    rw [hcop.gcd_eq_one] at hg
    have hle1 := Nat.le_of_dvd (by decide) hg
    have := hmf.two_le; omega
  have hchk : (List.range 47).all (fun p => decide (¬ p.Prime ∨ p ∣ wheel43)) = true := by decide +kernel
  have hp := of_decide_eq_true (List.all_eq_true.mp hchk n.minFac (List.mem_range.mpr hlt47))
  rcases hp with h1 | h2'
  · exact h1 hmf
  · exact hndvd h2'
private theorem prime_of_coprime_103_lt {n : ℕ} (h2 : 2 ≤ n) (hcop : n.Coprime wheel43)
    (h103 : ∀ p ∈ [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103], ¬ p ∣ n)
    (hlt : n < 11449) : n.Prime := by
  by_contra hnp
  have hmf := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hlt107 : n.minFac < 107 := by nlinarith
  have hndvd : ¬ n.minFac ∣ wheel43 := fun h => by
    have hg := Nat.dvd_gcd hdvd h
    rw [hcop.gcd_eq_one] at hg
    have hle1 := Nat.le_of_dvd (by decide) hg
    have := hmf.two_le; omega
  have hchk : (List.range 107).all (fun p => decide (¬ p.Prime ∨ p ∣ wheel43 ∨
      p ∈ [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103])) = true := by decide +kernel
  have hp := of_decide_eq_true (List.all_eq_true.mp hchk n.minFac (List.mem_range.mpr hlt107))
  rcases hp with h1 | h2' | h3
  · exact h1 hmf
  · exact hndvd h2'
  · exact h103 n.minFac h3 hdvd
private theorem moebiusRough43_eq {d : ℕ} (h1 : 1 ≤ d) (hhi : d ≤ 11200) (hcop : d.Coprime wheel43) :
    moebiusRough43 d = (μ d : ℤ) := by
  unfold moebiusRough43
  by_cases hd1 : d = 1
  · subst hd1; simp
  · rw [ite_eq_right hd1]
    set ps := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
    cases hf : ps.find? (fun p => decide (p ∣ d)) with
    | none =>
      have hnone : ∀ p ∈ ps, ¬ p ∣ d := fun p hp h => by
        have := List.find?_eq_none.mp hf p hp
        exact this (decide_eq_true h)
      have hpr := prime_of_coprime_103_lt (by omega) hcop hnone (by omega)
      rw [ArithmeticFunction.moebius_apply_prime hpr]
    | some p =>
      dsimp only
      have hpmem : p ∈ ps := List.mem_of_find?_eq_some hf
      have hpdvd : p ∣ d := of_decide_eq_true (by simpa using List.find?_some hf)
      have hp_pr : p.Prime := by
        have hchk : ps.all (fun x => decide x.Prime) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk p hpmem)
      have hp47 : 47 ≤ p := by
        have hchk : ps.all (fun x => decide (47 ≤ x)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk p hpmem)
      set q := d / p
      have hdpq : p * q = d := Nat.mul_div_cancel' hpdvd
      by_cases hq1 : q = 1
      · rw [ite_eq_left hq1]
        have hdp : d = p := by rw [← hdpq, hq1, Nat.mul_one]
        rw [hdp, ArithmeticFunction.moebius_apply_prime hp_pr]
      · rw [ite_eq_right hq1]
        by_cases hqp : q = p
        · rw [ite_eq_left hqp]
          have hdp2 : d = p ^ 2 := by rw [← hdpq, hqp, sq]
          rw [hdp2, ArithmeticFunction.moebius_apply_prime_pow hp_pr (by decide)]
          simp
        · rw [ite_eq_right hqp]
          have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hdpq; omega)
          have hq_pos : 2 ≤ q := Nat.lt_of_le_of_ne hq0 (Ne.symm hq1)
          have hq_cop : q.Coprime wheel43 := hcop.coprime_dvd_left ⟨p, by rw [Nat.mul_comm]; exact hdpq.symm⟩
          have hq_lt : q < 2209 := by nlinarith
          have hq_pr : q.Prime := prime_of_coprime_43_lt hq_pos hq_cop hq_lt
          have hcop_pq : p.Coprime q := (Nat.coprime_primes hp_pr hq_pr).mpr (Ne.symm hqp)
          rw [← hdpq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq,
            ArithmeticFunction.moebius_apply_prime hp_pr, ArithmeticFunction.moebius_apply_prime hq_pr]
          rfl
def coprime43Fast (d : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun p => decide (Nat.mod d p ≠ 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coprime43Fast_check :
    (List.range 11201).all (fun d => coprime43Fast d == decide (d.Coprime wheel43)) = true := by
  decide +kernel
private theorem coprime43Fast_iff {d : ℕ} (hd : d ≤ 11200) :
    coprime43Fast d = true ↔ d.Coprime wheel43 := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp coprime43Fast_check d (List.mem_range.mpr (by omega)))
  rw [h, decide_eq_true_eq]
def roughSqfDs : List ℕ :=
  (List.range 11200).filterMap fun k =>
    let d := k + 1
    if coprime43Fast d && decide (moebiusRough43 d ≠ 0) then some d else none
def roughEntriesGo : ℕ → List ℕ → List (ℕ × ℤ × ℕ)
  | _, [] => []
  | idx, d :: ds =>
    (d, moebiusRough43 d, (kdTable >>> (24 * idx)) &&& 16777215) :: roughEntriesGo (idx + 1) ds
def roughEntries : List (ℕ × ℤ × ℕ) :=
  roughEntriesGo 0 roughSqfDs
structure CacheVal {α : Type} (x : α) where
  val : α
  eq : val = x
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cRoughEntries : CacheVal roughEntries := by
  refine ⟨?v, ?c⟩; case c => reduce; rfl
def checkRoughEntries : Bool :=
  decide (roughEntries.length = 1547) &&
  roughEntries.all fun e =>
    let d := e.1; let kd := e.2.2
    decide (1 ≤ kd ∧ kd < 15826944 ∧ edgeFast (kd - 1) < d * Bval ∧ d * Bval ≤ edgeFast kd)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem roughEntries_ok : checkRoughEntries = true := by decide +kernel
private theorem roughEntries_spec {e : ℕ × ℤ × ℕ} (he : e ∈ roughEntries) :
    1 ≤ e.2.2 ∧ e.2.2 < 15826944 ∧
    Task4791Edges.edge (e.2.2 - 1) < e.1 * Bval ∧ e.1 * Bval ≤ Task4791Edges.edge e.2.2 := by
  have hall := (Bool.and_eq_true _ _ |>.mp roughEntries_ok).2
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true (List.all_eq_true.mp hall e he)
  rw [edgeFast_eq (by omega)] at h3
  rw [edgeFast_eq h2] at h4
  exact ⟨h1, h2, h3, h4⟩
private theorem roughSqfDs_nodup : roughSqfDs.Nodup := by
  unfold roughSqfDs
  apply List.Nodup.filterMap _ List.nodup_range
  intro a b c ha hb
  dsimp only at ha hb
  split_ifs at ha hb <;> simp_all <;> omega
private theorem mem_roughSqfDs {d : ℕ} :
    d ∈ roughSqfDs ↔ 1 ≤ d ∧ d ≤ 11200 ∧ d.Coprime wheel43 ∧ μ d ≠ 0 := by
  unfold roughSqfDs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hsome⟩
    have hklt := List.mem_range.mp hk
    dsimp only at hsome
    split_ifs at hsome with hc
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hcop := (coprime43Fast_iff (by omega)).mp hc.1
    have hmu := moebiusRough43_eq (by omega) (by omega) hcop
    exact ⟨by omega, by omega, hcop, by rw [← hmu]; exact hc.2⟩
  · rintro ⟨h1, hhi, hcop, hmu⟩
    refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    dsimp only
    have hd : d - 1 + 1 = d := by omega
    rw [hd]
    have hmr := moebiusRough43_eq h1 hhi hcop
    have hcf : coprime43Fast d = true := (coprime43Fast_iff hhi).mpr hcop
    have hne : moebiusRough43 d ≠ 0 := by rw [hmr]; exact hmu
    simp [hcf, hne]
private theorem roughEntriesGo_map_fst : ∀ idx (L : List ℕ), (roughEntriesGo idx L).map Prod.fst = L
  | _, [] => rfl
  | idx, d :: ds => by simp [roughEntriesGo, roughEntriesGo_map_fst (idx + 1) ds]
private theorem roughEntries_map_fst : roughEntries.map Prod.fst = roughSqfDs :=
  roughEntriesGo_map_fst 0 roughSqfDs
private theorem roughEntriesGo_mem : ∀ idx (L : List ℕ) (e : ℕ × ℤ × ℕ),
    e ∈ roughEntriesGo idx L → e.1 ∈ L ∧ e.2.1 = moebiusRough43 e.1
  | _, [], _, h => by cases h
  | idx, d :: ds, e, h => by
    unfold roughEntriesGo at h
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨hm, hs⟩ := roughEntriesGo_mem (idx + 1) ds e hmem
      exact ⟨List.mem_cons_of_mem _ hm, hs⟩
private theorem roughEntries_snd_eq {e : ℕ × ℤ × ℕ} (he : e ∈ roughEntries) :
    e.2.1 = (μ e.1 : ℤ) := by
  obtain ⟨hmem, hmr⟩ := roughEntriesGo_mem 0 roughSqfDs e he
  obtain ⟨h1, hhi, hcop, _⟩ := mem_roughSqfDs.mp hmem
  rw [hmr]
  exact moebiusRough43_eq h1 hhi hcop
def entryIdx (tk kd : ℕ) : ℕ :=
  let m := 1 <<< tk
  let j0 := m * tierJ0 tk
  let st := m * tierStride tk
  if kd ≤ j0 then 0 else (kd - j0 + st - 1) / st
private theorem entryIdx_le_iff {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk)
    {e : ℕ × ℤ × ℕ} (he : e ∈ roughEntries) :
    e.1 * Bval ≤ nodeFn tk i ↔ entryIdx tk e.2.2 ≤ i := by
  obtain ⟨hk1, hkl, hlt, hle⟩ := roughEntries_spec he
  have hnode_lt := nodeIdx_lt htk hi
  have hkd_iff : e.1 * Bval ≤ nodeFn tk i ↔ e.2.2 ≤ 2 ^ tk * (tierJ0 tk + tierStride tk * i) := by
    unfold nodeFn
    constructor
    · intro h
      by_contra hgt
      have hm := edge_mono (show 2 ^ tk * (tierJ0 tk + tierStride tk * i) ≤ e.2.2 - 1 by omega) (by omega)
      omega
    · intro h
      exact hle.trans (edge_mono h hnode_lt)
  rw [hkd_iff]
  unfold entryIdx
  dsimp only
  rw [Nat.one_shiftLeft]
  have hst_pos : 0 < 2 ^ tk * tierStride tk := by interval_cases tk <;> decide
  have hexp : 2 ^ tk * (tierJ0 tk + tierStride tk * i) = 2 ^ tk * tierJ0 tk + (2 ^ tk * tierStride tk) * i := by ring
  rw [hexp]
  by_cases h0 : e.2.2 ≤ 2 ^ tk * tierJ0 tk
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    have hdiv := Nat.div_le_iff_le_mul_add_pred
      (a := e.2.2 - 2 ^ tk * tierJ0 tk + 2 ^ tk * tierStride tk - 1)
      (b := 2 ^ tk * tierStride tk) (c := i) hst_pos
    omega
theorem nonzeroDivs_card_eq_filter {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    (Low43.Long.nonzeroDivs Bval (nodeFn tk i)).card =
      (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).length := by
  have hnd_e : (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).map Prod.fst =
      roughSqfDs.filter (fun d => decide (d * Bval ≤ nodeFn tk i)) := by
    have h1 : ∀ (L : List (ℕ × ℤ × ℕ)),
        (∀ e ∈ L, e.1 * Bval ≤ nodeFn tk i ↔ entryIdx tk e.2.2 ≤ i) →
        (L.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).map Prod.fst =
        (L.map Prod.fst).filter (fun d => decide (d * Bval ≤ nodeFn tk i)) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons e ts ih =>
        have he := hL e List.mem_cons_self
        have hts := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        simp only [List.filter_cons, List.map_cons]
        by_cases h : entryIdx tk e.2.2 ≤ i
        · have h' : e.1 * Bval ≤ nodeFn tk i := he.mpr h
          simp [h, h', hts]
        · have h' : ¬ e.1 * Bval ≤ nodeFn tk i := fun hc => h (he.mp hc)
          simp [h, h', hts]
    rw [h1 roughEntries (fun e he => entryIdx_le_iff htk hi he), roughEntries_map_fst]
  have hlen : (roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).length =
      (roughSqfDs.filter (fun d => decide (d * Bval ≤ nodeFn tk i))).length := by
    rw [← List.length_map Prod.fst, hnd_e]
  rw [hlen]
  have hnd : (roughSqfDs.filter (fun d => decide (d * Bval ≤ nodeFn tk i))).Nodup :=
    List.Nodup.filter _ roughSqfDs_nodup
  rw [← List.toFinset_card_of_nodup hnd]
  have hcap := nodeFn_le_cap htk hi
  have hdiv_iff : ∀ d, d ≤ nodeFn tk i / Bval ↔ d * Bval ≤ nodeFn tk i := fun d =>
    Nat.le_div_iff_mul_le (by decide : 0 < Bval)
  have hset : Low43.Long.nonzeroDivs Bval (nodeFn tk i) =
      (roughSqfDs.filter (fun d => decide (d * Bval ≤ nodeFn tk i))).toFinset := by
    ext d
    simp only [Low43.Long.nonzeroDivs, Low43.Long.divs, mem_filter, mem_Icc, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, mem_roughSqfDs, hdiv_iff]
    constructor
    · rintro ⟨⟨⟨h1, hdle⟩, hcop⟩, hmu⟩
      have hdhi : d ≤ 11200 := by
        have : d * 1000000000 ≤ 11200500000000 := hdle.trans hcap
        omega
      exact ⟨⟨h1, hdhi, hcop, hmu⟩, hdle⟩
    · rintro ⟨⟨h1, _, hcop, hmu⟩, hdle⟩
      exact ⟨⟨⟨h1, hdle⟩, hcop⟩, hmu⟩
  rw [hset]
theorem divs_sum_eq_filter {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    ∑ d ∈ Low43.Long.divs Bval (nodeFn tk i), (μ d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d =
      ((roughEntries.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).map
        (fun e => (e.2.1 : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) e.1)).sum := by
  have hfilt : ∑ d ∈ Low43.Long.divs Bval (nodeFn tk i),
      (μ d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d =
      ∑ d ∈ Low43.Long.nonzeroDivs Bval (nodeFn tk i),
      (μ d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d := by
    rw [Low43.Long.nonzeroDivs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : μ d = 0 <;> simp [h]
  rw [hfilt]
  have hcap := nodeFn_le_cap htk hi
  have hdiv_iff : ∀ d, d ≤ nodeFn tk i / Bval ↔ d * Bval ≤ nodeFn tk i := fun d =>
    Nat.le_div_iff_mul_le (by decide : 0 < Bval)
  have hset : Low43.Long.nonzeroDivs Bval (nodeFn tk i) =
      (roughSqfDs.filter (fun d => decide (d * Bval ≤ nodeFn tk i))).toFinset := by
    ext d
    simp only [Low43.Long.nonzeroDivs, Low43.Long.divs, mem_filter, mem_Icc, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, mem_roughSqfDs, hdiv_iff]
    constructor
    · rintro ⟨⟨⟨h1, hdle⟩, hcop⟩, hmu⟩
      have hdhi : d ≤ 11200 := by
        have : d * 1000000000 ≤ 11200500000000 := hdle.trans hcap
        omega
      exact ⟨⟨h1, hdhi, hcop, hmu⟩, hdle⟩
    · rintro ⟨⟨h1, _, hcop, hmu⟩, hdle⟩
      exact ⟨⟨⟨h1, hdle⟩, hcop⟩, hmu⟩
  rw [hset, List.sum_toFinset _ (List.Nodup.filter _ roughSqfDs_nodup)]
  have hmap : ∀ (L : List (ℕ × ℤ × ℕ)),
      (∀ e ∈ L, (e.1 * Bval ≤ nodeFn tk i ↔ entryIdx tk e.2.2 ≤ i) ∧ e.2.1 = (μ e.1 : ℤ)) →
      ((L.map Prod.fst).filter (fun d => decide (d * Bval ≤ nodeFn tk i))).map
        (fun d => (μ d : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) d) =
      (L.filter (fun e => decide (entryIdx tk e.2.2 ≤ i))).map
        (fun e => (e.2.1 : ℝ) * Low43.Long.mainTerm Bval (nodeFn tk i) e.1) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons e ts ih =>
      obtain ⟨hiff, hmu⟩ := hL e List.mem_cons_self
      have hts := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.filter_cons]
      by_cases h : entryIdx tk e.2.2 ≤ i
      · have h' : e.1 * Bval ≤ nodeFn tk i := hiff.mpr h
        simp only [h, h', decide_true, ite_true, List.map_cons, hts, hmu]
      · have h' : ¬ e.1 * Bval ≤ nodeFn tk i := fun hc => h (hiff.mp hc)
        simp only [h, h', decide_false, Bool.false_eq_true, ite_false, hts]
  rw [← roughEntries_map_fst, hmap roughEntries (fun e he => ⟨entryIdx_le_iff htk hi he, roughEntries_snd_eq he⟩)]
abbrev ACState := ℤ × ℤ × ℤ × ℤ
def stepAC (st : ACState) (e : ℕ × ℤ × ℕ) : ACState :=
  force e.1 fun d =>
  let mu := e.2.1
  force e.2.2 fun kd =>
  force (d * Bval) fun x =>
  force (if edgeFast kd = x then kd else kd - 1) fun jd =>
  force (edgeFast jd) fun ed =>
  force (x - ed) fun diff =>
  let s64 : ℕ := 1 <<< 64
  force (jd <<< 45) fun base64 =>
  let lgLo : ℤ := ((base64 + (diff <<< 64) / x : ℕ) : ℤ) - (s64 : ℤ)
  let lgHi : ℤ := ((base64 + (s64 + ed - 2) / (ed - 1) + ((diff <<< 64) + ed - 1) / ed : ℕ) : ℤ) - (s64 : ℤ)
  let invLo : ℤ := (s64 / d : ℕ)
  let invHi : ℤ := ((s64 + d - 1) / d : ℕ)
  if mu = 1 then
    (st.1 + invLo, st.2.1 + invHi, st.2.2.1 - lgHi, st.2.2.2 - lgLo)
  else
    (st.1 - invHi, st.2.1 - invLo, st.2.2.1 + lgLo, st.2.2.2 + lgHi)
abbrev P16N : ℕ := 1 <<< 16
abbrev P48N : ℕ := 1 <<< 48
abbrev P64N : ℕ := 1 <<< 64
private theorem inv_div64_bounds {d : ℕ} (hd : 0 < d) :
    ((((1 <<< 64) / d : ℕ) : ℝ) / (P64N : ℝ) ≤ (1 : ℝ) / (d : ℝ)) ∧
    ((1 : ℝ) / (d : ℝ) ≤ ((((1 <<< 64) + d - 1) / d : ℕ) : ℝ) / (P64N : ℝ)) := by
  have hP64_pos : (0 : ℝ) < (P64N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · rw [div_le_div_iff₀ hP64_pos hd_pos, one_mul]
    have h := Nat.cast_le (α := ℝ).mpr (Nat.div_mul_le_self P64N d)
    simpa only [Nat.cast_mul] using h
  · rw [div_le_div_iff₀ hd_pos hP64_pos, one_mul]
    have hmul : P64N ≤ (P64N + d - 1) / d * d := by
      have hdm := Nat.div_add_mod (P64N + d - 1) d
      have hlt' := Nat.mod_lt (P64N + d - 1) hd
      rw [Nat.mul_comm] at hdm; omega
    have h := Nat.cast_le (α := ℝ).mpr hmul
    simpa only [Nat.cast_mul] using h
private theorem frac_div64_bounds {a b : ℕ} (hb : 0 < b) :
    ((((a <<< 64) / b : ℕ) : ℝ) / (P64N : ℝ) ≤ (a : ℝ) / (b : ℝ)) ∧
    ((a : ℝ) / (b : ℝ) ≤ ((((a <<< 64) + b - 1) / b : ℕ) : ℝ) / (P64N : ℝ)) := by
  have hP64_pos : (0 : ℝ) < (P64N : ℝ) := Nat.cast_pos.mpr (by decide)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsh : a * P64N = a <<< 64 := by
    change a * (1 <<< 64) = a <<< 64
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
  constructor
  · rw [div_le_div_iff₀ hP64_pos hb_pos]
    have hmul : (a <<< 64) / b * b ≤ a * P64N := by rw [hsh]; exact Nat.div_mul_le_self _ _
    have h := Nat.cast_le (α := ℝ).mpr hmul
    simpa only [Nat.cast_mul] using h
  · rw [div_le_div_iff₀ hb_pos hP64_pos]
    have hmul : a * P64N ≤ ((a <<< 64) + b - 1) / b * b := by
      rw [hsh]
      have hdm := Nat.div_add_mod ((a <<< 64) + b - 1) b
      have hlt' := Nat.mod_lt ((a <<< 64) + b - 1) hb
      rw [Nat.mul_comm] at hdm; omega
    have h := Nat.cast_le (α := ℝ).mpr hmul
    simpa only [Nat.cast_mul] using h
private theorem stepAC_sound (st : ACState) (e : ℕ × ℤ × ℕ) (he : e ∈ roughEntries)
    {A C : ℝ}
    (hA1 : (st.1 : ℝ) / (P64N : ℝ) ≤ A) (hA2 : A ≤ (st.2.1 : ℝ) / (P64N : ℝ))
    (hC1 : (st.2.2.1 : ℝ) / (P64N : ℝ) ≤ C) (hC2 : C ≤ (st.2.2.2 : ℝ) / (P64N : ℝ)) :
    let st' := stepAC st e
    let A' := A + (e.2.1 : ℝ) / (e.1 : ℝ)
    let C' := C + (-(e.2.1 : ℝ)) * (Real.log ((e.1 : ℝ) * (Bval : ℝ)) - 1)
    (st'.1 : ℝ) / (P64N : ℝ) ≤ A' ∧ A' ≤ (st'.2.1 : ℝ) / (P64N : ℝ) ∧
    (st'.2.2.1 : ℝ) / (P64N : ℝ) ≤ C' ∧ C' ≤ (st'.2.2.2 : ℝ) / (P64N : ℝ) := by
  obtain ⟨hk1, hkl, hlt, hle⟩ := roughEntries_spec he
  have hmem : e.1 ∈ roughSqfDs := by
    rw [← roughEntries_map_fst]; exact List.mem_map_of_mem he
  obtain ⟨hd1, _, _, hmu0⟩ := mem_roughSqfDs.mp hmem
  have hmu_eq := roughEntries_snd_eq he
  have hmu_pm : e.2.1 = 1 ∨ e.2.1 = -1 := by
    rw [hmu_eq]
    have hsq := ArithmeticFunction.moebius_apply_of_squarefree (by
      by_contra hns; exact hmu0 (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns))
    rw [hsq]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors e.1) with hev | hod
    · left; exact hev.neg_one_pow (α := ℤ)
    · right; exact hod.neg_one_pow (α := ℤ)
  rcases e with ⟨d, mu, kd⟩
  dsimp only at hk1 hkl hlt hle hd1 hmu0 hmu_eq hmu_pm ⊢
  have hkd_fast : edgeFast kd = Task4791Edges.edge kd := edgeFast_eq hkl
  have hjd_lt : (if edgeFast kd = d * Bval then kd else kd - 1) < 15826944 := by split_ifs <;> omega
  have hjd_fast : edgeFast (if edgeFast kd = d * Bval then kd else kd - 1) =
      Task4791Edges.edge (if edgeFast kd = d * Bval then kd else kd - 1) := edgeFast_eq hjd_lt
  unfold stepAC
  simp only [force_eq]
  rw [hjd_fast]
  generalize hjd_def : (if edgeFast kd = d * Bval then kd else kd - 1) = jd at hjd_lt ⊢
  generalize hed_def : Task4791Edges.edge jd = ed
  have hx_ge : 1000000000 ≤ d * Bval := by
    have : 1 * 1000000000 ≤ d * 1000000000 := Nat.mul_le_mul_right _ hd1
    simpa [Bval] using this
  have hed_le : ed ≤ d * Bval := by
    rw [← hed_def, ← hjd_def]
    split_ifs with h
    · rw [hkd_fast] at h; omega
    · omega
  have hx_lt_next : d * Bval < Task4791Edges.edge (jd + 1) := by
    rw [← hjd_def]
    split_ifs with h
    · rw [hkd_fast] at h
      have h2 : 2 ≤ Task4791Edges.edge kd := by omega
      have hkd1_lt : kd + 1 < 15826944 := by
        by_contra hge
        have hkd_eq : kd = 15826943 := by omega
        subst hkd_eq
        have hc : 11200500000000 < Task4791Edges.edge 15826943 := by decide +kernel
        have hd_le : d ≤ 11200 := (mem_roughSqfDs.mp hmem).2.1
        have : d * Bval ≤ 11200000000000 := by
          have := Nat.mul_le_mul_right 1000000000 hd_le
          simpa [Bval] using this
        omega
      by_contra hge
      have hpos : 0 < d * Bval := by omega
      have h1 : kd + 1 ≤ logBin R524k (d * Bval) := (le_index_all hkd1_lt hpos).mp (by omega)
      have h2' := (logBin_bounds R524k hpos).1
      have h3' := edge_log_tight hkl h2
      have hR : ((R524k : ℕ) : ℝ) = 524288 := by norm_num [R524k]
      rw [h] at h3'; rw [hR] at h2'
      have h4' : ((kd + 1 : ℕ) : ℝ) / 524288 ≤ Real.log ((d * Bval : ℕ) : ℝ) := by
        have h1R : ((kd + 1 : ℕ) : ℝ) ≤ (logBin R524k (d * Bval) : ℝ) := Nat.cast_le.mpr h1
        exact (div_le_div_of_nonneg_right h1R (by norm_num)).trans h2'
      have hinv : 1 / ((d * Bval - 1 : ℕ) : ℝ) < 1 / (524288 : ℝ) := by
        apply one_div_lt_one_div_of_lt (by norm_num)
        exact_mod_cast (show 524288 < d * Bval - 1 by omega)
      rw [Nat.cast_add, Nat.cast_one, add_div] at h4'
      linarith
    · rw [show kd - 1 + 1 = kd by omega]; omega
  have hed_ge2 : 2 ≤ ed := by
    by_contra hlt2
    have hed_le1 : ed ≤ 1 := by omega
    have hj0 : jd ≤ 363306 := by
      by_contra hgt
      have hm := edge_mono (show 363307 ≤ jd by omega) hjd_lt
      have hc : 2 ≤ Task4791Edges.edge 363307 := by decide +kernel
      rw [hed_def] at hm; omega
    have hm2 := edge_mono (show jd + 1 ≤ 363307 by omega) (by decide)
    have hc : Task4791Edges.edge 363307 < 1000000000 := by decide +kernel
    omega
  have hlog_ed_ge : (jd : ℝ) / 524288 ≤ Real.log (ed : ℝ) := by
    rw [← hed_def]; exact edge_log_ge hjd_lt
  have hlog_ed_lt : Real.log (ed : ℝ) < (jd : ℝ) / 524288 + 1 / ((ed - 1 : ℕ) : ℝ) := by
    rw [← hed_def]; exact edge_log_tight hjd_lt (hed_def.symm ▸ hed_ge2)
  have hx_pos : (0 : ℝ) < ((d * Bval : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hed_pos : (0 : ℝ) < (ed : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_cast : ((d * Bval - ed : ℕ) : ℝ) = ((d * Bval : ℕ) : ℝ) - (ed : ℝ) := Nat.cast_sub hed_le
  have hlog_lo_R : (jd : ℝ) / 524288 + ((d * Bval - ed : ℕ) : ℝ) / ((d * Bval : ℕ) : ℝ) ≤
      Real.log ((d * Bval : ℕ) : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hed_pos hx_pos)
    rw [Real.log_div hed_pos.ne' hx_pos.ne'] at h1
    have h2 : (ed : ℝ) / ((d * Bval : ℕ) : ℝ) - 1 = -(((d * Bval - ed : ℕ) : ℝ) / ((d * Bval : ℕ) : ℝ)) := by
      rw [hdiff_cast]; field_simp [hx_pos.ne']; ring
    linarith
  have hlog_hi_R : Real.log ((d * Bval : ℕ) : ℝ) ≤
      (jd : ℝ) / 524288 + 1 / ((ed - 1 : ℕ) : ℝ) + ((d * Bval - ed : ℕ) : ℝ) / (ed : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hed_pos)
    rw [Real.log_div hx_pos.ne' hed_pos.ne'] at h1
    have h2 : ((d * Bval : ℕ) : ℝ) / (ed : ℝ) - 1 = ((d * Bval - ed : ℕ) : ℝ) / (ed : ℝ) := by
      rw [hdiff_cast]; field_simp [hed_pos.ne']
    linarith
  have hP64_pos : (0 : ℝ) < (P64N : ℝ) := Nat.cast_pos.mpr (by decide)
  obtain ⟨hinv_lo, hinv_hi⟩ := inv_div64_bounds (show 0 < d by omega)
  have hbase : ((jd <<< 45 : ℕ) : ℝ) / (P64N : ℝ) = (jd : ℝ) / 524288 := by
    have hmul : (jd <<< 45) * 524288 = jd * P64N := by
      rw [Nat.shiftLeft_eq]
      have h45 : 2 ^ 45 * 524288 = P64N := by decide
      rw [Nat.mul_assoc, h45]
    rw [div_eq_div_iff hP64_pos.ne' (by norm_num)]
    have hR := congrArg (Nat.cast (R := ℝ)) hmul
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hR
  have hq_lo := (frac_div64_bounds (a := d * Bval - ed) (b := d * Bval) (by omega)).1
  have hq_hi1 : (1 : ℝ) / ((ed - 1 : ℕ) : ℝ) ≤ ((((1 <<< 64) + ed - 2) / (ed - 1) : ℕ) : ℝ) / (P64N : ℝ) := by
    have h1 := (inv_div64_bounds (d := ed - 1) (by omega)).2
    simpa only [show P64N + (ed - 1) - 1 = (1 <<< 64) + ed - 2 by change (1 <<< 64) + (ed - 1) - 1 = _; omega] using h1
  have hq_hi2 := (frac_div64_bounds (a := d * Bval - ed) (b := ed) (by omega)).2
  have h1div : ((1 <<< 64 : ℕ) : ℝ) / (P64N : ℝ) = 1 := div_self hP64_pos.ne'
  set lgLoZ : ℤ := (((jd <<< 45) + ((d * Bval - ed) <<< 64) / (d * Bval) : ℕ) : ℤ) - ((1 <<< 64 : ℕ) : ℤ)
  set lgHiZ : ℤ := (((jd <<< 45) + ((1 <<< 64) + ed - 2) / (ed - 1) + (((d * Bval - ed) <<< 64) + ed - 1) / ed : ℕ) : ℤ) - ((1 <<< 64 : ℕ) : ℤ)
  have hlg_lo : (lgLoZ : ℝ) / (P64N : ℝ) ≤ Real.log ((d : ℝ) * (Bval : ℝ)) - 1 := by
    have hxC : ((d : ℝ) * (Bval : ℝ)) = ((d * Bval : ℕ) : ℝ) := (Nat.cast_mul d Bval).symm
    dsimp only [lgLoZ]
    rw [hxC, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, sub_div, add_div, hbase, h1div]
    linarith only [hq_lo, hlog_lo_R]
  have hlg_hi : Real.log ((d : ℝ) * (Bval : ℝ)) - 1 ≤ (lgHiZ : ℝ) / (P64N : ℝ) := by
    have hxC : ((d : ℝ) * (Bval : ℝ)) = ((d * Bval : ℕ) : ℝ) := (Nat.cast_mul d Bval).symm
    dsimp only [lgHiZ]
    rw [hxC, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add,
      sub_div, add_div, add_div, hbase, h1div]
    linarith only [hq_hi1, hq_hi2, hlog_hi_R]
  rcases hmu_pm with rfl | rfl
  · simp only [ite_true, Int.cast_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.cast_add, Int.cast_natCast, add_div]; linarith only [hA1, hinv_lo]
    · rw [Int.cast_add, Int.cast_natCast, add_div]; linarith only [hA2, hinv_hi]
    · rw [Int.cast_sub, sub_div]; linarith only [hC1, hlg_hi]
    · rw [Int.cast_sub, sub_div]; linarith only [hC2, hlg_lo]
  · simp only [show ¬ (-1 : ℤ) = 1 by decide, ite_false, Int.cast_neg, Int.cast_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_natCast, sub_div, neg_div]; linarith only [hA1, hinv_hi]
    · rw [Int.cast_sub, Int.cast_natCast, sub_div, neg_div]; linarith only [hA2, hinv_lo]
    · rw [Int.cast_add, add_div]; linarith only [hC1, hlg_lo]
    · rw [Int.cast_add, add_div]; linarith only [hC2, hlg_hi]
def mkCenterItem (tk : ℕ) (isHi : Bool) (len : ℕ) (st : ACState) : PwItem :=
  force (tierR tk : ℕ) fun R =>
  if isHi then
    force ((420 * rho43Num * st.2.1.toNat + rho43Den * (1 <<< 16) - 1) / (rho43Den * (1 <<< 16))) fun aHi =>
    let cHi := (420 * R * rho43Num * Bval * st.2.2.2.toNat + rho43Den * (1 <<< 64) - 1) / (rho43Den * (1 <<< 64)) +
               ((aHi * (2 * R) + ((1 <<< 48) - 1)) >>> 48)
    (len, aHi, (1 <<< 48) - 1, cHi, 0)
  else
    let aLo := (420 * rho43Num * st.1.toNat) / (rho43Den * (1 <<< 16))
    let cLo := (420 * R * rho43Num * Bval * st.2.2.1.toNat) / (rho43Den * (1 <<< 64))
    (len, aLo, 0, cLo, 0)
def forceInt {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => force n fun n' => k (Int.ofNat n')
  | Int.negSucc n => force n fun n' => k (Int.negSucc n')
private theorem forceInt_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt, force_eq]
def forceAC {α : Type} (st : ACState) (k : ACState → α) : α :=
  forceInt st.1 fun a => forceInt st.2.1 fun b => forceInt st.2.2.1 fun c => forceInt st.2.2.2 fun d => k (a, b, c, d)
theorem forceAC_eq {α : Type} (st : ACState) (k : ACState → α) : forceAC st k = k st := by
  rcases st with ⟨a, b, c, d⟩; simp [forceAC, forceInt_eq]
def scanCenter (tk nc : ℕ) (isHi : Bool) : ℕ → ACState → List (ℕ × ℤ × ℕ) → List PwItem
  | curI, st, [] => if curI < nc then [mkCenterItem tk isHi (nc - curI) st] else []
  | curI, st, e :: rest =>
    let idx := entryIdx tk e.2.2
    if nc ≤ idx then
      if curI < nc then [mkCenterItem tk isHi (nc - curI) st] else []
    else if curI < idx then
      forceAC (stepAC st e) fun st' =>
        mkCenterItem tk isHi (idx - curI) st :: scanCenter tk nc isHi idx st' rest
    else
      forceAC (stepAC st e) fun st' =>
        scanCenter tk nc isHi curI st' rest
def tierCenterItemsFrom (entries : List (ℕ × ℤ × ℕ)) (tk : ℕ) (isHi : Bool) : List PwItem :=
  scanCenter tk (tierNC tk) isHi 0 (0, 0, 0, 0) entries
def tierCenterItems (tk : ℕ) (isHi : Bool) : List PwItem :=
  tierCenterItemsFrom roughEntries tk isHi
def checkSortedIdx (tk : ℕ) : ℕ → List (ℕ × ℤ × ℕ) → Bool
  | _, [] => true
  | prev, e :: rest => decide (prev ≤ entryIdx tk e.2.2) && checkSortedIdx tk (entryIdx tk e.2.2) rest
def checkScanPos (tk nc : ℕ) : ℕ → ACState → List (ℕ × ℤ × ℕ) → Bool
  | curI, st, [] => if curI < nc then decide (0 ≤ st.1 ∧ 0 ≤ st.2.2.1) else true
  | curI, st, e :: rest =>
    let idx := entryIdx tk e.2.2
    if nc ≤ idx then
      if curI < nc then decide (0 ≤ st.1 ∧ 0 ≤ st.2.2.1) else true
    else if curI < idx then
      decide (0 ≤ st.1 ∧ 0 ≤ st.2.2.1) && checkScanPos tk nc idx (stepAC st e) rest
    else
      checkScanPos tk nc curI (stepAC st e) rest
def centerCapOf : ℕ → ℕ
  | 0 => 5500000000000000000000
  | 1 => 2700000000000000000000
  | 2 => 1350000000000000000000
  | _ => 680000000000000000000
def checkCenterItems (tk : ℕ) : Bool :=
  let maxXlog := nodeFnFast tk (tierCC tk) * (tierJ0 tk + tierStride tk * tierCC tk - (tierR tk : ℕ))
  let lo := tierCenterItems tk false
  let hi := tierCenterItems tk true
  checkSortedIdx tk 0 roughEntries &&
  checkScanPos tk (tierNC tk) 0 (0, 0, 0, 0) roughEntries &&
  decide (lo.length ≤ 2048 ∧ hi.length ≤ 2048) &&
  lo.all (fun it => decide (it.2.1 * maxXlog < 1 <<< 128 ∧ ((it.2.1 * maxXlog) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk)) &&
  hi.all (fun it => decide (it.2.1 * maxXlog + ((1 <<< 48) - 1) < 1 <<< 128 ∧
    ((it.2.1 * maxXlog + ((1 <<< 48) - 1)) >>> 48) + it.2.2.2.1 ≤ centerCapOf tk))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem centerItems_ok : (List.range 4).all checkCenterItems = true := by decide +kernel
private theorem checkSortedIdx_le (tk : ℕ) :
    ∀ prev (L : List (ℕ × ℤ × ℕ)), checkSortedIdx tk prev L = true →
      ∀ e ∈ L, prev ≤ entryIdx tk e.2.2
  | _, [], _, _, he => by cases he
  | prev, x :: xs, h, e, he => by
    unfold checkSortedIdx at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact h.1.trans (checkSortedIdx_le tk (entryIdx tk x.2.2) xs h.2 e hmem)
theorem scanCenter_len (tk nc : ℕ) (isHi : Bool) :
    ∀ curI st rest, curI ≤ nc → checkSortedIdx tk curI rest = true →
      pwItemsLen (scanCenter tk nc isHi curI st rest) = nc - curI
  | curI, st, [], hle, _ => by
    unfold scanCenter; split_ifs with h <;> cases isHi <;> simp [pwItemsLen, pwLen, mkCenterItem, force_eq] <;> omega
  | curI, st, e :: rest, hle, hsort => by
    unfold checkSortedIdx at hsort
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨hge, hsortR⟩ := hsort
    unfold scanCenter
    dsimp only
    by_cases hnc : nc ≤ entryIdx tk e.2.2
    · rw [ite_eq_left hnc]; split_ifs with h <;> cases isHi <;> simp [pwItemsLen, pwLen, mkCenterItem, force_eq] <;> omega
    · rw [ite_eq_right hnc]
      by_cases hlt : curI < entryIdx tk e.2.2
      · rw [ite_eq_left hlt, forceAC_eq]
        have hrec := scanCenter_len tk nc isHi (entryIdx tk e.2.2) (stepAC st e) rest (by omega) hsortR
        unfold pwItemsLen at hrec ⊢
        cases isHi <;> simp [pwLen, mkCenterItem, force_eq] <;> omega
      · rw [ite_eq_right hlt, forceAC_eq]
        have heq : entryIdx tk e.2.2 = curI := by omega
        rw [heq] at hsortR
        exact scanCenter_len tk nc isHi curI (stepAC st e) rest hle hsortR
noncomputable def exactA (L : List (ℕ × ℤ × ℕ)) : ℝ :=
  (L.map fun e => (e.2.1 : ℝ) / (e.1 : ℝ)).sum
noncomputable def exactC (L : List (ℕ × ℤ × ℕ)) : ℝ :=
  (L.map fun e => (-(e.2.1 : ℝ)) * (Real.log ((e.1 : ℝ) * (Bval : ℝ)) - 1)).sum
def acValid (st : ACState) (L : List (ℕ × ℤ × ℕ)) : Prop :=
  (st.1 : ℝ) / (P64N : ℝ) ≤ exactA L ∧ exactA L ≤ (st.2.1 : ℝ) / (P64N : ℝ) ∧
  (st.2.2.1 : ℝ) / (P64N : ℝ) ≤ exactC L ∧ exactC L ≤ (st.2.2.2 : ℝ) / (P64N : ℝ)
private theorem acValid_step {st : ACState} {L : List (ℕ × ℤ × ℕ)} {e : ℕ × ℤ × ℕ}
    (hv : acValid st L) (he : e ∈ roughEntries) : acValid (stepAC st e) (L ++ [e]) := by
  have hA : exactA (L ++ [e]) = exactA L + (e.2.1 : ℝ) / (e.1 : ℝ) := by
    simp [exactA, List.map_append, List.sum_append]
  have hC : exactC (L ++ [e]) = exactC L + (-(e.2.1 : ℝ)) * (Real.log ((e.1 : ℝ) * (Bval : ℝ)) - 1) := by
    simp [exactC, List.map_append, List.sum_append]
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hs := stepAC_sound st e he h1 h2 h3 h4
  dsimp only at hs
  rw [acValid, hA, hC]
  exact hs
private theorem filter_done_rest (tk i : ℕ) (done rest : List (ℕ × ℤ × ℕ))
    (hdone : ∀ e ∈ done, entryIdx tk e.2.2 ≤ i) (hrest : ∀ e ∈ rest, i < entryIdx tk e.2.2) :
    (done ++ rest).filter (fun e => decide (entryIdx tk e.2.2 ≤ i)) = done := by
  rw [List.filter_append]
  have h1 : done.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)) = done :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hdone e he)
  have h2 : rest.filter (fun e => decide (entryIdx tk e.2.2 ≤ i)) = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by
      have := hrest e he; simp [show ¬ entryIdx tk e.2.2 ≤ i by omega]
  rw [h1, h2, List.append_nil]
theorem scanCenter_spec (tk nc : ℕ) (isHi : Bool) :
    ∀ rest curI st done (xFn : ℕ → ℕ),
      curI ≤ nc →
      checkSortedIdx tk curI rest = true →
      checkScanPos tk nc curI st rest = true →
      (∀ e ∈ rest, e ∈ roughEntries) →
      (∀ e ∈ done, entryIdx tk e.2.2 ≤ curI) →
      acValid st done →
      ∀ j < nc - curI,
        ∃ st_i : ACState,
          0 ≤ st_i.1 ∧ 0 ≤ st_i.2.2.1 ∧
          acValid st_i ((done ++ rest).filter (fun e => decide (entryIdx tk e.2.2 ≤ curI + j))) ∧
          pwEvalFn xFn (scanCenter tk nc isHi curI st rest) j =
            let it := mkCenterItem tk isHi 1 st_i
            ((it.2.1 * xFn j + it.2.2.1) >>> 48) + it.2.2.2.1 - it.2.2.2.2
  | [], curI, st, done, xFn, hle, _, hpos, _, hdone, hval, j, hj => by
    have hlt : curI < nc := by omega
    unfold checkScanPos at hpos
    rw [ite_eq_left hlt] at hpos
    have hp := of_decide_eq_true hpos
    refine ⟨st, hp.1, hp.2, ?_, ?_⟩
    · rw [filter_done_rest tk (curI + j) done [] (fun e he => (hdone e he).trans (by omega)) (fun _ h => by cases h)]
      exact hval
    · unfold scanCenter; rw [ite_eq_left hlt]
      cases isHi <;> simp [pwEvalFn, mkCenterItem, force_eq, hj]
  | e :: rest, curI, st, done, xFn, hle, hsort, hpos, hsub, hdone, hval, j, hj => by
    unfold checkSortedIdx at hsort
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsort
    obtain ⟨hge, hsortR⟩ := hsort
    have he_mem : e ∈ roughEntries := hsub e List.mem_cons_self
    have hsubR : ∀ x ∈ rest, x ∈ roughEntries := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hlt_nc : curI < nc := by omega
    unfold checkScanPos at hpos
    unfold scanCenter
    dsimp only at hpos ⊢
    by_cases hnc : nc ≤ entryIdx tk e.2.2
    · rw [ite_eq_left hnc] at hpos ⊢
      rw [ite_eq_left hlt_nc] at hpos ⊢
      have hp := of_decide_eq_true hpos
      refine ⟨st, hp.1, hp.2, ?_, ?_⟩
      · rw [filter_done_rest tk (curI + j) done (e :: rest)
          (fun x hx => (hdone x hx).trans (by omega))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm
            · omega
            · have := checkSortedIdx_le tk (entryIdx tk e.2.2) rest hsortR x hm; omega)]
        exact hval
      · cases isHi <;> simp [pwEvalFn, mkCenterItem, force_eq, hj]
    · rw [ite_eq_right hnc] at hpos ⊢
      by_cases hlt : curI < entryIdx tk e.2.2
      · rw [ite_eq_left hlt] at hpos ⊢
        rw [forceAC_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
        obtain ⟨hp, hposR⟩ := hpos
        by_cases hjlt : j < entryIdx tk e.2.2 - curI
        · refine ⟨st, hp.1, hp.2, ?_, ?_⟩
          · rw [filter_done_rest tk (curI + j) done (e :: rest)
              (fun x hx => (hdone x hx).trans (by omega))
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hm
                · omega
                · have := checkSortedIdx_le tk (entryIdx tk e.2.2) rest hsortR x hm; omega)]
            exact hval
          · cases isHi <;> simp [pwEvalFn, mkCenterItem, force_eq, hjlt]
        · have hrec := scanCenter_spec tk nc isHi rest (entryIdx tk e.2.2) (stepAC st e) (done ++ [e])
            (fun t => xFn (entryIdx tk e.2.2 - curI + t)) (by omega) hsortR hposR hsubR
            (fun x hx => by
              rcases List.mem_append.mp hx with h1 | h2
              · exact (hdone x h1).trans (by omega)
              · simp only [List.mem_singleton] at h2; subst h2; exact le_rfl)
            (acValid_step hval he_mem) (j - (entryIdx tk e.2.2 - curI)) (by omega)
          obtain ⟨st_i, h1, h2, hv_i, hev⟩ := hrec
          refine ⟨st_i, h1, h2, ?_, ?_⟩
          · have hcat : done ++ [e] ++ rest = done ++ e :: rest := by simp
            have hidx : entryIdx tk e.2.2 + (j - (entryIdx tk e.2.2 - curI)) = curI + j := by omega
            rwa [hcat, hidx] at hv_i
          · have hstep : pwEvalFn xFn (mkCenterItem tk isHi (entryIdx tk e.2.2 - curI) st ::
                scanCenter tk nc isHi (entryIdx tk e.2.2) (stepAC st e) rest) j =
                pwEvalFn (fun t => xFn (entryIdx tk e.2.2 - curI + t))
                  (scanCenter tk nc isHi (entryIdx tk e.2.2) (stepAC st e) rest)
                  (j - (entryIdx tk e.2.2 - curI)) := by
              cases isHi <;> simp [pwEvalFn, mkCenterItem, force_eq, hjlt]
            rw [hstep, hev, show entryIdx tk e.2.2 - curI + (j - (entryIdx tk e.2.2 - curI)) = j by omega]
      · rw [ite_eq_right hlt] at hpos ⊢
        rw [forceAC_eq]
        have heq : entryIdx tk e.2.2 = curI := by omega
        rw [heq] at hsortR
        have hrec := scanCenter_spec tk nc isHi rest curI (stepAC st e) (done ++ [e]) xFn hle hsortR hpos hsubR
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hdone x h1
            · simp only [List.mem_singleton] at h2; subst h2; omega)
          (acValid_step hval he_mem) j hj
        obtain ⟨st_i, h1, h2, hv_i, hev⟩ := hrec
        refine ⟨st_i, h1, h2, ?_, hev⟩
        simpa only [List.append_assoc, List.singleton_append] using hv_i
theorem list_sum_mainTerm_eq (x : ℕ) (L : List (ℕ × ℤ × ℕ)) :
    (L.map fun e => (e.2.1 : ℝ) * Low43.Long.mainTerm Bval x e.1).sum =
      exactA L * ((x : ℝ) * (Real.log (x : ℝ) - 1)) + (Bval : ℝ) * exactC L := by
  induction L with
  | nil => simp [exactA, exactC]
  | cons e ts ih =>
    simp only [List.map_cons, List.sum_cons, exactA, exactC] at ih ⊢
    rw [ih, Low43.Long.mainTerm]
    ring
theorem xlog_bounds {tk i : ℕ} (htk : tk < 4) (hi : i ≤ tierCC tk) :
    ((nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ)) : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) ≤
      (nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1) ∧
    (nodeFn tk i : ℝ) * (Real.log (nodeFn tk i : ℝ) - 1) ≤
      (((nodeFn tk i * (tierJ0 tk + tierStride tk * i - (tierR tk : ℕ)) + 2 * (tierR tk : ℕ)) : ℕ) : ℝ) /
        ((tierR tk : ℕ) : ℝ) := by
  have hge := nodeFn_ge_900B htk hi
  have hR_pos : (0 : ℝ) < ((tierR tk : ℕ) : ℝ) := by exact_mod_cast (tierR tk).2
  have hRleJ : (tierR tk : ℕ) ≤ tierJ0 tk + tierStride tk * i := by
    interval_cases tk <;> simp only [tierR, tierJ0, tierStride, R524k, R262k, R131k, R65k, PNat.mk_coe] <;> omega
  have hlo := nodeFn_log_lo htk hi
  have hsubR : ((tierJ0 tk + tierStride tk * i - (tierR tk : ℕ) : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) =
      ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hRleJ, sub_div, div_self hR_pos.ne']
  constructor
  · rw [Nat.cast_mul, mul_div_assoc, hsubR]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlo]) (Nat.cast_nonneg _)
  · have hge2 : 2 ≤ Task4791Edges.edge (2 ^ tk * (tierJ0 tk + tierStride tk * i)) := by
      change 2 ≤ nodeFn tk i; omega
    have ht : Real.log (nodeFn tk i : ℝ) ≤
        ((2 ^ tk * (tierJ0 tk + tierStride tk * i) : ℕ) : ℝ) / 524288 +
          1 / ((nodeFn tk i - 1 : ℕ) : ℝ) :=
      (edge_log_tight (nodeIdx_lt htk hi) hge2).le
    have hmR : ((2 ^ tk : ℕ) : ℝ) * ((tierR tk : ℕ) : ℝ) = (524288 : ℝ) := by
      exact_mod_cast tierR_mul_pow tk htk
    have hm_pos : (0 : ℝ) < ((2 ^ tk : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos tk
    have heq : ((2 ^ tk * (tierJ0 tk + tierStride tk * i) : ℕ) : ℝ) / 524288 =
        ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← hmR]; field_simp [hm_pos.ne', hR_pos.ne']
    rw [heq] at ht
    have hdiv2 : (nodeFn tk i : ℝ) * (1 / ((nodeFn tk i - 1 : ℕ) : ℝ)) ≤ 2 := by
      have hm1 : (0 : ℝ) < ((nodeFn tk i - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < nodeFn tk i - 1 by omega)
      rw [mul_one_div, div_le_iff₀ hm1]
      exact_mod_cast (show nodeFn tk i ≤ 2 * (nodeFn tk i - 1) by omega)
    have h1 := mul_le_mul_of_nonneg_left (show Real.log (nodeFn tk i : ℝ) - 1 ≤
      ((tierJ0 tk + tierStride tk * i : ℕ) : ℝ) / ((tierR tk : ℕ) : ℝ) - 1 + 1 / ((nodeFn tk i - 1 : ℕ) : ℝ) by linarith)
      (Nat.cast_nonneg (nodeFn tk i))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, add_div, mul_div_assoc, hsubR,
      mul_div_cancel_right₀ _ hR_pos.ne']
    nlinarith only [h1, hdiv2]
end Task4791Tiers
