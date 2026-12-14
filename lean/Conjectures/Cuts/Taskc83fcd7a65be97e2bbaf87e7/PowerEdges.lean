import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Edges

/-! Logarithmic edge certificates for the interval from 10^11 to 10^12.
Adapted from Edges, EngineB12 and EngineB13 of Task526c9b49614d44d25300ea64.
Original work by yxydw98 at 77918ecd6, Apache-2.0. -/

noncomputable section
namespace QuadAP
open Ap2PowWords Ap2PowEdges Ap2PowTiles Ap2PowTilesChecked

private theorem joined {f i j : ℕ} (l : Valid f i) (r : Valid (f + i) j) : Valid f (i + j) := by
  intro b lo hi
  by_cases h : b < f + i
  · exact l b lo h
  · exact r b (by omega) (by omega)

private theorem ofBatch2 (f rows cols : ℕ) (hc : 0 < cols) (h : batch2 f rows cols = true) :
    Valid f (rows * cols) := by
  intro b lo hi
  have hb : b - f < rows * cols := by omega
  have hr : (b - f) / cols < rows := (Nat.div_lt_iff_lt_mul hc).2 hb
  have hcm : (b - f) % cols < cols := Nat.mod_lt _ hc
  have h1 := List.all_eq_true.mp h ((b - f) / cols) (List.mem_range.mpr hr)
  have h2 := List.all_eq_true.mp h1 ((b - f) % cols) (List.mem_range.mpr hcm)
  have hdiv : ((b - f) / cols) * cols + (b - f) % cols = b - f := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (b - f) cols
  exact (show f + ((b - f) / cols) * cols + (b - f) % cols = b by omega) ▸ h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate0 : PLift (Valid 207488 2048) :=
  ⟨ofBatch2 207488 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate1 : PLift (Valid 209536 2048) :=
  ⟨ofBatch2 209536 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate2 : PLift (Valid 211584 2048) :=
  ⟨ofBatch2 211584 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate3 : PLift (Valid 213632 2048) :=
  ⟨ofBatch2 213632 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate4 : PLift (Valid 215680 2048) :=
  ⟨ofBatch2 215680 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate5 : PLift (Valid 217728 2048) :=
  ⟨ofBatch2 217728 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate6 : PLift (Valid 219776 2048) :=
  ⟨ofBatch2 219776 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate7 : PLift (Valid 221824 2048) :=
  ⟨ofBatch2 221824 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate8 : PLift (Valid 223872 2048) :=
  ⟨ofBatch2 223872 32 64 (by decide) (by decide +kernel)⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def certificate9 : PLift (Valid 225920 448) :=
  ⟨ofBatch2 225920 7 64 (by decide) (by decide +kernel)⟩

theorem walk_tiles_ok : Valid 207488 40267 := by
  have h0 : Valid 207488 2048 := certificate0.down
  have h1 : Valid 207488 4096 := joined h0 certificate1.down
  have h2 : Valid 207488 6144 := joined h1 certificate2.down
  have h3 : Valid 207488 8192 := joined h2 certificate3.down
  have h4 : Valid 207488 10240 := joined h3 certificate4.down
  have h5 : Valid 207488 12288 := joined h4 certificate5.down
  have h6 : Valid 207488 14336 := joined h5 certificate6.down
  have h7 : Valid 207488 16384 := joined h6 certificate7.down
  have h8 : Valid 207488 18432 := joined h7 certificate8.down
  have h9 : Valid 207488 18880 := joined h8 certificate9.down
  intro b hlo hhi
  by_cases h : b < 226353
  · exact h9 b hlo (by omega)
  · exact Ap2PowTilesChecked.walk_tiles_ok b (by omega) hhi

theorem walk_edge_le_index {n j : ℕ} (hlo : 207488 ≤ j / tileSize) (hhi : j / tileSize < 247755)
    (hn : 0 < n) : edge j ≤ n ↔ j ≤ logBinMax n :=
  le_index (walk_tiles_ok (j / tileSize) hlo hhi) hn

private theorem edge_lt_exp_add_one {j : ℕ} (_hlo : 207488 ≤ j / tileSize) (_hhi : j / tileSize < 247755) :
    (edge j : ℝ) < Real.exp ((j : ℝ) / 4194304) + 1 := by
  let b := j / tileSize
  let i := j % tileSize
  let p := seedAt b
  let r := atIndex i
  have left := Ap2PowSeeds.seed_covers b
  have right := atIndex_covers i
  have hdiv : tileSize * b + i = j := Nat.div_add_mod j tileSize
  have hmul : (p.1 : ℝ) * r.1 ≤ ((scale : ℝ) * scale) * Real.exp ((j : ℝ) / 4194304) := by
    have hl : (p.1 : ℝ) * r.1 ≤ (scale * Real.exp (((tileSize * b : ℕ) : ℝ) / 4194304)) *
        (scale * Real.exp ((i : ℝ) / 4194304)) :=
      mul_le_mul left.1 right.1 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    have hexp : Real.exp (((tileSize * b : ℕ) : ℝ) / 4194304) * Real.exp ((i : ℝ) / 4194304) =
        Real.exp ((j : ℝ) / 4194304) := by
      rw [← Real.exp_add, ← add_div, ← Nat.cast_add, hdiv]
    calc (p.1 : ℝ) * r.1 ≤ _ := hl
      _ = ((scale : ℝ) * scale) * (Real.exp (((tileSize * b : ℕ) : ℝ) / 4194304) * Real.exp ((i : ℝ) / 4194304)) := by ring
      _ = ((scale : ℝ) * scale) * Real.exp ((j : ℝ) / 4194304) := by rw [hexp]
  set c224 : ℝ := ((2 ^ 224 : ℕ) : ℝ)
  have hsc : (scale : ℝ) * scale = c224 := by dsimp [c224]; norm_num [scale]
  have hlt_div : ((edge j : ℕ) : ℝ) < ((p.1 * r.1 : ℕ) : ℝ) / c224 + 1 := by
    have hdiv_lt : edge j * 2 ^ 224 < p.1 * r.1 + 2 ^ 224 := by
      have hdiv_le : ((p.1 * r.1 + (2 ^ 224 - 1)) / 2 ^ 224 : ℕ) * 2 ^ 224 ≤ p.1 * r.1 + (2 ^ 224 - 1) :=
        Nat.div_mul_le_self _ _
      have hpow : 1 ≤ 2 ^ 224 := Nat.one_le_pow _ _ (by decide)
      change edge j * 2 ^ 224 ≤ _ at hdiv_le
      omega
    have hdiv_ltR : (edge j : ℝ) * c224 < ((p.1 * r.1 : ℕ) : ℝ) + c224 := by
      have h1 : ((edge j * 2 ^ 224 : ℕ) : ℝ) < ((p.1 * r.1 + 2 ^ 224 : ℕ) : ℝ) := by exact_mod_cast hdiv_lt
      simpa only [c224, Nat.cast_mul, Nat.cast_add] using h1
    have h224 : (0 : ℝ) < c224 := by positivity
    calc ((edge j : ℕ) : ℝ) < (((p.1 * r.1 : ℕ) : ℝ) + c224) / c224 := (lt_div_iff₀ h224).mpr hdiv_ltR
      _ = ((p.1 * r.1 : ℕ) : ℝ) / c224 + 1 := by field_simp [h224.ne']
  have hr : ((p.1 * r.1 : ℕ) : ℝ) / c224 ≤ Real.exp ((j : ℝ) / 4194304) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c224), mul_comm (Real.exp _)]
    rw [hsc] at hmul
    exact_mod_cast hmul
  linarith

theorem logBinMax_edge_eq {j : ℕ} (hlo : 207488 ≤ j / tileSize) (hhi : j / tileSize < 247755)
    (hbig : 4194305 ≤ edge j) : logBinMax (edge j) = j := by
  have hedge_pos : 0 < edge j := by omega
  have hj_le : j ≤ logBinMax (edge j) := (walk_edge_le_index hlo hhi hedge_pos).mp le_rfl
  have hlt1 := edge_lt_exp_add_one hlo hhi
  have hexp_gt : (4194304 : ℝ) < Real.exp ((j : ℝ) / 4194304) := by
    have : (4194305 : ℝ) ≤ (edge j : ℝ) := by exact_mod_cast hbig
    linarith
  have hstep : Real.exp ((j : ℝ) / 4194304) + 1 < Real.exp (((j + 1 : ℕ) : ℝ) / 4194304) := by
    have hadd : ((j + 1 : ℕ) : ℝ) / 4194304 = (j : ℝ) / 4194304 + (1 : ℝ) / 4194304 := by
      push_cast; ring
    rw [hadd, Real.exp_add]
    have h1le : (1 : ℝ) + (1 : ℝ) / 4194304 ≤ Real.exp ((1 : ℝ) / 4194304) := by
      linarith [Real.add_one_le_exp ((1 : ℝ) / 4194304)]
    have hexp_pos : 0 < Real.exp ((j : ℝ) / 4194304) := Real.exp_pos _
    nlinarith
  have hlog_lt : Real.log ((edge j : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) / 4194304 := by
    rw [Real.log_lt_iff_lt_exp (by exact_mod_cast hedge_pos)]
    linarith
  have hbin := bin_le_log 4194304 (by norm_num) hedge_pos
  have hlt_j1 : (logBinMax (edge j) : ℝ) < ((j + 1 : ℕ) : ℝ) := by
    change (logBin 4194304 (edge j) : ℝ) < _
    linarith [hbin.1, hlog_lt]
  have hnat : logBinMax (edge j) < j + 1 := by exact_mod_cast hlt_j1
  omega

private theorem edge_ge_exp {j : ℕ} (hlo : 207488 ≤ j / tileSize) (hhi : j / tileSize < 247755)
    (hbig : 4194305 ≤ edge j) : Real.exp ((j : ℝ) / 4194304) ≤ (edge j : ℝ) := by
  have hedge_pos : (0 : ℝ) < (edge j : ℝ) := by exact_mod_cast (by omega : 0 < edge j)
  have hlog : logBin 4194304 (edge j) = j := logBinMax_edge_eq hlo hhi hbig
  have hbin := (bin_le_log 4194304 (by norm_num) (by omega : 0 < edge j)).1
  rw [hlog] at hbin
  calc Real.exp ((j : ℝ) / 4194304) ≤ Real.exp (Real.log (edge j : ℝ)) := Real.exp_le_exp.mpr hbin
    _ = (edge j : ℝ) := Real.exp_log hedge_pos

private theorem exp_quad_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 256) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x ∧ Real.exp x ≤ 1 + x + (513 / 1024 : ℝ) * x ^ 2 := by
  constructor
  · have hs := Real.sum_le_exp_of_nonneg hx0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs
    linarith
  · have hb := Real.exp_bound' hx0 (by linarith : x ≤ 1) (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hx3 : x ^ 3 * (3 + 1 : ℝ) / ((3 : ℕ).factorial * 3) ≤ (1 / 1024 : ℝ) * x ^ 2 := by
      rw [show (3 : ℕ).factorial = 6 by decide]
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    linarith

theorem mul_le_div_ceil (a b : ℕ) (hb : 0 < b) : a ≤ ((a + (b - 1)) / b) * b := by
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  have hmod : (a + (b - 1)) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
  rw [Nat.mul_comm] at hdm
  omega

set_option maxHeartbeats 16000000 in
theorem edge_quad_bounds_wide {jl0 S L t : ℕ} (hLS : L * S ≤ 16384) (ht : t ≤ L)
    (hlo : 207488 ≤ jl0 / tileSize) (hhi : (jl0 + L * S) / tileSize < 247755)
    (hl0_big : 4194305 ≤ edge jl0) :
    let l0 := edge jl0
    let e1Lo := ((l0 - 1) * S) >>> 22
    let e2Lo := ((l0 - 1) * (S * S)) >>> 45
    let e1Hi := (l0 * S + 4194303) >>> 22
    let e2Hi := (513 * l0 * (S * S) + 18014398509481983) >>> 54
    (l0 - 1) + t * e1Lo + t * t * e2Lo ≤ edge (jl0 + t * S) ∧
    edge (jl0 + t * S) ≤ l0 + t * e1Hi + t * t * e2Hi := by
  intro l0 e1Lo e2Lo e1Hi e2Hi
  have hj_le : jl0 ≤ jl0 + t * S := Nat.le_add_right jl0 _
  have hj_leL : jl0 + t * S ≤ jl0 + L * S := Nat.add_le_add_left (Nat.mul_le_mul_right S ht) jl0
  have hloL : 207488 ≤ (jl0 + L * S) / 512 := hlo.trans (Nat.div_le_div_right (Nat.le_add_right jl0 _))
  have hl0_hi : jl0 / tileSize < 247755 :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right jl0 (L * S))) hhi
  have hj_lo : 207488 ≤ (jl0 + t * S) / tileSize := hlo.trans (Nat.div_le_div_right hj_le)
  have hj_hi : (jl0 + t * S) / tileSize < 247755 :=
    lt_of_le_of_lt (Nat.div_le_div_right hj_leL) hhi
  set E0 : ℝ := Real.exp ((jl0 : ℝ) / 4194304)
  set x : ℝ := ((t * S : ℕ) : ℝ) / 4194304
  have hE0_ge : (l0 : ℝ) - 1 < E0 := by
    have hlt := edge_lt_exp_add_one hlo hl0_hi
    change (l0 : ℝ) < E0 + 1 at hlt
    linarith
  have hE0_le : E0 ≤ (l0 : ℝ) := edge_ge_exp hlo hl0_hi hl0_big
  have hE0_nn : (0 : ℝ) ≤ E0 := (Real.exp_pos _).le
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hx1 : x ≤ 1 / 256 := by
    have hts : t * S ≤ 16384 := le_trans (Nat.mul_le_mul_right S ht) hLS
    have htsR : ((t * S : ℕ) : ℝ) ≤ 16384 := by exact_mod_cast hts
    dsimp only [x]; linarith
  have hxq := exp_quad_bounds hx0 hx1
  have hexp_j : Real.exp (((jl0 + t * S : ℕ) : ℝ) / 4194304) = E0 * Real.exp x := by
    dsimp only [E0, x]
    rw [← Real.exp_add, ← add_div, ← Nat.cast_add]
  have hj_big : 4194305 ≤ edge (jl0 + t * S) := by
    have h1 : 1 < edge (jl0 + t * S) := by
      by_contra hle1
      have hle1' : edge (jl0 + t * S) ≤ 1 := by omega
      have hl := (walk_edge_le_index hj_lo hj_hi (by decide : 0 < 1)).mp hle1'
      have h0 : logBinMax 1 = 0 := by simp [logBinMax, logBin]
      have hj_ge : 207488 * 512 ≤ jl0 + t * S :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj_lo
      change tileSize * 207488 ≤ _ at hj_ge
      have hts512 : tileSize = 512 := rfl
      rw [hts512] at hj_ge
      omega
    have hlog_lt : jl0 ≤ logBinMax (edge (jl0 + t * S)) := by
      have hl2 := (walk_edge_le_index hj_lo hj_hi (by omega : 0 < edge (jl0 + t * S))).mp le_rfl
      exact hj_le.trans hl2
    have hle_edge := (walk_edge_le_index hlo hl0_hi (by omega : 0 < edge (jl0 + t * S))).mpr hlog_lt
    exact hl0_big.trans hle_edge
  have hej_ge : E0 * Real.exp x ≤ (edge (jl0 + t * S) : ℝ) := by
    rw [← hexp_j]; exact edge_ge_exp hj_lo hj_hi hj_big
  have hej_lt : (edge (jl0 + t * S) : ℝ) < E0 * Real.exp x + 1 := by
    rw [← hexp_j]; exact edge_lt_exp_add_one hj_lo hj_hi
  have hl0_1 : 1 ≤ l0 := by omega
  have htm_cast : ((l0 - 1 : ℕ) : ℝ) = (l0 : ℝ) - 1 := by rw [Nat.cast_sub hl0_1]; norm_num
  constructor
  · have h1R : (t : ℝ) * (e1Lo : ℝ) ≤ ((l0 - 1 : ℕ) : ℝ) * x := by
      have hdiv : e1Lo * 4194304 ≤ (l0 - 1) * S := by
        dsimp only [e1Lo]; rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 22 = 4194304 by decide]
        exact Nat.div_mul_le_self _ _
      have hmR : (t : ℝ) * (e1Lo : ℝ) * 4194304 ≤ ((t * S : ℕ) : ℝ) * ((l0 - 1 : ℕ) : ℝ) := by
        have hmul : (t * e1Lo) * 4194304 ≤ (t * S) * (l0 - 1) := by nlinarith
        have hc : ((t * e1Lo * 4194304 : ℕ) : ℝ) ≤ ((t * S * (l0 - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
      dsimp only [x]; linarith
    have h2R : (t : ℝ) * (t : ℝ) * (e2Lo : ℝ) ≤ ((l0 - 1 : ℕ) : ℝ) * x ^ 2 / 2 := by
      have hdiv : e2Lo * 35184372088832 ≤ (l0 - 1) * (S * S) := by
        dsimp only [e2Lo]; rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 45 = 35184372088832 by decide]
        exact Nat.div_mul_le_self _ _
      have hmR : (t : ℝ) * (t : ℝ) * (e2Lo : ℝ) * (2 * 4194304 * 4194304) ≤
          ((l0 - 1 : ℕ) : ℝ) * ((t : ℝ) * (S : ℝ) * ((t : ℝ) * (S : ℝ))) := by
        have hmul : (t * t * e2Lo) * 35184372088832 ≤ (l0 - 1) * ((t * S) * (t * S)) := by nlinarith
        have hc : (((t * t * e2Lo) * 35184372088832 : ℕ) : ℝ) ≤ ((l0 - 1 : ℕ) : ℝ) * (((t * S : ℕ) : ℝ) * ((t * S : ℕ) : ℝ)) := by
          exact_mod_cast hmul
        push_cast at hc; linarith
      dsimp only [x]; push_cast; linarith
    have hcomb : (((l0 - 1) + t * e1Lo + t * t * e2Lo : ℕ) : ℝ) ≤ ((l0 - 1 : ℕ) : ℝ) * (1 + x + x ^ 2 / 2) := by
      push_cast; linarith
    have hle_E0 : ((l0 - 1 : ℕ) : ℝ) ≤ E0 := by rw [htm_cast]; exact hE0_ge.le
    have hpoly_nn : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
    have hle_ejR : (((l0 - 1) + t * e1Lo + t * t * e2Lo : ℕ) : ℝ) ≤ (edge (jl0 + t * S) : ℝ) :=
      hcomb.trans ((mul_le_mul_of_nonneg_right hle_E0 hpoly_nn).trans ((mul_le_mul_of_nonneg_left hxq.1 hE0_nn).trans hej_ge))
    exact_mod_cast hle_ejR
  · have h1R : (l0 : ℝ) * x ≤ (t : ℝ) * (e1Hi : ℝ) := by
      have hdiv : l0 * S ≤ e1Hi * 4194304 := by
        dsimp only [e1Hi]; rw [Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 22 = 4194304 by decide]
        exact mul_le_div_ceil (l0 * S) 4194304 (by decide)
      have hmR : ((t * S : ℕ) : ℝ) * (l0 : ℝ) ≤ (t : ℝ) * (e1Hi : ℝ) * 4194304 := by
        have hmul : (t * S) * l0 ≤ (t * e1Hi) * 4194304 := by nlinarith
        have hc : ((t * S * l0 : ℕ) : ℝ) ≤ ((t * e1Hi * 4194304 : ℕ) : ℝ) := by exact_mod_cast hmul
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
      dsimp only [x]; linarith
    have h2R : (513 / 1024 : ℝ) * (l0 : ℝ) * x ^ 2 ≤ (t : ℝ) * (t : ℝ) * (e2Hi : ℝ) := by
      have hdiv : 513 * l0 * (S * S) ≤ e2Hi * (2 ^ 54) := by
        dsimp only [e2Hi]; rw [Nat.shiftRight_eq_div_pow]
        exact mul_le_div_ceil (513 * l0 * (S * S)) (2 ^ 54) (by positivity)
      have hmR : (513 : ℝ) * (l0 : ℝ) * ((t : ℝ) * (S : ℝ) * ((t : ℝ) * (S : ℝ))) ≤
          (t : ℝ) * (t : ℝ) * (e2Hi : ℝ) * (1024 * 4194304 * 4194304) := by
        have h254 : (2 : ℕ) ^ 54 = 1024 * 4194304 * 4194304 := by norm_num
        have hmul : 513 * l0 * ((t * S) * (t * S)) ≤ (t * t * e2Hi) * (2 ^ 54) := by nlinarith
        rw [h254] at hmul
        have hc : ((513 * l0 * ((t * S) * (t * S)) : ℕ) : ℝ) ≤ (((t * t * e2Hi) * (1024 * 4194304 * 4194304) : ℕ) : ℝ) := by
          exact_mod_cast hmul
        push_cast at hc; linarith
      dsimp only [x]; push_cast; linarith
    have hlt_ejR : (edge (jl0 + t * S) : ℝ) < ((l0 + t * e1Hi + t * t * e2Hi + 1 : ℕ) : ℝ) := by
      have hpoly_nn : 0 ≤ 1 + x + (513 / 1024 : ℝ) * x ^ 2 := by positivity
      have hl0_nn : (0 : ℝ) ≤ (l0 : ℝ) := Nat.cast_nonneg _
      have h1 : E0 * Real.exp x ≤ (l0 : ℝ) * (1 + x + (513 / 1024 : ℝ) * x ^ 2) :=
        (mul_le_mul_of_nonneg_left hxq.2 hE0_nn).trans (mul_le_mul_of_nonneg_right hE0_le hpoly_nn)
      push_cast; linarith
    have hnat : edge (jl0 + t * S) < l0 + t * e1Hi + t * t * e2Hi + 1 := by exact_mod_cast hlt_ejR
    omega


theorem edge_le_of_le_walk {j1 j2 : ℕ}
    (h1 : 207488 ≤ j1 / 512) (h2 : j2 / 512 < 247755) (hle : j1 ≤ j2) : edge j1 ≤ edge j2 := by
  have hj2_lo : 207488 ≤ j2 / 512 := h1.trans (Nat.div_le_div_right hle)
  have h1_lt : 1 < edge j2 := by
    by_contra hle1
    have hle1' : edge j2 ≤ 1 := by omega
    have hlog := (walk_edge_le_index hj2_lo h2 (by decide : 0 < 1)).mp hle1'
    have h0 : logBinMax 1 = 0 := by simp [logBinMax, logBin]
    have hj2_ge : 207488 * 512 ≤ j2 := (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj2_lo
    omega
  have hj1_hi : j1 / 512 < 247755 := lt_of_le_of_lt (Nat.div_le_div_right hle) h2
  have hlog2 := (walk_edge_le_index hj2_lo h2 (by omega : 0 < edge j2)).mp le_rfl
  exact (walk_edge_le_index h1 hj1_hi (by omega : 0 < edge j2)).mpr (hle.trans hlog2)

end QuadAP
end
