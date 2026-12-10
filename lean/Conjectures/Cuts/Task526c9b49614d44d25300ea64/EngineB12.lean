import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB11

noncomputable section
namespace Ap2PowWalk
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowLogShort Ap2PowBoxes Ap2PowEdges Ap2PowNode
open Ap2PowDensity Ap2PowLong Ap2PowSharpLong Ap2PowEndpointRank Ap2PowShortInt
open Ap2PowCenter Ap2PowRegisters Ap2PowResolvedCoarse Ap2PowGrid Ap2PowWheelData
open Ap2PowTiles Ap2PowTilesChecked Ap2PowHistBank Ap2PowHistTile Ap2PowHistLanes
open Ap2PowGroupFFT Ap2PowScalarChain Ap2PowCoordEngine Ap2PowMomentEngine Ap2PowAtomTuples
open scoped ArithmeticFunction.Moebius


def xCutK (k : ℕ) : ℕ :=
  match k with
  | 0 => 13600000000000
  | 1 => 12600000000000
  | 2 => 12200000000000
  | 3 => 12100000000000
  | _ => 11900000000000

def eValK (k : ℕ) : ℕ := if k ≤ 2 then 114 else 178

def e0ValK (k : ℕ) : ℕ :=
  match k with
  | 0 => 10
  | 1 => 9
  | 2 => 7
  | 3 => 15
  | _ => 10

def dValK (k : ℕ) : ℕ :=
  match k with
  | 0 => 163
  | 1 => 162
  | 2 => 160
  | 3 => 254
  | _ => 249

abbrev jbCapB : ℕ := 84012406

def edgeFast (j : ℕ) : ℕ :=
  ceilProd (seedAt (j / 512)).1 (lane 288 (j % 512) lower)

theorem edgeFast_eq (j : ℕ) : edgeFast j = edge j := by
  unfold edgeFast edge
  have hi : j % tileSize < tileSize := Nat.mod_lt _ (by decide)
  have hfit : ∀ i < tileSize, (atIndex i).1 < 2 ^ 288 := fun i h =>
    Nat.lt_of_le_of_lt ((ordered (atIndex_covers i)).trans (micro_upper h)) (by decide)
  have hl : lane 288 (j % tileSize) lower = (atIndex (j % tileSize)).1 := by
    rw [lower_spec]
    exact lane_word 288 tileSize (fun i => (atIndex i).1) hfit hi
  change ceilProd (seedAt (j / tileSize)).1 (lane 288 (j % tileSize) lower) = _
  rw [hl]

theorem jbCapB_eq : logBinMax capB = jbCapB := by
  have hlo_e : edgeFast jbCapB ≤ capB := by decide +kernel
  have hhi_e : capB < edgeFast (jbCapB + 1) := by decide +kernel
  rw [edgeFast_eq] at hlo_e hhi_e
  have h1 : 29580 ≤ jbCapB / tileSize := by decide
  have h2 : jbCapB / tileSize < 164089 := by decide
  have h3 : 29580 ≤ (jbCapB + 1) / tileSize := by decide
  have h4 : (jbCapB + 1) / tileSize < 164089 := by decide
  have hlo := (sieve_edge_le_index h1 h2 (by decide : 0 < capB)).mp hlo_e
  have hhi : ¬ jbCapB + 1 ≤ logBinMax capB := by
    intro hle
    have := (sieve_edge_le_index h3 h4 (by decide : 0 < capB)).mpr hle
    omega
  omega

private theorem edge_lt_exp_add_one {j : ℕ} (hlo : 226353 ≤ j / tileSize) (hhi : j / tileSize < 247755) :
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

theorem logBinMax_edge_eq {j : ℕ} (hlo : 226353 ≤ j / tileSize) (hhi : j / tileSize < 247755)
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

private theorem edge_ge_exp {j : ℕ} (hlo : 226353 ≤ j / tileSize) (hhi : j / tileSize < 247755)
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

theorem edge_quad_bounds {jl0 S t : ℕ} (hS : S ≤ 256) (ht : t ≤ 64)
    (hlo : 226353 ≤ jl0 / tileSize) (hhi : (jl0 + 64 * S) / tileSize < 247755)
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
  have hj_le64 : jl0 + t * S ≤ jl0 + 64 * S := Nat.add_le_add_left (Nat.mul_le_mul_right S ht) jl0
  have hlo64 : 226353 ≤ (jl0 + 64 * S) / 512 := hlo.trans (Nat.div_le_div_right (Nat.le_add_right jl0 _))
  have hl0_hi : jl0 / tileSize < 247755 :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right jl0 (64 * S))) hhi
  have hj_lo : 226353 ≤ (jl0 + t * S) / tileSize := hlo.trans (Nat.div_le_div_right hj_le)
  have hj_hi : (jl0 + t * S) / tileSize < 247755 :=
    lt_of_le_of_lt (Nat.div_le_div_right hj_le64) hhi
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
    have hts : t * S ≤ 16384 := by nlinarith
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
      have hj_ge : 226353 * 512 ≤ jl0 + t * S :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj_lo
      change tileSize * 226353 ≤ _ at hj_ge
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

theorem edge_quad_bounds_wide {jl0 S L t : ℕ} (hLS : L * S ≤ 16384) (ht : t ≤ L)
    (hlo : 226353 ≤ jl0 / tileSize) (hhi : (jl0 + L * S) / tileSize < 247755)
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
  have hloL : 226353 ≤ (jl0 + L * S) / 512 := hlo.trans (Nat.div_le_div_right (Nat.le_add_right jl0 _))
  have hl0_hi : jl0 / tileSize < 247755 :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_add_right jl0 (L * S))) hhi
  have hj_lo : 226353 ≤ (jl0 + t * S) / tileSize := hlo.trans (Nat.div_le_div_right hj_le)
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
      have hj_ge : 226353 * 512 ≤ jl0 + t * S :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 512)).mp hj_lo
      change tileSize * 226353 ≤ _ at hj_ge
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


def smallDivFrom (d p bound : ℕ) : ℕ :=
  if bound < p then 0
  else if d % p = 0 then p
  else smallDivFrom d (p + 2) bound
termination_by bound + 2 - p

def moebWheel27200 (d : ℕ) : ℤ :=
  if d = 0 ∨ ¬ d.Coprime wheel then 0
  else if d = 1 then 1
  else
    let p0 := smallDivFrom d 37 (Nat.sqrt d)
    if p0 = 0 then -1
    else if d % (p0 * p0) = 0 then 0
    else 1

private theorem small_not_coprime_wheel_walk :
    (List.range 37).all (fun v => decide (v ≤ 1 ∨ ¬ v.Coprime wheel)) = true := by
  decide

private theorem ge_37_of_coprime_wheel {k : ℕ} (hk1 : 1 < k) (hcop : k.Coprime wheel) : 37 ≤ k := by
  by_contra hlt
  have hmem : k ∈ List.range 37 := List.mem_range.mpr (by omega)
  have hdec := of_decide_eq_true (List.all_eq_true.mp small_not_coprime_wheel_walk k hmem)
  rcases hdec with h1 | hnc
  · omega
  · exact hnc hcop

private theorem dvd_even_impossible {d p : ℕ} (hcop : d.Coprime wheel) (hp : p ∣ d) : ¬ 2 ∣ p := by
  intro h2
  have hd2 : 2 ∣ d := h2.trans hp
  have hw2 : 2 ∣ wheel := by decide
  have hg : 2 ∣ Nat.gcd d wheel := Nat.dvd_gcd hd2 hw2
  rw [hcop] at hg
  omega

private theorem smallDivFrom_spec (d bound : ℕ) (hcop : d.Coprime wheel)
    (p : ℕ) (hp : 37 ≤ p) (hodd : p % 2 = 1) (hprev : ∀ k, 37 ≤ k → k < p → ¬ k ∣ d) :
    (smallDivFrom d p bound = 0 → ∀ k, 37 ≤ k → k ≤ bound → ¬ k ∣ d) ∧
    (smallDivFrom d p bound ≠ 0 →
      smallDivFrom d p bound ∣ d ∧ 37 ≤ smallDivFrom d p bound ∧
      smallDivFrom d p bound ≤ bound ∧ ∀ k, 37 ≤ k → k < smallDivFrom d p bound → ¬ k ∣ d) := by
  unfold smallDivFrom
  split_ifs with hlt hdvd
  · refine ⟨fun _ k hk1 hk2 => hprev k hk1 (by omega), fun h => absurd rfl h⟩
  · refine ⟨fun h => by exfalso; omega, fun _ => ?_⟩
    exact ⟨Nat.dvd_of_mod_eq_zero hdvd, hp, Nat.le_of_not_lt hlt, hprev⟩
  · have hp1 : 37 ≤ p + 2 := by omega
    have hodd1 : (p + 2) % 2 = 1 := by omega
    have hprev1 : ∀ k, 37 ≤ k → k < p + 2 → ¬ k ∣ d := by
      intro k hk1 hk2 hkd
      by_cases hkp : k < p
      · exact hprev k hk1 hkp hkd
      · have hke : k = p ∨ k = p + 1 := by omega
        rcases hke with rfl | rfl
        · exact hdvd (Nat.mod_eq_zero_of_dvd hkd)
        · exact dvd_even_impossible hcop hkd ⟨(p + 1) / 2, by omega⟩
    exact smallDivFrom_spec d bound hcop (p + 2) hp1 hodd1 hprev1
termination_by bound + 2 - p

private theorem prime_of_no_small_div {n : ℕ} (hn1 : 1 < n) (hcop : n.Coprime wheel)
    (hno : ∀ k, 37 ≤ k → k ≤ Nat.sqrt n → ¬ k ∣ n) : Nat.Prime n := by
  by_contra hnp
  have hm_prime : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hm_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hm_cop : (Nat.minFac n).Coprime wheel := hcop.coprime_dvd_left hm_dvd
  have hm37 : 37 ≤ Nat.minFac n := ge_37_of_coprime_wheel hm_prime.one_lt hm_cop
  have hm_sq : Nat.minFac n ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact hno (Nat.minFac n) hm37 hm_sq hm_dvd

theorem moebWheel27200_eq (d : ℕ) (hd : d ≤ 27200) : moebWheel27200 d = moeb d := by
  unfold moebWheel27200 moeb
  by_cases hd0 : d = 0
  · subst hd0
    have hnc : ¬ Nat.Coprime 0 wheel := by decide
    simp [hnc]
  by_cases hcop : d.Coprime wheel
  · rw [if_neg (by push_neg; exact ⟨hd0, hcop⟩), if_pos hcop]
    by_cases hd1 : d = 1
    · subst hd1; simp
    · rw [if_neg hd1]
      have hd1_lt : 1 < d := by omega
      have hspec := smallDivFrom_spec d (Nat.sqrt d) hcop 37 (by decide) (by decide) (fun k hk1 hk2 => by omega)
      dsimp only
      by_cases hp0 : smallDivFrom d 37 (Nat.sqrt d) = 0
      · rw [if_pos hp0]
        have hprime : Nat.Prime d := prime_of_no_small_div hd1_lt hcop (hspec.1 hp0)
        simpa using (ArithmeticFunction.moebius_apply_prime hprime).symm
      · rw [if_neg hp0]
        obtain ⟨hp_dvd, hp37, hp_sq, hp_min⟩ := hspec.2 hp0
        set p0 := smallDivFrom d 37 (Nat.sqrt d)
        have hp0_cop : p0.Coprime wheel := hcop.coprime_dvd_left hp_dvd
        have hp0_prime : Nat.Prime p0 := by
          apply prime_of_no_small_div (by omega) hp0_cop
          intro k hk1 hk2 hkd
          have hk_lt : k < p0 := by
            have hsq : Nat.sqrt p0 < p0 := Nat.sqrt_lt_self (by omega)
            omega
          exact hp_min k hk1 hk_lt (hkd.trans hp_dvd)
        by_cases hsq_dvd : d % (p0 * p0) = 0
        · rw [if_pos hsq_dvd]
          have hnsq : ¬ Squarefree d := by
            intro hsf
            have hunit := hsf p0 (Nat.dvd_of_mod_eq_zero hsq_dvd)
            have hp1 : p0 = 1 := isUnit_iff_eq_one.mp hunit
            exact hp0_prime.ne_one hp1
          exact (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq).symm
        · rw [if_neg hsq_dvd]
          set q := d / p0
          have hpq : p0 * q = d := Nat.mul_div_cancel' hp_dvd
          have hq_gt1 : 1 < q := by
            have : p0 * p0 ≤ d := by rw [← Nat.le_sqrt]; exact hp_sq
            nlinarith
          have hq_dvd : q ∣ d := ⟨p0, by rw [← hpq, mul_comm]⟩
          have hq_cop_w : q.Coprime wheel := hcop.coprime_dvd_left hq_dvd
          have hq_lt : q < 37 * 37 := by nlinarith
          have hq_prime : Nat.Prime q := by
            apply prime_of_no_small_div hq_gt1 hq_cop_w
            intro k hk1 hk2 _
            have hksq : k * k ≤ q := by rw [← Nat.le_sqrt]; exact hk2
            nlinarith
          have hcop_pq : p0.Coprime q := by
            rw [Nat.Prime.coprime_iff_not_dvd hp0_prime]
            intro hpd
            exact hsq_dvd (Nat.mod_eq_zero_of_dvd (by rcases hpd with ⟨t, ht⟩; exact ⟨t, by rw [← hpq, ht]; ring⟩))
          have hmul : (μ d : ℤ) = (μ p0 : ℤ) * (μ q : ℤ) := by
            rw [← hpq]
            exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pq
          rw [hmul, ArithmeticFunction.moebius_apply_prime hp0_prime, ArithmeticFunction.moebius_apply_prime hq_prime]
          ring
  · have hcond : (d = 0 ∨ ¬ d.Coprime wheel) := Or.inr hcop
    rw [if_pos hcond, if_neg hcop]

def regC0 : List (ℕ × ℤ × ℕ) := [
  (1, 1, 0), (37, -1, 15145287), (41, -1, 15575850), (43, -1, 15775616), (47, -1, 16148689), (53, -1, 16652611), (59, -1, 17102431), (61, -1, 17242254),
  (67, -1, 17635759), (71, -1, 17878975), (73, -1, 17995491), (79, -1, 18326792), (83, -1, 18533960), (89, -1, 18826705), (97, -1, 19187728), (101, -1, 19357218),
  (103, -1, 19439462), (107, -1, 19599264), (109, -1, 19676939), (113, -1, 19828101), (127, -1, 20317993), (131, -1, 20448059), (137, -1, 20635895), (139, -1, 20696683),
  (149, -1, 20988072), (151, -1, 21043996), (157, -1, 21207432), (163, -1, 21364736), (167, -1, 21466421), (173, -1, 21614471), (179, -1, 21757473), (181, -1, 21804076),
  (191, -1, 22029631), (193, -1, 22073322), (197, -1, 22159362), (199, -1, 22201729), (211, -1, 22447319), (223, -1, 22679322), (227, -1, 22753889), (229, -1, 22790681),
  (233, -1, 22863312), (239, -1, 22969952), (241, -1, 23004905), (251, -1, 23175429), (257, -1, 23274512), (263, -1, 23371307), (269, -1, 23465920), (271, -1, 23496989),
  (277, -1, 23588839), (281, -1, 23648973), (283, -1, 23678720), (293, -1, 23824370), (307, -1, 24020140), (311, -1, 24074436), (313, -1, 24101323), (317, -1, 24154584),
  (331, -1, 24335848), (337, -1, 24411197), (347, -1, 24533846), (349, -1, 24557951), (353, -1, 24605750), (359, -1, 24676442), (367, -1, 24768882), (373, -1, 24836900),
  (379, -1, 24903831), (383, -1, 24947866), (389, -1, 25013064), (397, -1, 25098447), (401, -1, 25140496), (409, -1, 25223349), (419, -1, 25324666), (421, -1, 25344639),
  (431, -1, 25443101), (433, -1, 25462519), (439, -1, 25520240), (443, -1, 25558284), (449, -1, 25614710), (457, -1, 25688784), (461, -1, 25725335), (463, -1, 25743493),
  (467, -1, 25779573), (479, -1, 25885988), (487, -1, 25955460), (491, -1, 25989770), (499, -1, 26057558), (503, -1, 26091046), (509, -1, 26140781), (521, -1, 26238517),
  (523, -1, 26254587), (541, -1, 26396513), (547, -1, 26442774), (557, -1, 26518760), (563, -1, 26563700), (569, -1, 26608163), (571, -1, 26622879), (577, -1, 26666723),
  (587, -1, 26738792), (593, -1, 26781446), (599, -1, 26823671), (601, -1, 26837652), (607, -1, 26879317), (613, -1, 26920573), (617, -1, 26947853), (619, -1, 26961427),
  (631, -1, 27041960), (641, -1, 27107910), (643, -1, 27120976), (647, -1, 27146987), (653, -1, 27185704), (659, -1, 27224067), (661, -1, 27236777), (673, -1, 27312239),
  (677, -1, 27337094), (683, -1, 27374103), (691, -1, 27422946), (701, -1, 27483210), (709, -1, 27530805), (719, -1, 27589550), (727, -1, 27635960), (733, -1, 27670434),
  (739, -1, 27704627), (743, -1, 27727268), (751, -1, 27772188), (757, -1, 27805564), (761, -1, 27827669), (769, -1, 27871531), (773, -1, 27893292), (787, -1, 27968576),
  (797, -1, 28021535), (809, -1, 28084216), (811, -1, 28094572), (821, -1, 28145973), (823, -1, 28156179), (827, -1, 28176515), (829, -1, 28186646), (839, -1, 28236938),
  (853, -1, 28306349), (857, -1, 28325971), (859, -1, 28335748), (863, -1, 28355234), (877, -1, 28422730), (881, -1, 28441817), (883, -1, 28451328), (887, -1, 28470285),
  (907, -1, 28563807), (911, -1, 28582264), (919, -1, 28618936), (929, -1, 28664329), (937, -1, 28700293), (941, -1, 28718160), (947, -1, 28744819), (953, -1, 28771310),
  (967, -1, 28832478), (971, -1, 28849792), (977, -1, 28875629), (983, -1, 28901309), (991, -1, 28935305), (997, -1, 28960623), (1009, -1, 29010805), (1013, -1, 29027400)
]

def regC1 : List (ℕ × ℤ × ℕ) := [
  (1019, -1, 29052169), (1021, -1, 29060393), (1031, -1, 29101274), (1033, -1, 29109402), (1039, -1, 29133694), (1049, -1, 29173869), (1051, -1, 29181859), (1061, -1, 29221578),
  (1063, -1, 29229477), (1069, -1, 29253084), (1087, -1, 29323121), (1091, -1, 29338527), (1093, -1, 29346209), (1097, -1, 29361530), (1103, -1, 29384408), (1109, -1, 29407162),
  (1117, -1, 29437310), (1123, -1, 29459780), (1129, -1, 29482130), (1151, -1, 29563075), (1153, -1, 29570357), (1163, -1, 29606577), (1171, -1, 29635330), (1181, -1, 29670996),
  (1187, -1, 29692251), (1193, -1, 29713399), (1201, -1, 29741431), (1213, -1, 29783131), (1217, -1, 29796939), (1223, -1, 29817567), (1229, -1, 29838094), (1231, -1, 29844914),
  (1237, -1, 29865308), (1249, -1, 29905800), (1259, -1, 29939248), (1277, -1, 29998789), (1279, -1, 30005353), (1283, -1, 30018450), (1289, -1, 30038019), (1291, -1, 30044522),
  (1297, -1, 30063970), (1301, -1, 30076886), (1303, -1, 30083329), (1307, -1, 30096185), (1319, -1, 30134518), (1321, -1, 30140873), (1327, -1, 30159881), (1361, -1, 30265992),
  (1367, -1, 30284442), (1373, -1, 30302812), (1381, -1, 30327179), (1399, -1, 30381495), (1409, -1, 30411369), (1423, -1, 30452838), (1427, -1, 30464612), (1429, -1, 30470486),
  (1433, -1, 30482210), (1439, -1, 30499735), (1447, -1, 30522989), (1451, -1, 30534567), (1453, -1, 30540345), (1459, -1, 30557629), (1471, -1, 30591985), (1481, -1, 30620402),
  (1483, -1, 30626062), (1487, -1, 30637360), (1489, -1, 30642997), (1493, -1, 30654250), (1499, -1, 30671072), (1511, -1, 30704515), (1517, 1, 30721137), (1523, -1, 30737694),
  (1531, -1, 30759668), (1543, -1, 30792415), (1549, -1, 30808693), (1553, -1, 30819510), (1559, -1, 30835683), (1567, -1, 30857151), (1571, -1, 30867844), (1579, -1, 30889149),
  (1583, -1, 30899760), (1591, 1, 30920904), (1597, -1, 30936691), (1601, -1, 30947184), (1607, -1, 30962873), (1609, -1, 30968090), (1613, -1, 30978504), (1619, -1, 30994077),
  (1621, -1, 30999255), (1627, -1, 31014752), (1637, -1, 31040452), (1657, -1, 31091385), (1663, -1, 31106545), (1667, -1, 31116622), (1669, -1, 31121651), (1693, -1, 31181535),
  (1697, -1, 31191433), (1699, -1, 31196373), (1709, -1, 31220988), (1721, -1, 31250336), (1723, -1, 31255207), (1733, -1, 31279480), (1739, 1, 31293976), (1741, -1, 31298797),
  (1747, -1, 31313227), (1753, -1, 31327608), (1759, -1, 31341939), (1763, 1, 31351466), (1777, -1, 31384642), (1783, -1, 31398780), (1787, -1, 31408179), (1789, -1, 31412871),
  (1801, -1, 31440911), (1811, -1, 31464135), (1823, -1, 31491835), (1831, -1, 31510201), (1847, -1, 31546694), (1861, -1, 31578366), (1867, -1, 31591867), (1871, -1, 31600844),
  (1873, -1, 31605325), (1877, -1, 31614272), (1879, -1, 31618739), (1889, -1, 31641002), (1901, -1, 31667562), (1907, -1, 31680780), (1913, -1, 31693956), (1927, 1, 31724539),
  (1931, -1, 31733237), (1933, -1, 31737578), (1949, -1, 31772153), (1951, -1, 31776455), (1961, 1, 31797898), (1973, -1, 31823486), (1979, -1, 31836222), (1987, -1, 31853143),
  (1993, -1, 31865789), (1997, -1, 31874199), (1999, -1, 31878397), (2003, -1, 31886782), (2011, -1, 31903501), (2017, -1, 31915996), (2021, 1, 31924306), (2027, -1, 31936739),
  (2029, -1, 31940876), (2039, -1, 31961497), (2053, -1, 31990197), (2063, -1, 32010577), (2069, -1, 32022758), (2081, -1, 32047015), (2083, -1, 32051044), (2087, -1, 32059090),
  (2089, -1, 32063108), (2099, -1, 32083138), (2111, -1, 32107049), (2113, -1, 32111021), (2129, -1, 32142661), (2131, -1, 32146599), (2137, -1, 32158392), (2141, -1, 32166236)
]

def regC2 : List (ℕ × ℤ × ℕ) := [
  (2143, -1, 32170152), (2153, -1, 32189678), (2161, -1, 32205234), (2173, 1, 32228461), (2179, -1, 32240026), (2183, 1, 32247719), (2203, -1, 32285971), (2207, -1, 32293579),
  (2213, -1, 32304967), (2221, -1, 32320102), (2237, -1, 32350209), (2239, -1, 32353957), (2243, -1, 32361444), (2251, -1, 32376377), (2257, 1, 32387542), (2267, -1, 32406084),
  (2269, -1, 32409783), (2273, -1, 32417170), (2279, 1, 32428227), (2281, -1, 32431907), (2287, -1, 32442925), (2293, -1, 32453914), (2297, -1, 32461225), (2309, -1, 32483080),
  (2311, -1, 32486711), (2333, -1, 32526451), (2339, -1, 32537224), (2341, -1, 32540809), (2347, -1, 32551545), (2351, -1, 32558687), (2357, -1, 32569378), (2371, -1, 32594217),
  (2377, -1, 32604818), (2381, -1, 32611870), (2383, -1, 32615392), (2389, -1, 32625939), (2393, -1, 32632956), (2399, -1, 32643459), (2411, -1, 32664387), (2417, -1, 32674812),
  (2419, 1, 32678281), (2423, -1, 32685211), (2437, -1, 32709376), (2441, -1, 32716255), (2447, -1, 32726552), (2459, -1, 32747070), (2467, -1, 32760694), (2473, -1, 32770882),
  (2477, -1, 32777661), (2479, 1, 32781046), (2491, 1, 32801300), (2501, 1, 32818104), (2503, -1, 32821457), (2521, -1, 32851512), (2531, -1, 32868117), (2537, 1, 32878048),
  (2539, -1, 32881353), (2543, -1, 32887956), (2549, -1, 32897840), (2551, -1, 32901130), (2557, -1, 32910983), (2579, -1, 32946916), (2591, -1, 32966387), (2593, -1, 32969623),
  (2609, -1, 32995424), (2617, -1, 33008266), (2621, -1, 33014672), (2623, 1, 33017871), (2627, 1, 33024262), (2633, -1, 33033831), (2647, -1, 33056074), (2657, -1, 33071889),
  (2659, -1, 33075045), (2663, -1, 33081350), (2671, -1, 33093931), (2677, -1, 33103343), (2683, -1, 33112733), (2687, -1, 33118981), (2689, -1, 33122102), (2693, -1, 33128337),
  (2699, -1, 33137671), (2701, 1, 33140778), (2707, -1, 33150085), (2711, -1, 33156278), (2713, -1, 33159371), (2719, -1, 33168637), (2729, -1, 33184035), (2731, -1, 33187107),
  (2741, -1, 33202438), (2747, 1, 33211609), (2749, -1, 33214661), (2753, -1, 33220760), (2767, -1, 33242035), (2773, 1, 33251121), (2777, -1, 33257166), (2789, -1, 33275252),
  (2791, -1, 33278259), (2797, -1, 33287266), (2801, -1, 33293260), (2803, -1, 33296253), (2819, -1, 33320127), (2833, -1, 33340906), (2837, -1, 33346824), (2843, -1, 33355685),
  (2851, -1, 33367471), (2857, -1, 33376289), (2861, -1, 33382157), (2867, 1, 33390944), (2879, -1, 33408463), (2881, 1, 33411375), (2887, -1, 33420101), (2897, -1, 33434604),
  (2903, -1, 33443282), (2909, -1, 33451942), (2911, 1, 33454825), (2917, -1, 33463461), (2923, 1, 33472080), (2927, -1, 33477815), (2939, -1, 33494976), (2953, -1, 33514908),
  (2957, -1, 33520586), (2963, -1, 33529088), (2969, -1, 33537572), (2971, -1, 33540397), (2993, 1, 33571341), (2999, -1, 33579741), (3001, -1, 33582537), (3011, -1, 33596490),
  (3019, -1, 33607619), (3023, -1, 33613173), (3037, -1, 33632552), (3041, -1, 33638073), (3049, -1, 33649093), (3053, 1, 33654591), (3061, -1, 33665568), (3067, -1, 33673781),
  (3071, 1, 33679248), (3079, -1, 33690160), (3083, -1, 33695605), (3089, -1, 33703760), (3109, -1, 33730829), (3119, -1, 33744298), (3121, -1, 33746987), (3127, 1, 33755042),
  (3137, -1, 33768434), (3139, 1, 33771107), (3149, 1, 33784448), (3163, -1, 33803054), (3167, -1, 33808355), (3169, -1, 33811003), (3181, -1, 33826855), (3187, -1, 33834759),
  (3191, -1, 33840020), (3203, -1, 33855764), (3209, -1, 33863613), (3217, -1, 33874056), (3221, -1, 33879268), (3229, -1, 33889673), (3233, 1, 33894865), (3239, 1, 33902642)
]

def regC3 : List (ℕ × ℤ × ℕ) := [
  (3251, -1, 33918153), (3253, -1, 33920732), (3257, -1, 33925887), (3259, -1, 33928461), (3271, -1, 33943877), (3293, 1, 33971992), (3299, -1, 33979628), (3301, -1, 33982170),
  (3307, -1, 33989786), (3313, -1, 33997389), (3319, -1, 34004979), (3323, -1, 34010031), (3329, -1, 34017597), (3331, -1, 34020116), (3337, 1, 34027664), (3343, -1, 34035199),
  (3347, -1, 34040215), (3359, -1, 34055225), (3361, -1, 34057722), (3371, -1, 34070183), (3373, -1, 34072671), (3389, -1, 34092519), (3391, -1, 34094994), (3397, 1, 34102409),
  (3403, 1, 34109811), (3407, -1, 34114738), (3413, -1, 34122118), (3431, 1, 34144180), (3433, -1, 34146624), (3449, -1, 34166127), (3457, -1, 34175845), (3461, -1, 34180695),
  (3463, -1, 34183118), (3467, -1, 34187960), (3469, -1, 34190379), (3491, -1, 34216895), (3499, -1, 34226495), (3511, -1, 34240855), (3517, -1, 34248017), (3527, -1, 34259926),
  (3529, -1, 34262303), (3533, -1, 34267055), (3539, -1, 34274172), (3541, -1, 34276542), (3547, -1, 34283643), (3551, 1, 34288370), (3557, -1, 34295451), (3559, -1, 34297808),
  (3569, 1, 34309577), (3571, -1, 34311927), (3581, -1, 34323656), (3583, -1, 34325998), (3589, 1, 34333016), (3593, -1, 34337688), (3599, 1, 34344686), (3607, -1, 34353999),
  (3613, -1, 34360970), (3617, -1, 34365611), (3623, -1, 34372563), (3631, -1, 34381814), (3637, -1, 34388739), (3643, -1, 34395653), (3649, 1, 34402555), (3659, -1, 34414034),
  (3671, -1, 34427767), (3673, -1, 34430051), (3677, -1, 34434617), (3691, -1, 34450556), (3697, -1, 34457369), (3701, -1, 34461904), (3709, -1, 34470961), (3713, 1, 34475482),
  (3719, -1, 34482254), (3727, -1, 34491267), (3733, -1, 34498013), (3737, 1, 34502505), (3739, -1, 34504750), (3761, -1, 34529356), (3763, 1, 34531586), (3767, -1, 34536042),
  (3769, -1, 34538268), (3779, -1, 34549382), (3793, -1, 34564892), (3797, -1, 34569313), (3803, -1, 34575935), (3811, 1, 34584749), (3821, -1, 34595741), (3823, -1, 34597935),
  (3827, 1, 34602322), (3833, -1, 34608892), (3847, -1, 34624184), (3851, -1, 34628543), (3853, -1, 34630721), (3863, -1, 34641592), (3869, 1, 34648102), (3877, -1, 34656766),
  (3881, -1, 34661091), (3889, -1, 34669728), (3901, 1, 34682650), (3907, -1, 34689096), (3911, -1, 34693388), (3917, -1, 34699818), (3919, -1, 34701959), (3923, -1, 34706237),
  (3929, -1, 34712648), (3931, -1, 34714782), (3943, -1, 34727566), (3947, -1, 34731819), (3953, 1, 34738190), (3959, 1, 34744552), (3967, -1, 34753019), (3977, 1, 34763578),
  (3989, -1, 34776215), (4001, -1, 34788814), (4003, -1, 34790910), (4007, -1, 34795099), (4013, -1, 34801374), (4019, -1, 34807641), (4021, -1, 34809728), (4027, -1, 34815982),
  (4033, 1, 34822226), (4049, -1, 34838833), (4051, -1, 34840904), (4057, -1, 34847112), (4073, -1, 34863621), (4079, -1, 34869795), (4087, 1, 34878013), (4091, -1, 34882116),
  (4093, -1, 34884166), (4099, -1, 34890310), (4111, -1, 34902571), (4127, -1, 34918864), (4129, -1, 34920896), (4133, -1, 34924957), (4139, -1, 34931042), (4141, 1, 34933068),
  (4153, -1, 34945205), (4157, -1, 34949243), (4159, -1, 34951260), (4171, 1, 34963345), (4177, -1, 34969374), (4181, 1, 34973389), (4183, 1, 34975394), (4187, 1, 34979403),
  (4189, 1, 34981406), (4201, -1, 34993404), (4211, -1, 35003377), (4217, -1, 35009349), (4219, -1, 35011337), (4223, 1, 35015312), (4229, -1, 35021267), (4231, -1, 35023250),
  (4241, -1, 35033152), (4243, -1, 35035129), (4253, -1, 35045003), (4259, -1, 35050916), (4261, -1, 35052885), (4271, -1, 35062717), (4273, -1, 35064681), (4283, -1, 35074485)
]

def regC4 : List (ℕ × ℤ × ℕ) := [
  (4289, -1, 35080357), (4297, -1, 35088173), (4307, 1, 35097922), (4327, -1, 35117354), (4331, 1, 35121229), (4337, -1, 35127036), (4339, -1, 35128970), (4343, 1, 35132835),
  (4349, -1, 35138625), (4357, -1, 35146334), (4363, -1, 35152106), (4373, -1, 35161708), (4387, 1, 35175114), (4391, -1, 35178937), (4397, -1, 35184664), (4399, 1, 35186572),
  (4409, -1, 35196095), (4421, -1, 35207496), (4423, -1, 35209393), (4429, 1, 35215079), (4441, -1, 35226427), (4447, -1, 35232090), (4451, -1, 35235861), (4453, 1, 35237745),
  (4457, -1, 35241511), (4463, -1, 35247154), (4469, 1, 35252789), (4481, -1, 35264036), (4483, -1, 35265908), (4493, -1, 35275253), (4507, -1, 35288302), (4513, -1, 35293882),
  (4517, -1, 35297598), (4519, -1, 35299455), (4523, -1, 35303166), (4547, -1, 35325363), (4549, -1, 35327207), (4559, 1, 35336418), (4561, -1, 35338257), (4567, -1, 35343771),
  (4583, -1, 35358440), (4591, -1, 35365755), (4597, -1, 35371233), (4601, 1, 35374881), (4603, -1, 35376704), (4621, -1, 35393073), (4633, 1, 35403951), (4637, -1, 35407571),
  (4639, -1, 35409380), (4643, -1, 35412995), (4649, -1, 35418411), (4651, -1, 35420215), (4657, -1, 35425623), (4661, 1, 35429224), (4663, -1, 35431023), (4673, -1, 35440008),
  (4679, -1, 35445390), (4687, 1, 35452555), (4691, -1, 35456133), (4699, 1, 35463280), (4703, -1, 35466849), (4717, 1, 35479316), (4721, -1, 35482871), (4723, -1, 35484648),
  (4729, -1, 35489973), (4733, -1, 35493519), (4747, 1, 35505907), (4751, -1, 35509440), (4757, 1, 35514734), (4759, -1, 35516497), (4783, -1, 35537596), (4787, -1, 35541102),
  (4789, -1, 35542854), (4793, -1, 35546356), (4799, -1, 35551603), (4801, -1, 35553351), (4813, -1, 35563821), (4817, -1, 35567306), (4819, 1, 35569047), (4831, -1, 35579478),
  (4841, 1, 35588151), (4847, 1, 35593347), (4859, 1, 35603718), (4861, -1, 35605444), (4871, -1, 35614063), (4877, -1, 35619227), (4889, -1, 35629534), (4891, 1, 35631250),
  (4897, 1, 35636392), (4903, -1, 35641528), (4909, -1, 35646657), (4919, -1, 35655193), (4931, -1, 35665412), (4933, -1, 35667113), (4937, -1, 35670513), (4943, -1, 35675607),
  (4951, -1, 35682390), (4957, -1, 35687470), (4967, -1, 35695923), (4969, -1, 35697611), (4973, -1, 35700986), (4987, -1, 35712778), (4993, -1, 35717821), (4999, -1, 35722858),
  (5003, -1, 35726213), (5009, -1, 35731240), (5011, -1, 35732914), (5021, -1, 35741276), (5023, -1, 35742947), (5029, 1, 35747954), (5039, -1, 35756286), (5051, -1, 35766262),
  (5059, -1, 35772900), (5063, 1, 35776215), (5069, 1, 35781183), (5077, -1, 35787797), (5081, -1, 35791100), (5087, -1, 35796050), (5099, -1, 35805933), (5101, -1, 35807578),
  (5107, -1, 35812508), (5113, -1, 35817433), (5119, -1, 35822352), (5123, 1, 35825628), (5141, 1, 35840339), (5143, 1, 35841971), (5147, -1, 35845232), (5153, -1, 35850118),
  (5167, -1, 35861498), (5171, -1, 35864744), (5179, -1, 35871228), (5183, 1, 35874466), (5189, -1, 35879319), (5197, -1, 35885780), (5207, 1, 35893843), (5209, -1, 35895454),
  (5227, -1, 35909922), (5231, -1, 35913131), (5233, -1, 35914734), (5237, -1, 35917939), (5251, 1, 35929137), (5261, -1, 35937117), (5273, -1, 35946673), (5279, -1, 35951443),
  (5281, -1, 35953031), (5293, 1, 35962551), (5297, -1, 35965720), (5303, -1, 35970468), (5309, -1, 35975211), (5311, 1, 35976791), (5323, -1, 35986257), (5333, -1, 35994129),
  (5347, -1, 36005125), (5351, -1, 36008262), (5353, 1, 36009829), (5371, 1, 36023909), (5381, -1, 36031711), (5387, -1, 36036385), (5393, -1, 36041054), (5399, -1, 36045718)
]

def regC5 : List (ℕ × ℤ × ℕ) := [
  (5407, -1, 36051929), (5413, -1, 36056580), (5417, -1, 36059679), (5419, -1, 36061227), (5429, 1, 36068960), (5431, -1, 36070505), (5437, -1, 36075136), (5441, -1, 36078220),
  (5443, -1, 36079762), (5449, -1, 36084383), (5459, 1, 36092073), (5461, 1, 36093609), (5471, -1, 36101283), (5477, -1, 36105880), (5479, -1, 36107412), (5483, -1, 36110473),
  (5501, -1, 36124219), (5503, -1, 36125744), (5507, -1, 36128792), (5513, 1, 36133359), (5519, -1, 36137921), (5521, -1, 36139441), (5527, -1, 36143997), (5531, -1, 36147031),
  (5557, -1, 36166701), (5561, 1, 36169719), (5563, -1, 36171228), (5569, -1, 36175749), (5573, -1, 36178760), (5581, -1, 36184777), (5587, 1, 36189284), (5591, -1, 36192286),
  (5609, 1, 36205767), (5617, 1, 36211745), (5623, -1, 36216223), (5633, 1, 36223676), (5639, -1, 36228141), (5641, -1, 36229628), (5647, -1, 36234087), (5651, -1, 36237057),
  (5653, -1, 36238541), (5657, -1, 36241508), (5659, -1, 36242991), (5669, -1, 36250396), (5671, 1, 36251875), (5683, -1, 36260741), (5689, -1, 36265167), (5693, -1, 36268115),
  (5699, 1, 36272533), (5701, -1, 36274005), (5711, -1, 36281356), (5717, -1, 36285760), (5723, 1, 36290160), (5737, -1, 36300408), (5741, -1, 36303331), (5743, -1, 36304792),
  (5749, -1, 36309172), (5767, 1, 36322283), (5777, 1, 36329550), (5779, -1, 36331002), (5783, -1, 36333904), (5791, -1, 36339702), (5801, -1, 36346939), (5807, -1, 36351275),
  (5809, 1, 36352719), (5813, -1, 36355606), (5821, -1, 36361374), (5827, -1, 36365695), (5839, -1, 36374324), (5843, -1, 36377197), (5849, -1, 36381501), (5851, -1, 36382935),
  (5857, -1, 36387234), (5861, -1, 36390098), (5867, -1, 36394389), (5869, -1, 36395819), (5879, -1, 36402959), (5881, -1, 36404386), (5891, 1, 36411512), (5893, 1, 36412936),
  (5897, -1, 36415782), (5903, -1, 36420047), (5917, 1, 36429983), (5923, -1, 36434234), (5927, -1, 36437065), (5939, -1, 36445549), (5953, -1, 36455424), (5959, 1, 36459650),
  (5963, 1, 36462464), (5969, 1, 36466682), (5977, 1, 36472300), (5981, -1, 36475106), (5987, -1, 36479311), (5989, 1, 36480712), (6007, -1, 36493300), (6011, -1, 36496092),
  (6029, -1, 36508633), (6031, 1, 36510024), (6037, -1, 36514194), (6043, -1, 36518361), (6047, -1, 36521136), (6053, -1, 36525296), (6059, 1, 36529452), (6067, -1, 36534986),
  (6073, -1, 36539132), (6077, 1, 36541893), (6079, -1, 36543274), (6089, -1, 36550168), (6091, -1, 36551545), (6101, -1, 36558425), (6109, 1, 36563922), (6113, -1, 36566667),
  (6121, -1, 36572153), (6131, -1, 36578999), (6133, -1, 36580367), (6143, -1, 36587201), (6151, -1, 36592659), (6157, 1, 36596749), (6161, 1, 36599473), (6163, -1, 36600834),
  (6173, -1, 36607634), (6179, 1, 36611709), (6191, 1, 36619847), (6197, -1, 36623909), (6199, -1, 36625263), (6203, -1, 36627969), (6211, -1, 36633374), (6217, -1, 36637424),
  (6221, -1, 36640122), (6229, -1, 36645512), (6247, -1, 36657615), (6257, -1, 36664324), (6263, -1, 36668344), (6269, -1, 36672360), (6271, -1, 36673698), (6277, -1, 36677709),
  (6283, 1, 36681717), (6287, -1, 36684386), (6299, -1, 36692384), (6301, -1, 36693715), (6311, -1, 36700367), (6313, 1, 36701696), (6317, -1, 36704353), (6319, 1, 36705680),
  (6323, -1, 36708334), (6329, -1, 36712313), (6337, -1, 36717611), (6343, -1, 36721580), (6353, -1, 36728188), (6359, -1, 36732147), (6361, -1, 36733466), (6367, -1, 36737420),
  (6373, -1, 36741371), (6379, -1, 36745318), (6389, -1, 36751888), (6397, -1, 36757137), (6401, 1, 36759758), (6407, 1, 36763688), (6421, -1, 36772843), (6427, -1, 36776761)
]

def regC6 : List (ℕ × ℤ × ℕ) := [
  (6431, 1, 36779370), (6437, 1, 36783282), (6439, 1, 36784585), (6449, -1, 36791094), (6451, -1, 36792394), (6469, -1, 36804081), (6473, -1, 36806674), (6481, -1, 36811854),
  (6491, -1, 36818321), (6493, 1, 36819613), (6497, 1, 36822196), (6499, 1, 36823487), (6521, -1, 36837661), (6527, 1, 36841519), (6529, -1, 36842804), (6533, 1, 36845373),
  (6547, -1, 36854351), (6551, -1, 36856913), (6553, -1, 36858193), (6557, 1, 36860753), (6563, -1, 36864589), (6569, -1, 36868422), (6571, -1, 36869699), (6577, -1, 36873527),
  (6581, -1, 36876077), (6599, -1, 36887533), (6607, -1, 36892615), (6619, -1, 36900226), (6623, 1, 36902760), (6637, -1, 36911617), (6649, 1, 36919193), (6653, -1, 36921716),
  (6659, -1, 36925497), (6661, -1, 36926756), (6667, 1, 36930533), (6673, -1, 36934306), (6679, -1, 36938075), (6683, 1, 36940587), (6689, -1, 36944350), (6691, -1, 36945604),
  (6697, 1, 36949364), (6701, -1, 36951868), (6703, -1, 36953120), (6709, -1, 36956873), (6719, -1, 36963120), (6731, 1, 36970604), (6733, -1, 36971850), (6737, -1, 36974341),
  (6751, 1, 36983048), (6761, -1, 36989256), (6763, -1, 36990497), (6767, 1, 36992977), (6779, -1, 37000408), (6781, -1, 37001645), (6791, -1, 37007826), (6793, -1, 37009061),
  (6803, -1, 37015231), (6823, -1, 37027544), (6827, -1, 37030002), (6829, -1, 37031231), (6833, -1, 37033687), (6841, -1, 37038595), (6847, 1, 37042272), (6857, -1, 37048393),
  (6863, -1, 37052061), (6869, -1, 37055727), (6871, -1, 37056948), (6883, -1, 37064267), (6887, 1, 37066703), (6893, 1, 37070356), (6899, -1, 37074005), (6901, 1, 37075221),
  (6907, -1, 37078866), (6911, -1, 37081294), (6917, -1, 37084934), (6943, 1, 37100670), (6947, -1, 37103086), (6949, -1, 37104293), (6959, -1, 37110325), (6961, -1, 37111530),
  (6967, -1, 37115144), (6971, -1, 37117551), (6977, -1, 37121160), (6983, -1, 37124765), (6991, -1, 37129568), (6997, -1, 37133166), (7001, -1, 37135563), (7003, 1, 37136761),
  (7009, 1, 37140353), (7013, -1, 37142746), (7019, -1, 37146333), (7027, -1, 37151111), (7031, 1, 37153498), (7039, -1, 37158267), (7043, -1, 37160650), (7057, -1, 37168979),
  (7067, 1, 37174918), (7069, -1, 37176105), (7079, -1, 37182034), (7081, 1, 37183219), (7093, 1, 37190321), (7097, 1, 37192686), (7103, -1, 37196230), (7109, -1, 37199772),
  (7121, -1, 37206846), (7127, -1, 37210378), (7129, -1, 37211555), (7141, 1, 37218609), (7151, -1, 37224479), (7159, -1, 37229169), (7169, 1, 37235023), (7171, 1, 37236193),
  (7177, -1, 37239701), (7181, 1, 37242038), (7187, -1, 37245541), (7193, -1, 37249041), (7207, -1, 37257197), (7211, -1, 37259524), (7213, -1, 37260687), (7219, -1, 37264175),
  (7229, -1, 37269981), (7237, -1, 37274620), (7243, -1, 37278096), (7247, -1, 37280412), (7253, -1, 37283883), (7261, 1, 37288506), (7283, -1, 37301195), (7289, 1, 37304649),
  (7297, -1, 37309250), (7303, 1, 37312698), (7307, -1, 37314994), (7309, -1, 37316142), (7313, 1, 37318437), (7321, -1, 37323023), (7331, -1, 37328748), (7333, -1, 37329892),
  (7339, 1, 37333323), (7349, -1, 37339034), (7351, -1, 37340175), (7363, 1, 37347017), (7367, 1, 37349295), (7369, -1, 37350433), (7373, 1, 37352709), (7379, 1, 37356121),
  (7387, 1, 37360666), (7393, -1, 37364071), (7411, -1, 37374271), (7417, -1, 37377665), (7421, 1, 37379927), (7433, -1, 37386703), (7439, 1, 37390088), (7451, -1, 37396848),
  (7457, -1, 37400224), (7459, -1, 37401349), (7477, -1, 37411459), (7481, -1, 37413702), (7487, -1, 37417064), (7489, -1, 37418185), (7493, 1, 37420424), (7499, -1, 37423782)
]

def regC7 : List (ℕ × ℤ × ℕ) := [
  (7507, -1, 37428254), (7517, -1, 37433837), (7519, 1, 37434953), (7523, -1, 37437184), (7529, -1, 37440528), (7537, -1, 37444982), (7541, -1, 37447207), (7547, -1, 37450543),
  (7549, -1, 37451655), (7559, -1, 37457207), (7561, -1, 37458317), (7571, 1, 37463860), (7573, -1, 37464968), (7577, -1, 37467183), (7583, -1, 37470503), (7589, -1, 37473820),
  (7591, -1, 37474926), (7597, 1, 37478239), (7603, -1, 37481551), (7607, -1, 37483757), (7621, -1, 37491469), (7639, -1, 37501364), (7643, -1, 37503559), (7649, -1, 37506851),
  (7661, 1, 37513426), (7663, 1, 37514521), (7669, -1, 37517803), (7673, -1, 37519991), (7681, -1, 37524361), (7687, -1, 37527636), (7691, -1, 37529818), (7697, 1, 37533089),
  (7699, -1, 37534179), (7703, -1, 37536358), (7717, -1, 37543974), (7723, -1, 37547233), (7727, -1, 37549405), (7729, 1, 37550491), (7739, 1, 37555914), (7741, -1, 37556998),
  (7747, 1, 37560247), (7753, -1, 37563495), (7757, -1, 37565658), (7759, -1, 37566739), (7783, 1, 37579693), (7789, -1, 37582925), (7793, -1, 37585079), (7807, 1, 37592607),
  (7811, 1, 37594755), (7817, -1, 37597976), (7823, -1, 37601194), (7829, -1, 37604410), (7831, 1, 37605481), (7841, -1, 37610834), (7849, 1, 37615111), (7853, -1, 37617248),
  (7867, -1, 37624719), (7873, -1, 37627916), (7877, -1, 37630047), (7879, -1, 37631112), (7883, -1, 37633240), (7897, 1, 37640683), (7901, -1, 37642807), (7907, -1, 37645991),
  (7913, 1, 37649172), (7919, -1, 37652351), (7927, -1, 37656586), (7933, -1, 37659760), (7937, -1, 37661874), (7949, -1, 37668211), (7951, -1, 37669266), (7957, 1, 37672430),
  (7963, -1, 37675591), (7979, 1, 37684011), (7991, 1, 37690314), (7993, -1, 37691363), (8003, 1, 37696608), (8009, -1, 37699751), (8011, -1, 37700798), (8017, -1, 37703939),
  (8023, 1, 37707076), (8039, -1, 37715433), (8051, 1, 37721689), (8053, -1, 37722731), (8059, -1, 37725855), (8069, -1, 37731056), (8077, 1, 37735212), (8081, -1, 37737289),
  (8083, 1, 37738327), (8087, -1, 37740402), (8089, -1, 37741439), (8093, -1, 37743513), (8101, -1, 37747657), (8111, -1, 37752831), (8117, -1, 37755933), (8123, -1, 37759032),
  (8131, 1, 37763161), (8137, 1, 37766254), (8147, -1, 37771406), (8159, 1, 37777579), (8161, -1, 37778607), (8167, -1, 37781690), (8171, -1, 37783744), (8179, -1, 37787848),
  (8191, -1, 37793997), (8201, 1, 37799115), (8209, -1, 37803204), (8213, 1, 37805248), (8219, -1, 37808311), (8221, -1, 37809331), (8231, -1, 37814430), (8233, -1, 37815449),
  (8237, -1, 37817486), (8243, -1, 37820540), (8249, 1, 37823592), (8251, 1, 37824609), (8263, -1, 37830705), (8269, -1, 37833749), (8273, -1, 37835778), (8287, -1, 37842870),
  (8291, -1, 37844894), (8293, -1, 37845905), (8297, -1, 37847928), (8299, 1, 37848939), (8311, -1, 37854999), (8317, -1, 37858026), (8321, 1, 37860043), (8329, -1, 37864073),
  (8353, -1, 37876142), (8357, 1, 37878150), (8363, -1, 37881160), (8369, -1, 37884168), (8377, -1, 37888176), (8383, 1, 37891179), (8387, -1, 37893180), (8389, -1, 37894180),
  (8399, 1, 37899177), (8413, 1, 37906162), (8419, -1, 37909152), (8423, -1, 37911145), (8429, -1, 37914131), (8431, -1, 37915126), (8443, -1, 37921092), (8447, -1, 37923079),
  (8453, 1, 37926057), (8461, -1, 37930024), (8467, -1, 37932998), (8471, 1, 37934979), (8473, 1, 37935969), (8479, 1, 37938938), (8501, -1, 37949807), (8507, 1, 37952766),
  (8509, 1, 37953752), (8513, -1, 37955723), (8521, -1, 37959663), (8527, -1, 37962615), (8537, -1, 37967531), (8539, -1, 37968514), (8543, -1, 37970478), (8549, 1, 37973423)
]

def regC8 : List (ℕ × ℤ × ℕ) := [
  (8557, 1, 37977346), (8563, -1, 37980286), (8573, -1, 37985181), (8581, -1, 37989093), (8597, -1, 37996907), (8599, -1, 37997882), (8609, -1, 38002757), (8611, 1, 38003731),
  (8621, 1, 38008599), (8623, -1, 38009572), (8627, -1, 38011517), (8629, -1, 38012490), (8633, 1, 38014434), (8639, 1, 38017348), (8641, -1, 38018319), (8647, -1, 38021230),
  (8651, 1, 38023170), (8663, -1, 38028984), (8669, -1, 38031888), (8677, -1, 38035756), (8681, -1, 38037690), (8689, -1, 38041553), (8693, -1, 38043483), (8699, -1, 38046377),
  (8707, -1, 38050233), (8713, -1, 38053122), (8719, -1, 38056010), (8731, -1, 38061778), (8737, -1, 38064660), (8741, -1, 38066579), (8747, -1, 38069457), (8753, -1, 38072334),
  (8761, -1, 38076165), (8777, 1, 38083818), (8779, -1, 38084774), (8783, -1, 38086684), (8791, 1, 38090503), (8803, -1, 38096225), (8807, -1, 38098130), (8819, -1, 38103841),
  (8821, -1, 38104792), (8831, -1, 38109544), (8837, -1, 38112393), (8839, -1, 38113342), (8843, 1, 38115240), (8849, -1, 38118085), (8851, 1, 38119033), (8861, -1, 38123769),
  (8863, -1, 38124715), (8867, -1, 38126608), (8881, 1, 38133225), (8887, -1, 38136058), (8893, -1, 38138889), (8909, 1, 38146428), (8917, 1, 38150193), (8923, -1, 38153014),
  (8927, 1, 38154894), (8929, -1, 38155833), (8933, -1, 38157712), (8941, -1, 38161466), (8951, -1, 38166155), (8963, -1, 38171774), (8969, -1, 38174581), (8971, -1, 38175516),
  (8977, 1, 38178320), (8989, 1, 38183923), (8999, -1, 38188587), (9001, -1, 38189519), (9007, -1, 38192314), (9011, -1, 38194176), (9013, -1, 38195107), (9017, 1, 38196968),
  (9029, -1, 38202546), (9041, -1, 38208117), (9043, -1, 38209045), (9047, 1, 38210900), (9049, -1, 38211827), (9059, -1, 38216459), (9067, -1, 38220162), (9071, 1, 38222011),
  (9073, 1, 38222936), (9089, 1, 38230326), (9091, -1, 38231249), (9103, -1, 38236782), (9109, -1, 38239545), (9127, -1, 38247826), (9133, -1, 38250582), (9137, -1, 38252418),
  (9143, 1, 38255172), (9151, -1, 38258840), (9157, -1, 38261589), (9161, -1, 38263421), (9167, 1, 38266167), (9169, 1, 38267082), (9173, -1, 38268912), (9179, 1, 38271654),
  (9181, -1, 38272568), (9187, -1, 38275308), (9199, -1, 38280783), (9203, -1, 38282607), (9209, -1, 38285340), (9211, 1, 38286251), (9221, -1, 38290802), (9227, -1, 38293530),
  (9239, -1, 38298982), (9241, -1, 38299890), (9257, -1, 38307145), (9259, 1, 38308052), (9263, 1, 38309863), (9271, 1, 38313484), (9277, -1, 38316198), (9281, -1, 38318006),
  (9283, -1, 38318909), (9287, 1, 38320716), (9293, -1, 38323425), (9301, 1, 38327034), (9307, 1, 38329739), (9311, -1, 38331541), (9313, 1, 38332442), (9319, -1, 38335144),
  (9323, -1, 38336944), (9337, -1, 38343237), (9341, -1, 38345034), (9343, -1, 38345932), (9349, -1, 38348624), (9353, 1, 38350419), (9371, -1, 38358483), (9377, -1, 38361167),
  (9379, 1, 38362062), (9389, 1, 38366532), (9391, -1, 38367425), (9397, -1, 38370104), (9403, -1, 38372781), (9413, -1, 38377239), (9419, -1, 38379912), (9421, -1, 38380803),
  (9431, -1, 38385252), (9433, -1, 38386142), (9437, -1, 38387920), (9439, -1, 38388809), (9461, -1, 38398573), (9463, -1, 38399460), (9467, -1, 38401232), (9473, -1, 38403890),
  (9479, -1, 38406545), (9487, 1, 38410084), (9491, -1, 38411852), (9497, -1, 38414503), (9509, 1, 38419799), (9511, -1, 38420681), (9521, -1, 38425089), (9523, 1, 38425970),
  (9533, -1, 38430372), (9539, -1, 38433011), (9547, -1, 38436527), (9551, -1, 38438284), (9553, 1, 38439162), (9563, 1, 38443550), (9577, 1, 38449686), (9587, -1, 38454063)
]

def regC9 : List (ℕ × ℤ × ℕ) := [
  (9589, 1, 38454938), (9593, 1, 38456688), (9601, -1, 38460184), (9613, -1, 38465423), (9617, 1, 38467168), (9619, -1, 38468040), (9623, -1, 38469784), (9629, -1, 38472398),
  (9631, -1, 38473269), (9643, -1, 38478492), (9649, -1, 38481101), (9661, -1, 38486314), (9677, -1, 38493255), (9679, -1, 38494121), (9689, -1, 38498453), (9697, -1, 38501914),
  (9701, 1, 38503644), (9719, -1, 38511419), (9721, -1, 38512282), (9727, 1, 38514870), (9731, 1, 38516595), (9733, -1, 38517457), (9739, -1, 38520042), (9743, -1, 38521764),
  (9749, -1, 38524346), (9761, 1, 38529506), (9767, -1, 38532083), (9769, -1, 38532942), (9781, -1, 38538091), (9787, -1, 38540663), (9791, -1, 38542377), (9797, 1, 38544947),
  (9799, 1, 38545803), (9803, -1, 38547514), (9811, -1, 38550936), (9817, -1, 38553500), (9829, -1, 38558624), (9833, -1, 38560331), (9839, -1, 38562889), (9847, 1, 38566298),
  (9851, -1, 38568002), (9853, 1, 38568853), (9857, -1, 38570555), (9859, -1, 38571406), (9869, 1, 38575659), (9871, -1, 38576508), (9881, 1, 38580755), (9883, -1, 38581604),
  (9887, -1, 38583302), (9901, -1, 38589236), (9907, -1, 38591777), (9917, 1, 38596009), (9923, -1, 38598546), (9929, -1, 38601081), (9931, -1, 38601926), (9941, -1, 38606147),
  (9943, 1, 38606991), (9949, -1, 38609521), (9953, 1, 38611207), (9967, -1, 38617103), (9973, -1, 38619627), (9983, 1, 38623831), (9991, 1, 38627190), (10001, 1, 38631386),
  (10007, -1, 38633902), (10009, -1, 38634740), (10019, 1, 38638929), (10027, 1, 38642276), (10033, 1, 38644785), (10037, -1, 38646457), (10039, -1, 38647293), (10057, 1, 38654807),
  (10061, -1, 38656474), (10067, -1, 38658975), (10069, -1, 38659808), (10079, -1, 38663972), (10091, -1, 38668963), (10093, -1, 38669794), (10099, -1, 38672286), (10103, -1, 38673947),
  (10111, -1, 38677267), (10117, 1, 38679755), (10123, 1, 38682242), (10133, -1, 38686383), (10139, -1, 38688866), (10141, -1, 38689694), (10147, 1, 38692174), (10151, -1, 38693828),
  (10159, -1, 38697132), (10163, -1, 38698783), (10169, -1, 38701258), (10177, -1, 38704557), (10181, -1, 38706205), (10187, 1, 38708676), (10193, -1, 38711146), (10207, 1, 38716903),
  (10211, -1, 38718546), (10223, -1, 38723472), (10229, 1, 38725933), (10243, -1, 38731670), (10247, -1, 38733308), (10249, 1, 38734126), (10253, -1, 38735763), (10259, -1, 38738216),
  (10267, -1, 38741486), (10271, -1, 38743120), (10273, -1, 38743936), (10277, 1, 38745569), (10289, -1, 38750464), (10291, 1, 38751279), (10301, -1, 38755353), (10303, -1, 38756167),
  (10313, -1, 38760236), (10321, -1, 38763488), (10331, -1, 38767550), (10333, -1, 38768362), (10337, -1, 38769985), (10343, -1, 38772419), (10349, 1, 38774852), (10357, -1, 38778093),
  (10363, 1, 38780522), (10369, -1, 38782950), (10379, 1, 38786993), (10391, -1, 38791839), (10397, 1, 38794260), (10399, -1, 38795067), (10403, 1, 38796680), (10427, -1, 38806346),
  (10429, -1, 38807150), (10433, -1, 38808758), (10441, 1, 38811973), (10453, -1, 38816791), (10457, -1, 38818396), (10459, -1, 38819198), (10463, -1, 38820802), (10471, 1, 38824007),
  (10477, -1, 38826410), (10481, 1, 38828011), (10487, -1, 38830412), (10499, -1, 38835208), (10501, -1, 38836007), (10513, -1, 38840797), (10519, 1, 38843191), (10529, -1, 38847176),
  (10531, -1, 38847973), (10537, 1, 38850362), (10541, 1, 38851954), (10547, 1, 38854340), (10553, 1, 38856726), (10559, -1, 38859110), (10561, 1, 38859904), (10567, -1, 38862286),
  (10573, 1, 38864667), (10579, 1, 38867047), (10589, -1, 38871010), (10597, -1, 38874177), (10601, -1, 38875760), (10607, -1, 38878133), (10613, -1, 38880505), (10627, -1, 38886034)
]

def regC10 : List (ℕ × ℤ × ℕ) := [
  (10631, -1, 38887613), (10639, -1, 38890768), (10651, -1, 38895496), (10657, -1, 38897858), (10663, -1, 38900219), (10667, -1, 38901792), (10669, 1, 38902579), (10679, 1, 38906508),
  (10687, -1, 38909649), (10691, -1, 38911218), (10709, -1, 38918274), (10711, -1, 38919058), (10721, 1, 38922972), (10723, -1, 38923754), (10729, -1, 38926100), (10733, -1, 38927664),
  (10739, -1, 38930008), (10753, -1, 38935472), (10763, 1, 38939371), (10771, -1, 38942487), (10781, -1, 38946380), (10783, 1, 38947158), (10789, -1, 38949491), (10793, 1, 38951046),
  (10799, -1, 38953377), (10807, 1, 38956483), (10823, 1, 38962688), (10831, -1, 38965787), (10837, -1, 38968110), (10841, 1, 38969658), (10847, -1, 38971978), (10853, -1, 38974298),
  (10859, -1, 38976616), (10861, -1, 38977388), (10867, -1, 38979705), (10873, 1, 38982020), (10877, 1, 38983563), (10883, -1, 38985876), (10889, -1, 38988187), (10891, -1, 38988958),
  (10903, -1, 38993577), (10909, -1, 38995884), (10919, 1, 38999727), (10921, 1, 39000495), (10937, -1, 39006636), (10939, -1, 39007403), (10949, -1, 39011235), (10951, 1, 39012001),
  (10957, -1, 39014299), (10961, 1, 39015830), (10973, -1, 39020419), (10979, -1, 39022712), (10981, 1, 39023476), (10987, -1, 39025767), (10993, -1, 39028057), (11003, -1, 39031871),
  (11009, 1, 39034157), (11021, 1, 39038727), (11023, 1, 39039488), (11027, -1, 39041009), (11029, 1, 39041770), (11041, 1, 39046331), (11047, -1, 39048610), (11051, 1, 39050128),
  (11057, -1, 39052405), (11059, -1, 39053163), (11069, -1, 39056954), (11071, -1, 39057712), (11083, -1, 39062256), (11087, -1, 39063769), (11093, -1, 39066039), (11111, 1, 39072839),
  (11113, -1, 39073594), (11117, -1, 39075103), (11119, -1, 39075858), (11131, -1, 39080382), (11147, 1, 39086407), (11149, -1, 39087159), (11159, -1, 39090920), (11161, -1, 39091671),
  (11171, -1, 39095428), (11173, -1, 39096178), (11177, -1, 39097680), (11183, 1, 39099931), (11189, 1, 39102180), (11197, -1, 39105178), (11213, -1, 39111167), (11227, 1, 39116401),
  (11233, 1, 39118642), (11239, -1, 39120882), (11243, -1, 39122374), (11251, -1, 39125358), (11257, -1, 39127594), (11261, -1, 39129084), (11269, 1, 39132063), (11273, -1, 39133551),
  (11279, -1, 39135783), (11287, -1, 39138757), (11299, -1, 39143214), (11303, 1, 39144698), (11309, 1, 39146924), (11311, -1, 39147666), (11317, -1, 39149890), (11321, -1, 39151372),
  (11327, 1, 39153595), (11329, -1, 39154335), (11351, -1, 39162472), (11353, -1, 39163211), (11357, 1, 39164689), (11359, 1, 39165427), (11369, -1, 39169118), (11371, 1, 39169856),
  (11383, -1, 39174280), (11387, 1, 39175754), (11393, -1, 39177963), (11399, -1, 39180171), (11411, -1, 39184585), (11413, 1, 39185320), (11423, -1, 39188993), (11437, -1, 39194130),
  (11443, -1, 39196330), (11447, -1, 39197796), (11461, 1, 39202923), (11467, -1, 39205118), (11471, -1, 39206581), (11483, -1, 39210966), (11489, -1, 39213157), (11491, -1, 39213887),
  (11497, -1, 39216077), (11503, -1, 39218265), (11507, 1, 39219723), (11519, -1, 39224095), (11521, 1, 39224823), (11527, -1, 39227007), (11537, 1, 39230644), (11549, -1, 39235004),
  (11551, -1, 39235731), (11567, 1, 39241537), (11573, 1, 39243712), (11579, -1, 39245886), (11581, 1, 39246610), (11587, -1, 39248782), (11591, 1, 39250230), (11593, -1, 39250954),
  (11597, -1, 39252401), (11603, 1, 39254570), (11617, -1, 39259628), (11621, -1, 39261072), (11623, 1, 39261794), (11633, -1, 39265401), (11639, 1, 39267563), (11651, 1, 39271886),
  (11653, 1, 39272606), (11657, -1, 39274045), (11659, 1, 39274765), (11663, 1, 39276203), (11677, -1, 39281235), (11681, -1, 39282672), (11689, -1, 39285543), (11699, -1, 39289130)
]

def regC11 : List (ℕ × ℤ × ℕ) := [
  (11701, -1, 39289847), (11717, -1, 39295578), (11719, -1, 39296294), (11729, 1, 39299872), (11731, -1, 39300587), (11741, 1, 39304161), (11743, -1, 39304875), (11771, 1, 39314864),
  (11773, 1, 39315577), (11777, -1, 39317002), (11779, -1, 39317714), (11783, -1, 39319138), (11789, -1, 39321273), (11797, 1, 39324118), (11801, -1, 39325540), (11807, -1, 39327672),
  (11813, -1, 39329803), (11819, 1, 39331933), (11821, -1, 39332643), (11827, -1, 39334771), (11831, -1, 39336189), (11833, -1, 39336898), (11839, -1, 39339025), (11857, 1, 39345397),
  (11863, -1, 39347519), (11867, -1, 39348933), (11887, -1, 39355995), (11897, -1, 39359522), (11899, 1, 39360228), (11903, -1, 39361637), (11909, -1, 39363751), (11911, 1, 39364455),
  (11923, -1, 39368679), (11927, -1, 39370086), (11929, 1, 39370789), (11933, -1, 39372195), (11939, -1, 39374304), (11941, -1, 39375006), (11953, -1, 39379219), (11959, -1, 39381324),
  (11969, -1, 39384830), (11971, -1, 39385530), (11981, -1, 39389033), (11987, -1, 39391133), (11993, 1, 39393232), (12007, -1, 39398125), (12011, -1, 39399522), (12013, 1, 39400220),
  (12017, 1, 39401617), (12031, 1, 39406500), (12037, -1, 39408592), (12041, -1, 39409985), (12043, -1, 39410682), (12049, -1, 39412771), (12071, -1, 39420422), (12073, -1, 39421117),
  (12079, 1, 39423201), (12083, 1, 39424590), (12091, 1, 39427366), (12097, -1, 39429447), (12101, -1, 39430833), (12107, -1, 39432912), (12109, -1, 39433605), (12113, -1, 39434991),
  (12119, -1, 39437068), (12127, 1, 39439835), (12137, 1, 39443293), (12139, 1, 39443984), (12143, -1, 39445366), (12149, -1, 39447438), (12157, -1, 39450199), (12161, -1, 39451578),
  (12163, -1, 39452268), (12169, 1, 39454337), (12191, 1, 39461913), (12193, 1, 39462601), (12197, -1, 39463976), (12203, -1, 39466039), (12211, -1, 39468788), (12227, -1, 39474280),
  (12239, -1, 39478395), (12241, -1, 39479080), (12247, 1, 39481135), (12251, -1, 39482505), (12253, -1, 39483190), (12263, -1, 39486611), (12269, -1, 39488663), (12277, -1, 39491397),
  (12281, -1, 39492763), (12283, 1, 39493446), (12289, -1, 39495495), (12301, -1, 39499588), (12317, 1, 39505040), (12319, 1, 39505721), (12323, -1, 39507083), (12329, -1, 39509125),
  (12343, -1, 39513885), (12347, -1, 39515244), (12349, 1, 39515923), (12361, 1, 39519997), (12367, 1, 39522032), (12371, 1, 39523389), (12373, -1, 39524067), (12377, -1, 39525423),
  (12379, -1, 39526100), (12391, -1, 39530164), (12401, -1, 39533548), (12403, 1, 39534224), (12409, -1, 39536253), (12413, -1, 39537604), (12421, -1, 39540307), (12433, -1, 39544357),
  (12437, -1, 39545706), (12449, 1, 39549751), (12451, -1, 39550425), (12457, -1, 39552446), (12469, 1, 39556484), (12473, -1, 39557829), (12479, -1, 39559846), (12487, -1, 39562535),
  (12491, -1, 39563878), (12497, -1, 39565892), (12503, -1, 39567905), (12511, -1, 39570588), (12517, -1, 39572599), (12527, -1, 39575949), (12533, 1, 39577957), (12539, -1, 39579965),
  (12541, -1, 39580634), (12547, -1, 39582640), (12553, -1, 39584645), (12569, -1, 39589988), (12577, -1, 39592657), (12583, -1, 39594657), (12587, 1, 39595990), (12589, -1, 39596656),
  (12599, 1, 39599987), (12601, -1, 39600653), (12611, -1, 39603980), (12613, -1, 39604645), (12619, -1, 39606640), (12629, 1, 39609962), (12637, -1, 39612618), (12641, -1, 39613946),
  (12643, 1, 39614609), (12647, -1, 39615936), (12653, -1, 39617925), (12659, -1, 39619914), (12667, 1, 39622564), (12671, -1, 39623888), (12689, -1, 39629842), (12697, -1, 39632486),
  (12703, -1, 39634467), (12707, 1, 39635788), (12709, 1, 39636448), (12713, -1, 39637768), (12721, -1, 39640406), (12737, 1, 39645678), (12739, -1, 39646337), (12743, -1, 39647654)
]

def regC12 : List (ℕ × ℤ × ℕ) := [
  (12751, 1, 39650286), (12757, -1, 39652259), (12763, -1, 39654231), (12773, 1, 39657516), (12781, -1, 39660143), (12791, -1, 39663423), (12797, 1, 39665390), (12799, -1, 39666045),
  (12809, -1, 39669321), (12821, -1, 39673249), (12823, -1, 39673903), (12827, 1, 39675211), (12829, -1, 39675865), (12833, 1, 39677173), (12839, 1, 39679133), (12841, -1, 39679787),
  (12851, 1, 39683052), (12853, -1, 39683704), (12871, 1, 39689574), (12877, 1, 39691529), (12889, -1, 39695436), (12893, -1, 39696737), (12899, -1, 39698689), (12907, -1, 39701289),
  (12911, -1, 39702589), (12913, 1, 39703239), (12917, -1, 39704538), (12919, -1, 39705187), (12923, -1, 39706485), (12931, 1, 39709081), (12941, -1, 39712323), (12953, -1, 39716211),
  (12959, -1, 39718153), (12967, -1, 39720742), (12973, -1, 39722682), (12979, -1, 39724622), (12983, -1, 39725914), (12997, 1, 39730434), (13001, -1, 39731725), (13003, -1, 39732370),
  (13007, -1, 39733660), (13009, -1, 39734305), (13019, 1, 39737528), (13031, 1, 39741392), (13033, -1, 39742036), (13037, -1, 39743323), (13043, -1, 39745253), (13049, -1, 39747182),
  (13061, 1, 39751037), (13063, -1, 39751680), (13067, 1, 39752964), (13081, 1, 39757455), (13093, -1, 39761301), (13099, -1, 39763223), (13103, -1, 39764503), (13109, -1, 39766423),
  (13121, -1, 39770261), (13127, -1, 39772179), (13147, -1, 39778564), (13151, -1, 39779840), (13157, 1, 39781753), (13159, -1, 39782391), (13163, -1, 39783666), (13171, -1, 39786214),
  (13177, -1, 39788124), (13183, -1, 39790034), (13187, -1, 39791306), (13193, 1, 39793214), (13199, 1, 39795121), (13201, 1, 39795757), (13207, 1, 39797663), (13213, 1, 39799568),
  (13217, -1, 39800837), (13219, -1, 39801472), (13229, -1, 39804644), (13231, 1, 39805278), (13241, -1, 39808446), (13249, -1, 39810980), (13259, -1, 39814144), (13261, 1, 39814777),
  (13267, -1, 39816674), (13283, 1, 39821730), (13289, 1, 39823624), (13291, -1, 39824255), (13297, -1, 39826148), (13301, 1, 39827409), (13303, 1, 39828040), (13309, -1, 39829931),
  (13313, -1, 39831192), (13327, -1, 39835600), (13331, -1, 39836859), (13333, 1, 39837488), (13337, -1, 39838746), (13339, -1, 39839375), (13367, -1, 39848170), (13373, 1, 39850053),
  (13381, -1, 39852561), (13393, 1, 39856321), (13397, -1, 39857573), (13399, -1, 39858199), (13411, -1, 39861954), (13417, -1, 39863830), (13421, -1, 39865080), (13439, 1, 39870702),
  (13441, -1, 39871326), (13451, -1, 39874445), (13457, -1, 39876316), (13459, 1, 39876939), (13463, -1, 39878186), (13469, -1, 39880054), (13477, -1, 39882545), (13483, 1, 39884412),
  (13487, -1, 39885656), (13493, 1, 39887521), (13499, -1, 39889386), (13511, 1, 39893113), (13513, -1, 39893734), (13523, -1, 39896837), (13529, 1, 39898697), (13537, -1, 39901177),
  (13553, -1, 39906131), (13561, 1, 39908606), (13567, -1, 39910462), (13571, 1, 39911698), (13577, -1, 39913552), (13579, 1, 39914170), (13589, 1, 39917257), (13591, -1, 39917875),
  (13597, -1, 39919726), (13603, 1, 39921576), (13613, -1, 39924659), (13619, -1, 39926507), (13621, 1, 39927123), (13627, -1, 39928970), (13631, 1, 39930201), (13633, -1, 39930816),
  (13649, -1, 39935736), (13667, 1, 39941264), (13669, -1, 39941877), (13679, -1, 39944945), (13681, -1, 39945558), (13687, -1, 39947397), (13691, -1, 39948623), (13693, -1, 39949235),
  (13697, -1, 39950460), (13703, 1, 39952297), (13709, -1, 39954133), (13711, -1, 39954745), (13721, -1, 39957803), (13723, -1, 39958415), (13729, -1, 39960248), (13747, 1, 39965744),
  (13751, -1, 39966964), (13757, -1, 39968793), (13759, -1, 39969403), (13763, -1, 39970622), (13771, 1, 39973060), (13781, -1, 39976104), (13789, -1, 39978538), (13799, -1, 39981579)
]

def regC13 : List (ℕ × ℤ × ℕ) := [
  (13801, 1, 39982187), (13807, -1, 39984010), (13817, 1, 39987047), (13829, -1, 39990688), (13831, -1, 39991294), (13837, 1, 39993114), (13841, -1, 39994326), (13843, 1, 39994932),
  (13847, 1, 39996144), (13859, -1, 39999777), (13861, 1, 40000382), (13873, -1, 40004012), (13877, -1, 40005221), (13879, -1, 40005825), (13883, -1, 40007034), (13901, -1, 40012469),
  (13903, -1, 40013072), (13907, -1, 40014279), (13913, -1, 40016088), (13921, -1, 40018499), (13931, -1, 40021511), (13933, -1, 40022113), (13939, 1, 40023919), (13943, 1, 40025122),
  (13963, -1, 40031134), (13967, -1, 40032336), (13969, 1, 40032936), (13973, 1, 40034137), (13987, 1, 40038337), (13997, -1, 40041335), (13999, -1, 40041934), (14009, -1, 40044929),
  (14011, -1, 40045528), (14017, 1, 40047324), (14023, 1, 40049119), (14029, -1, 40050913), (14033, -1, 40052109), (14039, 1, 40053902), (14051, -1, 40057485), (14057, -1, 40059276),
  (14071, -1, 40063451), (14081, -1, 40066431), (14083, -1, 40067027), (14087, -1, 40068218), (14089, 1, 40068813), (14101, 1, 40072384), (14107, -1, 40074168), (14111, 1, 40075358),
  (14129, 1, 40080704), (14137, 1, 40083079), (14141, 1, 40084265), (14143, -1, 40084858), (14149, -1, 40086637), (14153, -1, 40087823), (14159, -1, 40089601), (14171, 1, 40093154),
  (14173, -1, 40093746), (14177, -1, 40094929), (14197, -1, 40100842), (14207, -1, 40103796), (14213, 1, 40105567), (14219, 1, 40107337), (14221, -1, 40107927), (14227, 1, 40109696),
  (14233, 1, 40111465), (14243, -1, 40114410), (14249, -1, 40116177), (14251, -1, 40116766), (14257, 1, 40118531), (14279, 1, 40124998), (14281, -1, 40125586), (14293, -1, 40129109),
  (14299, 1, 40130869), (14303, -1, 40132042), (14309, 1, 40133801), (14317, 1, 40136146), (14321, -1, 40137317), (14323, -1, 40137903), (14327, -1, 40139074), (14341, -1, 40143171),
  (14347, -1, 40144925), (14351, 1, 40146094), (14359, 1, 40148432), (14363, 1, 40149600), (14369, -1, 40151352), (14381, 1, 40154853), (14387, -1, 40156603), (14389, -1, 40157186),
  (14393, 1, 40158352), (14401, -1, 40160682), (14407, -1, 40162429), (14411, -1, 40163594), (14419, -1, 40165922), (14423, -1, 40167085), (14429, 1, 40168829), (14431, -1, 40169411),
  (14437, -1, 40171154), (14447, -1, 40174058), (14449, -1, 40174639), (14453, 1, 40175800), (14461, -1, 40178121), (14473, 1, 40181600), (14479, -1, 40183339), (14489, -1, 40186234),
  (14491, 1, 40186813), (14503, -1, 40190285), (14507, 1, 40191442), (14519, -1, 40194910), (14527, 1, 40197220), (14533, -1, 40198952), (14537, -1, 40200107), (14543, -1, 40201837),
  (14549, -1, 40203567), (14551, -1, 40204144), (14557, -1, 40205873), (14561, -1, 40207025), (14563, -1, 40207602), (14579, 1, 40212207), (14591, -1, 40215658), (14593, -1, 40216233),
  (14617, 1, 40223125), (14621, -1, 40224273), (14627, -1, 40225994), (14629, -1, 40226567), (14633, -1, 40227714), (14639, -1, 40229433), (14647, 1, 40231725), (14653, -1, 40233443),
  (14657, -1, 40234588), (14659, 1, 40235160), (14669, -1, 40238020), (14681, 1, 40241450), (14683, -1, 40242021), (14689, 1, 40243735), (14699, -1, 40246589), (14701, 1, 40247160),
  (14711, 1, 40250012), (14713, -1, 40250582), (14717, -1, 40251722), (14719, 1, 40252292), (14723, -1, 40253432), (14731, -1, 40255710), (14737, -1, 40257418), (14741, -1, 40258557),
  (14747, -1, 40260264), (14753, -1, 40261970), (14759, -1, 40263675), (14767, -1, 40265948), (14771, -1, 40267084), (14779, -1, 40269355), (14783, -1, 40270490), (14797, -1, 40274460),
  (14803, 1, 40276161), (14809, 1, 40277860), (14813, -1, 40278993), (14821, -1, 40281258), (14827, -1, 40282955), (14831, -1, 40284087), (14837, 1, 40285783), (14843, -1, 40287479)
]

def regC14 : List (ℕ × ℤ × ℕ) := [
  (14851, -1, 40289739), (14857, 1, 40291433), (14863, 1, 40293127), (14867, -1, 40294256), (14869, -1, 40294820), (14873, 1, 40295948), (14879, -1, 40297640), (14887, -1, 40299894),
  (14891, -1, 40301021), (14893, 1, 40301584), (14897, -1, 40302711), (14899, 1, 40303274), (14921, 1, 40309463), (14923, -1, 40310025), (14929, -1, 40311711), (14933, 1, 40312834),
  (14939, -1, 40314519), (14941, 1, 40315081), (14947, -1, 40316765), (14951, -1, 40317887), (14957, -1, 40319570), (14969, -1, 40322934), (14981, 1, 40326295), (14983, -1, 40326855),
  (14999, 1, 40331331), (15007, 1, 40333568), (15013, -1, 40335244), (15017, -1, 40336362), (15023, 1, 40338037), (15031, -1, 40340270), (15047, 1, 40344732), (15049, 1, 40345290),
  (15053, -1, 40346405), (15061, -1, 40348633), (15073, -1, 40351974), (15077, -1, 40353087), (15083, -1, 40354755), (15089, 1, 40356424), (15091, -1, 40356979), (15101, -1, 40359758),
  (15107, -1, 40361424), (15121, -1, 40365309), (15131, -1, 40368082), (15133, 1, 40368636), (15137, -1, 40369745), (15139, -1, 40370299), (15149, -1, 40373069), (15151, 1, 40373622),
  (15161, -1, 40376390), (15163, 1, 40376943), (15173, -1, 40379708), (15179, 1, 40381367), (15187, -1, 40383577), (15193, -1, 40385233), (15199, -1, 40386889), (15209, 1, 40389648),
  (15217, -1, 40391854), (15227, -1, 40394609), (15229, 1, 40395160), (15233, -1, 40396262), (15241, -1, 40398464), (15247, 1, 40400115), (15251, 1, 40401215), (15259, -1, 40403414),
  (15263, -1, 40404514), (15269, -1, 40406162), (15271, -1, 40406712), (15277, -1, 40408359), (15287, -1, 40411104), (15289, -1, 40411653), (15293, 1, 40412750), (15299, -1, 40414395),
  (15307, -1, 40416588), (15311, 1, 40417684), (15313, -1, 40418231), (15319, -1, 40419875), (15329, -1, 40422612), (15331, -1, 40423159), (15343, 1, 40426441), (15347, 1, 40427534),
  (15349, -1, 40428080), (15359, -1, 40430812), (15361, -1, 40431358), (15373, -1, 40434634), (15377, -1, 40435725), (15383, -1, 40437361), (15391, -1, 40439542), (15397, 1, 40441177),
  (15401, -1, 40442266), (15403, 1, 40442811), (15413, -1, 40445533), (15427, -1, 40449341), (15437, 1, 40452059), (15439, -1, 40452602), (15443, -1, 40453689), (15451, -1, 40455861),
  (15461, -1, 40458575), (15467, -1, 40460202), (15473, -1, 40461829), (15481, 1, 40463997), (15493, -1, 40467247), (15497, -1, 40468329), (15503, 1, 40469953), (15511, -1, 40472117),
  (15517, 1, 40473739), (15527, -1, 40476441), (15529, 1, 40476981), (15539, 1, 40479682), (15541, -1, 40480221), (15551, -1, 40482919), (15553, 1, 40483459), (15557, 1, 40484537),
  (15559, -1, 40485076), (15563, 1, 40486155), (15569, -1, 40487771), (15577, 1, 40489926), (15581, -1, 40491003), (15583, -1, 40491541), (15601, -1, 40496383), (15607, -1, 40497996),
  (15611, 1, 40499071), (15619, -1, 40501220), (15629, -1, 40503904), (15641, -1, 40507124), (15643, -1, 40507660), (15647, -1, 40508732), (15649, -1, 40509268), (15661, -1, 40512483),
  (15667, -1, 40514090), (15671, -1, 40515161), (15677, 1, 40516766), (15679, -1, 40517301), (15683, -1, 40518371), (15703, 1, 40523717), (15707, 1, 40524785), (15721, 1, 40528522),
  (15727, -1, 40530122), (15731, -1, 40531189), (15733, -1, 40531722), (15737, -1, 40532788), (15739, -1, 40533321), (15749, -1, 40535985), (15761, -1, 40539180), (15767, -1, 40540776),
  (15773, -1, 40542372), (15781, 1, 40544499), (15787, -1, 40546093), (15791, -1, 40547156), (15797, -1, 40548749), (15803, -1, 40550342), (15809, -1, 40551934), (15811, 1, 40552465),
  (15817, -1, 40554056), (15823, -1, 40555647), (15833, 1, 40558297), (15839, 1, 40559886), (15853, 1, 40563592), (15857, 1, 40564650), (15859, -1, 40565179), (15871, 1, 40568351)
]

def regC15 : List (ℕ × ℤ × ℕ) := [
  (15877, -1, 40569937), (15881, -1, 40570993), (15887, -1, 40572578), (15889, -1, 40573106), (15901, -1, 40576272), (15907, -1, 40577855), (15913, -1, 40579436), (15919, -1, 40581017),
  (15923, -1, 40582071), (15931, 1, 40584178), (15937, -1, 40585757), (15943, 1, 40587336), (15947, 1, 40588388), (15949, 1, 40588914), (15959, -1, 40591543), (15971, -1, 40594696),
  (15973, -1, 40595221), (15989, 1, 40599420), (15991, -1, 40599945), (16001, -1, 40602567), (16007, -1, 40604140), (16013, 1, 40605712), (16019, 1, 40607283), (16021, 1, 40607806),
  (16033, -1, 40610947), (16039, 1, 40612516), (16043, 1, 40613562), (16057, -1, 40617221), (16061, -1, 40618265), (16063, -1, 40618788), (16067, -1, 40619832), (16069, -1, 40620354),
  (16073, -1, 40621398), (16087, -1, 40625050), (16091, -1, 40626093), (16097, -1, 40627656), (16103, -1, 40629219), (16109, 1, 40630782), (16111, -1, 40631303), (16117, 1, 40632864),
  (16127, -1, 40635466), (16139, -1, 40638586), (16141, -1, 40639105), (16147, 1, 40640664), (16157, 1, 40643261), (16171, 1, 40646894), (16183, -1, 40650005), (16187, -1, 40651042),
  (16189, -1, 40651560), (16193, -1, 40652596), (16199, 1, 40654150), (16217, -1, 40658808), (16223, -1, 40660360), (16229, -1, 40661911), (16231, -1, 40662427), (16241, 1, 40665011),
  (16243, 1, 40665527), (16249, -1, 40667076), (16253, -1, 40668109), (16259, 1, 40669657), (16267, -1, 40671720), (16271, 1, 40672751), (16273, -1, 40673267), (16277, 1, 40674298),
  (16279, 1, 40674813), (16297, 1, 40679448), (16301, -1, 40680477), (16309, 1, 40682535), (16319, -1, 40685106), (16333, -1, 40688703), (16339, -1, 40690244), (16343, 1, 40691270),
  (16349, -1, 40692810), (16351, 1, 40693323), (16361, -1, 40695887), (16363, -1, 40696400), (16369, -1, 40697938), (16381, -1, 40701011), (16391, 1, 40703571), (16403, 1, 40706641),
  (16409, 1, 40708175), (16411, -1, 40708686), (16417, -1, 40710219), (16421, -1, 40711241), (16427, -1, 40712773), (16433, -1, 40714305), (16441, 1, 40716346), (16447, -1, 40717876),
  (16451, -1, 40718896), (16453, -1, 40719406), (16459, 1, 40720936), (16463, 1, 40721955), (16469, 1, 40723483), (16477, -1, 40725520), (16481, -1, 40726538), (16483, 1, 40727047),
  (16487, -1, 40728065), (16493, -1, 40729591), (16517, 1, 40735690), (16519, -1, 40736198), (16529, -1, 40738736), (16531, 1, 40739244), (16543, 1, 40742287), (16547, -1, 40743301),
  (16553, -1, 40744822), (16561, -1, 40746848), (16567, -1, 40748368), (16571, 1, 40749380), (16573, -1, 40749886), (16579, 1, 40751405), (16589, 1, 40753934), (16591, 1, 40754439),
  (16603, -1, 40757472), (16607, -1, 40758482), (16613, 1, 40759997), (16619, -1, 40761512), (16631, -1, 40764539), (16633, -1, 40765044), (16637, 1, 40766052), (16649, -1, 40769077),
  (16651, -1, 40769580), (16657, -1, 40771092), (16661, -1, 40772099), (16669, 1, 40774112), (16673, -1, 40775118), (16691, -1, 40779644), (16693, -1, 40780147), (16697, 1, 40781152),
  (16699, -1, 40781654), (16703, -1, 40782659), (16717, 1, 40786173), (16727, 1, 40788681), (16729, -1, 40789182), (16741, -1, 40792190), (16747, -1, 40793693), (16759, -1, 40796697),
  (16763, -1, 40797698), (16769, 1, 40799199), (16781, 1, 40802200), (16787, -1, 40803699), (16789, 1, 40804199), (16799, 1, 40806696), (16801, 1, 40807195), (16811, -1, 40809691),
  (16817, 1, 40811188), (16823, -1, 40812684), (16829, -1, 40814180), (16831, -1, 40814678), (16837, 1, 40816173), (16843, -1, 40817668), (16867, 1, 40823640), (16871, -1, 40824634),
  (16873, 1, 40825132), (16879, -1, 40826623), (16883, -1, 40827617), (16889, -1, 40829107), (16897, 1, 40831093), (16901, -1, 40832086), (16903, -1, 40832582), (16909, 1, 40834071)
]

def regC16 : List (ℕ × ℤ × ℕ) := [
  (16921, -1, 40837047), (16927, -1, 40838534), (16931, -1, 40839525), (16937, -1, 40841011), (16943, -1, 40842496), (16963, -1, 40847444), (16969, 1, 40848928), (16979, -1, 40851399),
  (16981, -1, 40851893), (16987, -1, 40853375), (16993, -1, 40854856), (16999, 1, 40856336), (17009, 1, 40858803), (17011, -1, 40859296), (17021, -1, 40861761), (17027, -1, 40863239),
  (17029, -1, 40863732), (17033, -1, 40864717), (17041, -1, 40866687), (17047, -1, 40868163), (17053, -1, 40869639), (17057, 1, 40870623), (17063, 1, 40872098), (17071, 1, 40874064),
  (17077, -1, 40875538), (17093, -1, 40879466), (17099, -1, 40880938), (17107, -1, 40882900), (17111, 1, 40883880), (17113, 1, 40884371), (17117, -1, 40885351), (17123, -1, 40886821),
  (17131, 1, 40888780), (17137, -1, 40890249), (17141, 1, 40891228), (17159, -1, 40895630), (17167, -1, 40897585), (17177, 1, 40900027), (17179, 1, 40900516), (17183, -1, 40901492),
  (17189, -1, 40902957), (17191, -1, 40903445), (17201, 1, 40905884), (17203, -1, 40906371), (17207, -1, 40907347), (17209, -1, 40907834), (17219, 1, 40910271), (17231, -1, 40913193),
  (17239, -1, 40915139), (17243, 1, 40916113), (17249, 1, 40917572), (17257, -1, 40919517), (17261, 1, 40920489), (17263, 1, 40920975), (17279, 1, 40924860), (17287, 1, 40926802),
  (17291, -1, 40927772), (17293, -1, 40928257), (17299, -1, 40929712), (17317, -1, 40934074), (17321, -1, 40935043), (17327, -1, 40936496), (17333, -1, 40937948), (17341, -1, 40939883),
  (17351, -1, 40942301), (17359, -1, 40944235), (17363, 1, 40945201), (17377, -1, 40948582), (17383, -1, 40950030), (17387, -1, 40950995), (17389, -1, 40951477), (17393, -1, 40952442),
  (17399, 1, 40953888), (17401, -1, 40954371), (17417, -1, 40958225), (17419, -1, 40958707), (17431, -1, 40961595), (17441, 1, 40964001), (17443, -1, 40964482), (17447, 1, 40965444),
  (17449, -1, 40965924), (17467, -1, 40970249), (17471, -1, 40971209), (17473, 1, 40971689), (17477, -1, 40972650), (17483, -1, 40974089), (17489, -1, 40975528), (17491, -1, 40976008),
  (17497, -1, 40977447), (17509, -1, 40980322), (17513, 1, 40981280), (17519, -1, 40982717), (17531, 1, 40985589), (17533, 1, 40986068), (17539, -1, 40987503), (17543, 1, 40988459),
  (17551, -1, 40990371), (17557, 1, 40991805), (17569, -1, 40994671), (17573, -1, 40995626), (17579, -1, 40997057), (17581, -1, 40997535), (17587, 1, 40998966), (17593, 1, 41000396),
  (17597, -1, 41001350), (17599, -1, 41001827), (17609, -1, 41004209), (17617, 1, 41006114), (17621, 1, 41007067), (17623, -1, 41007543), (17627, -1, 41008494), (17653, 1, 41014677),
  (17657, -1, 41015627), (17659, -1, 41016102), (17669, -1, 41018476), (17671, 1, 41018951), (17681, -1, 41021324), (17683, -1, 41021798), (17707, -1, 41027487), (17711, 1, 41028435),
  (17713, -1, 41028908), (17723, 1, 41031275), (17729, -1, 41032695), (17737, -1, 41034587), (17741, 1, 41035533), (17747, -1, 41036951), (17749, -1, 41037424), (17753, 1, 41038369),
  (17761, -1, 41040259), (17767, 1, 41041676), (17783, -1, 41045451), (17789, -1, 41046866), (17791, -1, 41047337), (17807, -1, 41051108), (17813, 1, 41052521), (17819, 1, 41053933),
  (17821, 1, 41054404), (17827, -1, 41055816), (17837, -1, 41058168), (17839, -1, 41058638), (17851, -1, 41061459), (17861, 1, 41063808), (17863, -1, 41064278), (17869, 1, 41065686),
  (17873, 1, 41066625), (17881, -1, 41068502), (17891, -1, 41070847), (17903, -1, 41073659), (17909, -1, 41075065), (17911, -1, 41075533), (17921, -1, 41077874), (17923, -1, 41078342),
  (17929, -1, 41079746), (17933, 1, 41080682), (17939, -1, 41082085), (17947, 1, 41083955), (17957, -1, 41086291), (17959, -1, 41086758), (17971, -1, 41089560), (17977, -1, 41090960)
]

def regC17 : List (ℕ × ℤ × ℕ) := [
  (17981, -1, 41091893), (17987, -1, 41093293), (17989, -1, 41093759), (17999, 1, 41096090), (18001, 1, 41096556), (18013, -1, 41099351), (18017, 1, 41100282), (18019, 1, 41100748),
  (18023, 1, 41101679), (18041, -1, 41105866), (18043, -1, 41106331), (18047, -1, 41107260), (18049, -1, 41107725), (18059, -1, 41110048), (18061, -1, 41110513), (18077, -1, 41114227),
  (18079, 1, 41114691), (18089, -1, 41117010), (18091, 1, 41117474), (18097, -1, 41118865), (18103, 1, 41120255), (18113, 1, 41122572), (18119, -1, 41123961), (18121, -1, 41124424),
  (18127, -1, 41125812), (18131, -1, 41126738), (18133, -1, 41127200), (18143, -1, 41129513), (18149, -1, 41130900), (18157, 1, 41132748), (18163, 1, 41134134), (18167, 1, 41135057),
  (18169, -1, 41135519), (18181, -1, 41138288), (18191, -1, 41140595), (18199, -1, 41142439), (18203, 1, 41143361), (18209, 1, 41144743), (18211, -1, 41145204), (18217, -1, 41146585),
  (18223, -1, 41147966), (18229, -1, 41149347), (18233, -1, 41150267), (18247, 1, 41153487), (18251, -1, 41154406), (18253, -1, 41154866), (18257, -1, 41155785), (18269, -1, 41158541),
  (18281, 1, 41161295), (18283, 1, 41161754), (18287, -1, 41162671), (18289, -1, 41163130), (18301, -1, 41165881), (18307, -1, 41167256), (18311, -1, 41168172), (18313, -1, 41168630),
  (18323, 1, 41170920), (18329, -1, 41172293), (18341, -1, 41175038), (18349, 1, 41176867), (18353, -1, 41177782), (18367, -1, 41180980), (18371, -1, 41181893), (18379, -1, 41183719),
  (18391, 1, 41186457), (18397, -1, 41187825), (18401, -1, 41188737), (18407, 1, 41190104), (18409, 1, 41190560), (18413, -1, 41191471), (18419, 1, 41192838), (18427, -1, 41194659),
  (18433, -1, 41196025), (18437, 1, 41196935), (18439, -1, 41197390), (18443, -1, 41198300), (18451, -1, 41200119), (18457, -1, 41201482), (18461, -1, 41202391), (18463, 1, 41202846),
  (18467, 1, 41203754), (18481, -1, 41206933), (18493, -1, 41209655), (18497, 1, 41210562), (18503, -1, 41211923), (18509, 1, 41213283), (18511, 1, 41213736), (18517, -1, 41215095),
  (18521, -1, 41216001), (18523, -1, 41216454), (18527, 1, 41217360), (18533, 1, 41218718), (18539, -1, 41220075), (18541, -1, 41220528), (18553, -1, 41223241), (18559, 1, 41224598),
  (18583, -1, 41230018), (18587, -1, 41230921), (18593, -1, 41232275), (18611, 1, 41236333), (18617, -1, 41237685), (18619, 1, 41238136), (18637, -1, 41242189), (18643, 1, 41243539),
  (18659, 1, 41247137), (18661, -1, 41247586), (18671, -1, 41249833), (18673, 1, 41250283), (18679, -1, 41251630), (18691, -1, 41254324), (18701, -1, 41256567), (18703, 1, 41257016),
  (18709, 1, 41258361), (18713, -1, 41259258), (18719, -1, 41260602), (18721, 1, 41261051), (18727, 1, 41262395), (18731, -1, 41263290), (18737, 1, 41264634), (18743, -1, 41265977),
  (18749, -1, 41267319), (18757, -1, 41269108), (18761, 1, 41270003), (18773, -1, 41272685), (18779, 1, 41274025), (18787, -1, 41275811), (18793, -1, 41277151), (18797, -1, 41278043),
  (18803, -1, 41279382), (18827, 1, 41284732), (18833, 1, 41286069), (18839, -1, 41287405), (18841, 1, 41287850), (18847, 1, 41289185), (18857, 1, 41291410), (18859, -1, 41291855),
  (18869, -1, 41294079), (18871, 1, 41294523), (18877, 1, 41295856), (18881, 1, 41296745), (18899, -1, 41300742), (18901, 1, 41301186), (18911, -1, 41303404), (18913, -1, 41303848),
  (18917, -1, 41304735), (18919, -1, 41305178), (18923, 1, 41306065), (18947, -1, 41311381), (18959, -1, 41314037), (18961, 1, 41314479), (18971, 1, 41316691), (18973, -1, 41317133),
  (18979, -1, 41318459), (18983, 1, 41319343), (19001, -1, 41323318), (19007, 1, 41324642), (19009, -1, 41325084), (19013, -1, 41325966), (19027, 1, 41329053), (19031, -1, 41329935)
]

def regC18 : List (ℕ × ℤ × ℕ) := [
  (19037, -1, 41331257), (19039, 1, 41331698), (19043, 1, 41332579), (19049, 1, 41333900), (19051, -1, 41334341), (19069, -1, 41338302), (19073, -1, 41339181), (19079, -1, 41340501),
  (19081, -1, 41340940), (19087, -1, 41342259), (19093, 1, 41343577), (19099, 1, 41344895), (19109, 1, 41347091), (19121, -1, 41349724), (19139, -1, 41353670), (19141, -1, 41354109),
  (19147, 1, 41355423), (19153, 1, 41356737), (19157, -1, 41357613), (19163, -1, 41358927), (19177, 1, 41361990), (19181, -1, 41362864), (19183, -1, 41363302), (19199, 1, 41366799),
  (19207, -1, 41368546), (19211, -1, 41369419), (19213, -1, 41369856), (19219, -1, 41371166), (19223, 1, 41372039), (19231, -1, 41373784), (19237, -1, 41375092), (19241, 1, 41375964),
  (19249, -1, 41377708), (19259, -1, 41379886), (19267, -1, 41381628), (19273, -1, 41382934), (19277, 1, 41383804), (19289, -1, 41386415), (19291, 1, 41386849), (19301, -1, 41389023),
  (19303, 1, 41389458), (19307, 1, 41390327), (19309, -1, 41390761), (19319, -1, 41392933), (19333, -1, 41395971), (19337, 1, 41396839), (19339, 1, 41397273), (19351, 1, 41399875),
  (19367, 1, 41403341), (19373, -1, 41404640), (19379, -1, 41405939), (19381, -1, 41406372), (19387, -1, 41407670), (19391, -1, 41408536), (19403, -1, 41411130), (19417, -1, 41414156),
  (19421, -1, 41415020), (19423, -1, 41415451), (19427, -1, 41416315), (19429, -1, 41416747), (19433, -1, 41417610), (19441, -1, 41419337), (19447, -1, 41420631), (19451, 1, 41421494),
  (19457, -1, 41422787), (19463, -1, 41424080), (19469, -1, 41425373), (19471, -1, 41425804), (19477, -1, 41427096), (19483, -1, 41428388), (19489, -1, 41429680), (19493, 1, 41430540),
  (19501, -1, 41432261), (19507, -1, 41433552), (19511, 1, 41434412), (19519, 1, 41436131), (19529, 1, 41438279), (19531, -1, 41438709), (19541, -1, 41440856), (19543, -1, 41441285),
  (19549, 1, 41442573), (19553, -1, 41443431), (19559, -1, 41444718), (19571, -1, 41447290), (19577, -1, 41448576), (19583, -1, 41449861), (19597, -1, 41452859), (19603, -1, 41454143),
  (19609, -1, 41455426), (19631, 1, 41460129), (19637, 1, 41461411), (19639, 1, 41461838), (19651, 1, 41464400), (19661, -1, 41466534), (19667, 1, 41467814), (19673, 1, 41469093),
  (19681, -1, 41470799), (19687, -1, 41472077), (19693, 1, 41473355), (19697, -1, 41474207), (19699, -1, 41474633), (19709, -1, 41476762), (19717, -1, 41478464), (19727, -1, 41480590),
  (19729, 1, 41481016), (19739, -1, 41483141), (19751, -1, 41485690), (19753, -1, 41486115), (19759, -1, 41487389), (19763, -1, 41488238), (19769, 1, 41489511), (19777, -1, 41491208),
  (19781, 1, 41492056), (19783, 1, 41492480), (19787, 1, 41493328), (19793, -1, 41494600), (19801, -1, 41496295), (19813, -1, 41498836), (19819, -1, 41500106), (19823, 1, 41500952),
  (19829, 1, 41502221), (19837, 1, 41503913), (19841, -1, 41504759), (19843, -1, 41505182), (19847, 1, 41506027), (19853, -1, 41507295), (19861, -1, 41508985), (19867, -1, 41510252),
  (19879, 1, 41512784), (19883, 1, 41513628), (19889, -1, 41514894), (19891, -1, 41515315), (19897, 1, 41516580), (19909, 1, 41519109), (19913, -1, 41519952), (19919, -1, 41521216),
  (19927, -1, 41522900), (19937, -1, 41525004), (19939, 1, 41525425), (19949, -1, 41527528), (19951, 1, 41527948), (19961, -1, 41530050), (19963, -1, 41530470), (19967, 1, 41531311),
  (19973, -1, 41532571), (19979, -1, 41533831), (19991, -1, 41536349), (19993, -1, 41536769), (19997, -1, 41537608), (20003, 1, 41538866), (20011, -1, 41540543), (20017, 1, 41541801),
  (20021, -1, 41542639), (20023, -1, 41543058), (20029, -1, 41544314), (20047, -1, 41548082), (20051, -1, 41548919), (20063, -1, 41551428), (20071, -1, 41553100), (20081, 1, 41555190)
]

def regC19 : List (ℕ × ℤ × ℕ) := [
  (20087, 1, 41556443), (20089, -1, 41556860), (20093, 1, 41557695), (20099, 1, 41558948), (20101, -1, 41559365), (20107, -1, 41560617), (20113, -1, 41561868), (20117, -1, 41562702),
  (20123, -1, 41563953), (20129, -1, 41565203), (20131, 1, 41565620), (20143, -1, 41568120), (20147, -1, 41568952), (20149, -1, 41569369), (20161, -1, 41571866), (20173, -1, 41574362),
  (20177, -1, 41575193), (20183, -1, 41576440), (20191, 1, 41578103), (20201, -1, 41580179), (20203, 1, 41580595), (20219, -1, 41583915), (20221, 1, 41584330), (20227, 1, 41585574),
  (20231, -1, 41586404), (20233, -1, 41586818), (20239, 1, 41588062), (20249, -1, 41590134), (20257, 1, 41591790), (20261, -1, 41592619), (20269, -1, 41594274), (20287, -1, 41597997),
  (20291, 1, 41598824), (20297, -1, 41600064), (20299, 1, 41600478), (20303, 1, 41601304), (20323, -1, 41605434), (20327, -1, 41606259), (20333, -1, 41607497), (20341, -1, 41609147),
  (20347, -1, 41610384), (20351, 1, 41611209), (20353, -1, 41611621), (20357, -1, 41612445), (20359, -1, 41612857), (20369, -1, 41614917), (20381, 1, 41617387), (20389, -1, 41619033),
  (20393, -1, 41619856), (20399, -1, 41621090), (20407, -1, 41622734), (20411, -1, 41623556), (20413, 1, 41623967), (20431, -1, 41627664), (20437, 1, 41628896), (20441, -1, 41629716),
  (20443, -1, 41630127), (20453, 1, 41632178), (20459, 1, 41633408), (20467, 1, 41635048), (20473, 1, 41636277), (20477, -1, 41637097), (20479, -1, 41637506), (20483, -1, 41638326),
  (20497, 1, 41641191), (20507, -1, 41643237), (20509, -1, 41643646), (20513, 1, 41644464), (20521, -1, 41646100), (20533, -1, 41648552), (20543, -1, 41650594), (20549, -1, 41651819),
  (20551, -1, 41652227), (20557, 1, 41653451), (20563, -1, 41654675), (20567, 1, 41655491), (20569, 1, 41655899), (20591, 1, 41660383), (20593, -1, 41660790), (20597, 1, 41661605),
  (20599, -1, 41662012), (20609, 1, 41664048), (20611, -1, 41664455), (20617, 1, 41665675), (20623, 1, 41666896), (20627, -1, 41667709), (20633, 1, 41668929), (20639, -1, 41670149),
  (20641, -1, 41670555), (20651, 1, 41672587), (20659, 1, 41674211), (20663, -1, 41675023), (20681, -1, 41678675), (20687, 1, 41679892), (20693, -1, 41681108), (20701, 1, 41682730),
  (20707, -1, 41683945), (20711, 1, 41684755), (20717, -1, 41685970), (20719, -1, 41686375), (20731, -1, 41688804), (20737, 1, 41690017), (20743, -1, 41691231), (20747, -1, 41692040),
  (20749, -1, 41692444), (20753, -1, 41693252), (20759, -1, 41694465), (20771, -1, 41696889), (20773, -1, 41697292), (20777, 1, 41698100), (20789, -1, 41700522), (20803, 1, 41703345),
  (20807, -1, 41704152), (20809, -1, 41704555), (20819, 1, 41706570), (20821, 1, 41706973), (20827, 1, 41708182), (20831, 1, 41708987), (20833, 1, 41709390), (20837, 1, 41710195),
  (20849, -1, 41712610), (20857, -1, 41714219), (20869, 1, 41716631), (20873, -1, 41717435), (20879, -1, 41718641), (20887, -1, 41720247), (20897, -1, 41722255), (20899, -1, 41722656),
  (20903, -1, 41723459), (20921, -1, 41727069), (20929, -1, 41728673), (20939, -1, 41730677), (20941, 1, 41731077), (20947, -1, 41732279), (20959, -1, 41734681), (20963, -1, 41735481),
  (20971, 1, 41737082), (20981, -1, 41739081), (20983, -1, 41739481), (20989, 1, 41740680), (21001, -1, 41743077), (21011, -1, 41745074), (21013, -1, 41745473), (21017, -1, 41746272),
  (21019, -1, 41746671), (21023, -1, 41747469), (21031, -1, 41749065), (21037, 1, 41750261), (21041, 1, 41751059), (21053, 1, 41753450), (21059, -1, 41754645), (21061, -1, 41755044),
  (21067, -1, 41756238), (21079, 1, 41758627), (21089, -1, 41760616), (21101, -1, 41763002), (21103, 1, 41763400), (21107, -1, 41764194), (21113, 1, 41765387), (21121, -1, 41766976)
]

def regC20 : List (ℕ × ℤ × ℕ) := [
  (21127, 1, 41768167), (21139, -1, 41770549), (21143, -1, 41771342), (21149, -1, 41772532), (21157, -1, 41774119), (21163, -1, 41775308), (21167, 1, 41776101), (21169, -1, 41776497),
  (21179, -1, 41778478), (21181, 1, 41778874), (21187, -1, 41780062), (21191, -1, 41780853), (21193, -1, 41781249), (21209, 1, 41784415), (21211, -1, 41784810), (21221, -1, 41786787),
  (21227, -1, 41787973), (21239, 1, 41790343), (21247, -1, 41791923), (21251, 1, 41792712), (21253, 1, 41793107), (21269, -1, 41796264), (21271, 1, 41796658), (21277, -1, 41797841),
  (21283, -1, 41799024), (21289, 1, 41800206), (21293, 1, 41800994), (21311, 1, 41804538), (21313, -1, 41804932), (21317, -1, 41805719), (21319, -1, 41806112), (21323, -1, 41806899),
  (21331, 1, 41808472), (21341, -1, 41810438), (21347, -1, 41811617), (21349, 1, 41812010), (21353, 1, 41812796), (21361, 1, 41814367), (21377, -1, 41817508), (21379, -1, 41817900),
  (21383, -1, 41818685), (21389, 1, 41819861), (21391, -1, 41820254), (21397, -1, 41821430), (21401, -1, 41822214), (21407, -1, 41823390), (21409, 1, 41823781), (21419, -1, 41825740),
  (21433, -1, 41828481), (21443, 1, 41830437), (21449, 1, 41831611), (21457, 1, 41833175), (21467, -1, 41835129), (21473, 1, 41836301), (21479, 1, 41837473), (21481, -1, 41837864),
  (21487, -1, 41839035), (21491, -1, 41839816), (21493, -1, 41840206), (21499, -1, 41841377), (21503, -1, 41842157), (21509, 1, 41843327), (21517, -1, 41844887), (21521, -1, 41845667),
  (21523, -1, 41846056), (21529, -1, 41847225), (21533, 1, 41848005), (21557, -1, 41852677), (21559, -1, 41853066), (21563, -1, 41853844), (21569, -1, 41855011), (21577, -1, 41856566),
  (21583, 1, 41857733), (21587, -1, 41858510), (21589, -1, 41858898), (21599, -1, 41860841), (21601, -1, 41861229), (21611, -1, 41863170), (21613, -1, 41863559), (21617, -1, 41864335),
  (21629, 1, 41866662), (21631, 1, 41867050), (21647, -1, 41870152), (21649, -1, 41870539), (21653, 1, 41871314), (21661, -1, 41872863), (21667, 1, 41874025), (21673, -1, 41875186),
  (21677, 1, 41875960), (21683, -1, 41877121), (21691, 1, 41878668), (21701, -1, 41880602), (21713, -1, 41882920), (21719, 1, 41884079), (21727, -1, 41885624), (21733, 1, 41886782),
  (21737, -1, 41887554), (21739, -1, 41887940), (21751, -1, 41890254), (21757, -1, 41891411), (21761, 1, 41892182), (21767, -1, 41893338), (21773, -1, 41894494), (21787, -1, 41897190),
  (21797, 1, 41899115), (21799, -1, 41899500), (21803, -1, 41900270), (21809, 1, 41901424), (21817, -1, 41902962), (21821, -1, 41903731), (21823, 1, 41904115), (21829, 1, 41905268),
  (21839, -1, 41907189), (21841, -1, 41907573), (21851, -1, 41909493), (21859, -1, 41911029), (21863, -1, 41911796), (21871, -1, 41913331), (21877, 1, 41914481), (21881, -1, 41915248),
  (21883, 1, 41915631), (21887, 1, 41916398), (21893, -1, 41917547), (21899, 1, 41918697), (21911, -1, 41920995), (21929, -1, 41924439), (21937, -1, 41925969), (21941, 1, 41926733),
  (21943, -1, 41927116), (21949, 1, 41928262), (21961, -1, 41930555), (21971, 1, 41932464), (21977, -1, 41933610), (21991, -1, 41936281), (21997, -1, 41937425), (22003, -1, 41938569),
  (22007, 1, 41939331), (22013, -1, 41940475), (22019, 1, 41941618), (22027, -1, 41943141), (22031, -1, 41943903), (22037, -1, 41945045), (22039, -1, 41945426), (22051, -1, 41947709),
  (22063, -1, 41949991), (22067, -1, 41950751), (22073, -1, 41951891), (22079, -1, 41953031), (22081, 1, 41953411), (22091, -1, 41955310), (22093, -1, 41955690), (22109, -1, 41958726),
  (22111, -1, 41959106), (22123, -1, 41961381), (22129, -1, 41962519), (22133, -1, 41963277), (22147, -1, 41965929), (22153, -1, 41967065), (22157, -1, 41967823), (22159, -1, 41968201)
]


end Ap2PowWalk
end
