import Conjectures.Tfc.Route255.Spectral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators

namespace Route255Banach

open Route255Helpers

/-! ### Section 1: Elementary l1 Sequence Space and Contraction Fixed Point -/

lemma abs_tsum_le_tsum_abs {α : Type*} {f : α → ℝ} (hf : Summable (fun a => |f a|)) :
    |∑' a, f a| ≤ ∑' a, |f a| := by
  simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using hf)

def IsL1 (a : ℕ → ℝ) : Prop := Summable (fun j => |a j|)

noncomputable def l1Norm (a : ℕ → ℝ) : ℝ := ∑' j : ℕ, |a j|

lemma isL1_zero : IsL1 (fun _ => 0) := by
  simp [IsL1]

lemma l1Norm_nonneg (a : ℕ → ℝ) : 0 ≤ l1Norm a :=
  tsum_nonneg (fun _ => abs_nonneg _)

lemma l1Norm_zero : l1Norm (fun _ => 0) = 0 := by
  simp [l1Norm]

lemma isL1_neg {a : ℕ → ℝ} (ha : IsL1 a) : IsL1 (fun j => -a j) := by
  simpa [IsL1] using ha

lemma l1Norm_neg (a : ℕ → ℝ) : l1Norm (fun j => -a j) = l1Norm a := by
  simp [l1Norm]

lemma isL1_smul {a : ℕ → ℝ} (c : ℝ) (ha : IsL1 a) : IsL1 (fun j => c * a j) := by
  have h : (fun j => |c * a j|) = fun j => |c| * |a j| := by ext j; exact abs_mul c (a j)
  rw [IsL1, h]
  exact ha.mul_left |c|

lemma l1Norm_smul (c : ℝ) (a : ℕ → ℝ) : l1Norm (fun j => c * a j) = |c| * l1Norm a := by
  dsimp only [l1Norm]
  simp_rw [abs_mul]
  exact tsum_mul_left

lemma isL1_add {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) : IsL1 (fun j => a j + b j) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => abs_add_le (a j) (b j)) ?_
  exact ha.add hb

lemma isL1_sub {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) : IsL1 (fun j => a j - b j) := by
  simpa [sub_eq_add_neg] using isL1_add ha (isL1_neg hb)

lemma l1Norm_add_le {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    l1Norm (fun j => a j + b j) ≤ l1Norm a + l1Norm b := by
  dsimp only [l1Norm]
  calc
    ∑' j, |a j + b j| ≤ ∑' j, (|a j| + |b j|) :=
      (isL1_add ha hb).tsum_le_tsum (fun j => abs_add_le (a j) (b j)) (ha.add hb)
    _ = (∑' j, |a j|) + ∑' j, |b j| := ha.tsum_add hb

lemma l1Norm_sub_le {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    l1Norm (fun j => a j - b j) ≤ l1Norm a + l1Norm b := by
  simpa [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le ha (isL1_neg hb)

lemma abs_le_l1Norm {a : ℕ → ℝ} (ha : IsL1 a) (j : ℕ) : |a j| ≤ l1Norm a :=
  ha.le_tsum j (fun _ _ => abs_nonneg _)

lemma eq_zero_of_l1Norm_eq_zero {a : ℕ → ℝ} (ha : IsL1 a) (h0 : l1Norm a = 0) :
    a = fun _ => 0 := by
  ext j
  have h1 : |a j| ≤ 0 := by linarith [abs_le_l1Norm ha j]
  exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

lemma isL1_of_fin_supp {a : ℕ → ℝ} (N : ℕ) (hN : ∀ j, N ≤ j → a j = 0) : IsL1 a := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [hN j hj]

lemma l1Norm_eq_finset_sum {a : ℕ → ℝ} (N : ℕ) (hN : ∀ j, N ≤ j → a j = 0) :
    l1Norm a = ∑ j ∈ Finset.range N, |a j| := by
  dsimp only [l1Norm]
  refine tsum_eq_sum fun j hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [hN j hj]

lemma l1Norm_mono {a b : ℕ → ℝ} (hb : IsL1 b) (hle : ∀ j, |a j| ≤ |b j|) :
    IsL1 a ∧ l1Norm a ≤ l1Norm b := by
  have ha : IsL1 a := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hb
  exact ⟨ha, ha.tsum_le_tsum hle hb⟩

/-- Self-contained Banach fixed point theorem on the closed l1 ball of radius r. -/
theorem banach_fixed_point_l1 (T : (ℕ → ℝ) → (ℕ → ℝ)) {r κ : ℝ}
    (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hT_l1 : ∀ x, IsL1 x → l1Norm x ≤ r → IsL1 (T x))
    (hT0 : l1Norm (T (fun _ => 0)) ≤ (1 - κ) * r)
    (hT_lip : ∀ x y, IsL1 x → l1Norm x ≤ r → IsL1 y → l1Norm y ≤ r →
      l1Norm (fun j => T x j - T y j) ≤ κ * l1Norm (fun j => x j - y j)) :
    ∃ z : ℕ → ℝ, IsL1 z ∧ l1Norm z ≤ r ∧ T z = z := by
  let z : ℕ → (ℕ → ℝ) := fun n => Nat.rec (fun _ => 0) (fun _ prev => T prev) n
  have hz_step : ∀ n, IsL1 (z n) ∧ l1Norm (z n) ≤ r ∧
      l1Norm (fun j => z (n + 1) j - z n j) ≤ κ ^ n * ((1 - κ) * r) := by
    intro n
    induction n with
    | zero =>
      have h0l1 : IsL1 (z 0) := isL1_zero
      have h0n : l1Norm (z 0) ≤ r := by simpa [z, l1Norm_zero] using hr
      have hsub : (fun j => z (0 + 1) j - z 0 j) = T (fun _ => 0) := by ext j; simp [z]
      refine ⟨h0l1, h0n, ?_⟩
      rw [hsub, pow_zero, one_mul]
      exact hT0
    | succ n ih =>
      obtain ⟨hnl1, hnn, hndiff⟩ := ih
      have h1l1 : IsL1 (z (n + 1)) := hT_l1 (z n) hnl1 hnn
      have h1n : l1Norm (z (n + 1)) ≤ r := by
        have htri : l1Norm (z (n + 1)) ≤
            l1Norm (fun j => T (z n) j - T (fun _ => 0) j) + l1Norm (T (fun _ => 0)) := by
          have heq : z (n + 1) = fun j => (T (z n) j - T (fun _ => 0) j) + T (fun _ => 0) j := by
            ext j; simp [z]
          rw [heq]
          exact l1Norm_add_le
            (isL1_sub (hT_l1 (z n) hnl1 hnn) (hT_l1 (fun _ => 0) isL1_zero (by simpa [l1Norm_zero] using hr)))
            (hT_l1 (fun _ => 0) isL1_zero (by simpa [l1Norm_zero] using hr))
        have hlip := hT_lip (z n) (fun _ => 0) hnl1 hnn isL1_zero (by simpa [l1Norm_zero] using hr)
        have hsub0 : (fun j => z n j - 0) = z n := by ext j; ring
        rw [hsub0] at hlip
        have hκr : κ * l1Norm (z n) ≤ κ * r := mul_le_mul_of_nonneg_left hnn hκ0
        linarith
      have hdiff1 : l1Norm (fun j => z (n + 2) j - z (n + 1) j) ≤ κ ^ (n + 1) * ((1 - κ) * r) := by
        have hlip := hT_lip (z (n + 1)) (z n) h1l1 h1n hnl1 hnn
        have heq : (fun j => z (n + 2) j - z (n + 1) j) = fun j => T (z (n + 1)) j - T (z n) j := rfl
        rw [heq]
        calc
          l1Norm (fun j => T (z (n + 1)) j - T (z n) j)
            ≤ κ * l1Norm (fun j => z (n + 1) j - z n j) := hlip
          _ ≤ κ * (κ ^ n * ((1 - κ) * r)) := mul_le_mul_of_nonneg_left hndiff hκ0
          _ = κ ^ (n + 1) * ((1 - κ) * r) := by rw [pow_succ']; ring
      exact ⟨h1l1, h1n, hdiff1⟩
  let d : ℕ → ℕ → ℝ := fun n j => z (n + 1) j - z n j
  have hd_l1 : ∀ n, IsL1 (d n) := fun n => isL1_sub (hz_step (n + 1)).1 (hz_step n).1
  have hd_norm : ∀ n, l1Norm (d n) ≤ κ ^ n * ((1 - κ) * r) := fun n => (hz_step n).2.2
  have hgeom : Summable (fun n : ℕ => κ ^ n * ((1 - κ) * r)) :=
    (summable_geometric_of_lt_one hκ0 hκ1).mul_right _
  have hsum_d_j : ∀ j, Summable (fun n => |d n j|) := fun j =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => le_trans (abs_le_l1Norm (hd_l1 n) j) (hd_norm n)) hgeom
  let zStar : ℕ → ℝ := fun j => ∑' n : ℕ, d n j
  have htail_eq : ∀ N j, zStar j - z N j = ∑' m : ℕ, d (N + m) j := by
    intro N j
    have hs : Summable (fun n => d n j) := (hsum_d_j j).of_abs
    have hsplit := (hs.sum_add_tsum_nat_add N).symm
    have htele_all : ∀ M : ℕ, ∑ n ∈ Finset.range M, d n j = z M j := fun M => by
      induction M with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [d]; ring
    have htele := htele_all N
    have hrew : (∑' m : ℕ, d (m + N) j) = ∑' m : ℕ, d (N + m) j := by
      congr 1; ext m; rw [add_comm]
    rw [htele, hrew] at hsplit
    dsimp only [zStar]
    linarith
  have htail_bound : ∀ N, IsL1 (fun j => zStar j - z N j) ∧
      l1Norm (fun j => zStar j - z N j) ≤ κ ^ N * r := by
    intro N
    have hge_m : Summable (fun m : ℕ => κ ^ (N + m) * ((1 - κ) * r)) := by
      simpa [add_comm] using (summable_nat_add_iff N).mpr hgeom
    have htsum_ge : ∑' m : ℕ, κ ^ (N + m) * ((1 - κ) * r) = κ ^ N * r := by
      have h1 : (fun m : ℕ => κ ^ (N + m) * ((1 - κ) * r)) =
          fun m => (κ ^ N * ((1 - κ) * r)) * κ ^ m := by
        ext m; rw [pow_add]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hκ0 hκ1]
      have hne : (1 - κ) ≠ 0 := by linarith
      field_simp [hne]
    have henn : ∑' j : ℕ, ENNReal.ofReal |zStar j - z N j| ≤ ENNReal.ofReal (κ ^ N * r) := by
      have hpt : ∀ j, ENNReal.ofReal |zStar j - z N j| ≤
          ∑' m : ℕ, ENNReal.ofReal |d (N + m) j| := by
        intro j
        rw [htail_eq N j]
        have hsj : Summable (fun m : ℕ => |d (N + m) j|) := by
          simpa [add_comm] using (summable_nat_add_iff N).mpr (hsum_d_j j)
        have habs : |∑' m : ℕ, d (N + m) j| ≤ ∑' m : ℕ, |d (N + m) j| :=
          abs_tsum_le_tsum_abs hsj
        calc
          ENNReal.ofReal |∑' m : ℕ, d (N + m) j|
            ≤ ENNReal.ofReal (∑' m : ℕ, |d (N + m) j|) := ENNReal.ofReal_le_ofReal habs
          _ = ∑' m : ℕ, ENNReal.ofReal |d (N + m) j| :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsj
      calc
        ∑' j : ℕ, ENNReal.ofReal |zStar j - z N j|
          ≤ ∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal |d (N + m) j| := ENNReal.tsum_le_tsum hpt
        _ = ∑' m : ℕ, ∑' j : ℕ, ENNReal.ofReal |d (N + m) j| := ENNReal.tsum_comm
        _ = ∑' m : ℕ, ENNReal.ofReal (l1Norm (d (N + m))) := by
            congr 1; ext m
            exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) (hd_l1 (N + m))).symm
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (κ ^ (N + m) * ((1 - κ) * r)) :=
            ENNReal.tsum_le_tsum (fun m => ENNReal.ofReal_le_ofReal (hd_norm (N + m)))
        _ = ENNReal.ofReal (∑' m : ℕ, κ ^ (N + m) * ((1 - κ) * r)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hge_m).symm
        _ = ENNReal.ofReal (κ ^ N * r) := by rw [htsum_ge]
    have hlt_top : ∑' j : ℕ, ENNReal.ofReal |zStar j - z N j| ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn
    have hsum : IsL1 (fun j => zStar j - z N j) :=
      ENNReal.summable_toReal hlt_top |>.congr (fun j => ENNReal.toReal_ofReal (abs_nonneg _))
    have hle : l1Norm (fun j => zStar j - z N j) ≤ κ ^ N * r := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      have h2 : (∑' j : ℕ, ENNReal.ofReal |zStar j - z N j|).toReal = l1Norm (fun j => zStar j - z N j) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsum,
          ENNReal.toReal_ofReal (tsum_nonneg (fun _ => abs_nonneg _))]
        rfl
      linarith
    exact ⟨hsum, hle⟩
  have hzStar_l1 : IsL1 zStar := by
    have h0 := (htail_bound 0).1
    simpa [z] using h0
  have hzStar_norm : l1Norm zStar ≤ r := by
    have h0 := (htail_bound 0).2
    simpa [z] using h0
  have hTz_l1 : IsL1 (T zStar) := hT_l1 zStar hzStar_l1 hzStar_norm
  have hfix : l1Norm (fun j => T zStar j - zStar j) = 0 := by
    have hge : 0 ≤ l1Norm (fun j => T zStar j - zStar j) := l1Norm_nonneg _
    have hle_all : ∀ N : ℕ, l1Norm (fun j => T zStar j - zStar j) ≤ 2 * κ ^ N * r := by
      intro N
      have hsplit : (fun j => T zStar j - zStar j) =
          fun j => (T zStar j - T (z N) j) + (-(zStar j - z (N + 1) j)) := by
        ext j; change T zStar j - zStar j = (T zStar j - T (z N) j) + -(zStar j - T (z N) j); ring
      rw [hsplit]
      have h1 := l1Norm_add_le
        (isL1_sub hTz_l1 (hT_l1 (z N) (hz_step N).1 (hz_step N).2.1))
        (isL1_neg (htail_bound (N + 1)).1)
      rw [l1Norm_neg] at h1
      have hlip := hT_lip zStar (z N) hzStar_l1 hzStar_norm (hz_step N).1 (hz_step N).2.1
      have hb1 := (htail_bound N).2
      have hb2 := (htail_bound (N + 1)).2
      have hmul1 : κ * l1Norm (fun j => zStar j - z N j) ≤ κ * (κ ^ N * r) :=
        mul_le_mul_of_nonneg_left hb1 hκ0
      have hκ_le : κ * (κ ^ N * r) ≤ κ ^ N * r := by
        have : 0 ≤ κ ^ N * r := by positivity
        nlinarith
      have hκ_le2 : κ ^ (N + 1) * r ≤ κ ^ N * r := by
        rw [pow_succ']
        have : 0 ≤ κ ^ N * r := by positivity
        nlinarith
      linarith
    by_contra hne
    have hpos : 0 < l1Norm (fun j => T zStar j - zStar j) := lt_of_le_of_ne hge (Ne.symm hne)
    have htend : Tendsto (fun N : ℕ => 2 * κ ^ N * r) atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ => κ ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1
      simpa using ((h0.const_mul 2).mul_const r)
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (l1Norm (fun j => T zStar j - zStar j)) hpos
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    linarith [hle_all N]
  have hTz_eq : T zStar = zStar := by
    have h0 := eq_zero_of_l1Norm_eq_zero (isL1_sub hTz_l1 hzStar_l1) hfix
    ext j
    have := congr_fun h0 j
    linarith
  exact ⟨zStar, hzStar_l1, hzStar_norm, hTz_eq⟩

/-! ### Section 2: Chebyshev-U Unit-Norm Banach Algebra -/

noncomputable def eFun (j : ℕ) (t : ISet) : ℝ := UFun j t / ((j : ℝ) + 1)

lemma continuous_eFun (j : ℕ) : Continuous (eFun j) :=
  (continuous_U j).div_const _

lemma abs_eFun_le_one (j : ℕ) (t : ISet) : |eFun j t| ≤ 1 := by
  dsimp only [eFun]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1), div_le_one (by positivity)]
  exact abs_U_le j t

noncomputable def evalB (a : ℕ → ℝ) (t : ISet) : ℝ := ∑' j : ℕ, a j * eFun j t

lemma summable_evalB_term {a : ℕ → ℝ} (ha : IsL1 a) (t : ISet) :
    Summable (fun j => a j * eFun j t) := by
  refine Summable.of_norm_bounded ha fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |a j| * |eFun j t| ≤ |a j| * 1 := mul_le_mul_of_nonneg_left (abs_eFun_le_one j t) (abs_nonneg _)
    _ = |a j| := mul_one _

lemma continuous_evalB {a : ℕ → ℝ} (ha : IsL1 a) : Continuous (evalB a) := by
  refine continuous_tsum (fun j => continuous_const.mul (continuous_eFun j)) ha fun j t => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |a j| * |eFun j t| ≤ |a j| * 1 := mul_le_mul_of_nonneg_left (abs_eFun_le_one j t) (abs_nonneg _)
    _ = |a j| := mul_one _

noncomputable def evalBField {a : ℕ → ℝ} (ha : IsL1 a) : FieldT :=
  ⟨evalB a, continuous_evalB ha⟩

lemma abs_evalB_le {a : ℕ → ℝ} (ha : IsL1 a) (t : ISet) : |evalB a t| ≤ l1Norm a := by
  have hs : Summable (fun j => |a j * eFun j t|) := (summable_evalB_term ha t).abs
  calc
    |evalB a t| ≤ ∑' j, |a j * eFun j t| := abs_tsum_le_tsum_abs hs
    _ ≤ ∑' j, |a j| := hs.tsum_le_tsum (fun j => by
        rw [abs_mul]
        calc |a j| * |eFun j t| ≤ |a j| * 1 := mul_le_mul_of_nonneg_left (abs_eFun_le_one j t) (abs_nonneg _)
          _ = |a j| := mul_one _) ha

lemma evalB_zero (t : ISet) : evalB (fun _ => 0) t = 0 := by
  simp [evalB]

lemma evalB_add {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (t : ISet) :
    evalB (fun j => a j + b j) t = evalB a t + evalB b t := by
  dsimp only [evalB]
  simp_rw [add_mul]
  exact (summable_evalB_term ha t).tsum_add (summable_evalB_term hb t)

lemma evalB_sub {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (t : ISet) :
    evalB (fun j => a j - b j) t = evalB a t - evalB b t := by
  dsimp only [evalB]
  simp_rw [sub_mul]
  exact (summable_evalB_term ha t).tsum_sub (summable_evalB_term hb t)

lemma evalB_smul (c : ℝ) (a : ℕ → ℝ) (t : ISet) :
    evalB (fun j => c * a j) t = c * evalB a t := by
  dsimp only [evalB]
  simp_rw [mul_assoc]
  exact tsum_mul_left

lemma cf_evalB {a : ℕ → ℝ} (ha : IsL1 a) (l : ℕ) :
    cfFun (evalB a) l = a l / ((l : ℝ) + 1) := by
  dsimp only [cfFun, evalB]
  have hrew : (fun t : ISet => (∑' j : ℕ, a j * eFun j t) * UFun l t) =
      fun t => ∑' j : ℕ, (a j * eFun j t * UFun l t) := by
    ext t; exact (tsum_mul_right).symm
  rw [hrew]
  have hint_j : ∀ j : ℕ, Integrable (fun t : ISet => a j * eFun j t * UFun l t) mu := fun j =>
    integrable_mu_of_continuous ((continuous_const.mul (continuous_eFun j)).mul (continuous_U l))
  have hnorm_sum : Summable (fun j : ℕ => ∫ t : ISet, ‖a j * eFun j t * UFun l t‖ ∂mu) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _)) (fun j => ?_)
      (ha.mul_right ((l : ℝ) + 1))
    have hle : ∀ t : ISet, ‖a j * eFun j t * UFun l t‖ ≤ |a j| * ((l : ℝ) + 1) := fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |a j| * |eFun j t| * |UFun l t|
          ≤ |a j| * 1 * ((l : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_eFun_le_one j t) (abs_nonneg _))
              (abs_U_le l t) (abs_nonneg _) (by positivity)
        _ = |a j| * ((l : ℝ) + 1) := by ring
    calc
      ∫ t : ISet, ‖a j * eFun j t * UFun l t‖ ∂mu
        ≤ ∫ _t : ISet, (|a j| * ((l : ℝ) + 1)) ∂mu :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_mu_of_continuous continuous_const) (Filter.Eventually.of_forall hle)
      _ = |a j| * ((l : ℝ) + 1) := by
          have hmu1 : (mu Set.univ).toReal = 1 := by
            have h0 := mu_univ_eq_one
            simpa [integral_const, Measure.real_def] using h0
          rw [integral_const, Measure.real_def, hmu1, one_smul]
  rw [integral_tsum (fun j => (hint_j j).aestronglyMeasurable) (by
    have hrew2 : ∀ j, ∫⁻ t : ISet, ‖a j * eFun j t * UFun l t‖ₑ ∂mu =
        ENNReal.ofReal (∫ t : ISet, ‖a j * eFun j t * UFun l t‖ ∂mu) := fun j => by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_j j)]
    simp_rw [hrew2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (fun _ => norm_nonneg _)) hnorm_sum]
    exact ENNReal.ofReal_ne_top)]
  have heval_j : ∀ j : ℕ, (∫ t : ISet, a j * eFun j t * UFun l t ∂mu) =
      if j = l then a l / ((l : ℝ) + 1) else 0 := by
    intro j
    have h1 : (fun t : ISet => a j * eFun j t * UFun l t) =
        fun t => (a j / ((j : ℝ) + 1)) * (UFun j t * UFun l t) := by
      ext t; dsimp only [eFun]; ring
    rw [h1, integral_const_mul]
    have hcf := cf_U j l
    dsimp only [cfFun] at hcf
    rw [hcf]
    by_cases h : j = l
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [heval_j]
  rw [tsum_ite_eq]

lemma eq_of_evalB_eq {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b)
    (heq : ∀ t : ISet, evalB a t = evalB b t) : a = b := by
  ext l
  have h1 : cfFun (evalB a) l = cfFun (evalB b) l := by
    dsimp only [cfFun]; congr 1; ext t; rw [heq t]
  rw [cf_evalB ha l, cf_evalB hb l] at h1
  have hpos : ((l : ℝ) + 1) ≠ 0 := by positivity
  exact (div_left_inj' hpos).mp h1

/-! ### Section 3: Exact Chebyshev-U Product Formula and bmul -/

lemma U_mul_U_cos (m n : ℕ) (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    UFun m (cosI θ) * UFun n (cosI θ) =
      ∑ r ∈ Finset.range (min m n + 1), UFun (m + n - 2 * r) (cosI θ) := by
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hs2_ne : 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hs2_ne
  have h1 : 2 * Real.sin θ ^ 2 * (UFun m (cosI θ) * UFun n (cosI θ)) =
      2 * (UFun m (cosI θ) * Real.sin θ) * (UFun n (cosI θ) * Real.sin θ) := by ring
  rw [h1, U_cos_mul_sin, U_cos_mul_sin]
  have hlhs : 2 * Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) =
      Real.cos ((((m + n - 2 * min m n : ℕ) : ℝ)) * θ) - Real.cos (((m + n + 2 : ℕ) : ℝ) * θ) := by
    have hprod := Real.two_mul_sin_mul_sin (((m : ℝ) + 1) * θ) (((n : ℝ) + 1) * θ)
    have hadd : ((m : ℝ) + 1) * θ + ((n : ℝ) + 1) * θ = ((m + n + 2 : ℕ) : ℝ) * θ := by
      push_cast; ring
    have hsub : Real.cos (((m : ℝ) + 1) * θ - ((n : ℝ) + 1) * θ) =
        Real.cos ((((m + n - 2 * min m n : ℕ) : ℝ)) * θ) := by
      rcases le_total m n with hmn | hnm
      · rw [min_eq_left hmn]
        have hnat : m + n - 2 * m = n - m := by omega
        rw [hnat, ← Real.cos_neg]
        congr 1
        rw [Nat.cast_sub hmn]; ring
      · rw [min_eq_right hnm]
        have hnat : m + n - 2 * n = m - n := by omega
        rw [hnat]
        congr 1
        rw [Nat.cast_sub hnm]; ring
    rw [hprod, hadd, hsub]
  rw [hlhs, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.range (min m n + 1),
      2 * Real.sin θ ^ 2 * UFun (m + n - 2 * r) (cosI θ) =
      Real.cos (((m + n - 2 * r : ℕ) : ℝ) * θ) - Real.cos (((m + n + 2 - 2 * r : ℕ) : ℝ) * θ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hle : 2 * r ≤ m + n := by omega
    have h2 : 2 * Real.sin θ ^ 2 * UFun (m + n - 2 * r) (cosI θ) =
        2 * (UFun (m + n - 2 * r) (cosI θ) * Real.sin θ) * Real.sin θ := by ring
    rw [h2, U_cos_mul_sin]
    have hprod := Real.two_mul_sin_mul_sin ((((m + n - 2 * r : ℕ) : ℝ) + 1) * θ) θ
    have ha : (((m + n - 2 * r : ℕ) : ℝ) + 1) * θ - θ = ((m + n - 2 * r : ℕ) : ℝ) * θ := by ring
    have hb : (((m + n - 2 * r : ℕ) : ℝ) + 1) * θ + θ = ((m + n + 2 - 2 * r : ℕ) : ℝ) * θ := by
      have : m + n + 2 - 2 * r = (m + n - 2 * r) + 2 := by omega
      rw [this]; push_cast; ring
    rw [hprod, ha, hb]
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ K : ℕ, K ≤ min m n + 1 →
      ∑ r ∈ Finset.range K,
        (Real.cos (((m + n - 2 * r : ℕ) : ℝ) * θ) - Real.cos (((m + n + 2 - 2 * r : ℕ) : ℝ) * θ)) =
      if K = 0 then 0
      else Real.cos (((m + n + 2 - 2 * K : ℕ) : ℝ) * θ) - Real.cos (((m + n + 2 : ℕ) : ℝ) * θ) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hmatch : m + n + 2 - 2 * (j + 1) = m + n - 2 * j := by omega
        have hmatch2 : m + n + 2 - 2 * (j + 1 + 1) = m + n - 2 * (j + 1) := by omega
        rw [hmatch, hmatch2]; ring
  have hres := htele (min m n + 1) le_rfl
  simp only [Nat.succ_ne_zero, ↓reduceIte] at hres
  have hnat_end : m + n + 2 - 2 * (min m n + 1) = m + n - 2 * min m n := by omega
  rw [hres, hnat_end]

lemma U_mul_U (m n : ℕ) (t : ISet) :
    UFun m t * UFun n t =
      ∑ r ∈ Finset.range (min m n + 1), UFun (m + n - 2 * r) t := by
  let f : ISet → ℝ := fun x => UFun m x * UFun n x
  let g : ISet → ℝ := fun x => ∑ r ∈ Finset.range (min m n + 1), UFun (m + n - 2 * r) x
  have hf : Continuous f := (continuous_U m).mul (continuous_U n)
  have hg : Continuous g := by fun_prop
  have heq_open : ∀ x : ISet, -1 < x.val → x.val < 1 → f x = g x := by
    intro x hx1 hx2
    set θ : ℝ := Real.arccos x.val
    have hθ0 : 0 < θ := Real.arccos_pos.mpr hx2
    have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hx1
    have hcos : cosI θ = x := Subtype.ext (Real.cos_arccos x.property.1 x.property.2)
    rw [← hcos]
    exact U_mul_U_cos m n θ hθ0 hθπ
  have htend0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun k => ?_)
    dsimp only [Function.comp_apply]
    push_cast; ring
  rcases eq_or_lt_of_le t.property.1 with ht1 | ht1
  · let seq : ℕ → ISet := fun k => ⟨-1 + (1 : ℝ) / ((k : ℝ) + 2), by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one hk]; linarith
      constructor <;> linarith⟩
    have htend : Tendsto seq atTop (nhds t) := by
      rw [tendsto_subtype_rng]
      have h1 := htend0.const_add (-1 : ℝ)
      simpa [seq, ← ht1] using h1
    have hfeq : ∀ k, f (seq k) = g (seq k) := fun k => by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
      exact heq_open (seq k) (by dsimp only [seq]; linarith) (by dsimp only [seq]; linarith)
    exact tendsto_nhds_unique ((hf.tendsto t).comp htend)
      (((hg.tendsto t).comp htend).congr (fun k => (hfeq k).symm))
  · rcases eq_or_lt_of_le t.property.2 with ht2 | ht2
    · let seq : ℕ → ISet := fun k => ⟨1 - (1 : ℝ) / ((k : ℝ) + 2), by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 2) := by positivity
        have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one hk]; linarith
        constructor <;> linarith⟩
      have htend : Tendsto seq atTop (nhds t) := by
        rw [tendsto_subtype_rng]
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub htend0
        simpa [seq, ht2] using h1
      have hfeq : ∀ k, f (seq k) = g (seq k) := fun k => by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
        have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk]; linarith
        exact heq_open (seq k) (by dsimp only [seq]; linarith) (by dsimp only [seq]; linarith)
      exact tendsto_nhds_unique ((hf.tendsto t).comp htend)
        (((hg.tendsto t).comp htend).congr (fun k => (hfeq k).symm))
    · exact heq_open t ht1 ht2

def validTriple (m n k : ℕ) : Prop :=
  m ≤ n + k ∧ n ≤ m + k ∧ k ≤ m + n ∧ (m + n + k) % 2 = 0

instance (m n k : ℕ) : Decidable (validTriple m n k) := by
  unfold validTriple; infer_instance

noncomputable def coeffMul (m n k : ℕ) : ℝ :=
  if validTriple m n k then ((k : ℝ) + 1) / (((m : ℝ) + 1) * ((n : ℝ) + 1)) else 0

lemma coeffMul_nonneg (m n k : ℕ) : 0 ≤ coeffMul m n k := by
  dsimp only [coeffMul]; split_ifs <;> positivity

lemma coeffMul_eq_zero_of_gt {m n k : ℕ} (h : m + n < k) : coeffMul m n k = 0 := by
  dsimp only [coeffMul, validTriple]
  rw [if_neg]; omega

lemma sum_validTriple_eq_range (m n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + n + 1), (if validTriple m n k then f k else 0) =
      ∑ r ∈ Finset.range (min m n + 1), f (m + n - 2 * r) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => (m + n - k) / 2) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨_, h1, h2, h3, h4⟩ := hk
    rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    obtain ⟨_, _, _, _, h4₁⟩ := hk₁
    obtain ⟨_, _, _, _, h4₂⟩ := hk₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    refine ⟨m + n - 2 * r, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by unfold validTriple; omega⟩
    · omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨_, _, _, _, h4⟩ := hk
    congr 1; omega

lemma tsum_coeffMul_eq_one (m n : ℕ) : ∑' k : ℕ, coeffMul m n k = 1 := by
  rw [tsum_eq_sum (s := Finset.range (m + n + 1)) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    exact coeffMul_eq_zero_of_gt (by omega))]
  dsimp only [coeffMul]
  rw [sum_validTriple_eq_range m n (fun k => ((k : ℝ) + 1) / (((m : ℝ) + 1) * ((n : ℝ) + 1)))]
  rw [← Finset.sum_div]
  have hsum : ∑ r ∈ Finset.range (min m n + 1), (((m + n - 2 * r : ℕ) : ℝ) + 1) =
      ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
    have hnat : ∀ K : ℕ, K ≤ min m n + 1 →
        ∑ r ∈ Finset.range K, (((m + n - 2 * r : ℕ) : ℝ) + 1) =
          (K : ℝ) * ((m : ℝ) + (n : ℝ) + 2 - (K : ℝ)) := by
      intro K
      induction K with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega)]
        have hle : 2 * k ≤ m + n := by omega
        rw [Nat.cast_sub hle]
        push_cast; ring
    rw [hnat (min m n + 1) le_rfl]
    rcases le_total m n with h | h
    · rw [min_eq_left h]; push_cast; ring
    · rw [min_eq_right h]; push_cast; ring
  rw [hsum, div_self (by positivity)]

lemma tsum_coeffMul_div_le (m n : ℕ) :
    ∑' k : ℕ, coeffMul m n k / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
  rw [tsum_eq_sum (s := Finset.range (m + n + 1)) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [coeffMul_eq_zero_of_gt (by omega), zero_div])]
  have hterm : ∀ k ∈ Finset.range (m + n + 1),
      coeffMul m n k / ((k : ℝ) + 1) =
        if validTriple m n k then 1 / (((m : ℝ) + 1) * ((n : ℝ) + 1)) else 0 := by
    intro k _
    dsimp only [coeffMul]
    split_ifs
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    · simp
  rw [Finset.sum_congr rfl hterm, sum_validTriple_eq_range]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmin : ((min m n : ℝ) + 1) ≤ (m : ℝ) + 1 := by
    have : min m n ≤ m := min_le_left m n
    exact_mod_cast Nat.add_le_add_right this 1
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  push_cast
  nlinarith

lemma eFun_mul_eFun (m n : ℕ) (t : ISet) :
    eFun m t * eFun n t = ∑' k : ℕ, coeffMul m n k * eFun k t := by
  rw [tsum_eq_sum (s := Finset.range (m + n + 1)) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [coeffMul_eq_zero_of_gt (by omega), zero_mul])]
  have hterm : ∀ k ∈ Finset.range (m + n + 1),
      coeffMul m n k * eFun k t =
        if validTriple m n k then UFun k t / (((m : ℝ) + 1) * ((n : ℝ) + 1)) else 0 := by
    intro k _
    dsimp only [coeffMul, eFun]
    split_ifs
    · have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    · simp
  rw [Finset.sum_congr rfl hterm, sum_validTriple_eq_range, ← Finset.sum_div, ← U_mul_U m n t]
  dsimp only [eFun]
  rw [div_mul_div_comm]

noncomputable def bmul (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' m : ℕ, ∑' n : ℕ, coeffMul m n k * a m * b n

lemma coeffMul_le_succ (m n k : ℕ) : coeffMul m n k ≤ (k : ℝ) + 1 := by
  dsimp only [coeffMul]; split_ifs
  · exact div_le_self (by positivity) (by nlinarith)
  · positivity

lemma summable_bmul_inner {a b : ℕ → ℝ} (hb : IsL1 b) (k m : ℕ) :
    Summable (fun n => |coeffMul m n k * a m * b n|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    (hb.mul_left (|a m| * ((k : ℝ) + 1)))
  rw [abs_mul, abs_mul, abs_of_nonneg (coeffMul_nonneg m n k)]
  have hc := coeffMul_le_succ m n k
  have h1 : coeffMul m n k * |a m| ≤ ((k : ℝ) + 1) * |a m| :=
    mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b n))
  linarith

lemma summable_bmul_abs_inner {a b : ℕ → ℝ} (hb : IsL1 b) (k m : ℕ) :
    Summable (fun n => coeffMul m n k * |a m| * |b n|) := by
  have h := summable_bmul_inner (a := a) hb k m
  refine h.congr fun n => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (coeffMul_nonneg m n k)]

lemma summable_bmul_abs_outer {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (k : ℕ) :
    Summable (fun m : ℕ => ∑' n : ℕ, coeffMul m n k * |a m| * |b n|) := by
  refine Summable.of_nonneg_of_le
    (fun m => tsum_nonneg (fun n => mul_nonneg (mul_nonneg (coeffMul_nonneg m n k) (abs_nonneg _)) (abs_nonneg _)))
    (fun m => ?_) (ha.mul_right (((k : ℝ) + 1) * l1Norm b))
  have hinner := summable_bmul_abs_inner (a := a) hb k m
  have hle : ∀ n, coeffMul m n k * |a m| * |b n| ≤ ((k : ℝ) + 1) * |a m| * |b n| := fun n => by
    have hc := coeffMul_le_succ m n k
    have h1 : coeffMul m n k * |a m| ≤ ((k : ℝ) + 1) * |a m| :=
      mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  calc
    ∑' n, coeffMul m n k * |a m| * |b n|
      ≤ ∑' n, (((k : ℝ) + 1) * |a m| * |b n|) :=
        hinner.tsum_le_tsum hle (by simpa [mul_assoc] using hb.mul_left (((k : ℝ) + 1) * |a m|))
    _ = |a m| * (((k : ℝ) + 1) * l1Norm b) := by
        simp_rw [mul_assoc]; rw [tsum_mul_left, tsum_mul_left]; dsimp only [l1Norm]; ring

lemma isL1_and_l1Norm_bmul {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    IsL1 (bmul a b) ∧ l1Norm (bmul a b) ≤ l1Norm a * l1Norm b := by
  have henn : ∑' k : ℕ, ENNReal.ofReal |bmul a b k| ≤ ENNReal.ofReal (l1Norm a * l1Norm b) := by
    have hpt : ∀ k : ℕ, ENNReal.ofReal |bmul a b k| ≤
        ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (coeffMul m n k * |a m| * |b n|) := by
      intro k
      have hm_le : ∀ m : ℕ, |∑' n : ℕ, coeffMul m n k * a m * b n| ≤
          ∑' n : ℕ, coeffMul m n k * |a m| * |b n| := fun m => by
        have h1 : (fun n => |coeffMul m n k * a m * b n|) =
            fun n => coeffMul m n k * |a m| * |b n| := by
          ext n; rw [abs_mul, abs_mul, abs_of_nonneg (coeffMul_nonneg m n k)]
        rw [← h1]
        exact abs_tsum_le_tsum_abs (summable_bmul_inner hb k m)
      have hm_sum := summable_bmul_abs_outer ha hb k
      have habs_k : |bmul a b k| ≤ ∑' m : ℕ, ∑' n : ℕ, coeffMul m n k * |a m| * |b n| := by
        have hm_abs : Summable (fun m => |∑' n : ℕ, coeffMul m n k * a m * b n|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hm_le hm_sum
        exact le_trans (abs_tsum_le_tsum_abs hm_abs) (hm_abs.tsum_le_tsum hm_le hm_sum)
      calc
        ENNReal.ofReal |bmul a b k|
          ≤ ENNReal.ofReal (∑' m : ℕ, ∑' n : ℕ, coeffMul m n k * |a m| * |b n|) :=
            ENNReal.ofReal_le_ofReal habs_k
        _ = ∑' m : ℕ, ENNReal.ofReal (∑' n : ℕ, coeffMul m n k * |a m| * |b n|) :=
            ENNReal.ofReal_tsum_of_nonneg (fun m => tsum_nonneg (fun n =>
              mul_nonneg (mul_nonneg (coeffMul_nonneg m n k) (abs_nonneg _)) (abs_nonneg _))) hm_sum
        _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (coeffMul m n k * |a m| * |b n|) := by
            congr 1; ext m
            exact ENNReal.ofReal_tsum_of_nonneg (fun n =>
              mul_nonneg (mul_nonneg (coeffMul_nonneg m n k) (abs_nonneg _)) (abs_nonneg _))
              (summable_bmul_abs_inner hb k m)
    calc
      ∑' k : ℕ, ENNReal.ofReal |bmul a b k|
        ≤ ∑' k : ℕ, ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (coeffMul m n k * |a m| * |b n|) :=
          ENNReal.tsum_le_tsum hpt
      _ = ∑' m : ℕ, ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (coeffMul m n k * |a m| * |b n|) :=
          ENNReal.tsum_comm
      _ = ∑' m : ℕ, ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal (coeffMul m n k * |a m| * |b n|) := by
          congr 1; ext m; exact ENNReal.tsum_comm
      _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (|a m| * |b n|) := by
          congr 1; ext m; congr 1; ext n
          simp_rw [mul_assoc, ENNReal.ofReal_mul (coeffMul_nonneg m n _)]
          rw [ENNReal.tsum_mul_right]
          have hc_sum : Summable (fun k => coeffMul m n k) :=
            summable_of_ne_finset_zero (s := Finset.range (m + n + 1)) fun k hk =>
              coeffMul_eq_zero_of_gt (by rw [Finset.mem_range, not_lt] at hk; omega)
          rw [← ENNReal.ofReal_tsum_of_nonneg (coeffMul_nonneg m n) hc_sum, tsum_coeffMul_eq_one,
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (l1Norm a * l1Norm b) := by
          have hinner : ∀ m, ∑' n : ℕ, ENNReal.ofReal (|a m| * |b n|) =
              ENNReal.ofReal (|a m| * l1Norm b) := fun m => by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hb.mul_left |a m|), tsum_mul_left]
            rfl
          simp_rw [hinner]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (abs_nonneg _) (l1Norm_nonneg _))
            (ha.mul_right (l1Norm b)), tsum_mul_right]
          rfl
  have hlt : ∑' k : ℕ, ENNReal.ofReal |bmul a b k| ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn
  have hsum : IsL1 (bmul a b) :=
    ENNReal.summable_toReal hlt |>.congr (fun k => ENNReal.toReal_ofReal (abs_nonneg _))
  have hle : l1Norm (bmul a b) ≤ l1Norm a * l1Norm b := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rw [ENNReal.toReal_ofReal (mul_nonneg (l1Norm_nonneg a) (l1Norm_nonneg b))] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg (fun _ => abs_nonneg _))] at h1
    exact h1
  exact ⟨hsum, hle⟩

lemma isL1_bmul {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) : IsL1 (bmul a b) :=
  (isL1_and_l1Norm_bmul ha hb).1

lemma l1Norm_bmul_le {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    l1Norm (bmul a b) ≤ l1Norm a * l1Norm b :=
  (isL1_and_l1Norm_bmul ha hb).2

private lemma summable_bmul_outer_raw {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (k : ℕ) :
    Summable (fun m : ℕ => ∑' n : ℕ, coeffMul m n k * a m * b n) := by
  refine Summable.of_norm_bounded (summable_bmul_abs_outer ha hb k) fun m => ?_
  refine le_trans (norm_tsum_le_tsum_norm (f := fun n => coeffMul m n k * a m * b n)
    (by simpa [Real.norm_eq_abs] using summable_bmul_inner (a := a) hb k m)) ?_
  exact le_of_eq (tsum_congr fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (coeffMul_nonneg m n k)])

private lemma bmul_sub_left_raw {a₁ a₂ b : ℕ → ℝ} (ha₁ : IsL1 a₁) (ha₂ : IsL1 a₂) (hb : IsL1 b) (k : ℕ) :
    bmul (fun m => a₁ m - a₂ m) b k = bmul a₁ b k - bmul a₂ b k := by
  dsimp only [bmul]
  have hinner : ∀ m : ℕ, (∑' n : ℕ, coeffMul m n k * (a₁ m - a₂ m) * b n) =
      (∑' n : ℕ, coeffMul m n k * a₁ m * b n) - (∑' n : ℕ, coeffMul m n k * a₂ m * b n) := fun m => by
    have hrew : (fun n => coeffMul m n k * (a₁ m - a₂ m) * b n) =
        fun n => coeffMul m n k * a₁ m * b n - coeffMul m n k * a₂ m * b n := by ext n; ring
    rw [hrew]
    exact ((summable_bmul_inner (a := a₁) hb k m).of_abs).tsum_sub
      ((summable_bmul_inner (a := a₂) hb k m).of_abs)
  simp_rw [hinner]
  exact (summable_bmul_outer_raw ha₁ hb k).tsum_sub (summable_bmul_outer_raw ha₂ hb k)

private lemma bmul_sub_right_raw {a b₁ b₂ : ℕ → ℝ} (ha : IsL1 a) (hb₁ : IsL1 b₁) (hb₂ : IsL1 b₂) (k : ℕ) :
    bmul a (fun n => b₁ n - b₂ n) k = bmul a b₁ k - bmul a b₂ k := by
  dsimp only [bmul]
  have hinner : ∀ m : ℕ, (∑' n : ℕ, coeffMul m n k * a m * (b₁ n - b₂ n)) =
      (∑' n : ℕ, coeffMul m n k * a m * b₁ n) - (∑' n : ℕ, coeffMul m n k * a m * b₂ n) := fun m => by
    have hrew : (fun n => coeffMul m n k * a m * (b₁ n - b₂ n)) =
        fun n => coeffMul m n k * a m * b₁ n - coeffMul m n k * a m * b₂ n := by ext n; ring
    rw [hrew]
    exact ((summable_bmul_inner (a := a) hb₁ k m).of_abs).tsum_sub
      ((summable_bmul_inner (a := a) hb₂ k m).of_abs)
  simp_rw [hinner]
  exact (summable_bmul_outer_raw ha hb₁ k).tsum_sub (summable_bmul_outer_raw ha hb₂ k)

private lemma evalB_bmul_fin {a b : ℕ → ℝ} {M : ℕ}
    (ha : ∀ m, M ≤ m → a m = 0) (hb : ∀ n, M ≤ n → b n = 0) (t : ISet) :
    evalB (bmul a b) t = evalB a t * evalB b t := by
  have hbmul_eq : ∀ k : ℕ, bmul a b k =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, coeffMul m n k * a m * b n := fun k => by
    dsimp only [bmul]
    rw [tsum_eq_sum (s := Finset.range M) (fun m hm => by
      rw [Finset.mem_range, not_lt] at hm
      simp [ha m hm])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tsum_eq_sum (s := Finset.range M) (fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      simp [hb n hn])]
  have hbmul_zero : ∀ k : ℕ, 2 * M ≤ k → bmul a b k = 0 := fun k hk => by
    rw [hbmul_eq k]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_range] at hm hn
    rw [coeffMul_eq_zero_of_gt (by omega)]; ring
  dsimp only [evalB]
  rw [tsum_eq_sum (s := Finset.range (2 * M)) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [hbmul_zero k hk, zero_mul])]
  rw [tsum_eq_sum (s := Finset.range M) (fun m hm => by
    rw [Finset.mem_range, not_lt] at hm; rw [ha m hm, zero_mul])]
  rw [tsum_eq_sum (s := Finset.range M) (fun n hn => by
    rw [Finset.mem_range, not_lt] at hn; rw [hb n hn, zero_mul])]
  simp_rw [hbmul_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : ∀ m ∈ Finset.range M,
      (∑ k ∈ Finset.range (2 * M), ∑ n ∈ Finset.range M, coeffMul m n k * a m * b n * eFun k t) =
      ∑ n ∈ Finset.range M, (a m * eFun m t) * (b n * eFun n t) := fun m hm => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hm hn
    have hpull : (∑ k ∈ Finset.range (2 * M), coeffMul m n k * a m * b n * eFun k t) =
        (a m * b n) * (∑ k ∈ Finset.range (2 * M), coeffMul m n k * eFun k t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    have htsum : (∑ k ∈ Finset.range (2 * M), coeffMul m n k * eFun k t) = eFun m t * eFun n t := by
      rw [eFun_mul_eFun m n t, tsum_eq_sum (s := Finset.range (2 * M)) (fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        rw [coeffMul_eq_zero_of_gt (by omega), zero_mul])]
    rw [htsum]; ring
  rw [Finset.sum_congr rfl hswap]
  simp_rw [← Finset.mul_sum]

lemma evalB_bmul {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (t : ISet) :
    evalB (bmul a b) t = evalB a t * evalB b t := by
  let trunc : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f M k => if k < M then f k else 0
  let tail : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f M k => f k - trunc f M k
  have htrunc_l1 : ∀ (f : ℕ → ℝ) (M : ℕ), IsL1 (trunc f M) := fun f M =>
    isL1_of_fin_supp M (fun k hk => by dsimp only [trunc]; rw [if_neg (not_lt.mpr hk)])
  have htrunc_le : ∀ {f : ℕ → ℝ}, IsL1 f → ∀ M : ℕ, l1Norm (trunc f M) ≤ l1Norm f := fun hf M => by
    refine (htrunc_l1 _ M).tsum_le_tsum (fun k => ?_) hf
    dsimp only [trunc]; split_ifs
    · exact le_rfl
    · simp [abs_nonneg]
  have htail_tendsto : ∀ {f : ℕ → ℝ}, IsL1 f →
      Tendsto (fun M => l1Norm (tail f M)) atTop (nhds 0) := fun {f} hf => by
    have heq : ∀ M : ℕ, l1Norm (tail f M) = l1Norm f - ∑ k ∈ Finset.range M, |f k| := fun M => by
      have h1 : ∀ k : ℕ, |tail f M k| + |trunc f M k| = |f k| := fun k => by
        dsimp only [tail, trunc]; split_ifs <;> simp
      have hsum : l1Norm (tail f M) + l1Norm (trunc f M) = l1Norm f := by
        dsimp only [l1Norm]
        rw [← (isL1_sub hf (htrunc_l1 f M)).tsum_add (htrunc_l1 f M)]
        exact tsum_congr h1
      have htr : l1Norm (trunc f M) = ∑ k ∈ Finset.range M, |f k| := by
        dsimp only [l1Norm]
        rw [tsum_eq_sum (s := Finset.range M) (fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          dsimp only [trunc]; rw [if_neg (not_lt.mpr hk), abs_zero])]
        refine Finset.sum_congr rfl fun k hk => by
          rw [Finset.mem_range] at hk
          dsimp only [trunc]; rw [if_pos hk]
      linarith
    simp_rw [heq]
    have h0 := (tendsto_const_nhds (x := l1Norm f)).sub hf.hasSum.tendsto_sum_nat
    simpa [l1Norm] using h0
  have hbound : ∀ M : ℕ, |evalB (bmul a b) t - evalB a t * evalB b t| ≤
      2 * (l1Norm (tail a M) * l1Norm b + l1Norm a * l1Norm (tail b M)) := fun M => by
    set aM := trunc a M
    set bM := trunc b M
    have haM : IsL1 aM := htrunc_l1 a M
    have hbM : IsL1 bM := htrunc_l1 b M
    have hta : IsL1 (tail a M) := isL1_sub ha haM
    have htb : IsL1 (tail b M) := isL1_sub hb hbM
    have hfin : evalB (bmul aM bM) t = evalB aM t * evalB bM t :=
      evalB_bmul_fin (fun m hm => by dsimp only [aM, trunc]; rw [if_neg (not_lt.mpr hm)])
        (fun n hn => by dsimp only [bM, trunc]; rw [if_neg (not_lt.mpr hn)]) t
    have hdiff_seq : (fun k => bmul a b k - bmul aM bM k) =
        fun k => bmul (tail a M) b k + bmul aM (tail b M) k := by
      ext k
      rw [bmul_sub_left_raw ha haM hb k, bmul_sub_right_raw haM hb hbM k]
      ring
    have hpart1 : |evalB (bmul a b) t - evalB (bmul aM bM) t| ≤
        l1Norm (tail a M) * l1Norm b + l1Norm a * l1Norm (tail b M) := by
      rw [← evalB_sub (isL1_bmul ha hb) (isL1_bmul haM hbM), hdiff_seq]
      have h1 := abs_evalB_le (isL1_add (isL1_bmul hta hb) (isL1_bmul haM htb)) t
      have h2 := l1Norm_add_le (isL1_bmul hta hb) (isL1_bmul haM htb)
      have h3 := l1Norm_bmul_le hta hb
      have h4 := l1Norm_bmul_le haM htb
      have h5 := htrunc_le ha M
      nlinarith [l1Norm_nonneg (tail b M)]
    have hpart2 : |evalB aM t * evalB bM t - evalB a t * evalB b t| ≤
        l1Norm (tail a M) * l1Norm b + l1Norm a * l1Norm (tail b M) := by
      have hid : evalB aM t * evalB bM t - evalB a t * evalB b t =
          -(evalB (tail a M) t * evalB b t) - evalB aM t * evalB (tail b M) t := by
        dsimp only [tail]
        rw [evalB_sub ha haM, evalB_sub hb hbM]; ring
      rw [hid]
      have htri := abs_sub (-(evalB (tail a M) t * evalB b t)) (evalB aM t * evalB (tail b M) t)
      rw [abs_neg, abs_mul, abs_mul] at htri
      have h1 := abs_evalB_le hta t
      have h2 := abs_evalB_le hb t
      have h3 := abs_evalB_le haM t
      have h4 := abs_evalB_le htb t
      have h5 := htrunc_le ha M
      nlinarith [abs_nonneg (evalB (tail a M) t), abs_nonneg (evalB b t),
        abs_nonneg (evalB aM t), abs_nonneg (evalB (tail b M) t),
        l1Norm_nonneg (tail a M), l1Norm_nonneg b, l1Norm_nonneg aM, l1Norm_nonneg (tail b M)]
    have htri0 := abs_sub_le (evalB (bmul a b) t) (evalB (bmul aM bM) t) (evalB a t * evalB b t)
    rw [hfin] at htri0 hpart1
    linarith
  have htend_rhs : Tendsto (fun M => 2 * (l1Norm (tail a M) * l1Norm b + l1Norm a * l1Norm (tail b M)))
      atTop (nhds 0) := by
    have h1 := (htail_tendsto ha).mul_const (l1Norm b)
    have h2 := (htail_tendsto hb).const_mul (l1Norm a)
    have h3 := (h1.add h2).const_mul (2 : ℝ)
    simpa using h3
  have hle0 : |evalB (bmul a b) t - evalB a t * evalB b t| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_rhs hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

def oneSeq : ℕ → ℝ := fun k => if k = 0 then 1 else 0

lemma isL1_oneSeq : IsL1 oneSeq :=
  isL1_of_fin_supp 1 (fun j hj => by dsimp only [oneSeq]; rw [if_neg (by omega)])

lemma l1Norm_oneSeq : l1Norm oneSeq = 1 := by
  rw [l1Norm_eq_finset_sum 1 (fun j hj => by dsimp only [oneSeq]; rw [if_neg (by omega)])]
  simp [oneSeq]

lemma evalB_oneSeq (t : ISet) : evalB oneSeq t = 1 := by
  dsimp only [evalB, oneSeq]
  rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
  simp [eFun, UFun]

lemma bmul_comm {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) : bmul a b = bmul b a :=
  eq_of_evalB_eq (isL1_bmul ha hb) (isL1_bmul hb ha) fun t => by
    rw [evalB_bmul ha hb, evalB_bmul hb ha, mul_comm]

lemma bmul_assoc {a b c : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) (hc : IsL1 c) :
    bmul (bmul a b) c = bmul a (bmul b c) :=
  eq_of_evalB_eq (isL1_bmul (isL1_bmul ha hb) hc) (isL1_bmul ha (isL1_bmul hb hc)) fun t => by
    rw [evalB_bmul (isL1_bmul ha hb) hc, evalB_bmul ha hb, evalB_bmul ha (isL1_bmul hb hc),
      evalB_bmul hb hc, mul_assoc]

lemma bmul_one_left {a : ℕ → ℝ} (ha : IsL1 a) : bmul oneSeq a = a :=
  eq_of_evalB_eq (isL1_bmul isL1_oneSeq ha) ha fun t => by
    rw [evalB_bmul isL1_oneSeq ha, evalB_oneSeq, one_mul]

lemma bmul_one_right {a : ℕ → ℝ} (ha : IsL1 a) : bmul a oneSeq = a := by
  rw [bmul_comm ha isL1_oneSeq, bmul_one_left ha]

lemma bmul_add_left {a₁ a₂ b : ℕ → ℝ} (ha₁ : IsL1 a₁) (ha₂ : IsL1 a₂) (hb : IsL1 b) :
    bmul (fun j => a₁ j + a₂ j) b = fun j => bmul a₁ b j + bmul a₂ b j :=
  eq_of_evalB_eq (isL1_bmul (isL1_add ha₁ ha₂) hb) (isL1_add (isL1_bmul ha₁ hb) (isL1_bmul ha₂ hb)) fun t => by
    rw [evalB_bmul (isL1_add ha₁ ha₂) hb, evalB_add ha₁ ha₂, evalB_add (isL1_bmul ha₁ hb) (isL1_bmul ha₂ hb),
      evalB_bmul ha₁ hb, evalB_bmul ha₂ hb, add_mul]

lemma bmul_add_right {a b₁ b₂ : ℕ → ℝ} (ha : IsL1 a) (hb₁ : IsL1 b₁) (hb₂ : IsL1 b₂) :
    bmul a (fun j => b₁ j + b₂ j) = fun j => bmul a b₁ j + bmul a b₂ j :=
  eq_of_evalB_eq (isL1_bmul ha (isL1_add hb₁ hb₂)) (isL1_add (isL1_bmul ha hb₁) (isL1_bmul ha hb₂)) fun t => by
    rw [evalB_bmul ha (isL1_add hb₁ hb₂), evalB_add hb₁ hb₂, evalB_add (isL1_bmul ha hb₁) (isL1_bmul ha hb₂),
      evalB_bmul ha hb₁, evalB_bmul ha hb₂, mul_add]

lemma bmul_sub_left {a₁ a₂ b : ℕ → ℝ} (ha₁ : IsL1 a₁) (ha₂ : IsL1 a₂) (hb : IsL1 b) :
    bmul (fun j => a₁ j - a₂ j) b = fun j => bmul a₁ b j - bmul a₂ b j :=
  eq_of_evalB_eq (isL1_bmul (isL1_sub ha₁ ha₂) hb) (isL1_sub (isL1_bmul ha₁ hb) (isL1_bmul ha₂ hb)) fun t => by
    rw [evalB_bmul (isL1_sub ha₁ ha₂) hb, evalB_sub ha₁ ha₂, evalB_sub (isL1_bmul ha₁ hb) (isL1_bmul ha₂ hb),
      evalB_bmul ha₁ hb, evalB_bmul ha₂ hb, sub_mul]

lemma bmul_sub_right {a b₁ b₂ : ℕ → ℝ} (ha : IsL1 a) (hb₁ : IsL1 b₁) (hb₂ : IsL1 b₂) :
    bmul a (fun j => b₁ j - b₂ j) = fun j => bmul a b₁ j - bmul a b₂ j :=
  eq_of_evalB_eq (isL1_bmul ha (isL1_sub hb₁ hb₂)) (isL1_sub (isL1_bmul ha hb₁) (isL1_bmul ha hb₂)) fun t => by
    rw [evalB_bmul ha (isL1_sub hb₁ hb₂), evalB_sub hb₁ hb₂, evalB_sub (isL1_bmul ha hb₁) (isL1_bmul ha hb₂),
      evalB_bmul ha hb₁, evalB_bmul ha hb₂, mul_sub]

lemma bmul_smul_left (c : ℝ) {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    bmul (fun j => c * a j) b = fun j => c * bmul a b j :=
  eq_of_evalB_eq (isL1_bmul (isL1_smul c ha) hb) (isL1_smul c (isL1_bmul ha hb)) fun t => by
    rw [evalB_bmul (isL1_smul c ha) hb, evalB_smul, evalB_smul, evalB_bmul ha hb, mul_assoc]

lemma bmul_smul_right (c : ℝ) {a b : ℕ → ℝ} (ha : IsL1 a) (hb : IsL1 b) :
    bmul a (fun j => c * b j) = fun j => c * bmul a b j := by
  rw [bmul_comm ha (isL1_smul c hb), bmul_smul_left c hb ha, bmul_comm hb ha]

noncomputable def bpow (a : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => oneSeq
  | n + 1 => bmul a (bpow a n)

lemma isL1_bpow {a : ℕ → ℝ} (ha : IsL1 a) : ∀ n, IsL1 (bpow a n)
  | 0 => isL1_oneSeq
  | n + 1 => isL1_bmul ha (isL1_bpow ha n)

lemma l1Norm_bpow_le {a : ℕ → ℝ} (ha : IsL1 a) : ∀ n, l1Norm (bpow a n) ≤ l1Norm a ^ n
  | 0 => by simp [bpow, l1Norm_oneSeq]
  | n + 1 => by
    calc l1Norm (bpow a (n + 1))
        ≤ l1Norm a * l1Norm (bpow a n) := l1Norm_bmul_le ha (isL1_bpow ha n)
      _ ≤ l1Norm a * l1Norm a ^ n := mul_le_mul_of_nonneg_left (l1Norm_bpow_le ha n) (l1Norm_nonneg a)
      _ = l1Norm a ^ (n + 1) := by rw [pow_succ']

lemma evalB_bpow {a : ℕ → ℝ} (ha : IsL1 a) (t : ISet) :
    ∀ n, evalB (bpow a n) t = (evalB a t) ^ n
  | 0 => by simp [bpow, evalB_oneSeq]
  | n + 1 => by
    rw [bpow, evalB_bmul ha (isL1_bpow ha n), evalB_bpow ha t n, pow_succ']

/-! ### Section 4: Diagonal Inverse Operator S_op and Tail Contraction Lemma -/

noncomputable def S_op (a : ℕ → ℝ) (k : ℕ) : ℝ := a k / ((k : ℝ) + 1)

lemma isL1_S_op {a : ℕ → ℝ} (ha : IsL1 a) : IsL1 (S_op a) := by
  refine (l1Norm_mono ha fun k => ?_).1
  dsimp only [S_op]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  exact div_le_self (abs_nonneg _) (by linarith)

lemma l1Norm_S_op_le {a : ℕ → ℝ} (ha : IsL1 a) : l1Norm (S_op a) ≤ l1Norm a := by
  refine (l1Norm_mono ha fun k => ?_).2
  dsimp only [S_op]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  exact div_le_self (abs_nonneg _) (by linarith)

lemma S_op_add (a b : ℕ → ℝ) : S_op (fun k => a k + b k) = fun k => S_op a k + S_op b k := by
  ext k; dsimp only [S_op]; ring

lemma S_op_sub (a b : ℕ → ℝ) : S_op (fun k => a k - b k) = fun k => S_op a k - S_op b k := by
  ext k; dsimp only [S_op]; ring

lemma S_op_smul (c : ℝ) (a : ℕ → ℝ) : S_op (fun k => c * a k) = fun k => c * S_op a k := by
  ext k; dsimp only [S_op]; ring

private lemma ofReal_S_op_bmul_le {q u : ℕ → ℝ} (hq : IsL1 q) (hu : IsL1 u) (k : ℕ) :
    ENNReal.ofReal |S_op (bmul q u) k| ≤
      ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal ((coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  dsimp only [S_op]
  rw [abs_div, abs_of_pos hk_pos]
  have hm_le : ∀ m : ℕ, |∑' n : ℕ, coeffMul m n k * q m * u n| ≤
      ∑' n : ℕ, coeffMul m n k * |q m| * |u n| := fun m => by
    have h1 : (fun n => |coeffMul m n k * q m * u n|) =
        fun n => coeffMul m n k * |q m| * |u n| := by
      ext n; rw [abs_mul, abs_mul, abs_of_nonneg (coeffMul_nonneg m n k)]
    rw [← h1]; exact abs_tsum_le_tsum_abs (summable_bmul_inner hu k m)
  have hm_sum := summable_bmul_abs_outer hq hu k
  have habs_k : |bmul q u k| / ((k : ℝ) + 1) ≤
      ∑' m : ℕ, ∑' n : ℕ, (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n| := by
    have hm_abs : Summable (fun m => |∑' n : ℕ, coeffMul m n k * q m * u n|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hm_le hm_sum
    have h1 : |bmul q u k| ≤ ∑' m : ℕ, ∑' n : ℕ, coeffMul m n k * |q m| * |u n| :=
      le_trans (abs_tsum_le_tsum_abs hm_abs) (hm_abs.tsum_le_tsum hm_le hm_sum)
    have h2 := div_le_div_of_nonneg_right h1 hk_pos.le
    rw [← tsum_div_const] at h2
    refine le_trans h2 (le_of_eq ?_)
    congr 1; ext m
    rw [← tsum_div_const]
    congr 1; ext n; ring
  have hm_sum_div : Summable (fun m : ℕ => ∑' n : ℕ, (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) := by
    have hrew : (fun m => ∑' n : ℕ, (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) =
        fun m => (∑' n : ℕ, coeffMul m n k * |q m| * |u n|) / ((k : ℝ) + 1) := by
      ext m; rw [← tsum_div_const]; congr 1; ext n; ring
    rw [hrew]; exact hm_sum.div_const _
  calc
    ENNReal.ofReal (|bmul q u k| / ((k : ℝ) + 1))
      ≤ ENNReal.ofReal (∑' m : ℕ, ∑' n : ℕ, (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) :=
        ENNReal.ofReal_le_ofReal habs_k
    _ = ∑' m : ℕ, ENNReal.ofReal (∑' n : ℕ, (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) :=
        ENNReal.ofReal_tsum_of_nonneg (fun m => tsum_nonneg (fun n =>
          mul_nonneg (mul_nonneg (div_nonneg (coeffMul_nonneg m n k) hk_pos.le) (abs_nonneg _)) (abs_nonneg _)))
          hm_sum_div
    _ = ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal ((coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) := by
        congr 1; ext m
        have hinner : Summable (fun n => (coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|) :=
          ((summable_bmul_abs_inner hu k m).div_const ((k : ℝ) + 1)).congr (fun n => by ring)
        exact ENNReal.ofReal_tsum_of_nonneg (fun n =>
          mul_nonneg (mul_nonneg (div_nonneg (coeffMul_nonneg m n k) hk_pos.le) (abs_nonneg _)) (abs_nonneg _))
          hinner

set_option maxHeartbeats 600000 in
/-- The magic S-operator tail contraction bound:
    if u is supported on modes >= N, then ||S(q * u)||_1 <= (||q||_1 / (N + 1)) * ||u||_1! -/
lemma l1Norm_S_op_bmul_tail {q u : ℕ → ℝ} (hq : IsL1 q) (hu : IsL1 u) (N : ℕ)
    (hu_tail : ∀ n < N, u n = 0) :
    l1Norm (S_op (bmul q u)) ≤ (l1Norm q / ((N : ℝ) + 1)) * l1Norm u := by
  have henn : ∑' k : ℕ, ENNReal.ofReal |S_op (bmul q u) k| ≤
      ENNReal.ofReal ((l1Norm q / ((N : ℝ) + 1)) * l1Norm u) := by
    let g : ℕ → ℕ → ℕ → ENNReal :=
      fun k m n => ENNReal.ofReal ((coeffMul m n k / ((k : ℝ) + 1)) * |q m| * |u n|)
    have hstep1 : ∑' k : ℕ, ENNReal.ofReal |S_op (bmul q u) k| ≤
        ∑' k : ℕ, ∑' m : ℕ, ∑' n : ℕ, g k m n :=
      tsum_le_tsum (ofReal_S_op_bmul_le hq hu)
    have hstep2a : (∑' k : ℕ, ∑' m : ℕ, ∑' n : ℕ, g k m n) =
        ∑' m : ℕ, ∑' k : ℕ, ∑' n : ℕ, g k m n :=
      tsum_comm (f := fun k m => ∑' n : ℕ, g k m n)
    have hstep2b : (∑' m : ℕ, ∑' k : ℕ, ∑' n : ℕ, g k m n) =
        ∑' m : ℕ, ∑' n : ℕ, ∑' k : ℕ, g k m n :=
      tsum_congr fun m => tsum_comm (f := fun k n => g k m n)
    have hstep3 : (∑' m : ℕ, ∑' n : ℕ, ∑' k : ℕ, g k m n) ≤
        ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal ((1 / ((N : ℝ) + 1)) * (|q m| * |u n|)) := by
      refine tsum_le_tsum fun m => tsum_le_tsum fun n => ?_
      by_cases hn : n < N
      · simp [g, hu_tail n hn]
      · have hrew : (fun k : ℕ => g k m n) =
            fun k => ENNReal.ofReal (coeffMul m n k / ((k : ℝ) + 1)) * ENNReal.ofReal (|q m| * |u n|) := by
          ext k
          dsimp only [g]
          rw [mul_assoc, ENNReal.ofReal_mul (div_nonneg (coeffMul_nonneg m n k) (by positivity))]
        rw [hrew, ENNReal.tsum_mul_right, ENNReal.ofReal_mul (by positivity)]
        have hcs : Summable (fun k => coeffMul m n k / ((k : ℝ) + 1)) :=
          summable_of_ne_finset_zero (s := Finset.range (m + n + 1)) fun k hk => by
            rw [Finset.mem_range, not_lt] at hk
            rw [coeffMul_eq_zero_of_gt (by omega), zero_div]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (coeffMul_nonneg m n k) (by positivity)) hcs]
        have hNle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : N ≤ n := not_lt.mp hn
          exact_mod_cast Nat.add_le_add_right this 1
        have hle_r : (∑' k, coeffMul m n k / ((k : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
          le_trans (tsum_coeffMul_div_le m n) (one_div_le_one_div_of_le (by positivity) hNle)
        rw [← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (tsum_nonneg (fun k => div_nonneg (coeffMul_nonneg m n k) (by positivity)))]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle_r (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hstep4 : (∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal ((1 / ((N : ℝ) + 1)) * (|q m| * |u n|))) =
        ENNReal.ofReal ((l1Norm q / ((N : ℝ) + 1)) * l1Norm u) := by
      have hinner : ∀ m, ∑' n : ℕ, ENNReal.ofReal ((1 / ((N : ℝ) + 1)) * (|q m| * |u n|)) =
          ENNReal.ofReal ((|q m| / ((N : ℝ) + 1)) * l1Norm u) := fun m => by
        have hs : Summable (fun n => (1 / ((N : ℝ) + 1)) * (|q m| * |u n|)) :=
          (hu.mul_left |q m|).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left, tsum_mul_left]
        congr 1; dsimp only [l1Norm]; ring
      simp_rw [hinner]
      have hs2 : Summable (fun m => (|q m| / ((N : ℝ) + 1)) * l1Norm u) :=
        (hq.div_const ((N : ℝ) + 1)).mul_right _
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (l1Norm_nonneg u)) hs2,
        tsum_mul_right, tsum_div_const]
      rfl
    exact le_trans hstep1 (le_trans (hstep2a.trans hstep2b).le (le_trans hstep3 hstep4.le))
  have hsum : IsL1 (S_op (bmul q u)) := isL1_S_op (isL1_bmul hq hu)
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => abs_nonneg _)),
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (l1Norm_nonneg q) (by positivity)) (l1Norm_nonneg u))] at h1
  exact h1

/-! ### Section 5: Computable Exact-Integer U-Coefficient Engine -/

def getListI (A : List Int) (k : ℕ) : Int := (A[k]?).getD 0

lemma getListI_eq_zero_of_ge (A : List Int) {k : ℕ} (hk : A.length ≤ k) :
    getListI A k = 0 := by
  dsimp only [getListI]
  rw [List.getElem?_eq_none hk]
  rfl

def dotListAcc (acc : Int) : List Int → List Int → Int
  | x :: xs, y :: ys => dotListAcc (acc + x * y) xs ys
  | _, _ => acc

def revTake (acc : List Int) : ℕ → List Int → List Int
  | 0, _ => acc
  | _, [] => acc
  | n + 1, x :: xs => revTake (x :: acc) n xs

def cCoeffList (a b : List Int) (k : ℕ) : Int :=
  let pos :=
    if k == 0 then dotListAcc 0 a b
    else dotListAcc 0 a (b.drop k) + dotListAcc 0 (a.drop k) b
  let neg :=
    if k < 2 then 0
    else
      let m := k - 2
      let lb := b.length
      if m < lb then dotListAcc 0 a (revTake [] (m + 1) b)
      else dotListAcc 0 (a.drop (m + 1 - lb)) (revTake [] lb b)
  pos - neg

def scanEvenOdd (prev2 prev1 : Int) : List Int → List Int
  | [] => []
  | c :: cs =>
    let cur := c + prev2
    cur :: scanEvenOdd prev1 cur cs

def mkCList (a b : List Int) : ℕ → ℕ → List Int
  | _, 0 => []
  | k, n + 1 => cCoeffList a b k :: mkCList a b (k + 1) n

def umulList (a b : List Int) : List Int :=
  if a.isEmpty || b.isEmpty then []
  else scanEvenOdd 0 0 (mkCList a b 0 (a.length + b.length - 1))

/-- Structurally recursive binary-tree sum (pure kernel reduction, depth <= fuel). -/
def sumTreeFuel : ℕ → (ℕ → Int) → ℕ → ℕ → Int
  | 0, f, lo, len => if len == 0 then 0 else f lo
  | fuel + 1, f, lo, len =>
    if len == 0 then 0
    else if len == 1 then f lo
    else
      let half := len / 2
      sumTreeFuel fuel f lo half + sumTreeFuel fuel f (lo + half) (len - half)

def sumTree (f : ℕ → Int) (lo len : ℕ) : Int := sumTreeFuel 20 f lo len

lemma sumTreeFuel_eq_finset_sum (f : ℕ → Int) :
    ∀ fuel lo len : ℕ, len ≤ 2 ^ fuel →
      sumTreeFuel fuel f lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen
    have : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases this with rfl | rfl <;> simp [sumTreeFuel]
  | succ fuel ih =>
    intro lo len hlen
    dsimp only [sumTreeFuel]
    by_cases h0 : len = 0
    · subst h0; simp
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      rw [h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1; simp
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        rw [h1b]; simp only [Bool.false_eq_true, ↓reduceIte]
        set half := len / 2
        have hhalf1 : half ≤ 2 ^ fuel := by
          have : len ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hlen
          omega
        have hhalf2 : len - half ≤ 2 ^ fuel := by
          have : len ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hlen
          omega
        rw [ih lo half hhalf1, ih (lo + half) (len - half) hhalf2]
        have hsplit : len = half + (len - half) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1; apply Finset.sum_congr rfl; intro i _; congr 1; omega

lemma sumTree_eq_finset_sum (f : ℕ → Int) (lo len : ℕ) (hlen : len ≤ 1048576 := by omega) :
    sumTree f lo len = ∑ i ∈ Finset.range len, f (lo + i) :=
  sumTreeFuel_eq_finset_sum f 20 lo len hlen

lemma dotListAcc_add (acc : Int) (xs ys : List Int) :
    dotListAcc acc xs ys = acc + dotListAcc 0 xs ys := by
  induction xs generalizing acc ys with
  | nil => cases ys <;> simp [dotListAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotListAcc]
    | cons y ys =>
      dsimp only [dotListAcc]
      rw [ih (acc + x * y), ih (0 + x * y)]
      ring

lemma dotListAcc_eq_sum (xs ys : List Int) :
    dotListAcc 0 xs ys = ∑ i ∈ Finset.range (min xs.length ys.length), getListI xs i * getListI ys i := by
  induction xs generalizing ys with
  | nil => simp [dotListAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotListAcc]
    | cons y ys =>
      dsimp only [dotListAcc]
      rw [dotListAcc_add, zero_add, ih ys]
      have hlen : min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 := by
        simp only [List.length_cons]; omega
      rw [hlen, Finset.sum_range_succ']
      simp [getListI, add_comm]

lemma dotListAcc_eq_sum_of_le (xs ys : List Int) {M : ℕ} (hM : min xs.length ys.length ≤ M) :
    dotListAcc 0 xs ys = ∑ i ∈ Finset.range M, getListI xs i * getListI ys i := by
  rw [dotListAcc_eq_sum]
  refine Finset.sum_subset (Finset.range_mono hM) fun i hi hni => ?_
  rw [Finset.mem_range, not_lt] at hni
  rcases le_total xs.length ys.length with h | h
  · rw [min_eq_left h] at hni
    rw [getListI_eq_zero_of_ge xs hni, zero_mul]
  · rw [min_eq_right h] at hni
    rw [getListI_eq_zero_of_ge ys hni, mul_zero]

lemma getListI_drop (xs : List Int) (k i : ℕ) :
    getListI (xs.drop k) i = getListI xs (k + i) := by
  simp [getListI, List.getElem?_drop]

lemma revTake_eq (acc : List Int) (n : ℕ) (xs : List Int) :
    revTake acc n xs = (xs.take n).reverse ++ acc := by
  induction n generalizing acc xs with
  | zero => simp [revTake]
  | succ n ih =>
    cases xs with
    | nil => simp [revTake]
    | cons x xs =>
      simp [revTake, ih]

lemma getListI_revTake (n : ℕ) (xs : List Int) (hn : n ≤ xs.length) (i : ℕ) :
    getListI (revTake [] n xs) i = if i < n then getListI xs (n - 1 - i) else 0 := by
  rw [revTake_eq, List.append_nil]
  have hlen : (xs.take n).reverse.length = n := by simp [Nat.min_eq_left hn]
  by_cases hi : i < n
  · rw [if_pos hi]
    have hi' : i < (xs.take n).reverse.length := by omega
    have hj : n - 1 - i < xs.length := by omega
    dsimp only [getListI]
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
      List.getElem_reverse, List.getElem_take]
    simp only [Option.getD_some]
    congr 1
    simp [Nat.min_eq_left hn]
  · rw [if_neg hi]
    exact getListI_eq_zero_of_ge _ (by omega)

lemma cCoeffList_eq_double_sum (a b : List Int) (k : ℕ) :
    cCoeffList a b k =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        ((if (i + k = j ∨ j + k = i) then getListI a i * getListI b j else 0) -
         (if i + j + 2 = k then getListI a i * getListI b j else 0)) := by
  simp_rw [Finset.sum_sub_distrib]
  dsimp only [cCoeffList]
  congr 1
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, add_zero]
      have hor : ∀ i j : ℕ, (i = j ∨ j = i) ↔ (i = j) := fun i j => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
      simp_rw [hor]
      rw [dotListAcc_eq_sum_of_le a b (min_le_left _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq (Finset.range b.length)]
      by_cases hi : i < b.length
      · rw [if_pos (Finset.mem_range.mpr hi)]
      · rw [if_neg (by rw [Finset.mem_range]; exact hi),
          getListI_eq_zero_of_ge b (not_lt.mp hi), mul_zero]
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : dotListAcc 0 a (b.drop k) =
          ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
            if i + k = j then getListI a i * getListI b j else 0 := by
        rw [dotListAcc_eq_sum_of_le a (b.drop k) (min_le_left _ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getListI_drop, add_comm k i, Finset.sum_ite_eq (Finset.range b.length)]
        by_cases hik : i + k < b.length
        · rw [if_pos (Finset.mem_range.mpr hik)]
        · rw [if_neg (by rw [Finset.mem_range]; exact hik),
            getListI_eq_zero_of_ge b (not_lt.mp hik), mul_zero]
      have h2 : dotListAcc 0 (a.drop k) b =
          ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
            if j + k = i then getListI a i * getListI b j else 0 := by
        rw [Finset.sum_comm, dotListAcc_eq_sum_of_le (a.drop k) b (min_le_right _ _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [getListI_drop, add_comm k j, Finset.sum_ite_eq (Finset.range a.length)]
        by_cases hjk : j + k < a.length
        · rw [if_pos (Finset.mem_range.mpr hjk)]
        · rw [if_neg (by rw [Finset.mem_range]; exact hjk),
            getListI_eq_zero_of_ge a (not_lt.mp hjk), zero_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1e : i + k = j
      · have h2e : ¬ (j + k = i) := by omega
        simp [h1e, h2e]
      · by_cases h2e : j + k = i
        · simp [h1e, h2e]
        · simp [h1e, h2e]
  · by_cases hk2 : k < 2
    · rw [if_pos hk2]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega)]
    · rw [if_neg hk2]
      set m := k - 2
      have hcond : ∀ i j : ℕ, (i + j + 2 = k) ↔ (i + j = m) := fun i j => by omega
      simp_rw [hcond]
      by_cases hmb : m < b.length
      · rw [if_pos hmb]
        rw [dotListAcc_eq_sum_of_le a (revTake [] (m + 1) b) (min_le_left _ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [getListI_revTake (m + 1) b (by omega) i]
        by_cases him : i < m + 1
        · rw [if_pos him]
          have hj : m - i < b.length := by omega
          have heq : m + 1 - 1 - i = m - i := by omega
          rw [heq]
          have hsum_j : ∑ j ∈ Finset.range b.length, (if i + j = m then getListI a i * getListI b j else 0) =
              ∑ j ∈ Finset.range b.length, (if m - i = j then getListI a i * getListI b j else 0) :=
            Finset.sum_congr rfl fun j _ => by congr 1; exact propext (by omega)
          rw [hsum_j, Finset.sum_ite_eq (Finset.range b.length), if_pos (Finset.mem_range.mpr hj)]
        · rw [if_neg him, mul_zero]
          symm; refine Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
      · rw [if_neg hmb]
        by_cases hlb0 : b.length = 0
        · have hb_nil : b = [] := List.eq_nil_of_length_eq_zero hlb0
          subst hb_nil; simp [revTake, dotListAcc]
        · rw [dotListAcc_eq_sum_of_le (a.drop (m + 1 - b.length)) (revTake [] b.length b) (M := b.length) (by
            rw [revTake_eq, List.append_nil, List.length_reverse, List.length_take, Nat.min_self]
            exact min_le_right _ _)]
          rw [Finset.sum_comm]
          have hrew : ∑ i ∈ Finset.range b.length,
                getListI (a.drop (m + 1 - b.length)) i * getListI (revTake [] b.length b) i =
              ∑ j ∈ Finset.range b.length,
                getListI a (m - j) * getListI b j := by
            refine Finset.sum_bij (fun i _ => b.length - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨b.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi; rw [Finset.mem_range] at hi
              rw [getListI_drop, getListI_revTake b.length b le_rfl i, if_pos hi]
              congr 2; omega
          rw [hrew]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hsum_i : ∑ i ∈ Finset.range a.length, (if i + j = m then getListI a i * getListI b j else 0) =
              ∑ i ∈ Finset.range a.length, (if m - j = i then getListI a i * getListI b j else 0) :=
            Finset.sum_congr rfl fun i _ => by congr 1; exact propext (by omega)
          rw [hsum_i, Finset.sum_ite_eq (Finset.range a.length)]
          by_cases hmj : m - j < a.length
          · rw [if_pos (Finset.mem_range.mpr hmj)]
          · rw [if_neg (by rw [Finset.mem_range]; exact hmj),
              getListI_eq_zero_of_ge a (not_lt.mp hmj), zero_mul]

lemma length_mkCList (a b : List Int) (k n : ℕ) : (mkCList a b k n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [mkCList, ih]

lemma getListI_mkCList (a b : List Int) (k₀ n r : ℕ) (hr : r < n) :
    getListI (mkCList a b k₀ n) r = cCoeffList a b (k₀ + r) := by
  induction n generalizing k₀ r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => simp [mkCList, getListI]
    | succ r =>
      dsimp only [mkCList, getListI]
      simp only [List.getElem?_cons_succ]
      change getListI (mkCList a b (k₀ + 1) n) r = _
      rw [ih (k₀ + 1) r (by omega)]
      congr 1; omega

lemma length_scanEvenOdd (p2 p1 : Int) (cs : List Int) :
    (scanEvenOdd p2 p1 cs).length = cs.length := by
  induction cs generalizing p2 p1 with
  | nil => rfl
  | cons c cs ih => simp [scanEvenOdd, ih]

lemma getListI_scanEvenOdd (p2 p1 : Int) (cs : List Int) (k : ℕ) (hk : k < cs.length) :
    getListI (scanEvenOdd p2 p1 cs) k =
      (if k % 2 = 0 then p2 else p1) +
        ∑ r ∈ Finset.range (k + 1), if r % 2 = k % 2 then getListI cs r else 0 := by
  induction cs generalizing p2 p1 k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => simp [scanEvenOdd, getListI]; ring
    | succ k =>
      dsimp only [scanEvenOdd, getListI]
      simp only [List.getElem?_cons_succ]
      change getListI (scanEvenOdd p1 (c + p2) cs) k = _
      rw [ih p1 (c + p2) k (by simpa using hk)]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [getListI, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      have hmod : ∀ r, ((r + 1) % 2 = (k + 1) % 2) ↔ (r % 2 = k % 2) := fun r => by omega
      simp_rw [hmod]
      by_cases hk2 : k % 2 = 0
      · have hk12 : (k + 1) % 2 = 1 := by omega
        have h0ne : ¬ (0 % 2 = 1) := by omega
        simp only [hk2, hk12, h0ne, one_ne_zero, ↓reduceIte, add_zero]
      · have hk12 : (k + 1) % 2 = 0 := by omega
        simp only [hk2, hk12, ↓reduceIte]
        ring

lemma length_umulList (a b : List Int) (ha : a ≠ []) (hb : b ≠ []) :
    (umulList a b).length = a.length + b.length - 1 := by
  dsimp only [umulList]
  have h1 : a.isEmpty = false := List.isEmpty_eq_false_iff.mpr ha
  have h2 : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb
  rw [h1, h2]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rw [length_scanEvenOdd, length_mkCList]

lemma getListI_umulList (a b : List Int) (k : ℕ) :
    getListI (umulList a b) k =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        if validTriple i j k then getListI a i * getListI b j else 0 := by
  by_cases ha : a = []
  · subst ha; simp [umulList, getListI]
  · by_cases hb : b = []
    · subst hb; simp [umulList, getListI]
    · have ha_len : 0 < a.length := List.length_pos_of_ne_nil ha
      have hb_len : 0 < b.length := List.length_pos_of_ne_nil hb
      by_cases hk : k < a.length + b.length - 1
      · have h1 : a.isEmpty = false := List.isEmpty_eq_false_iff.mpr ha
        have h2 : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb
        dsimp only [umulList]
        rw [h1, h2]; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [getListI_scanEvenOdd 0 0 _ k (by rw [length_mkCList]; exact hk)]
        simp only [ite_self, zero_add]
        have hrew : ∀ r ∈ Finset.range (k + 1),
            (if r % 2 = k % 2 then getListI (mkCList a b 0 (a.length + b.length - 1)) r else 0) =
            ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
              if r % 2 = k % 2 then
                ((if (i + r = j ∨ j + r = i) then getListI a i * getListI b j else 0) -
                 (if i + j + 2 = r then getListI a i * getListI b j else 0))
              else 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          by_cases hmod : r % 2 = k % 2
          · rw [if_pos hmod, getListI_mkCList a b 0 (a.length + b.length - 1) r (by omega), zero_add,
              cCoeffList_eq_double_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [if_pos hmod]
          · rw [if_neg hmod]
            symm; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [if_neg hmod]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        set p : Int := getListI a i * getListI b j
        have hsub : ∑ r ∈ Finset.range (k + 1),
            (if r % 2 = k % 2 then ((if (i + r = j ∨ j + r = i) then p else 0) - (if i + j + 2 = r then p else 0)) else 0) =
            (∑ r ∈ Finset.range (k + 1), if (r % 2 = k % 2 ∧ (i + r = j ∨ j + r = i)) then p else 0) -
            (∑ r ∈ Finset.range (k + 1), if (r % 2 = k % 2 ∧ i + j + 2 = r) then p else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hm : r % 2 = k % 2 <;> simp [hm]
        rw [hsub]
        set d : ℕ := if i ≤ j then j - i else i - j
        have hd_eq : ∀ r : ℕ, (i + r = j ∨ j + r = i) ↔ (d = r) := fun r => by
          dsimp only [d]; split_ifs <;> omega
        have hd_mod : d % 2 = (i + j) % 2 := by dsimp only [d]; split_ifs <;> omega
        have hs1 : (∑ r ∈ Finset.range (k + 1), if (r % 2 = k % 2 ∧ (i + r = j ∨ j + r = i)) then p else 0) =
            if (d % 2 = k % 2 ∧ d ≤ k) then p else 0 := by
          have hr1 : ∀ r ∈ Finset.range (k + 1),
              (if (r % 2 = k % 2 ∧ (i + r = j ∨ j + r = i)) then p else 0) =
              if d = r then (if d % 2 = k % 2 then p else 0) else 0 := fun r _ => by
            by_cases hdr : d = r
            · subst hdr; simp [(hd_eq d).mpr rfl]
            · have hne : ¬ (i + r = j ∨ j + r = i) := fun h => hdr ((hd_eq r).mp h)
              simp [hdr, hne]
          rw [Finset.sum_congr rfl hr1, Finset.sum_ite_eq (Finset.range (k + 1))]
          by_cases hdk : d ≤ k
          · rw [if_pos (Finset.mem_range.mpr (by omega))]
            by_cases hm : d % 2 = k % 2 <;> simp [hm, hdk]
          · rw [if_neg (by rw [Finset.mem_range]; omega)]
            simp [hdk]
        have hs2 : (∑ r ∈ Finset.range (k + 1), if (r % 2 = k % 2 ∧ i + j + 2 = r) then p else 0) =
            if ((i + j + 2) % 2 = k % 2 ∧ i + j + 2 ≤ k) then p else 0 := by
          have hr2 : ∀ r ∈ Finset.range (k + 1),
              (if (r % 2 = k % 2 ∧ i + j + 2 = r) then p else 0) =
              if i + j + 2 = r then (if (i + j + 2) % 2 = k % 2 then p else 0) else 0 := fun r _ => by
            by_cases h2 : i + j + 2 = r
            · rw [← h2]; simp
            · simp [h2]
          rw [Finset.sum_congr rfl hr2, Finset.sum_ite_eq (Finset.range (k + 1))]
          by_cases h2k : i + j + 2 ≤ k
          · rw [if_pos (Finset.mem_range.mpr (by omega))]
            by_cases hm : (i + j + 2) % 2 = k % 2 <;> simp [hm, h2k]
          · rw [if_neg (by rw [Finset.mem_range]; omega)]
            simp [h2k]
        rw [hs1, hs2]
        by_cases hv : validTriple i j k
        · unfold validTriple at hv
          have h1c : d % 2 = k % 2 ∧ d ≤ k := by dsimp only [d]; split_ifs <;> omega
          have h2c : ¬ ((i + j + 2) % 2 = k % 2 ∧ i + j + 2 ≤ k) := by omega
          rw [if_pos h1c, if_neg h2c, if_pos (by unfold validTriple; exact hv), sub_zero]
        · rw [if_neg hv]
          unfold validTriple at hv
          by_cases hmod : (i + j) % 2 = k % 2
          · have h1m : d % 2 = k % 2 := by omega
            have h2m : (i + j + 2) % 2 = k % 2 := by omega
            by_cases hdk : d ≤ k
            · have h2k : i + j + 2 ≤ k := by dsimp only [d] at hdk; split_ifs at hdk <;> omega
              rw [if_pos ⟨h1m, hdk⟩, if_pos ⟨h2m, h2k⟩, sub_self]
            · have h2k : ¬ (i + j + 2 ≤ k) := by dsimp only [d] at hdk; split_ifs at hdk <;> omega
              rw [if_neg (by tauto), if_neg (by tauto), sub_self]
          · have h1m : ¬ (d % 2 = k % 2) := by omega
            have h2m : ¬ ((i + j + 2) % 2 = k % 2) := by omega
            rw [if_neg (by tauto), if_neg (by tauto), sub_self]
      · rw [getListI_eq_zero_of_ge _ (by rw [length_umulList a b ha hb]; omega)]
        symm
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hi hj
        rw [if_neg (by unfold validTriple; omega)]

noncomputable def ofU (A : List Int) (D : ℕ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * (getListI A k : ℝ) / (D : ℝ)

lemma ofU_eq_zero_of_ge (A : List Int) (D : ℕ) {k : ℕ} (hk : A.length ≤ k) :
    ofU A D k = 0 := by
  dsimp only [ofU]; rw [getListI_eq_zero_of_ge A hk]; simp

lemma isL1_ofU (A : List Int) (D : ℕ) : IsL1 (ofU A D) :=
  isL1_of_fin_supp A.length (fun _ hk => ofU_eq_zero_of_ge A D hk)

lemma natAbs_cast_real (x : Int) : ((x.natAbs : Int) : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_natCast, Int.cast_negSucc]
    rw [abs_neg, abs_of_nonneg (by positivity)]

lemma l1Norm_ofU (A : List Int) {D : ℕ} (hD : 0 < D) (hlen : A.length ≤ 1048576 := by decide) :
    l1Norm (ofU A D) =
      (sumTree (fun k => ((k + 1 : Int) * (getListI A k).natAbs)) 0 A.length : ℝ) / (D : ℝ) := by
  rw [l1Norm_eq_finset_sum A.length (fun _ hk => ofU_eq_zero_of_ge A D hk)]
  rw [sumTree_eq_finset_sum _ 0 A.length hlen]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [ofU]
  rw [zero_add, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
    abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
  have hab := natAbs_cast_real (getListI A k)
  push_cast at hab
  simp only [zero_add, hab]

lemma bmul_ofU (A B : List Int) {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    bmul (ofU A D₁) (ofU B D₂) = ofU (umulList A B) (D₁ * D₂) := by
  ext k
  dsimp only [bmul]
  rw [tsum_eq_sum (s := Finset.range A.length) (fun m hm => by
    rw [Finset.mem_range, not_lt] at hm
    simp only [ofU_eq_zero_of_ge A D₁ hm, mul_zero, zero_mul, tsum_zero])]
  have hinner : ∀ m ∈ Finset.range A.length,
      (∑' n : ℕ, coeffMul m n k * ofU A D₁ m * ofU B D₂ n) =
      ∑ n ∈ Finset.range B.length, coeffMul m n k * ofU A D₁ m * ofU B D₂ n := fun m _ =>
    tsum_eq_sum (s := Finset.range B.length) (fun n hn => by
      rw [Finset.mem_range, not_lt] at hn
      simp only [ofU_eq_zero_of_ge B D₂ hn, mul_zero])
  rw [Finset.sum_congr rfl hinner]
  dsimp only [ofU]
  rw [getListI_umulList]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [coeffMul]
  by_cases hv : validTriple m n k
  · rw [if_pos hv, if_pos hv]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hd1 : (D₁ : ℝ) ≠ 0 := by positivity
    have hd2 : (D₂ : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hn1, hd1, hd2]
  · rw [if_neg hv, if_neg hv]; simp

lemma ofU_one : ofU [1] 1 = oneSeq := by
  ext k
  cases k with
  | zero => simp [ofU, getListI, oneSeq]
  | succ k => simp [ofU, getListI, oneSeq]

lemma evalB_ofU (A : List Int) (D : ℕ) (t : ISet) :
    evalB (ofU A D) t = (∑ k ∈ Finset.range A.length, (getListI A k : ℝ) * UFun k t) / (D : ℝ) := by
  dsimp only [evalB]
  rw [tsum_eq_sum (s := Finset.range A.length) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [ofU_eq_zero_of_ge A D hk, zero_mul])]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [ofU, eFun]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk]

lemma evalB_vSeq (t : ISet) : evalB (ofU [2, 1] 4) t = vFun t := by
  rw [evalB_ofU]
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, getListI, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    UFun, vFun]
  simp only [Nat.cast_zero, Nat.cast_one, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  push_cast; ring

lemma bpow_vSeq_four : bpow (ofU [2, 1] 4) 4 = ofU [42, 48, 27, 8, 1] 256 := by
  have h1 : bpow (ofU [2, 1] 4) 1 = ofU [2, 1] 4 := by
    rw [bpow, bpow, bmul_one_right (isL1_ofU _ _)]
  have h2 : bpow (ofU [2, 1] 4) 2 = ofU (umulList [2, 1] [2, 1]) 16 := by
    rw [bpow, h1, bmul_ofU _ _ (by decide) (by decide)]
  have h3 : bpow (ofU [2, 1] 4) 3 = ofU (umulList [2, 1] (umulList [2, 1] [2, 1])) 64 := by
    rw [bpow, h2, bmul_ofU _ _ (by decide) (by decide)]
  have h4 : bpow (ofU [2, 1] 4) 4 = ofU (umulList [2, 1] (umulList [2, 1] (umulList [2, 1] [2, 1]))) 256 := by
    rw [bpow, h3, bmul_ofU _ _ (by decide) (by decide)]
  rw [h4]
  have hcomp : umulList [2, 1] (umulList [2, 1] (umulList [2, 1] [2, 1])) = [42, 48, 27, 8, 1] := by decide
  rw [hcomp]

lemma l1Norm_vSeq : l1Norm (ofU [2, 1] 4) = 1 := by
  rw [l1Norm_ofU _ (by decide) (by decide)]
  have h : sumTree (fun k => (k + 1 : Int) * (getListI [2, 1] k).natAbs) 0 2 = 4 := by decide
  have hl : ([2, 1] : List Int).length = 2 := rfl
  rw [hl, h]
  norm_num

lemma l1Norm_v4Seq : l1Norm (ofU [42, 48, 27, 8, 1] 256) = 1 := by
  rw [l1Norm_ofU _ (by decide) (by decide)]
  have h : sumTree (fun k => (k + 1 : Int) * (getListI [42, 48, 27, 8, 1] k).natAbs) 0 5 = 256 := by decide
  have hl : ([42, 48, 27, 8, 1] : List Int).length = 5 := rfl
  rw [hl, h]
  norm_num

end Route255Banach
