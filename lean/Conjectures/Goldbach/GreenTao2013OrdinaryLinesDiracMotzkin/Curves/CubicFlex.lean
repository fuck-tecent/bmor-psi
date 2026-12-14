import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

namespace Conjectures.Goldbach.GreenTao2013

private lemma tendsto_div_pow_atTop (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Filter.Tendsto (fun x : ℝ => c / x ^ n) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop hn)

private lemma poly4_tendsto_atTop {a4 a3 a2 a1 a0 : ℝ} (ha4 : 0 < a4) :
    Filter.Tendsto (fun x : ℝ => a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0)
      Filter.atTop Filter.atTop := by
  have hinv : Filter.Tendsto (fun x : ℝ => a4 + a3 / x + a2 / x ^ 2 + a1 / x ^ 3 + a0 / x ^ 4)
      Filter.atTop (nhds a4) := by
    simpa using (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)).add
      (tendsto_div_pow_atTop a2 (by norm_num))).add
      (tendsto_div_pow_atTop a1 (by norm_num))).add (tendsto_div_pow_atTop a0 (by norm_num))
  refine (Filter.Tendsto.atTop_mul_pos ha4 (Filter.tendsto_pow_atTop (n := 4) (by norm_num)) hinv).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp

private lemma hextic_pos_eventually {b6 b5 b4 b3 b2 b1 b0 : ℝ} (hb6 : 0 < b6) :
    ∀ᶠ x : ℝ in Filter.atTop,
      0 < b6 * x ^ 6 + b5 * x ^ 5 + b4 * x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 := by
  have hinv : Filter.Tendsto (fun x : ℝ => b6 + b5 / x + b4 / x ^ 2 + b3 / x ^ 3 +
      b2 / x ^ 4 + b1 / x ^ 5 + b0 / x ^ 6) Filter.atTop (nhds b6) := by
    simpa using (((((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)).add
      (tendsto_div_pow_atTop b4 (by norm_num))).add (tendsto_div_pow_atTop b3 (by norm_num))).add
      (tendsto_div_pow_atTop b2 (by norm_num))).add (tendsto_div_pow_atTop b1 (by norm_num))).add
      (tendsto_div_pow_atTop b0 (by norm_num))
  have h1 := Filter.Tendsto.atTop_mul_pos hb6 (Filter.tendsto_pow_atTop (n := 6) (by norm_num)) hinv
  filter_upwards [h1.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
    Filter.eventually_gt_atTop (0 : ℝ)] with x hpos hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have heq : x ^ 6 * (b6 + b5 / x + b4 / x ^ 2 + b3 / x ^ 3 + b2 / x ^ 4 + b1 / x ^ 5 + b0 / x ^ 6) =
      b6 * x ^ 6 + b5 * x ^ 5 + b4 * x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 := by field_simp
  linarith

private lemma hasDerivAt_poly4 (a4 a3 a2 a1 a0 x : ℝ) :
    HasDerivAt (fun t : ℝ => a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0)
      (4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1) x := by
  have h := ((((hasDerivAt_pow 4 x).const_mul a4).add ((hasDerivAt_pow 3 x).const_mul a3)).add
    ((hasDerivAt_pow 2 x).const_mul a2)).add ((hasDerivAt_id x).const_mul a1) |>.add (hasDerivAt_const x a0)
  convert h using 1
  · funext t; simp
  · norm_num; ring

private lemma hasDerivAt_poly3 (a3 a2 a1 a0 x : ℝ) :
    HasDerivAt (fun t : ℝ => a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0)
      (3 * a3 * x ^ 2 + 2 * a2 * x + a1) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul a3).add ((hasDerivAt_pow 2 x).const_mul a2)).add
    ((hasDerivAt_id x).const_mul a1) |>.add (hasDerivAt_const x a0)
  convert h using 1
  · funext t; simp
  · norm_num; ring

private lemma hasDerivAt_poly2 (a2 a1 a0 x : ℝ) :
    HasDerivAt (fun t : ℝ => a2 * t ^ 2 + a1 * t + a0) (2 * a2 * x + a1) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul a2).add ((hasDerivAt_id x).const_mul a1) |>.add (hasDerivAt_const x a0)
  convert h using 1
  · funext t; simp
  · norm_num; ring

private lemma hasDerivAt_poly1 (a1 a0 x : ℝ) :
    HasDerivAt (fun t : ℝ => a1 * t + a0) a1 x := by
  have h := ((hasDerivAt_id x).const_mul a1).add (hasDerivAt_const x a0)
  convert h using 1
  · funext t; simp
  · ring

private lemma flex_slope_alg {ε A B C S : ℝ} (hε : ε ^ 2 = 1) (hS2 : S ^ 2 = A)
    (hS : S ≠ 0) (hsum : ε * B + 2 * C * S ≠ 0) :
    (B ^ 2 - 4 * C ^ 2 * A) / (4 * S * (ε * B + 2 * C * S)) = (ε * B / (2 * S) - C) / 2 := by
  have hden : 4 * S * (ε * B + 2 * C * S) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hS) hsum
  rw [div_eq_iff hden, ← hS2]
  field_simp
  linear_combination -4 * B ^ 2 * hε

private lemma flex_slope_tendsto {c1 c4 c0 a3 a2 a1 a0 : ℝ} (hc1 : c1 ≠ 0)
    (ha3 : a3 = 2 * c1 * c4 - 4 * c0)
    (hP_pos : ∀ x : ℝ, 0 < c1 ^ 2 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0) :
    let ε : ℝ := if 0 < c1 then 1 else -1
    let P : ℝ → ℝ := fun x => c1 ^ 2 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
    let P' : ℝ → ℝ := fun x => 4 * c1 ^ 2 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1
    let Q' : ℝ → ℝ := fun x => 2 * c1 * x + c4
    Filter.Tendsto (fun x : ℝ => (ε * P' x / (2 * Real.sqrt (P x)) - Q' x) / 2)
      Filter.atTop (nhds (-c0 / c1)) ∧
    Filter.Tendsto (fun x : ℝ => (ε * P' x / (2 * Real.sqrt (P x)) - Q' x) / 2)
      Filter.atBot (nhds (-c0 / c1)) := by
  intro ε P P' Q'
  have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hεc1 : ε * c1 = |c1| := by
    dsimp only [ε]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hc1)]
  have hlim : ∀ (l : Filter ℝ), (∀ᶠ x in l, x ≠ 0) →
      Filter.Tendsto (fun x : ℝ => (1 : ℝ) / x) l (nhds 0) →
      Filter.Tendsto (fun x : ℝ => (ε * P' x / (2 * Real.sqrt (P x)) - Q' x) / 2) l (nhds (-c0 / c1)) := by
    intro l hne0 hinv
    have hinv2 : Filter.Tendsto (fun x : ℝ => 1 / x ^ 2) l (nhds 0) := by simpa [one_div_pow] using hinv.pow 2
    have hinv3 : Filter.Tendsto (fun x : ℝ => 1 / x ^ 3) l (nhds 0) := by simpa [one_div_pow] using hinv.pow 3
    have hinv4 : Filter.Tendsto (fun x : ℝ => 1 / x ^ 4) l (nhds 0) := by simpa [one_div_pow] using hinv.pow 4
    have hinv5 : Filter.Tendsto (fun x : ℝ => 1 / x ^ 5) l (nhds 0) := by simpa [one_div_pow] using hinv.pow 5
    let b4 := 9 * a3 ^ 2 - 16 * c1 * c4 * a3 - 4 * c4 ^ 2 * c1 ^ 2
    let b3 := 12 * a3 * a2 - 8 * c1 ^ 2 * a1 - 16 * c1 * c4 * a2 - 4 * c4 ^ 2 * a3
    let b2 := 4 * a2 ^ 2 + 6 * a3 * a1 - 16 * c1 ^ 2 * a0 - 16 * c1 * c4 * a1 - 4 * c4 ^ 2 * a2
    let b1 := 4 * a2 * a1 - 16 * c1 * c4 * a0 - 4 * c4 ^ 2 * a1
    let b0 := a1 ^ 2 - 4 * c4 ^ 2 * a0
    have hnum_id : ∀ x, P' x ^ 2 - 4 * Q' x ^ 2 * P x =
        (-32 * c1 ^ 2 * c0) * x ^ 5 + b4 * x ^ 4 + b3 * x ^ 3 + b2 * x ^ 2 + b1 * x + b0 := by
      intro x; dsimp only [P, P', Q', b4, b3, b2, b1, b0]; linear_combination 8 * c1 ^ 2 * x ^ 5 * ha3
    let g : ℝ → ℝ := fun x => c1 ^ 2 + a3 * (1 / x) + a2 * (1 / x ^ 2) + a1 * (1 / x ^ 3) + a0 * (1 / x ^ 4)
    have hg : Filter.Tendsto g l (nhds (c1 ^ 2)) := by
      simpa [g] using (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hinv2)).add (tendsto_const_nhds.mul hinv3)).add (tendsto_const_nhds.mul hinv4)
    have hsqrt_g : Filter.Tendsto (fun x => Real.sqrt (g x)) l (nhds |c1|) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto (c1 ^ 2)).comp hg
    let numF : ℝ → ℝ := fun x =>
      -32 * c1 ^ 2 * c0 + b4 * (1 / x) + b3 * (1 / x ^ 2) + b2 * (1 / x ^ 3) + b1 * (1 / x ^ 4) + b0 * (1 / x ^ 5)
    have hnumF : Filter.Tendsto numF l (nhds (-32 * c1 ^ 2 * c0)) := by
      simpa [numF] using ((((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hinv2)).add (tendsto_const_nhds.mul hinv3)).add
        (tendsto_const_nhds.mul hinv4)).add (tendsto_const_nhds.mul hinv5)
    let p3F : ℝ → ℝ := fun x => 4 * c1 ^ 2 + 3 * a3 * (1 / x) + 2 * a2 * (1 / x ^ 2) + a1 * (1 / x ^ 3)
    have hp3F : Filter.Tendsto p3F l (nhds (4 * c1 ^ 2)) := by
      simpa [p3F] using ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hinv2)).add (tendsto_const_nhds.mul hinv3)
    let q1F : ℝ → ℝ := fun x => 2 * c1 + c4 * (1 / x)
    have hq1F : Filter.Tendsto q1F l (nhds (2 * c1)) := by
      simpa [q1F] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    let denF : ℝ → ℝ := fun x => 4 * Real.sqrt (g x) * (ε * p3F x + 2 * q1F x * Real.sqrt (g x))
    have hden_lim : 4 * |c1| * (ε * (4 * c1 ^ 2) + 2 * (2 * c1) * |c1|) = 32 * c1 ^ 3 := by
      have hsq : |c1| ^ 2 = c1 ^ 2 := sq_abs c1
      have h1 : ε * |c1| = c1 := by rw [← hεc1]; linear_combination c1 * hε_sq
      linear_combination 16 * c1 ^ 2 * h1 + 16 * c1 * hsq
    have hdenF : Filter.Tendsto denF l (nhds (32 * c1 ^ 3)) := by
      rw [← hden_lim]
      exact (tendsto_const_nhds.mul hsqrt_g).mul
        ((tendsto_const_nhds.mul hp3F).add ((tendsto_const_nhds.mul hq1F).mul hsqrt_g))
    have hden_ne : 32 * c1 ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc1)
    have hquot : Filter.Tendsto (fun x => numF x / denF x) l (nhds (-c0 / c1)) := by
      have hval : (-32 * c1 ^ 2 * c0) / (32 * c1 ^ 3) = -c0 / c1 := by field_simp
      rw [← hval]; exact hnumF.div hdenF hden_ne
    refine hquot.congr' ?_
    filter_upwards [hne0, hdenF.eventually_ne hden_ne] with x hx0 hden0
    have hPx : 0 < P x := hP_pos x
    have hsqrt_pos : 0 < Real.sqrt (P x) := Real.sqrt_pos.mpr hPx
    have hgx : g x = P x / x ^ 4 := by dsimp only [g, P]; field_simp
    have hsg : Real.sqrt (g x) = Real.sqrt (P x) / x ^ 2 := by
      rw [hgx, Real.sqrt_div (le_of_lt hPx), show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)]
    have hp3x : p3F x = P' x / x ^ 3 := by dsimp only [p3F, P']; field_simp
    have hq1x : q1F x = Q' x / x := by dsimp only [q1F, Q']; field_simp
    have hnumx : numF x = (P' x ^ 2 - 4 * Q' x ^ 2 * P x) / x ^ 5 := by
      rw [hnum_id]; dsimp only [numF]; field_simp
    have hdenx : denF x = 4 * Real.sqrt (P x) * (ε * P' x + 2 * Q' x * Real.sqrt (P x)) / x ^ 5 := by
      dsimp only [denF]; rw [hsg, hp3x, hq1x]; field_simp
    have hsum_ne : ε * P' x + 2 * Q' x * Real.sqrt (P x) ≠ 0 := by
      intro h0; apply hden0; rw [hdenx, h0, mul_zero, zero_div]
    rw [hnumx, hdenx, div_div_div_cancel_right₀ (pow_ne_zero 5 hx0)]
    exact flex_slope_alg hε_sq (Real.sq_sqrt (le_of_lt hPx)) (ne_of_gt hsqrt_pos) hsum_ne
  exact ⟨hlim Filter.atTop (Filter.eventually_ne_atTop 0) (tendsto_const_nhds.div_atTop Filter.tendsto_id),
    hlim Filter.atBot (Filter.eventually_ne_atBot 0) (tendsto_const_nhds.div_atBot Filter.tendsto_id)⟩

private lemma exists_deriv_zero_neg {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (htop : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hbot : Filter.Tendsto ψ Filter.atBot (nhds 0))
    {x1 : ℝ} (hlt : ψ x1 < 0) : ∃ x0 : ℝ, deriv ψ x0 = 0 := by
  obtain ⟨M1, hM1⟩ := (htop.eventually (Ioi_mem_nhds hlt)).exists_forall_of_atTop
  obtain ⟨M2, hM2⟩ := (hbot.eventually (Ioi_mem_nhds hlt)).exists_forall_of_atBot
  let M := max (max (|x1| + 1) (|M1| + 1)) (|M2| + 1)
  have hx1_mem : x1 ∈ Set.Icc (-M) M :=
    ⟨by linarith [neg_abs_le x1, le_trans (le_max_left (|x1| + 1) (|M1| + 1)) (le_max_left _ (|M2| + 1))],
     by linarith [le_abs_self x1, le_trans (le_max_left (|x1| + 1) (|M1| + 1)) (le_max_left _ (|M2| + 1))]⟩
  obtain ⟨x0, hx0_mem, hx0_min⟩ := isCompact_Icc.exists_isMinOn ⟨x1, hx1_mem⟩ hcont.continuousOn
  have hx0_le : ψ x0 ≤ ψ x1 := hx0_min hx1_mem
  have hlt_top : ψ x1 < ψ M := hM1 M (by linarith [le_abs_self M1, le_trans (le_max_right (|x1| + 1) (|M1| + 1)) (le_max_left _ (|M2| + 1))])
  have hlt_bot : ψ x1 < ψ (-M) := hM2 (-M) (by linarith [neg_abs_le M2, le_max_right (max (|x1| + 1) (|M1| + 1)) (|M2| + 1)])
  have hx0_ioo : x0 ∈ Set.Ioo (-M) M :=
    ⟨lt_of_le_of_ne hx0_mem.1 (fun h => by rw [← h] at hx0_le; linarith),
     lt_of_le_of_ne hx0_mem.2 (fun h => by rw [h] at hx0_le; linarith)⟩
  exact ⟨x0, (hx0_min.isLocalMin (Icc_mem_nhds hx0_ioo.1 hx0_ioo.2)).deriv_eq_zero⟩

private lemma deriv_quot_alg {ε A B D S c1 : ℝ} (hS2 : S ^ 2 = A) (hA : A ≠ 0) (hS : S ≠ 0) :
    (ε * (2 * A * D - B ^ 2) / (4 * A * S) - 2 * c1) / 2 =
    (((ε * D) * (2 * S) - (ε * B) * (2 * (B / (2 * S)))) / (2 * S) ^ 2 - 2 * c1) / 2 - 0 := by
  field_simp; rw [← hS2]; ring

lemma exists_flex_param {c1 c4 c8 c0 c2 c5 c9 : ℝ} (hc1 : c1 ≠ 0)
    (hsmooth : ∀ x : ℝ,
      (c1 * x ^ 2 + c4 * x + c8) ^ 2 - 4 * (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) = 0 →
      2 * (c1 * x ^ 2 + c4 * x + c8) * (2 * c1 * x + c4) - 4 * (3 * c0 * x ^ 2 + 2 * c2 * x + c5) ≠ 0)
    (hno_line : ∀ L b : ℝ, ¬ ∀ x : ℝ,
      (L * x + b) ^ 2 + (c1 * x ^ 2 + c4 * x + c8) * (L * x + b) +
        (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) = 0) :
    ∃ x0 s : ℝ,
      s ^ 2 = (c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9) ∧
      s ≠ 0 ∧
      2 * ((c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9)) *
        (2 * (2 * c1 * x0 + c4) ^ 2 + 4 * c1 * (c1 * x0 ^ 2 + c4 * x0 + c8) - 4 * (6 * c0 * x0 + 2 * c2)) -
      (2 * (c1 * x0 ^ 2 + c4 * x0 + c8) * (2 * c1 * x0 + c4) - 4 * (3 * c0 * x0 ^ 2 + 2 * c2 * x0 + c5)) ^ 2 =
      8 * c1 * ((c1 * x0 ^ 2 + c4 * x0 + c8) ^ 2 - 4 * (c0 * x0 ^ 3 + c2 * x0 ^ 2 + c5 * x0 + c9)) * s := by
  let a4 := c1 ^ 2; let a3 := 2 * c1 * c4 - 4 * c0; let a2 := c4 ^ 2 + 2 * c1 * c8 - 4 * c2
  let a1 := 2 * c4 * c8 - 4 * c5; let a0 := c8 ^ 2 - 4 * c9
  let P : ℝ → ℝ := fun x => a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0
  let P' : ℝ → ℝ := fun x => 4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1
  let P'' : ℝ → ℝ := fun x => 12 * a4 * x ^ 2 + 6 * a3 * x + 2 * a2
  have hP_eq : ∀ x, P x = (c1 * x ^ 2 + c4 * x + c8) ^ 2 - 4 * (c0 * x ^ 3 + c2 * x ^ 2 + c5 * x + c9) := by
    intro x; dsimp only [P, a4, a3, a2, a1, a0]; ring
  have hP'_eq : ∀ x, P' x = 2 * (c1 * x ^ 2 + c4 * x + c8) * (2 * c1 * x + c4) -
      4 * (3 * c0 * x ^ 2 + 2 * c2 * x + c5) := by intro x; dsimp only [P', a4, a3, a2, a1]; ring
  have hP''_eq : ∀ x, P'' x = 2 * (2 * c1 * x + c4) ^ 2 + 4 * c1 * (c1 * x ^ 2 + c4 * x + c8) -
      4 * (6 * c0 * x + 2 * c2) := by intro x; dsimp only [P'', a4, a3, a2]; ring
  have hP_cont : Continuous P := by fun_prop
  by_cases hex : ∃ x : ℝ, P x ≤ 0
  · let A : Set ℝ := {x : ℝ | P x ≤ 0}
    obtain ⟨M0, hM0⟩ := ((poly4_tendsto_atTop (a3 := a3) (a2 := a2) (a1 := a1) (a0 := a0)
      (sq_pos_of_ne_zero hc1)).eventually (Filter.eventually_gt_atTop (0 : ℝ))).exists_forall_of_atTop
    have hA_bdd : BddAbove A := ⟨M0, fun x hx => by
      change P x ≤ 0 at hx; by_contra hgt; linarith [hM0 x (le_of_lt (not_le.mp hgt))]⟩
    let r := sSup A
    have hP_gt : ∀ x, r < x → 0 < P x := fun x hx => by
      by_contra hle; exact not_le.mpr hx (le_csSup hA_bdd (not_lt.mp hle))
    have hPr_eq : P r = 0 := by
      have hle0 : P r ≤ 0 := (isClosed_le hP_cont continuous_const).csSup_mem hex hA_bdd
      have hlim : Filter.Tendsto (fun n : ℕ => P (r + 1 / ((n : ℝ) + 1))) Filter.atTop (nhds (P r)) :=
        (hP_cont.tendsto r).comp (by
          simpa [add_zero] using tendsto_const_nhds (x := r) |>.add tendsto_one_div_add_atTop_nhds_zero_nat)
      have hge0 : 0 ≤ P r := ge_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
        le_of_lt (hP_gt _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])))
      linarith
    have hP'r_ne : P' r ≠ 0 := by rw [hP'_eq]; exact hsmooth r (by rwa [← hP_eq])
    let ε : ℝ := if 0 < c1 then -1 else 1
    have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    have hεc1_neg : c1 * ε < 0 := by
      dsimp only [ε]; split_ifs with h
      · linarith
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp h) hc1) one_pos
    let hfun : ℝ → ℝ := fun x => 2 * P x * P'' x - P' x ^ 2 - 8 * c1 * P x * (ε * Real.sqrt (P x))
    have hh_cont : Continuous hfun := by fun_prop
    have hhr : hfun r < 0 := by
      dsimp only [hfun]; rw [hPr_eq]; norm_num; exact sq_pos_of_ne_zero hP'r_ne
    have hH_ev : ∀ᶠ x in Filter.atTop, 0 < 2 * P x * P'' x - P' x ^ 2 := by
      have hev := hextic_pos_eventually (b6 := 8 * a4 ^ 2) (b5 := 12 * a4 * a3)
        (b4 := 3 * a3 ^ 2 + 12 * a4 * a2) (b3 := 4 * a3 * a2 + 16 * a4 * a1)
        (b2 := 6 * a3 * a1 + 24 * a4 * a0) (b1 := 12 * a3 * a0) (b0 := 4 * a2 * a0 - a1 ^ 2)
        (by dsimp only [a4]; positivity)
      refine hev.mono fun x hx => ?_
      have hid : 2 * P x * P'' x - P' x ^ 2 =
          (8 * a4 ^ 2) * x ^ 6 + (12 * a4 * a3) * x ^ 5 + (3 * a3 ^ 2 + 12 * a4 * a2) * x ^ 4 +
          (4 * a3 * a2 + 16 * a4 * a1) * x ^ 3 + (6 * a3 * a1 + 24 * a4 * a0) * x ^ 2 +
          (12 * a3 * a0) * x + (4 * a2 * a0 - a1 ^ 2) := by dsimp only [P, P', P'']; ring
      linarith
    obtain ⟨M1, hM1⟩ := hH_ev.exists_forall_of_atTop
    let M := max (r + 1) M1
    have hM_gt : r < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hhM : 0 < hfun M := by
      have hH_pos : 0 < 2 * P M * P'' M - P' M ^ 2 := hM1 M (le_max_right _ _)
      have hPM_pos : 0 < P M := hP_gt M hM_gt
      have hterm : 0 < -(8 * c1 * P M * (ε * Real.sqrt (P M))) := by
        rw [show -(8 * c1 * P M * (ε * Real.sqrt (P M))) = 8 * (-(c1 * ε)) * P M * Real.sqrt (P M) by ring]
        exact mul_pos (mul_pos (mul_pos (by norm_num) (neg_pos.mpr hεc1_neg)) hPM_pos) (Real.sqrt_pos.mpr hPM_pos)
      dsimp only [hfun]; linarith
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Icc (le_of_lt hM_gt) hh_cont.continuousOn
      ⟨le_of_lt hhr, le_of_lt hhM⟩
    have hx0_gt : r < x0 := lt_of_le_of_ne hx0_mem.1 (fun h => by rw [← h] at hx0_eq; linarith)
    have hPx0 : 0 < P x0 := hP_gt x0 hx0_gt
    refine ⟨x0, ε * Real.sqrt (P x0), ?_, ?_, ?_⟩
    · rw [← hP_eq, mul_pow, hε_sq, one_mul, Real.sq_sqrt (le_of_lt hPx0)]
    · exact mul_ne_zero (by dsimp only [ε]; split_ifs <;> norm_num) (ne_of_gt (Real.sqrt_pos.mpr hPx0))
    · rw [← hP_eq, ← hP'_eq, ← hP''_eq]; dsimp only [hfun] at hx0_eq; linarith
  · push Not at hex
    let ε : ℝ := if 0 < c1 then 1 else -1
    have hε_sq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    let Q : ℝ → ℝ := fun x => c1 * x ^ 2 + c4 * x + c8
    let Q' : ℝ → ℝ := fun x => 2 * c1 * x + c4
    let φ : ℝ → ℝ := fun x => (ε * Real.sqrt (P x) - Q x) / 2
    let φ' : ℝ → ℝ := fun x => (ε * P' x / (2 * Real.sqrt (P x)) - Q' x) / 2
    have hsq_deriv : ∀ x, HasDerivAt (fun t => Real.sqrt (P t)) (P' x / (2 * Real.sqrt (P x))) x := fun x => by
      have h := (Real.hasDerivAt_sqrt (ne_of_gt (hex x))).comp x (hasDerivAt_poly4 a4 a3 a2 a1 a0 x)
      rw [show P' x / (2 * Real.sqrt (P x)) = 1 / (2 * Real.sqrt (P x)) * P' x by ring]
      exact h
    have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := fun x => by
      have h := (((hsq_deriv x).const_mul ε).sub (hasDerivAt_poly2 c1 c4 c8 x)).div_const 2
      convert h using 1
      dsimp only [φ', Q']; ring
    let L := -c0 / c1
    let ψ : ℝ → ℝ := fun x => φ' x - L
    have hψ_cont : Continuous ψ := by
      have hsq_ne : ∀ x, 2 * Real.sqrt (P x) ≠ 0 := fun x =>
        mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (hex x)))
      exact (((continuous_const.mul (by fun_prop : Continuous P')).div
        (by fun_prop : Continuous (fun x => 2 * Real.sqrt (P x))) hsq_ne).sub
        (by fun_prop : Continuous Q')).div_const 2 |>.sub continuous_const
    have hlim := flex_slope_tendsto hc1 rfl hex
    have htop : Filter.Tendsto ψ Filter.atTop (nhds 0) := by
      have := hlim.1.sub_const L; rw [sub_self] at this; exact this
    have hbot : Filter.Tendsto ψ Filter.atBot (nhds 0) := by
      have := hlim.2.sub_const L; rw [sub_self] at this; exact this
    have hne : ∃ x1 : ℝ, ψ x1 ≠ 0 := by
      by_contra hall; push Not at hall
      have hderiv_const : ∀ x, HasDerivAt (fun t => φ t - L * t) 0 x := fun x => by
        have h1 := (hφ_deriv x).sub ((hasDerivAt_id x).const_mul L)
        have h0 : φ' x - L * 1 = 0 := by have := hall x; dsimp only [ψ] at this; linarith
        rwa [h0] at h1
      have hconst : ∀ x, φ x - L * x = φ 0 - L * 0 := fun x =>
        is_const_of_deriv_eq_zero (fun t => (hderiv_const t).differentiableAt)
          (fun t => (hderiv_const t).deriv) x 0
      apply hno_line L (φ 0); intro x
      have hφx : φ x = L * x + φ 0 := by linarith [hconst x]
      rw [← hφx]
      have hsqP : Real.sqrt (P x) ^ 2 = P x := Real.sq_sqrt (le_of_lt (hex x))
      have hPe := hP_eq x; dsimp only [φ, Q]
      linear_combination (1 / 4 : ℝ) * Real.sqrt (P x) ^ 2 * hε_sq + (1 / 4 : ℝ) * hsqP - (1 / 4 : ℝ) * hPe
    obtain ⟨x1, hx1⟩ := hne
    have hex0 : ∃ x0 : ℝ, deriv ψ x0 = 0 := by
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact exists_deriv_zero_neg hψ_cont htop hbot hlt
      · obtain ⟨x0, hx0⟩ := exists_deriv_zero_neg (ψ := fun x => -ψ x) hψ_cont.neg
          (by simpa using htop.neg) (by simpa using hbot.neg) (neg_lt_zero.mpr hgt)
        have hx0' : deriv (-ψ) x0 = 0 := hx0
        rw [deriv.neg] at hx0'
        exact ⟨x0, by linarith⟩
    obtain ⟨x0, hx0⟩ := hex0
    have hPx0 := hex x0; have hsq_pos : 0 < Real.sqrt (P x0) := Real.sqrt_pos.mpr hPx0
    have hψ_deriv : HasDerivAt ψ
        ((ε * (2 * P x0 * P'' x0 - P' x0 ^ 2) / (4 * P x0 * Real.sqrt (P x0)) - 2 * c1) / 2) x0 := by
      have hP'd : HasDerivAt P' (P'' x0) x0 := by
        convert hasDerivAt_poly3 (4 * a4) (3 * a3) (2 * a2) a1 x0 using 1; dsimp only [P'']; ring
      have hdiv := (hP'd.const_mul ε).div ((hsq_deriv x0).const_mul 2)
        (mul_ne_zero (by norm_num) (ne_of_gt hsq_pos))
      have hsub := ((hdiv.sub (hasDerivAt_poly1 (2 * c1) c4 x0)).div_const 2).sub (hasDerivAt_const x0 L)
      convert hsub using 1
      exact deriv_quot_alg (Real.sq_sqrt (le_of_lt hPx0)) (ne_of_gt hPx0) (ne_of_gt hsq_pos)
    have hval0 : (ε * (2 * P x0 * P'' x0 - P' x0 ^ 2) / (4 * P x0 * Real.sqrt (P x0)) - 2 * c1) / 2 = 0 := by
      rw [← hψ_deriv.deriv, hx0]
    refine ⟨x0, ε * Real.sqrt (P x0), ?_, ?_, ?_⟩
    · rw [← hP_eq, mul_pow, hε_sq, one_mul, Real.sq_sqrt (le_of_lt hPx0)]
    · exact mul_ne_zero (by dsimp only [ε]; split_ifs <;> norm_num) (ne_of_gt hsq_pos)
    · rw [← hP_eq, ← hP'_eq, ← hP''_eq]
      have hden : 4 * P x0 * Real.sqrt (P x0) ≠ 0 := by positivity
      have h1 : ε * (2 * P x0 * P'' x0 - P' x0 ^ 2) / (4 * P x0 * Real.sqrt (P x0)) = 2 * c1 := by linarith
      rw [div_eq_iff hden] at h1
      have h2 := congrArg (fun t => ε * t) h1
      linear_combination h2 - (2 * P x0 * P'' x0 - P' x0 ^ 2) * hε_sq

end Conjectures.Goldbach.GreenTao2013
