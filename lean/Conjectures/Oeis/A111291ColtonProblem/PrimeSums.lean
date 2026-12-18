import Conjectures.Oeis.A111291ColtonProblem.Sieve

/- ===================== Mod3_PiAndAbel.lean ===================== -/

/-
Module 3: Computable rational log bounds (12 anchors, scale `10^9`),
zero-constant `π(x)` lower and upper bounds from Chebyshev `θ`,
`θ(10^7)` integral pinning helper, and exact Abel summation for `∑_{L < p ≤ U} 1/p`.
-/

namespace ColtonPiAbel

open Finset Real Chebyshev MeasureTheory

/- ### Part 1: Elementary `log (1 + d)` bounds and 12-anchor computable rational log -/

private lemma log_seven_bounds_aux :
    (1.945910148 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.945910150 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
  norm_num at h1
  have hlog7 : Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) := by
    have hmul : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (7 / 8) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    norm_num
  rw [abs_le] at h1
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> linarith

theorem two_mul_div_add_le_log_one_add {d : ℝ} (hd : 0 ≤ d) :
    2 * d / (2 + d) ≤ Real.log (1 + d) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 2 * t / (2 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hd2 : HasDerivAt (fun x => 2 * x / (2 + x)) (4 / (2 + t) ^ 2) t := by
      have ha : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hb : HasDerivAt (fun x => 2 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have hdiv := ha.div hb h2
      have heq : (2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2 = 4 / (2 + t) ^ 2 := by ring
      rwa [heq] at hdiv
    have hsub := hd1.sub hd2
    have heq : 1 / (1 + t) - 4 / (2 + t) ^ 2 = t ^ 2 / ((1 + t) * (2 + t) ^ 2) := by
      field_simp; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : f 0 ≤ f d := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp only [f, add_zero, Real.log_one, mul_zero, zero_div, sub_zero] at h0
  linarith

theorem log_one_add_le_mul_div {d : ℝ} (hd : 0 ≤ d) :
    Real.log (1 + d) ≤ d * (2 + d) / (2 * (1 + d)) := by
  let g : ℝ → ℝ := fun t => t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 1 + t ≠ 0 := by linarith
    have h2 : 2 * (1 + t) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => x * (2 + x) / (2 * (1 + x)))
        (((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2)) t := by
      have ha : HasDerivAt (fun x => x * (2 + x)) (2 + 2 * t) t := by
        have hmul := (hasDerivAt_id t).fun_mul ((hasDerivAt_id t).const_add 2)
        have heq : 1 * (2 + t) + t * 1 = 2 + 2 * t := by ring
        simpa only [id_eq, heq] using hmul
      have hb : HasDerivAt (fun x => 2 * (1 + x)) 2 t := by
        have := ((hasDerivAt_id t).const_add 1).const_mul 2
        simpa using this
      have hdiv := ha.div hb h2
      have heq : ((2 + 2 * t) * (2 * (1 + t)) - t * (2 + t) * 2) / (2 * (1 + t)) ^ 2 =
          ((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2) := by
        field_simp; ring
      rwa [heq] at hdiv
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa using this
    have hsub := hd1.sub hd2
    have heq : ((1 + t) ^ 2 + 1) / (2 * (1 + t) ^ 2) - 1 / (1 + t) =
        t ^ 2 / (2 * (1 + t) ^ 2) := by
      field_simp; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity
  have h0 : g 0 ≤ g d := hmono (Set.mem_Ici.mpr le_rfl) hd hd
  simp only [g, zero_mul, zero_div, add_zero, Real.log_one, sub_zero] at h0
  linarith

def logScale : Nat := 1000000000

def logAnchors : List (Nat × Nat × Nat × Nat) := [
  (1, 1, 0, 0),
  (16, 15, 64538518, 64538524),
  (9, 8, 117783033, 117783038),
  (7, 6, 154150678, 154150682),
  (5, 4, 223143550, 223143553),
  (4, 3, 287682071, 287682074),
  (7, 5, 336472235, 336472238),
  (3, 2, 405465107, 405465109),
  (8, 5, 470003627, 470003631),
  (5, 3, 510825623, 510825625),
  (7, 4, 559615786, 559615790),
  (15, 8, 628608657, 628608662)
]

private lemma logAnchors_valid :
    ∀ x ∈ logAnchors, 0 < x.1 ∧ 0 < x.2.1 ∧
      (x.2.2.1 : ℝ) / logScale ≤ Real.log ((x.1 : ℝ) / x.2.1) ∧
      Real.log ((x.1 : ℝ) / x.2.1) ≤ (x.2.2.2 : ℝ) / logScale := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h3lo := Real.log_three_gt_d9
  have h3hi := Real.log_three_lt_d9
  have h5lo := Real.log_five_gt_d9
  have h5hi := Real.log_five_lt_d9
  have h7lo := log_seven_bounds_aux.1
  have h7hi := log_seven_bounds_aux.2
  intro x hx
  simp only [logAnchors, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> push_cast
  · norm_num [logScale]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
            show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
            show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((7 : ℝ) / 6) = Real.log 7 - Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((7 : ℝ) / 6) = Real.log 7 - Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((5 : ℝ) / 4) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((5 : ℝ) / 4) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((8 : ℝ) / 5) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((8 : ℝ) / 5) = 3 * Real.log 2 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
    · rw [Real.log_div (by norm_num) (by norm_num)]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((7 : ℝ) / 4) = Real.log 7 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((7 : ℝ) / 4) = Real.log 7 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
      rw [h]; norm_num [logScale]; linarith
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · have h : Real.log ((15 : ℝ) / 8) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (15 : ℝ) = 3 * 5 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith
    · have h : Real.log ((15 : ℝ) / 8) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
            show (15 : ℝ) = 3 * 5 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      rw [h]; norm_num [logScale]; linarith

private def pickAnchorAux (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat) :
    List (Nat × Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => cur
  | x :: xs =>
    if x.1 * bp2 ≤ a * x.2.1 then pickAnchorAux a bp2 x xs
    else pickAnchorAux a bp2 cur xs

private lemma pickAnchorAux_spec (a bp2 : Nat) (cur : Nat × Nat × Nat × Nat)
    (L : List (Nat × Nat × Nat × Nat))
    (hcur_mem : cur ∈ logAnchors) (hcur_le : cur.1 * bp2 ≤ a * cur.2.1)
    (hL : ∀ x ∈ L, x ∈ logAnchors) :
    let res := pickAnchorAux a bp2 cur L
    res ∈ logAnchors ∧ res.1 * bp2 ≤ a * res.2.1 := by
  induction L generalizing cur with
  | nil => exact ⟨hcur_mem, hcur_le⟩
  | cons x xs ih =>
    unfold pickAnchorAux
    split
    · next hle =>
      exact ih x (hL x (by simp)) hle (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    · next _ =>
      exact ih cur hcur_mem hcur_le (fun y hy => hL y (List.mem_cons_of_mem _ hy))

/-- Computable scaled `[lo, hi]` bounds for `Real.log (a / b)` (`1 ≤ b ≤ a`), scaled by `10^9`. -/
def logRatBounds (a b : Nat) : Nat × Nat :=
  let k := (a / b).log2
  let bp2 := b * (1 <<< k)
  let anch := pickAnchorAux a bp2 (1, 1, 0, 0) logAnchors
  let num := anch.1
  let den := anch.2.1
  let alo := anch.2.2.1
  let ahi := anch.2.2.2
  let P := a * den - num * bp2
  let Q := num * bp2
  let dlo := (2 * P * logScale) / (2 * Q + P)
  let dhi := (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P))
  (k * 693147180 + alo + dlo, k * 693147181 + ahi + dhi)

def logRatLo (a b : Nat) : Nat := (logRatBounds a b).1
def logRatHi (a b : Nat) : Nat := (logRatBounds a b).2
def logNatLo (n : Nat) : Nat := logRatLo n 1
def logNatHi (n : Nat) : Nat := logRatHi n 1

theorem logRatBounds_correct {a b : Nat} (hb : 1 ≤ b) (hab : b ≤ a) :
    ((logRatLo a b : ℝ) / logScale) ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ ((logRatHi a b : ℝ) / logScale) := by
  unfold logRatLo logRatHi logRatBounds
  set k := (a / b).log2
  set bp2 := b * (1 <<< k)
  have hq_pos : 0 < a / b := Nat.div_pos hab hb
  have h2k_le : 2 ^ k ≤ a / b := Nat.log2_self_le hq_pos.ne'
  have hbp2_le : bp2 ≤ a := by
    have h1 : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [show bp2 = b * (1 <<< k) from rfl, h1]
    have := (Nat.le_div_iff_mul_le hb).mp h2k_le
    nlinarith
  have hpick := pickAnchorAux_spec a bp2 (1, 1, 0, 0) logAnchors (by simp [logAnchors])
    (by simpa using hbp2_le) (fun x hx => hx)
  set anch := pickAnchorAux a bp2 (1, 1, 0, 0) logAnchors
  obtain ⟨hnum_pos, hden_pos, halo_le, hahi_ge⟩ := logAnchors_valid anch hpick.1
  have hQ_pos : 0 < anch.1 * bp2 := by
    have : 0 < bp2 := by
      have : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      rw [show bp2 = b * (1 <<< k) from rfl, this]; positivity
    exact Nat.mul_pos hnum_pos this
  set P := a * anch.2.1 - anch.1 * bp2
  set Q := anch.1 * bp2
  have hPQ : a * anch.2.1 = Q + P := by
    have := hpick.2; omega
  have hbp2_real : (bp2 : ℝ) = (b : ℝ) * (2 : ℝ) ^ k := by
    have : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [show bp2 = b * (1 <<< k) from rfl, this]; push_cast; rfl
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hnum_posR : (0 : ℝ) < anch.1 := by exact_mod_cast hnum_pos
  have hden_posR : (0 : ℝ) < anch.2.1 := by exact_mod_cast hden_pos
  have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hP_nnR : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hfac : (a : ℝ) / b = (2 : ℝ) ^ k * ((anch.1 : ℝ) / anch.2.1) * (1 + (P : ℝ) / Q) := by
    have hPQ_R : (a : ℝ) * anch.2.1 = (Q : ℝ) + P := by exact_mod_cast hPQ
    have hQ_R : (Q : ℝ) = (anch.1 : ℝ) * (b : ℝ) * (2 : ℝ) ^ k := by
      calc (Q : ℝ) = (anch.1 : ℝ) * bp2 := by exact_mod_cast (rfl : Q = anch.1 * bp2)
        _ = (anch.1 : ℝ) * ((b : ℝ) * (2 : ℝ) ^ k) := by rw [hbp2_real]
        _ = _ := by ring
    field_simp
    nlinarith
  have hlog_eq : Real.log ((a : ℝ) / b) =
      (k : ℝ) * Real.log 2 + Real.log ((anch.1 : ℝ) / anch.2.1) + Real.log (1 + (P : ℝ) / Q) := by
    rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hd_lo := two_mul_div_add_le_log_one_add (show (0 : ℝ) ≤ (P : ℝ) / Q by positivity)
  have hd_hi := log_one_add_le_mul_div (show (0 : ℝ) ≤ (P : ℝ) / Q by positivity)
  have hlog2_lo : (693147180 : ℝ) / logScale ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num [logScale]; linarith
  have hlog2_hi : Real.log 2 ≤ (693147181 : ℝ) / logScale := by
    have := Real.log_two_lt_d9; norm_num [logScale]; linarith
  have hS_pos : (0 : ℝ) < logScale := by norm_num [logScale]
  dsimp only
  constructor
  · have hdlo_le : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) / logScale ≤
        2 * ((P : ℝ) / Q) / (2 + (P : ℝ) / Q) := by
      have hden_pos' : 0 < 2 * Q + P := by omega
      have hdiv_le : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) * (2 * Q + P) ≤
          2 * P * logScale := by
        exact_mod_cast Nat.div_mul_le_self (2 * P * logScale) (2 * Q + P)
      have h1 : (((2 * P * logScale) / (2 * Q + P) : Nat) : ℝ) / logScale ≤
          (2 * (P : ℝ)) / (2 * Q + P) := by
        rw [div_le_div_iff₀ hS_pos (by positivity)]
        linarith
      have h2 : (2 * (P : ℝ)) / (2 * Q + P) = 2 * ((P : ℝ) / Q) / (2 + (P : ℝ) / Q) := by
        field_simp
      linarith
    have hk_le : (k : ℝ) * (693147180 : ℝ) / logScale ≤ (k : ℝ) * Real.log 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg k)
    rw [hlog_eq]
    push_cast
    rw [add_div, add_div]
    linarith
  · have hdhi_ge : ((P : ℝ) / Q) * (2 + (P : ℝ) / Q) / (2 * (1 + (P : ℝ) / Q)) ≤
        (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) /
          logScale := by
      have hden_pos' : 0 < 2 * Q * (Q + P) := by positivity
      have hceil : P * (2 * Q + P) * logScale ≤
          ((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P))) *
            (2 * Q * (Q + P)) := by
        have hmod := Nat.div_add_mod (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) (2 * Q * (Q + P))
        have hlt := Nat.mod_lt (P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) hden_pos'
        rw [Nat.mul_comm] at hmod
        omega
      have hceilR : (P : ℝ) * (2 * Q + P) * logScale ≤
          (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) *
            (2 * Q * (Q + P)) := by exact_mod_cast hceil
      have h1 : (P : ℝ) * (2 * Q + P) / (2 * Q * (Q + P)) ≤
          (((P * (2 * Q + P) * logScale + 2 * Q * (Q + P) - 1) / (2 * Q * (Q + P)) : Nat) : ℝ) /
            logScale := by
        rw [div_le_div_iff₀ (by positivity) hS_pos]
        linarith
      have h2 : ((P : ℝ) / Q) * (2 + (P : ℝ) / Q) / (2 * (1 + (P : ℝ) / Q)) =
          (P : ℝ) * (2 * Q + P) / (2 * Q * (Q + P)) := by
        field_simp
      linarith
    have hk_ge : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693147181 : ℝ) / logScale := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlog2_hi (Nat.cast_nonneg k)
    rw [hlog_eq]
    push_cast
    rw [add_div, add_div]
    linarith

/- ### Part 2: FTC antiderivatives and zero-constant `π(x)` bounds for `x ≥ 10^7` -/

private lemma integral_one_div_log_sq_lower {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b / (Real.log b) ^ 2 - a / (Real.log a) ^ 2 ≤ ∫ t in a..b, 1 / (Real.log t) ^ 2 := by
  let F : ℝ → ℝ := fun t => t / (Real.log t) ^ 2
  let F' : ℝ → ℝ := fun t => (Real.log t - 2) / (Real.log t) ^ 3
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlog_ne : Real.log t ≠ 0 := hlog_pos.ne'
    have hd_sq : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log t / t) t := by
      have hp := (Real.hasDerivAt_log ht0).pow 2
      have heq : (2 : ℝ) * (Real.log t) ^ (2 - 1) * t⁻¹ = 2 * Real.log t / t := by
        simp [div_eq_mul_inv]
      simpa only [Nat.cast_ofNat] using heq ▸ hp
    have hdiv := (hasDerivAt_id t).fun_div hd_sq (pow_ne_zero 2 hlog_ne)
    have heq : (1 * (Real.log t) ^ 2 - t * (2 * Real.log t / t)) / ((Real.log t) ^ 2) ^ 2 = F' t := by
      dsimp only [F']; field_simp
    simpa only [id_eq, heq] using hdiv
  have hcont : ContinuousOn F' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h3 : (Real.log t) ^ 3 ≠ 0 := pow_ne_zero 3 hlog_ne
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [← hftc]
  apply intervalIntegral.integral_mono_on hab hcont.intervalIntegrable
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))
  intro t ht
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  dsimp only [F']
  rw [div_le_div_iff₀ (pow_pos hlog_pos 3) (pow_pos hlog_pos 2)]
  nlinarith

private lemma integral_one_div_log_sq_upper {a b : ℝ} (ha : (10 ^ 7 : ℝ) ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (Real.log t) ^ 2 ≤
      (b / (Real.log b) ^ 2 + 3 * b / (Real.log b) ^ 3) -
      (a / (Real.log a) ^ 2 + 3 * a / (Real.log a) ^ 3) := by
  let G : ℝ → ℝ := fun t => t / (Real.log t) ^ 2 + 3 * t / (Real.log t) ^ 3
  let G' : ℝ → ℝ := fun t => 1 / (Real.log t) ^ 2 + (Real.log t - 9) / (Real.log t) ^ 4
  have hlog_ge9 : ∀ t : ℝ, (10 ^ 7 : ℝ) ≤ t → 9 ≤ Real.log t := by
    intro t ht
    have h1 : Real.log (10 ^ 7 : ℝ) ≤ Real.log t := Real.log_le_log (by positivity) ht
    have h2 : Real.log (10 ^ 7 : ℝ) = 7 * (Real.log 2 + Real.log 5) := by
      rw [Real.log_pow, Real.log_ten_eq]; push_cast; ring
    have := Real.log_two_gt_d9
    have := Real.log_five_gt_d9
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt G (G' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := by linarith [hlog_ge9 t (by linarith [ht.1])]
    have hlog_ne : Real.log t ≠ 0 := hlog_pos.ne'
    have hd2 : HasDerivAt (fun x => x / (Real.log x) ^ 2)
        ((Real.log t - 2) / (Real.log t) ^ 3) t := by
      have hd_sq : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log t / t) t := by
        have hp := (Real.hasDerivAt_log ht0).pow 2
        have heq : (2 : ℝ) * (Real.log t) ^ (2 - 1) * t⁻¹ = 2 * Real.log t / t := by
          simp [div_eq_mul_inv]
        simpa only [Nat.cast_ofNat] using heq ▸ hp
      have hdiv := (hasDerivAt_id t).fun_div hd_sq (pow_ne_zero 2 hlog_ne)
      have heq : (1 * (Real.log t) ^ 2 - t * (2 * Real.log t / t)) / ((Real.log t) ^ 2) ^ 2 =
          (Real.log t - 2) / (Real.log t) ^ 3 := by field_simp
      simpa only [id_eq, heq] using hdiv
    have hd3 : HasDerivAt (fun x => 3 * x / (Real.log x) ^ 3)
        (3 * (Real.log t - 3) / (Real.log t) ^ 4) t := by
      have hnum : HasDerivAt (fun x => 3 * x) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
      have hd_cb : HasDerivAt (fun x => (Real.log x) ^ 3) (3 * (Real.log t) ^ 2 / t) t := by
        have hp := (Real.hasDerivAt_log ht0).pow 3
        have heq : (3 : ℝ) * (Real.log t) ^ (3 - 1) * t⁻¹ = 3 * (Real.log t) ^ 2 / t := by
          simp [div_eq_mul_inv]
        simpa only [Nat.cast_ofNat] using heq ▸ hp
      have hdiv := hnum.fun_div hd_cb (pow_ne_zero 3 hlog_ne)
      have heq : (3 * (Real.log t) ^ 3 - 3 * t * (3 * (Real.log t) ^ 2 / t)) / ((Real.log t) ^ 3) ^ 2 =
          3 * (Real.log t - 3) / (Real.log t) ^ 4 := by field_simp
      simpa only [heq] using hdiv
    have hadd := hd2.fun_add hd3
    have heq : (Real.log t - 2) / (Real.log t) ^ 3 + 3 * (Real.log t - 3) / (Real.log t) ^ 4 = G' t := by
      dsimp only [G']; field_simp; ring
    simpa only [heq] using hadd
  have hcont : ContinuousOn G' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (by linarith [hlog_ge9 t (by linarith [ht.1])] : 0 < Real.log t).ne'
    have h2 : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 hlog_ne
    have h4 : (Real.log t) ^ 4 ≠ 0 := pow_ne_zero 4 hlog_ne
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [← hftc]
  apply intervalIntegral.integral_mono_on hab
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))
    hcont.intervalIntegrable
  intro t ht
  have h9 : 9 ≤ Real.log t := hlog_ge9 t (by linarith [ht.1])
  have hlog_pos : 0 < Real.log t := by linarith
  dsimp only [G']
  have hnn : 0 ≤ (Real.log t - 9) / (Real.log t) ^ 4 := div_nonneg (by linarith) (by positivity)
  linarith

private lemma log_10M_bounds :
    (16.1180956 : ℝ) < Real.log (10 ^ 7 : ℝ) ∧ Real.log (10 ^ 7 : ℝ) < 16.1180957 := by
  have h : Real.log (10 ^ 7 : ℝ) = 7 * (Real.log 2 + Real.log 5) := by
    rw [Real.log_pow, Real.log_ten_eq]; push_cast; ring
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  have := Real.log_five_gt_d9
  have := Real.log_five_lt_d9
  rw [h]
  constructor <;> linarith

private lemma intervalIntegrable_theta_div {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => θ t / (t * (Real.log t) ^ 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
    (Set.Icc_subset_Icc_left ha)

theorem pi_lower_10M
    (htheta_lo : ∀ t : ℝ, (10 ^ 7 : ℝ) ≤ t → 0.9400 * t ≤ θ t)
    (hI_lo : (36183 : ℝ) ≤ ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2))
    {x : ℝ} (hx : (10 ^ 7 : ℝ) ≤ x) :
    0.9400 * (x / Real.log x + x / (Real.log x) ^ 2) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : 2 ≤ x := by linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have hsplit : ∫ t in (2 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) =
      (∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2)) +
      (∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_theta_div le_rfl (by norm_num))
      (intervalIntegrable_theta_div (by norm_num) hx)).symm
  rw [hsplit]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hmain : 0.9400 * (x / Real.log x) ≤ θ x / Real.log x := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (htheta_lo x hx) hlogx_pos.le
  have hint : 0.9400 * (x / (Real.log x) ^ 2 - (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2) ≤
      ∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) := by
    calc 0.9400 * (x / (Real.log x) ^ 2 - (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2)
        ≤ 0.9400 * ∫ t in (10 ^ 7 : ℝ)..x, 1 / (Real.log t) ^ 2 :=
          mul_le_mul_of_nonneg_left (integral_one_div_log_sq_lower (by norm_num) hx) (by norm_num)
      _ = ∫ t in (10 ^ 7 : ℝ)..x, 0.9400 * (1 / (Real.log t) ^ 2) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) := by
          apply intervalIntegral.integral_mono_on hx
            ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul _)
            (intervalIntegrable_theta_div (by norm_num) hx)
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have hth := htheta_lo t ht.1
          have h1 : 0.9400 * (1 / (Real.log t) ^ 2) = (0.9400 * t) / (t * (Real.log t) ^ 2) := by
            field_simp
          rw [h1]
          exact div_le_div_of_nonneg_right hth (by positivity)
  have hconst : 0.9400 * ((10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2) ≤ 36183 := by
    have hlog := log_10M_bounds.1
    have hsq : (16.1180956 : ℝ) ^ 2 ≤ (Real.log (10 ^ 7 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlog.le 2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem pi_upper_10M
    (htheta_hi : ∀ t : ℝ, (10 ^ 7 : ℝ) ≤ t → θ t ≤ 1.0562 * t)
    (hI_hi : ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) ≤ 48222)
    {x : ℝ} (hx : (10 ^ 7 : ℝ) ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      1.0562 * (x / Real.log x + x / (Real.log x) ^ 2 + 3 * x / (Real.log x) ^ 3) := by
  have hx2 : 2 ≤ x := by linarith
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2]
  have hsplit : ∫ t in (2 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) =
      (∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2)) +
      (∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_theta_div le_rfl (by norm_num))
      (intervalIntegrable_theta_div (by norm_num) hx)).symm
  rw [hsplit]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hmain : θ x / Real.log x ≤ 1.0562 * (x / Real.log x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (htheta_hi x hx) hlogx_pos.le
  have hint : ∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2) ≤
      1.0562 * ((x / (Real.log x) ^ 2 + 3 * x / (Real.log x) ^ 3) -
        ((10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2 +
          3 * (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 3)) := by
    calc ∫ t in (10 ^ 7 : ℝ)..x, θ t / (t * (Real.log t) ^ 2)
        ≤ ∫ t in (10 ^ 7 : ℝ)..x, 1.0562 * (1 / (Real.log t) ^ 2) := by
          apply intervalIntegral.integral_mono_on hx
            (intervalIntegrable_theta_div (by norm_num) hx)
            ((Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul _)
          intro t ht
          have ht0 : 0 < t := by linarith [ht.1]
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have hth := htheta_hi t ht.1
          have h1 : 1.0562 * (1 / (Real.log t) ^ 2) = (1.0562 * t) / (t * (Real.log t) ^ 2) := by
            field_simp
          rw [h1]
          exact div_le_div_of_nonneg_right hth (by positivity)
      _ = 1.0562 * ∫ t in (10 ^ 7 : ℝ)..x, 1 / (Real.log t) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_one_div_log_sq_upper le_rfl hx) (by norm_num)
  have hconst : 48222 ≤ 1.0562 * ((10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2 +
      3 * (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 3) := by
    have hlog := log_10M_bounds.2
    have hlog_pos : 0 < Real.log (10 ^ 7 : ℝ) := Real.log_pos (by norm_num)
    have hsq : (Real.log (10 ^ 7 : ℝ)) ^ 2 ≤ (16.1180957 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog.le 2
    have hcb : (Real.log (10 ^ 7 : ℝ)) ^ 3 ≤ (16.1180957 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hlog_pos.le hlog.le 3
    have h1 : (10 ^ 7 : ℝ) / (16.1180957 : ℝ) ^ 2 ≤ (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    have h2 : 3 * (10 ^ 7 : ℝ) / (16.1180957 : ℝ) ^ 3 ≤
        3 * (10 ^ 7 : ℝ) / (Real.log (10 ^ 7 : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcb
    norm_num at h1 h2
    linarith
  linarith

/- ### Part 3: Helper to pin `∫_2^{10^7} θ(t)/(t log^2 t) dt` from breakpoint `π` table -/

private lemma integrableOn_pi_div_id {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume a b := by
  have h1 : MonotoneOn (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) (Set.uIcc a b) := by
    intro x _ y _ hxy
    dsimp only
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hxy)
  have h2 : ContinuousOn (fun t : ℝ => (t : ℝ)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (continuousAt_inv₀ (by linarith [ht.1])).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) * t⁻¹) volume a b :=
    (h1.intervalIntegrable (μ := volume)).mul_continuousOn h2
  convert hint using 1
  ext t; rw [div_eq_mul_inv]

private lemma integral_pi_div_segment {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (a.primeCounting : ℝ) * Real.log ((b : ℝ) / a) ≤
      ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ∧
    ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
      (b.primeCounting : ℝ) * Real.log ((b : ℝ) / a) := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) < a := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : ∫ t in (a : ℝ)..(b : ℝ), (1 : ℝ) / t = Real.log ((b : ℝ) / a) := by
    rw [integral_one_div_of_pos ha0 hb0]
  have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume (a : ℝ) (b : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le habR]
    intro t ht
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := linarith [ht.1]))
  constructor
  · calc (a.primeCounting : ℝ) * Real.log ((b : ℝ) / a)
        = ∫ t in (a : ℝ)..(b : ℝ), (a.primeCounting : ℝ) * (1 / t) := by
          rw [intervalIntegral.integral_const_mul, hlog]
      _ ≤ ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
          apply intervalIntegral.integral_mono_on habR (hint_inv.const_mul _)
            (integrableOn_pi_div_id haR habR)
          intro t ht
          have hfl : a ≤ ⌊t⌋₊ := Nat.le_floor ht.1
          have hpi : (a.primeCounting : ℝ) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
            exact_mod_cast Nat.monotone_primeCounting hfl
          have ht0 : 0 < t := by linarith [ht.1]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hpi ht0.le
  · calc ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t
        ≤ ∫ t in (a : ℝ)..(b : ℝ), (b.primeCounting : ℝ) * (1 / t) := by
          apply intervalIntegral.integral_mono_on habR
            (integrableOn_pi_div_id haR habR) (hint_inv.const_mul _)
          intro t ht
          have hfl : ⌊t⌋₊ ≤ b := Nat.floor_le_of_le ht.2
          have hpi : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (b.primeCounting : ℝ) := by
            exact_mod_cast Nat.monotone_primeCounting hfl
          have ht0 : 0 < t := by linarith [ht.1]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hpi ht0.le
      _ = (b.primeCounting : ℝ) * Real.log ((b : ℝ) / a) := by
          rw [intervalIntegral.integral_const_mul, hlog]

def piIntLoSum : List (Nat × Nat) → Nat
  | [] => 0
  | [_] => 0
  | (a, pa) :: (b, pb) :: rest => pa * logRatLo b a + piIntLoSum ((b, pb) :: rest)

def piIntHiSum : List (Nat × Nat) → Nat
  | [] => 0
  | [_] => 0
  | (a, _pa) :: (b, pb) :: rest => pb * logRatHi b a + piIntHiSum ((b, pb) :: rest)

theorem piInt_chain_bounds :
    ∀ (pts : List (Nat × Nat)) (a _pa b pb : Nat),
      pts.head? = some (a, _pa) → pts.getLast? = some (b, pb) →
      2 ≤ a →
      (∀ p ∈ pts, p.2 = p.1.primeCounting) →
      pts.IsChain (fun p q => p.1 ≤ q.1) →
      ((piIntLoSum pts : ℝ) / logScale) ≤
        ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ∧
      ∫ t in (a : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
        ((piIntHiSum pts : ℝ) / logScale) := by
  intro pts
  induction pts with
  | nil => intro _ _ _ _ h; simp at h
  | cons p rest ih =>
    rcases rest with _ | ⟨q, rest'⟩
    · intro a _pa b pb h1 h2 _ _ _
      simp only [List.head?_cons, Option.some.injEq] at h1
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      rcases h1 with rfl
      injection h2 with h2'; rcases h2' with rfl
      simp [piIntLoSum, piIntHiSum]
    · intro a _pa b pb hhead hlast ha2 hpi hchain
      simp only [List.head?_cons, Option.some.injEq] at hhead
      have hp1 : p.1 = a := congrArg Prod.fst hhead
      have hlast' : (q :: rest').getLast? = some (b, pb) := by
        simpa [List.getLast?_cons_cons] using hlast
      have hpq : p.1 ≤ q.1 := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (q :: rest').IsChain (fun x y => x.1 ≤ y.1) :=
        (List.isChain_cons_cons.mp hchain).2
      have hpi' : ∀ x ∈ q :: rest', x.2 = x.1.primeCounting :=
        fun x hx => hpi x (List.mem_cons_of_mem _ hx)
      have hrec := ih q.1 q.2 b pb rfl hlast' (by omega) hpi' hchain'
      have hqb : q.1 ≤ b := by
        have hmem : ∀ (L : List (Nat × Nat)) (u v : Nat × Nat),
            L.head? = some u → L.getLast? = some v → L.IsChain (fun x y => x.1 ≤ y.1) → u.1 ≤ v.1 := by
          intro L
          induction L with
          | nil => intro _ _ h; simp at h
          | cons x xs ihL =>
            rcases xs with _ | ⟨y, ys⟩
            · intro u v hu hv _
              simp at hu hv; subst hu; subst hv; exact le_rfl
            · intro u v hu hv hc
              simp at hu; subst hu
              have hxy := (List.isChain_cons_cons.mp hc).1
              have hy := ihL y v rfl (by simpa [List.getLast?_cons_cons] using hv)
                (List.isChain_cons_cons.mp hc).2
              omega
        exact hmem (q :: rest') q (b, pb) rfl hlast' hchain'
      rw [← hp1]
      have hsplit : ∫ t in (p.1 : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t =
          (∫ t in (p.1 : ℝ)..(q.1 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) +
          (∫ t in (q.1 : ℝ)..(b : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (integrableOn_pi_div_id (by exact_mod_cast (show 2 ≤ p.1 by omega)) (by exact_mod_cast hpq))
          (integrableOn_pi_div_id (by exact_mod_cast (show 2 ≤ q.1 by omega))
            (by exact_mod_cast hqb))).symm
      obtain ⟨hseg_lo, hseg_hi⟩ := integral_pi_div_segment (by omega : 2 ≤ p.1) hpq
      obtain ⟨hlog_lo, hlog_hi⟩ := logRatBounds_correct (by omega : 1 ≤ p.1) hpq
      have hp_eq : p.2 = p.1.primeCounting := hpi p (by simp)
      have hq_eq : q.2 = q.1.primeCounting := hpi q (by simp)
      rw [hsplit]
      unfold piIntLoSum piIntHiSum
      push_cast
      rw [add_div, add_div]
      constructor
      · have hmul : (p.2 : ℝ) * (logRatLo q.1 p.1 : ℝ) / logScale ≤
            (p.1.primeCounting : ℝ) * Real.log ((q.1 : ℝ) / p.1) := by
          rw [hp_eq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hlog_lo (Nat.cast_nonneg _)
        linarith [hrec.1]
      · have hmul : (q.1.primeCounting : ℝ) * Real.log ((q.1 : ℝ) / p.1) ≤
            (q.2 : ℝ) * (logRatHi q.1 p.1 : ℝ) / logScale := by
          rw [hq_eq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hlog_hi (Nat.cast_nonneg _)
        linarith [hrec.2]

theorem theta_10M_integral_from_table
    (pts : List (Nat × Nat))
    (hhead : pts.head? = some (2, 1))
    (hlast : pts.getLast? = some (10000000, 664579))
    (hpi : ∀ p ∈ pts, p.2 = p.1.primeCounting)
    (hchain : pts.IsChain (fun p q => p.1 ≤ q.1))
    (hlo_chk : (664579 : ℝ) * 16.1180956 - (piIntHiSum pts : ℝ) / logScale ≥ 9940000)
    (hhi_chk : (664579 : ℝ) * 16.1180957 - (piIntLoSum pts : ℝ) / logScale ≤ 10080000) :
    (36183 : ℝ) ≤ ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) ∧
    ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) ≤ 48222 := by
  have h10M : ((10000000 : ℕ) : ℝ) = (10 ^ 7 : ℝ) := by norm_num
  have hpi10M : Nat.primeCounting 10000000 = 664579 := by
    have hmem : (10000000, 664579) ∈ pts := List.mem_of_getLast? hlast
    exact (hpi _ hmem).symm
  have hfl : ⌊(10 ^ 7 : ℝ)⌋₊ = 10000000 := by
    rw [← h10M]; exact Nat.floor_natCast 10000000
  have hI_eq : ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), θ t / (t * (Real.log t) ^ 2) =
      (664579 : ℝ) - θ (10 ^ 7 : ℝ) / Real.log (10 ^ 7 : ℝ) := by
    have h := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (10 ^ 7 : ℝ)) (by norm_num)
    rw [hfl, hpi10M] at h
    push_cast at h
    linarith
  have hth_eq : θ (10 ^ 7 : ℝ) =
      (664579 : ℝ) * Real.log (10 ^ 7 : ℝ) -
        ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
    have h := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral (x := (10 ^ 7 : ℝ)) (by norm_num)
    rw [hfl, hpi10M] at h
    push_cast at h
    exact h
  obtain ⟨hint_lo, hint_hi⟩ := piInt_chain_bounds pts 2 1 10000000 664579 hhead hlast (by decide) hpi hchain
  rw [h10M] at hint_lo hint_hi
  simp only [Nat.cast_ofNat] at hint_lo hint_hi
  obtain ⟨hlog_lo, hlog_hi⟩ := log_10M_bounds
  have hlog_pos : 0 < Real.log (10 ^ 7 : ℝ) := Real.log_pos (by norm_num)
  have hth_lo : (9940000 : ℝ) ≤ θ (10 ^ 7 : ℝ) := by
    rw [hth_eq]
    have h1 : (664579 : ℝ) * 16.1180956 ≤ (664579 : ℝ) * Real.log (10 ^ 7 : ℝ) := by linarith
    have h2 : ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
        (piIntHiSum pts : ℝ) / logScale := by convert hint_hi using 1
    linarith [hlo_chk]
  have hth_hi : θ (10 ^ 7 : ℝ) ≤ 10080000 := by
    rw [hth_eq]
    have h1 : (664579 : ℝ) * Real.log (10 ^ 7 : ℝ) ≤ (664579 : ℝ) * 16.1180957 := by linarith
    have h2 : (piIntLoSum pts : ℝ) / logScale ≤
        ∫ t in (2 : ℝ)..(10 ^ 7 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by convert hint_lo using 1
    linarith [hhi_chk]
  rw [hI_eq]
  constructor
  · have hdiv : θ (10 ^ 7 : ℝ) / Real.log (10 ^ 7 : ℝ) ≤ 10080000 / 16.1180956 := by
      calc θ (10 ^ 7 : ℝ) / Real.log (10 ^ 7 : ℝ)
          ≤ 10080000 / Real.log (10 ^ 7 : ℝ) := div_le_div_of_nonneg_right hth_hi hlog_pos.le
        _ ≤ 10080000 / 16.1180956 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_lo.le
    have hnum : (10080000 : ℝ) / 16.1180956 ≤ 664579 - 36183 := by norm_num
    linarith
  · have hdiv : 9940000 / 16.1180957 ≤ θ (10 ^ 7 : ℝ) / Real.log (10 ^ 7 : ℝ) := by
      calc 9940000 / 16.1180957
          ≤ 9940000 / Real.log (10 ^ 7 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_hi.le
        _ ≤ θ (10 ^ 7 : ℝ) / Real.log (10 ^ 7 : ℝ) :=
            div_le_div_of_nonneg_right hth_lo hlog_pos.le
    have hnum : (664579 : ℝ) - 48222 ≤ 9940000 / 16.1180957 := by norm_num
    linarith

/- ### Part 4: Exact finite Abel summation lower bound for `∑_{L < p ≤ U} 1/p` -/

private lemma abel_sum_Ioc_inv (pi_fn : ℕ → ℝ) {L U : ℕ} (_hL : 1 ≤ L) (hLU : L < U) :
    ∑ k ∈ Ioc L U, (pi_fn k - pi_fn (k - 1)) / (k : ℝ) =
      pi_fn U / (U : ℝ) - pi_fn L / ((L + 1 : ℕ) : ℝ) +
      ∑ k ∈ Icc (L + 1) (U - 1), pi_fn k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, U = L + 1 + d := ⟨U - (L + 1), by omega⟩
  clear hLU
  induction d with
  | zero =>
    have hIoc : Ioc L (L + 1 + 0) = {L + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    have hIcc : Icc (L + 1) (L + 1 + 0 - 1) = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hIoc, hIcc, sum_singleton, sum_empty]
    simp only [add_zero, Nat.add_sub_cancel]
    ring
  | succ d ih =>
    have hIoc : Ioc L (L + 1 + (d + 1)) = insert (L + 1 + (d + 1)) (Ioc L (L + 1 + d)) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    have hnot : (L + 1 + (d + 1)) ∉ Ioc L (L + 1 + d) := by simp
    rw [hIoc, sum_insert hnot, ih]
    have hIcc : Icc (L + 1) (L + 1 + (d + 1) - 1) =
        insert (L + 1 + d) (Icc (L + 1) (L + 1 + d - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot2 : (L + 1 + d) ∉ Icc (L + 1) (L + 1 + d - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot2]
    have hpred : L + 1 + (d + 1) - 1 = L + 1 + d := by omega
    rw [hpred]
    have hsucc : L + 1 + d + 1 = L + 1 + (d + 1) := by omega
    rw [hsucc]
    ring

private lemma primeCounting_sub_pred (k : ℕ) (hk : 1 ≤ k) :
    (k.primeCounting : ℝ) - ((k - 1).primeCounting : ℝ) = if k.Prime then 1 else 0 := by
  have h1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h1]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  rw [← h1]
  by_cases hp : k.Prime <;> simp [hp]

private lemma integral_one_div_t_log_t {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (t * Real.log t) = Real.log (Real.log b / Real.log a) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.log (Real.log x)) (1 / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have := (Real.hasDerivAt_log ht0).log hlog_pos.ne'
    convert this using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hmul : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog_ne
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by linarith)).ne']

theorem sum_inv_primes_lower
    (hpi_lo : ∀ m : ℕ, 101 ≤ m →
      0.9400 * ((m : ℝ) / Real.log m + (m : ℝ) / (Real.log m) ^ 2) ≤ (m.primeCounting : ℝ))
    {L U : ℕ} (hL : 100 ≤ L) (hLU : L < U) :
    (U.primeCounting : ℝ) / U - (L.primeCounting : ℝ) / L +
      0.9400 * Real.log (Real.log U / Real.log (L + 1 : ℕ)) ≤
      ∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p := by
  have hsum_eq : ∑ p ∈ (Ioc L U).filter Nat.Prime, (1 : ℝ) / p =
      ∑ k ∈ Ioc L U, ((k.primeCounting : ℝ) - ((k - 1).primeCounting : ℝ)) / k := by
    rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [primeCounting_sub_pred k hk1]
    split_ifs <;> simp
  rw [hsum_eq, abel_sum_Ioc_inv (fun k => (k.primeCounting : ℝ)) (by omega) hLU]
  have hL_bound : (L.primeCounting : ℝ) / ((L + 1 : ℕ) : ℝ) ≤ (L.primeCounting : ℝ) / L := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < L by omega))
    exact_mod_cast (show L ≤ L + 1 by omega)
  have hterm : ∀ k ∈ Icc (L + 1) (U - 1),
      0.9400 * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t) ≤
        (k.primeCounting : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk101 : 101 ≤ k := by have := (mem_Icc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hint_le : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t) ≤
        1 / ((k : ℝ) * Real.log k) := by
      have hab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + 1 by omega)
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
        rw [Set.uIcc_of_le hab]
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1, (show (2 : ℝ) ≤ k by exact_mod_cast (show 2 ≤ k by omega))])).ne'
        have hmul : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlt_ne
        exact ContinuousAt.continuousWithinAt (by fun_prop)
      calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t)
          ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / ((k : ℝ) * Real.log k) := by
            apply intervalIntegral.integral_mono_on hab hcont.intervalIntegrable
              intervalIntegrable_const
            intro t ht
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact mul_le_mul ht.1 (Real.log_le_log hk_pos ht.1) hlogk_pos.le (by linarith [ht.1])
        _ = 1 / ((k : ℝ) * Real.log k) := by
            rw [intervalIntegral.integral_const]
            push_cast
            simp
    have hdiff_eq : (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    have hlog_le_k : Real.log k ≤ (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos hk_pos; linarith
    have halg : 1 / ((k : ℝ) * Real.log k) ≤
        ((k : ℝ) / Real.log k + (k : ℝ) / (Real.log k) ^ 2) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
      push_cast
      rw [show (k : ℝ) / Real.log k + (k : ℝ) / (Real.log k) ^ 2 =
          (k : ℝ) * (Real.log k + 1) / (Real.log k) ^ 2 by field_simp]
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod := mul_le_mul_of_nonneg_left hlog_le_k (mul_pos hk_pos hlogk_pos).le
      linarith
    calc 0.9400 * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t)
        ≤ 0.9400 * (1 / ((k : ℝ) * Real.log k)) :=
          mul_le_mul_of_nonneg_left hint_le (by norm_num)
      _ ≤ 0.9400 * (((k : ℝ) / Real.log k + (k : ℝ) / (Real.log k) ^ 2) *
            (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left halg (by norm_num)
      _ = (0.9400 * ((k : ℝ) / Real.log k + (k : ℝ) / (Real.log k) ^ 2)) *
            (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by rw [← hdiff_eq]; ring
      _ ≤ (k.primeCounting : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (hpi_lo k hk101)
          rw [hdiff_eq]; positivity
  have hsum_int : ∑ k ∈ Icc (L + 1) (U - 1),
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t) =
      Real.log (Real.log U / Real.log (L + 1 : ℕ)) := by
    have htele : ∀ d : ℕ, ∑ k ∈ Icc (L + 1) (L + d),
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (t * Real.log t) =
        Real.log (Real.log ((L + 1 + d : ℕ) : ℝ) / Real.log (L + 1 : ℕ)) := by
      intro d
      induction d with
      | zero =>
        have : Icc (L + 1) (L + 0) = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [this, sum_empty]
        simp
      | succ d ih =>
        have hIcc : Icc (L + 1) (L + (d + 1)) = insert (L + 1 + d) (Icc (L + 1) (L + d)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : (L + 1 + d) ∉ Icc (L + 1) (L + d) := by simp only [mem_Icc]; omega
        rw [hIcc, sum_insert hnot, ih,
          integral_one_div_t_log_t (by exact_mod_cast (show 2 ≤ L + 1 + d by omega))
            (by exact_mod_cast (show L + 1 + d ≤ L + 1 + d + 1 by omega))]
        have hlog1 : 0 < Real.log (L + 1 : ℕ) :=
          Real.log_pos (by exact_mod_cast (show 1 < L + 1 by omega))
        have hlog2 : 0 < Real.log ((L + 1 + d : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < L + 1 + d by omega))
        have hlog3 : 0 < Real.log ((L + 1 + d + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < L + 1 + d + 1 by omega))
        rw [← Real.log_mul (div_pos hlog3 hlog2).ne' (div_pos hlog2 hlog1).ne']
        congr 1
        have heq : L + 1 + (d + 1) = L + 1 + d + 1 := by omega
        rw [heq]; field_simp
    have hU : U - 1 = L + (U - (L + 1)) := by omega
    have hU2 : L + 1 + (U - (L + 1)) = U := by omega
    rw [hU, htele (U - (L + 1)), hU2]
  have hsum_le : 0.9400 * Real.log (Real.log U / Real.log (L + 1 : ℕ)) ≤
      ∑ k ∈ Icc (L + 1) (U - 1), (k.primeCounting : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    rw [← hsum_int, mul_sum]
    exact sum_le_sum hterm
  linarith

end ColtonPiAbel
