import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.MenelausGrids
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Melchior

namespace Conjectures.Goldbach.GreenTao2013

open Classical

/-! ### Multi-grids, Dual Sylvester-Gallai, and Fact 1 (Concurrent Line Convexity Bound) -/

/-- A multi-grid (Green-Tao grid) on line l with respect to distinct reference points q1, q2 ∈ l:
    a union of at most n^(1/30) ratio grids on l with the same reference pair (q1, q2). -/
def IsMultiGrid (n : ℕ) (l q1 q2 : RP2) (X : Finset RP2) : Prop :=
  ∃ parts : List (Finset RP2),
    parts.length ^ 30 ≤ n ∧
    (∀ S ∈ parts, IsRatioGrid n l q1 q2 S) ∧
    (∀ x ∈ X, ∃ S ∈ parts, x ∈ S)

lemma isMultiGrid_of_isRatioGrid {n : ℕ} (hn : 1 ≤ n) {l q1 q2 : RP2} {X : Finset RP2}
    (hX : IsRatioGrid n l q1 q2 X) : IsMultiGrid n l q1 q2 X :=
  ⟨[X], by simpa using hn, by intro S hS; simp only [List.mem_singleton] at hS; exact hS ▸ hX,
   fun x hx => ⟨X, List.mem_singleton_self X, hx⟩⟩

/-- Intersection of a multi-grid X and an inequivalent single ratio grid X' on the same line:
    |X ∩ X'|^210 ≤ 70^210 * n^205 (exponent 205/210 = 1/30 + 66/70 < 1). -/
theorem inequivalent_multigrid_inter_le {n : ℕ} (hn : 1 ≤ n)
    {l q1 q2 q1' q2' : RP2} {X X' : Finset RP2}
    (hX : IsMultiGrid n l q1 q2 X) (hX' : IsRatioGrid n l q1' q2' X')
    (hineq : ¬ ((q1 = q1' ∧ q2 = q2') ∨ (q1 = q2' ∧ q2 = q1'))) :
    (X ∩ X').card ^ 210 ≤ 70 ^ 210 * n ^ 205 := by
  obtain ⟨parts, hlen, hparts, hcov⟩ := hX
  -- Bound |X ∩ X'| ≤ ∑_{S ∈ parts} |S ∩ X'|
  have hsum_le : (X ∩ X').card ≤ (parts.map (fun S => (S ∩ X').card)).sum := by
    induction parts generalizing X with
    | nil =>
      have hemp : X ∩ X' = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
        intro ⟨hx, _⟩; obtain ⟨S, hS, _⟩ := hcov x hx; simp at hS
      rw [hemp]; simp
    | cons S rest ih =>
      -- Every element of X ∩ X' is in (S ∩ X') or in ((X \ S) ∩ X')
      let Xrest := X \ S
      have hcov_rest : ∀ x ∈ Xrest, ∃ T ∈ rest, x ∈ T := by
        intro x hx
        have hxX := (Finset.mem_sdiff.mp hx).1
        have hxS := (Finset.mem_sdiff.mp hx).2
        obtain ⟨T, hT, hxT⟩ := hcov x hxX
        rcases List.mem_cons.mp hT with rfl | hTrest
        · exact absurd hxT hxS
        · exact ⟨T, hTrest, hxT⟩
      have hsub : X ∩ X' ⊆ (S ∩ X') ∪ (Xrest ∩ X') := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxX, hxX'⟩
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hxX'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxS⟩, hxX'⟩)
      have h1 : (X ∩ X').card ≤ (S ∩ X').card + (Xrest ∩ X').card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := ih (by
        have : rest.length ≤ (S :: rest).length := by simp
        exact (Nat.pow_le_pow_left this 30).trans hlen)
        (fun T hT => hparts T (List.mem_cons_of_mem S hT)) hcov_rest
      simp only [List.map_cons, List.sum_cons]
      omega
  -- Each term |S ∩ X'| satisfies |S ∩ X'|^70 ≤ 70^70 * n^66
  -- Hence (X ∩ X').card ≤ parts.length * max_{S ∈ parts} |S ∩ X'|
  -- Cleanly: let M be the max of |S ∩ X'| over S ∈ parts
  have hex_max : ∃ M : ℕ, M ^ 70 ≤ 70 ^ 70 * n ^ 66 ∧
      (parts.map (fun S => (S ∩ X').card)).sum ≤ parts.length * M := by
    clear hsum_le hcov hlen
    induction parts with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons S rest ih =>
      obtain ⟨M, hM, hsum⟩ := ih (fun T hT => hparts T (List.mem_cons_of_mem S hT))
      have hS := inequivalent_grids_inter_le hn (hparts S (List.mem_cons_self ..)) hX' hineq
      refine ⟨max (S ∩ X').card M, ?_, ?_⟩
      · rcases max_cases (S ∩ X').card M with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact hS
        · exact hM
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 : (S ∩ X').card ≤ max (S ∩ X').card M := le_max_left _ _
        have h2 : M ≤ max (S ∩ X').card M := le_max_right _ _
        have h3 : rest.length * M ≤ rest.length * max (S ∩ X').card M := Nat.mul_le_mul_left _ h2
        linarith
  obtain ⟨M, hM70, hsumM⟩ := hex_max
  have hcard_le : (X ∩ X').card ≤ parts.length * M := hsum_le.trans hsumM
  calc (X ∩ X').card ^ 210
      ≤ (parts.length * M) ^ 210 := Nat.pow_le_pow_left hcard_le 210
    _ = (parts.length ^ 30) ^ 7 * (M ^ 70) ^ 3 := by ring
    _ ≤ n ^ 7 * (70 ^ 70 * n ^ 66) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hlen 7) (Nat.pow_le_pow_left hM70 3)
    _ = 70 ^ 210 * n ^ 205 := by ring

/-- Dual Sylvester-Gallai Theorem (from Melchior's inequality):
    for any finite set L of non-concurrent lines in RP2, there are two distinct lines li, lj ∈ L
    whose intersection point lies on no other line of L. -/
theorem dual_sylvester_gallai (L : Finset RP2)
    (hnc : ∀ O : RP2, ¬ ∀ l ∈ L, incident O l) :
    ∃ li ∈ L, ∃ lj ∈ L, li ≠ lj ∧
      ∀ lk ∈ L, incident (meet li lj) lk → lk = li ∨ lk = lj := by
  have hnc' : ∀ p : RP2, linePoints L p ≠ L := by
    intro p hEq
    apply hnc p
    intro l hl
    have : l ∈ linePoints L p := hEq.symm ▸ hl
    exact (incident_comm l p).mp (Finset.mem_filter.mp this).2
  have hmel := melchior_t2_bound L hnc'
  have hpos : 0 < (ordinaryLines L).card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have hq_card : (linePoints L q).card = 2 := (Finset.mem_filter.mp hq).2
  obtain ⟨li, lj, hne, hpair⟩ := Finset.card_eq_two.mp hq_card
  have hli_mem : li ∈ linePoints L q := by rw [hpair]; simp
  have hlj_mem : lj ∈ linePoints L q := by rw [hpair]; simp
  have hliL : li ∈ L := (Finset.mem_filter.mp hli_mem).1
  have hljL : lj ∈ L := (Finset.mem_filter.mp hlj_mem).1
  have hq_li : incident q li := (incident_comm li q).mp (Finset.mem_filter.mp hli_mem).2
  have hq_lj : incident q lj := (incident_comm lj q).mp (Finset.mem_filter.mp hlj_mem).2
  have hq_eq : q = meet li lj := meet_unique hne hq_li hq_lj
  refine ⟨li, hliL, lj, hljL, hne, ?_⟩
  intro lk hlk hinc
  have hlk_mem : lk ∈ linePoints L q :=
    Finset.mem_filter.mpr ⟨hlk, (incident_comm lk q).mpr (hq_eq.symm ▸ hinc)⟩
  rw [hpair] at hlk_mem
  simpa using hlk_mem

/-- Strict convexity or concavity of f(y) = log |(c1*y + c2) / (c3*y + c4)| on any convex set
    where numerator, denominator, and 2*c1*c3*y + c2*c3 + c1*c4 do not vanish. -/
private lemma linear_frac_log_strictConvex_or_concave {c1 c2 c3 c4 : ℝ}
    {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hu : ∀ y ∈ I, c1 * y + c2 ≠ 0)
    (hv : ∀ y ∈ I, c3 * y + c4 ≠ 0)
    (hsign : (∀ y ∈ I, 0 < (c2 * c3 - c1 * c4) * (2 * c1 * c3 * y + c2 * c3 + c1 * c4)) ∨
             (∀ y ∈ I, (c2 * c3 - c1 * c4) * (2 * c1 * c3 * y + c2 * c3 + c1 * c4) < 0)) :
    let f := fun y : ℝ => Real.log |(c1 * y + c2) / (c3 * y + c4)|
    StrictConvexOn ℝ I f ∨ StrictConcaveOn ℝ I f := by
  intro f
  let f1 := fun y : ℝ => c1 / (c1 * y + c2) - c3 / (c3 * y + c4)
  have hf_deriv : ∀ y ∈ I, HasDerivAt f (f1 y) y := by
    intro y hy
    have hu0 := hu y hy
    have hv0 := hv y hy
    have hdiv_ne : (c1 * y + c2) / (c3 * y + c4) ≠ 0 := div_ne_zero hu0 hv0
    have h1 : HasDerivAt (fun t => c1 * t + c2) c1 y := by
      simpa using ((hasDerivAt_id y).const_mul c1).add_const c2
    have h2 : HasDerivAt (fun t => c3 * t + c4) c3 y := by
      simpa using ((hasDerivAt_id y).const_mul c3).add_const c4
    have hq := h1.div h2 hv0
    have hlog := HasDerivAt.log hq hdiv_ne
    have hfeq : f = fun t => Real.log ((c1 * t + c2) / (c3 * t + c4)) := by
      ext t; exact Real.log_abs _
    rw [hfeq]
    convert hlog using 1
    have hdenom : y * c3 + c4 ≠ 0 := by rwa [mul_comm]
    dsimp only [f1, Pi.div_apply]
    field_simp [hu0, hv0, hdenom]
  let f2 := fun y : ℝ =>
    (c2 * c3 - c1 * c4) * (2 * c1 * c3 * y + c2 * c3 + c1 * c4) /
      ((c1 * y + c2) ^ 2 * (c3 * y + c4) ^ 2)
  have hf1_deriv : ∀ y ∈ I, HasDerivAt f1 (f2 y) y := by
    intro y hy
    have hu0 := hu y hy
    have hv0 := hv y hy
    have h1d : HasDerivAt (fun t => c1 * t + c2) c1 y := by
      simpa using ((hasDerivAt_id y).const_mul c1).add_const c2
    have h2d : HasDerivAt (fun t => c3 * t + c4) c3 y := by
      simpa using ((hasDerivAt_id y).const_mul c3).add_const c4
    have h1q : HasDerivAt (fun t => c1 / (c1 * t + c2)) (-(c1 * c1) / (c1 * y + c2) ^ 2) y := by
      convert (hasDerivAt_const y c1).div h1d hu0 using 1; ring
    have h2q : HasDerivAt (fun t => c3 / (c3 * t + c4)) (-(c3 * c3) / (c3 * y + c4) ^ 2) y := by
      convert (hasDerivAt_const y c3).div h2d hv0 using 1; ring
    have hsub := h1q.sub h2q
    convert hsub using 1
    dsimp only [f2]
    field_simp [hu0, hv0]
    ring
  have hf_cont : ContinuousOn f I := fun y hy => (hf_deriv y hy).continuousAt.continuousWithinAt
  rcases hsign with hpos | hneg
  · left
    have hf1_mono : StrictMonoOn f1 I := by
      refine strictMonoOn_of_deriv_pos hI_conv (fun y hy => (hf1_deriv y hy).continuousAt.continuousWithinAt) ?_
      intro y hy
      have hyI : y ∈ I := interior_subset hy
      rw [(hf1_deriv y hyI).deriv]
      dsimp only [f2]
      exact div_pos (hpos y hyI) (mul_pos (sq_pos_of_ne_zero (hu y hyI)) (sq_pos_of_ne_zero (hv y hyI)))
    have hderiv_mono : StrictMonoOn (deriv f) (interior I) := by
      intro x hx y hy hxy
      rw [(hf_deriv x (interior_subset hx)).deriv, (hf_deriv y (interior_subset hy)).deriv]
      exact hf1_mono (interior_subset hx) (interior_subset hy) hxy
    exact hderiv_mono.strictConvexOn_of_deriv hI_conv hf_cont
  · right
    have hf1_anti : StrictAntiOn f1 I := by
      refine strictAntiOn_of_deriv_neg hI_conv (fun y hy => (hf1_deriv y hy).continuousAt.continuousWithinAt) ?_
      intro y hy
      have hyI : y ∈ I := interior_subset hy
      rw [(hf1_deriv y hyI).deriv]
      dsimp only [f2]
      exact div_neg_of_neg_of_pos (hneg y hyI) (mul_pos (sq_pos_of_ne_zero (hu y hyI)) (sq_pos_of_ne_zero (hv y hyI)))
    have hderiv_anti : StrictAntiOn (deriv f) (interior I) := by
      intro x hx y hy hxy
      rw [(hf_deriv x (interior_subset hx)).deriv, (hf_deriv y (interior_subset hy)).deriv]
      exact hf1_anti (interior_subset hx) (interior_subset hy) hxy
    exact hderiv_anti.strictConcaveOn_of_deriv hI_conv hf_cont

/-- Fact 1 core convexity bound (Green-Tao Lemma 6.12, Fact 1):
    If X is a ratio grid on line l, and the additive coordinate y(x) = α / projRatio A Q x
    (for distinct A, Q ∈ l and α ≠ 0) has difference set size <= n^(11/10),
    then X.card ^ 70 ≤ 70 ^ 70 * n ^ 66. -/
theorem concurrent_additive_vs_ratio_grid {n : ℕ} (hn : 1 ≤ n)
    {l A Q q1 q2 : RP2} {X : Finset RP2} {α : ℝ}
    (hAQ : A ≠ Q) (hAl : incident A l) (hQl : incident Q l) (hα : α ≠ 0)
    (hX : IsRatioGrid n l q1 q2 X)
    (hXA : ∀ x ∈ X, x ≠ A) (hXQ : ∀ x ∈ X, x ≠ Q)
    (hdiff : (Finset.image₂ (· - ·)
        (X.image (fun x => α / projRatio A Q x))
        (X.image (fun x => α / projRatio A Q x))).card ^ 10 ≤ n ^ 11) :
    X.card ^ 70 ≤ 70 ^ 70 * n ^ 66 := by
  rcases hX with ⟨hq12, hq1l, hq2l, hXmem, _, hXdiff⟩
  obtain ⟨⟨a0, b0⟩, hA_lin, _⟩ :=
    exists_unique_lincomb_on_line hq12 hq1l hq2l (repV A) ((incident_iff_dot3_repV A l).mp hAl)
  obtain ⟨⟨c0, d0⟩, hQ_lin, _⟩ :=
    exists_unique_lincomb_on_line hq12 hq1l hq2l (repV Q) ((incident_iff_dot3_repV Q l).mp hQl)
  have hdet0 : a0 * d0 - b0 * c0 ≠ 0 := by
    intro h0
    have hA_ne : a0 ≠ 0 ∨ b0 ≠ 0 := by
      by_contra h; push Not at h; apply repV_ne_zero A
      rw [hA_lin, h.1, h.2]; simp [smul3, vadd]
    have hQ_ne : c0 ≠ 0 ∨ d0 ≠ 0 := by
      by_contra h; push Not at h; apply repV_ne_zero Q
      rw [hQ_lin, h.1, h.2]; simp [smul3, vadd]
    apply hAQ
    rcases hA_ne with ha0 | hb0
    · have hc0 : c0 ≠ 0 := by
        intro hc; rcases hQ_ne with h1 | hd0
        · exact h1 hc
        · rw [hc, mul_zero, sub_zero] at h0; exact mul_ne_zero ha0 hd0 h0
      apply eq_of_repV_smul (div_ne_zero ha0 hc0)
      rw [hA_lin, hQ_lin]; simp only [smul3, vadd, Prod.mk.injEq]
      have h1 : a0 / c0 * c0 = a0 := div_mul_cancel₀ a0 hc0
      have h2 : a0 / c0 * d0 = b0 := by
        apply (mul_left_inj' hc0).mp
        rw [mul_right_comm, div_mul_cancel₀ a0 hc0]; linarith only [h0]
      refine ⟨by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]⟩
    · have hd0 : d0 ≠ 0 := by
        intro hd; rcases hQ_ne with hc0 | h2
        · rw [hd, mul_zero, zero_sub] at h0; exact mul_ne_zero hb0 hc0 (by linarith only [h0])
        · exact h2 hd
      apply eq_of_repV_smul (div_ne_zero hb0 hd0)
      rw [hA_lin, hQ_lin]; simp only [smul3, vadd, Prod.mk.injEq]
      have h2 : b0 / d0 * d0 = b0 := div_mul_cancel₀ b0 hd0
      have h1 : b0 / d0 * c0 = a0 := by
        apply (mul_left_inj' hd0).mp
        rw [mul_right_comm, div_mul_cancel₀ b0 hd0]; linarith only [h0]
      refine ⟨by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2],
              by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]⟩
  let c1 := b0; let c2 := α * d0; let c3 := a0; let c4 := α * c0
  have hdet : c2 * c3 - c1 * c4 ≠ 0 := by
    have heq : c2 * c3 - c1 * c4 = α * (a0 * d0 - b0 * c0) := by dsimp only [c1, c2, c3, c4]; ring
    rw [heq]; exact mul_ne_zero hα hdet0
  let g : RP2 → ℝ := fun x => α / projRatio A Q x
  let t : RP2 → ℝ := fun x => Real.log |projRatio q1 q2 x|
  let f : ℝ → ℝ := fun y => Real.log |(c1 * y + c2) / (c3 * y + c4)|
  -- Show f (g x) = t x for all x ∈ X
  have hf_eq : ∀ x ∈ X, f (g x) = t x := by
    intro x hx
    obtain ⟨hxl, _, _⟩ := hXmem x hx
    obtain ⟨hu_ne, lam, hlam_ne, hrepx⟩ := projRatio_spec hAQ hAl hQl hxl (hXA x hx) (hXQ x hx)
    have hy_ne : g x ≠ 0 := div_ne_zero hα hu_ne
    have hu_eq : projRatio A Q x = α / g x := by
      dsimp only [g]; field_simp [hα, hu_ne]
    have hlin : repV x = vadd (smul3 ((lam / g x) * (c3 * g x + c4)) (repV q1))
                              (smul3 ((lam / g x) * (c1 * g x + c2)) (repV q2)) := by
      rw [hrepx, hA_lin, hQ_lin, hu_eq]
      dsimp only [c1, c2, c3, c4, smul3, vadd]
      have h1 : lam / g x * (a0 * g x + α * c0) = lam * (a0 + α / g x * c0) := by
        field_simp [hy_ne]
      have h2 : lam / g x * (b0 * g x + α * d0) = lam * (b0 + α / g x * d0) := by
        field_simp [hy_ne]
      refine Prod.ext (by rw [h1, h2]; ring) (Prod.ext (by rw [h1, h2]; ring) (by rw [h1, h2]; ring))
    have hpr : projRatio q1 q2 x = (c1 * g x + c2) / (c3 * g x + c4) := by
      rw [projRatio_eq_of_lincomb hq12 hlin, mul_div_mul_left _ _ (div_ne_zero hlam_ne hy_ne)]
    dsimp only [f, t]; rw [hpr]
  -- Injectivity of g on X
  have hg_inj : Set.InjOn g (X : Set RP2) := by
    intro x1 hx1 x2 hx2 heq
    obtain ⟨hx1l, _, _⟩ := hXmem x1 hx1
    obtain ⟨hx2l, _, _⟩ := hXmem x2 hx2
    have h1 := (projRatio_spec hAQ hAl hQl hx1l (hXA x1 hx1) (hXQ x1 hx1)).1
    have h2 := (projRatio_spec hAQ hAl hQl hx2l (hXA x2 hx2) (hXQ x2 hx2)).1
    have hpr : projRatio A Q x1 = projRatio A Q x2 := by
      dsimp only [g] at heq
      have : α / projRatio A Q x1 * (projRatio A Q x1 * projRatio A Q x2) =
             α / projRatio A Q x2 * (projRatio A Q x1 * projRatio A Q x2) := congrArg (· * _) heq
      rw [← mul_assoc, div_mul_cancel₀ _ h1, mul_comm (projRatio A Q x1), ← mul_assoc,
          div_mul_cancel₀ _ h2] at this
      exact (mul_left_cancel₀ hα this).symm
    exact projRatio_inj hAQ hAl hQl hx1l hx2l (hXA x1 hx1) (hXQ x1 hx1) (hXA x2 hx2) (hXQ x2 hx2) hpr
  let Y := X.image g
  have hYcard : Y.card = X.card := Finset.card_image_of_injOn hg_inj
  let r1 : ℝ := -c2 / c1
  let r2 : ℝ := -c4 / c3
  let r3 : ℝ := -(c2 * c3 + c1 * c4) / (2 * c1 * c3)
  obtain ⟨I, hI_conv, hr1, hr2, hr3, hYI_card⟩ := exists_interval_avoiding_three Y r1 r2 r3
  have hu : ∀ y ∈ I, c1 * y + c2 ≠ 0 := by
    intro y hy h0
    have hc1 : c1 ≠ 0 := by
      intro h; rw [h, zero_mul, zero_add] at h0; rw [h, h0] at hdet; exact hdet (by ring)
    have hy_eq : y = r1 := by
      dsimp only [r1]; apply (mul_left_inj' hc1).mp; rw [div_mul_cancel₀ _ hc1]; linarith only [h0]
    exact hr1 (hy_eq ▸ hy)
  have hv : ∀ y ∈ I, c3 * y + c4 ≠ 0 := by
    intro y hy h0
    have hc3 : c3 ≠ 0 := by
      intro h; rw [h, zero_mul, zero_add] at h0; rw [h, h0] at hdet; exact hdet (by ring)
    have hy_eq : y = r2 := by
      dsimp only [r2]; apply (mul_left_inj' hc3).mp; rw [div_mul_cancel₀ _ hc3]; linarith only [h0]
    exact hr2 (hy_eq ▸ hy)
  have hlin_sign : (∀ y ∈ I, 0 < 2 * c1 * c3 * y + c2 * c3 + c1 * c4) ∨
                   (∀ y ∈ I, 2 * c1 * c3 * y + c2 * c3 + c1 * c4 < 0) := by
    by_cases h13 : c1 * c3 = 0
    · have hsum_ne : c2 * c3 + c1 * c4 ≠ 0 := by
        rcases mul_eq_zero.mp h13 with hc1 | hc3
        · rw [hc1, zero_mul, add_zero]; rw [hc1, zero_mul, sub_zero] at hdet; exact hdet
        · rw [hc3, mul_zero, zero_add]; rw [hc3, mul_zero, zero_sub] at hdet
          exact fun h => hdet (by linarith only [h])
      rcases lt_or_gt_of_ne hsum_ne with hlt | hgt
      · right; intro y _; rw [show 2 * c1 * c3 * y = 2 * (c1 * c3) * y by ring, h13]; linarith only [hlt]
      · left; intro y _; rw [show 2 * c1 * c3 * y = 2 * (c1 * c3) * y by ring, h13]; linarith only [hgt]
    · have h213 : 2 * c1 * c3 ≠ 0 := by
        intro h; apply h13; linarith only [h]
      have hroot : 2 * c1 * c3 * r3 + c2 * c3 + c1 * c4 = 0 := by
        dsimp only [r3]; rw [mul_div_cancel₀ _ h213]; ring
      rcases convex_avoids_one_side hI_conv hr3 with hlt | hgt
      · rcases lt_or_gt_of_ne h213 with hneg | hpos
        · left; intro y hy; have := hlt y hy; nlinarith only [hneg, this, hroot]
        · right; intro y hy; have := hlt y hy; nlinarith only [hpos, this, hroot]
      · rcases lt_or_gt_of_ne h213 with hneg | hpos
        · right; intro y hy; have := hgt y hy; nlinarith only [hneg, this, hroot]
        · left; intro y hy; have := hgt y hy; nlinarith only [hpos, this, hroot]
  have hsign : (∀ y ∈ I, 0 < (c2 * c3 - c1 * c4) * (2 * c1 * c3 * y + c2 * c3 + c1 * c4)) ∨
               (∀ y ∈ I, (c2 * c3 - c1 * c4) * (2 * c1 * c3 * y + c2 * c3 + c1 * c4) < 0) := by
    rcases lt_or_gt_of_ne hdet with hd_neg | hd_pos
    · rcases hlin_sign with hp | hn'
      · right; intro y hy; exact mul_neg_of_neg_of_pos hd_neg (hp y hy)
      · left; intro y hy; exact mul_pos_of_neg_of_neg hd_neg (hn' y hy)
    · rcases hlin_sign with hp | hn'
      · left; intro y hy; exact mul_pos hd_pos (hp y hy)
      · right; intro y hy; exact mul_neg_of_pos_of_neg hd_pos (hn' y hy)
  have hconv_or_conc := linear_frac_log_strictConvex_or_concave hI_conv hu hv hsign
  set YI := Y.filter (fun y => y ∈ I)
  have hYI_sub : (YI : Set ℝ) ⊆ I := fun y hy => (Finset.mem_filter.mp hy).2
  have hYI_bound : ((1 / 10 : ℝ) ^ 6) * (YI.card : ℝ) ^ 7 ≤
      (max ((Finset.image₂ (· - ·) YI YI).card : ℝ)
           ((Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card : ℝ)) ^ 6 := by
    rcases hconv_or_conc with hconv | hconc
    · exact Additive.convex_diff_sixth_power hconv hYI_sub
    · have hconv_neg : StrictConvexOn ℝ I (-f) := hconc.neg
      have hb := Additive.convex_diff_sixth_power hconv_neg hYI_sub
      have heq_neg : Finset.image₂ (· - ·) (YI.image (-f)) (YI.image (-f)) =
          Finset.image₂ (· - ·) (YI.image f) (YI.image f) := by
        ext w
        simp only [Finset.mem_image₂, Finset.mem_image, Pi.neg_apply]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨f v, ⟨v, hv, rfl⟩, f u, ⟨u, hu, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨-f v, ⟨v, hv, rfl⟩, -f u, ⟨u, hu, rfl⟩, by ring⟩
      rwa [heq_neg] at hb
  have hYI_sub_Y : YI ⊆ X.image g := fun y hy => (Finset.mem_filter.mp hy).1
  have hfYI_sub_X : YI.image f ⊆ X.image t := by
    intro w hw
    obtain ⟨y, hyI, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hyI).1
    rw [hf_eq x hxX]
    exact Finset.mem_image_of_mem t hxX
  have hd1 : (Finset.image₂ (· - ·) YI YI).card ^ 10 ≤ n ^ 11 := by
    have hle := Finset.card_le_card (Finset.image₂_subset (f := (· - ·)) hYI_sub_Y hYI_sub_Y)
    exact (Nat.pow_le_pow_left hle 10).trans hdiff
  have hd2 : (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card ^ 10 ≤ n ^ 11 := by
    have hle := Finset.card_le_card (Finset.image₂_subset (f := (· - ·)) hfYI_sub_X hfYI_sub_X)
    exact (Nat.pow_le_pow_left hle 10).trans hXdiff
  let M := max (Finset.image₂ (· - ·) YI YI).card (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card
  have hM10 : M ^ 10 ≤ n ^ 11 := by
    dsimp only [M]; rcases max_cases (Finset.image₂ (· - ·) YI YI).card
      (Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hd1
    · exact hd2
  have hYI7 : YI.card ^ 7 ≤ 10 ^ 6 * M ^ 6 := by
    have hMcast : (M : ℝ) = max ((Finset.image₂ (· - ·) YI YI).card : ℝ)
        ((Finset.image₂ (· - ·) (YI.image f) (YI.image f)).card : ℝ) := by
      dsimp only [M]; push_cast; rfl
    rw [← hMcast] at hYI_bound
    have hreal : (YI.card : ℝ) ^ 7 ≤ (10 : ℝ) ^ 6 * (M : ℝ) ^ 6 := by
      have h10 : (0 : ℝ) < (10 : ℝ) ^ 6 := by positivity
      have hm := mul_le_mul_of_nonneg_left hYI_bound (le_of_lt h10)
      have hcancel : (10 : ℝ) ^ 6 * (1 / 10 : ℝ) ^ 6 = 1 := by norm_num
      linarith [show (10 : ℝ) ^ 6 * ((1 / 10 : ℝ) ^ 6 * (YI.card : ℝ) ^ 7) = (YI.card : ℝ) ^ 7 by
        rw [← mul_assoc, hcancel, one_mul]]
    exact_mod_cast hreal
  have hYI70 : YI.card ^ 70 ≤ 10 ^ 60 * n ^ 66 := by
    calc YI.card ^ 70 = (YI.card ^ 7) ^ 10 := by rw [← pow_mul]
      _ ≤ (10 ^ 6 * M ^ 6) ^ 10 := Nat.pow_le_pow_left hYI7 10
      _ = 10 ^ 60 * (M ^ 10) ^ 6 := by ring
      _ ≤ 10 ^ 60 * (n ^ 11) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM10 6)
      _ = 10 ^ 60 * n ^ 66 := by ring
  have hYI_card' : X.card ≤ 4 * YI.card + 3 := by
    rw [← hYcard]; convert hYI_card
  by_cases hYI0 : YI.card = 0
  · have hX3 : X.card ≤ 3 := by omega
    calc X.card ^ 70 ≤ 3 ^ 70 := Nat.pow_le_pow_left hX3 70
      _ ≤ 70 ^ 70 := Nat.pow_le_pow_left (by omega) 70
      _ = 70 ^ 70 * 1 := (mul_one _).symm
      _ ≤ 70 ^ 70 * n ^ 66 := Nat.mul_le_mul_left _ (Nat.one_le_pow 66 n hn)
  · have hX7 : X.card ≤ 7 * YI.card := by omega
    calc X.card ^ 70 ≤ (7 * YI.card) ^ 70 := Nat.pow_le_pow_left hX7 70
      _ = 7 ^ 70 * YI.card ^ 70 := mul_pow 7 YI.card 70
      _ ≤ 7 ^ 70 * (10 ^ 60 * n ^ 66) := Nat.mul_le_mul_left _ hYI70
      _ = (7 ^ 70 * 10 ^ 60) * n ^ 66 := by ring
      _ ≤ (7 ^ 70 * 10 ^ 70) * n ^ 66 := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 70 ^ 70 * n ^ 66 := by rw [← mul_pow]; norm_num

end Conjectures.Goldbach.GreenTao2013
