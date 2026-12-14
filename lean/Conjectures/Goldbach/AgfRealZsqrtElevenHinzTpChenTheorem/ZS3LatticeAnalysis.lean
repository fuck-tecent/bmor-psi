import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Adapted from AntZsqrt3RademacherMitsuiTernary/ZS3LatticeAnalysis.lean (jiazhenz026, b14ada532, Apache-2.0).
-- Uses the present arithmetic or the corresponding analytic lemmas.
-- Adapted from AntZsqrt3RademacherMitsuiTernary.ZS3LatticeAnalysis, with specialized imports.

/-!
Field-independent real analysis for the hyperbolic lattice count.

Verbatim copy of Sections 2 and 3 of the template file QGold5Lattice: the 1D integer
interval count, the monotone / antitone sum versus integral bounds, the hyperbola
branch `hR`, the slice length `sliceLen` and its exact integral. Names and statements
are unchanged; nothing here mentions a number field. All declarations are public.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Finset

noncomputable section

/-! ### Section 2: 1D integer counting and monotone sum-integral bounds -/

/-- Number of integers in a bounded interval `[L, U]` (open, closed, or half-open) is within `1` of `max 0 (U - L)`. -/
lemma int_interval_card_approx {L U : ℝ} (P : ℝ → Prop)
    (hlo : ∀ x, L < x → x < U → P x) (hhi : ∀ x, P x → L ≤ x ∧ x ≤ U) :
    let S := (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => P (n : ℝ))
    |(S.card : ℝ) - max 0 (U - L)| ≤ 1 := by
  intro S
  by_cases hLU : U ≤ L
  · have hmax : max 0 (U - L) = 0 := max_eq_left (by linarith)
    rw [hmax, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have haP := hhi (a : ℝ) (Finset.mem_filter.mp ha).2
      have hbP := hhi (b : ℝ) (Finset.mem_filter.mp hb).2
      have heq : (a : ℝ) = (b : ℝ) := by linarith
      exact_mod_cast heq
    exact_mod_cast hcard
  · push Not at hLU
    have hmax : max 0 (U - L) = U - L := max_eq_right (by linarith)
    rw [hmax, abs_le]
    constructor
    · -- Lower bound: U - L - 1 ≤ S.card
      have hsub : Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1) ⊆ S := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply hlo
        · have h1 := Int.lt_floor_add_one L
          have h2 : ((⌊L⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          push_cast at h2; linarith
        · have h1 := Int.ceil_lt_add_one U
          have h2 : (n : ℝ) ≤ ((⌈U⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hn2
          push_cast at h2; linarith
      by_cases hne : ⌊L⌋ + 1 ≤ ⌈U⌉ - 1
      · have hc : (Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1)).card ≤ S.card := Finset.card_le_card hsub
        have hcr : ((⌈U⌉ - ⌊L⌋ - 1 : ℤ) : ℝ) ≤ (S.card : ℝ) := by
          have : (Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1)).card = (⌈U⌉ - ⌊L⌋ - 1).toNat := by
            rw [Int.card_Icc]; congr 1; omega
          rw [this] at hc
          have hnn : 0 ≤ ⌈U⌉ - ⌊L⌋ - 1 := by omega
          have h1 : (⌈U⌉ - ⌊L⌋ - 1 : ℤ) ≤ (S.card : ℤ) := by omega
          exact_mod_cast h1
        have hfl := Int.floor_le L
        have hcl := Int.le_ceil U
        push_cast at hcr
        linarith
      · have hle : ⌈U⌉ ≤ ⌊L⌋ + 1 := by omega
        have hfl := Int.floor_le L
        have hcl := Int.le_ceil U
        have hleR : (⌈U⌉ : ℝ) ≤ (⌊L⌋ : ℝ) + 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        linarith
    · -- Upper bound: S.card ≤ U - L + 1
      have hsub : S ⊆ Finset.Icc ⌈L⌉ ⌊U⌋ := by
        intro n hn
        have hP := hhi (n : ℝ) (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hP.1, Int.le_floor.mpr hP.2⟩
      have hc : S.card ≤ (Finset.Icc ⌈L⌉ ⌊U⌋).card := Finset.card_le_card hsub
      by_cases hne : ⌈L⌉ ≤ ⌊U⌋
      · have hcard : (Finset.Icc ⌈L⌉ ⌊U⌋).card = (⌊U⌋ - ⌈L⌉ + 1).toNat := by
          rw [Int.card_Icc]; congr 1; omega
        rw [hcard] at hc
        have h1 : (S.card : ℤ) ≤ ⌊U⌋ - ⌈L⌉ + 1 := by omega
        have h1r : (S.card : ℝ) ≤ ((⌊U⌋ - ⌈L⌉ + 1 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r
        have hfl := Int.floor_le U
        have hcl := Int.le_ceil L
        linarith
      · have hemp : Finset.Icc ⌈L⌉ ⌊U⌋ = ∅ := Finset.Icc_eq_empty hne
        rw [hemp, Finset.card_empty] at hc
        have hc0 : S.card = 0 := Nat.le_zero.mp hc
        rw [hc0]; simp; linarith

/-- Monotone increasing sum vs integral bound on `[a, b]`. -/
lemma monotoneOn_sum_sub_integral_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hmono : MonotoneOn f (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ)) - ∫ t in a..b, f t| ≤ 2 * M := by
  have hint : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := by
    intro u v hau huv hvb
    have hm : MonotoneOn f (Set.uIcc u v) := by
      rw [Set.uIcc_of_le huv]
      exact hmono.mono (Set.Icc_subset_Icc hau hvb)
    exact hm.intervalIntegrable
  by_cases hne : ⌈a⌉ ≤ ⌊b⌋
  · set k1 : ℤ := ⌈a⌉
    set k2 : ℤ := ⌊b⌋
    have ha_k1 : a ≤ (k1 : ℝ) := Int.le_ceil a
    have hk1_k2 : (k1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hne
    have hk2_b : (k2 : ℝ) ≤ b := Int.floor_le b
    have hk1_a : (k1 : ℝ) - a ≤ 1 := by
      have := Int.ceil_lt_add_one a; linarith
    have hb_k2 : b - (k2 : ℝ) ≤ 1 := by
      have := Int.lt_floor_add_one b; linarith
    -- Helper: sum of unit-step integrals equals integral from k1 to k2
    have htel : ∀ n : ℕ, (k1 : ℝ) + (n : ℝ) ≤ (k2 : ℝ) →
        ∑ j ∈ Finset.range n, ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t =
        ∫ t in (k1 : ℝ)..((k1 + n : ℤ) : ℝ), f t := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by push_cast at hm ⊢; linarith)]
        have h1 : a ≤ (k1 : ℝ) := ha_k1
        have h2 : (k1 : ℝ) ≤ ((k1 + m : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : ((k1 + m : ℤ) : ℝ) ≤ ((k1 + m + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h4 : ((k1 + m + 1 : ℤ) : ℝ) ≤ b := by
          have : ((k1 + (m + 1 : ℕ) : ℤ) : ℝ) ≤ (k2 : ℝ) := by push_cast at hm ⊢; linarith
          push_cast at this ⊢; linarith
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ h1 h2 (h3.trans h4)) (hint _ _ (h1.trans h2) h3 h4)
        convert hadd using 2 <;> push_cast <;> ring
    set n : ℕ := (k2 - k1).toNat
    have hn_eq : (k1 : ℤ) + (n : ℤ) = k2 := by omega
    have htel_full : ∑ j ∈ Finset.range n, ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t =
        ∫ t in (k1 : ℝ)..(k2 : ℝ), f t := by
      have h1 := htel n (by have : ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) := by exact_mod_cast hn_eq
                            push_cast at this; linarith)
      rwa [show ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) by exact_mod_cast hn_eq] at h1
    -- Express the Finset.Icc sum via Finset.range (n + 1)
    have hsum_range : ∑ k ∈ Finset.Icc k1 k2, f (k : ℝ) =
        ∑ j ∈ Finset.range (n + 1), f ((k1 + j : ℤ) : ℝ) := by
      refine Finset.sum_bij (fun k _ => (k - k1).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        rcases Finset.mem_Icc.mp hx with ⟨hx1, _⟩
        rcases Finset.mem_Icc.mp hy with ⟨hy1, _⟩
        omega
      · intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨k1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩
        congr 1; exact_mod_cast (show k = k1 + ((k - k1).toNat : ℤ) by omega)
    -- Step bounds on each unit interval
    have hstep_le : ∀ j ∈ Finset.range n,
        f ((k1 + j : ℤ) : ℝ) ≤ ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hu : a ≤ ((k1 + j : ℤ) : ℝ) := by
        have : (k1 : ℝ) ≤ ((k1 + j : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      have hv : ((k1 + j + 1 : ℤ) : ℝ) ≤ b := by
        have : (k1 + j + 1 : ℤ) ≤ k2 := by omega
        have : ((k1 + j + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast this
        linarith
      have hle_uv : ((k1 + j : ℤ) : ℝ) ≤ ((k1 + j + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hc : ∫ _t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f ((k1 + j : ℤ) : ℝ) =
          f ((k1 + j : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on hle_uv intervalIntegrable_const (hint _ _ hu hle_uv hv) ?_
      intro t ht
      exact hmono ⟨hu, hle_uv.trans hv⟩ ⟨hu.trans ht.1, ht.2.trans hv⟩ ht.1
    have hstep_ge : ∀ j ∈ Finset.range n,
        ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t ≤ f ((k1 + j + 1 : ℤ) : ℝ) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hu : a ≤ ((k1 + j : ℤ) : ℝ) := by
        have : (k1 : ℝ) ≤ ((k1 + j : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      have hv : ((k1 + j + 1 : ℤ) : ℝ) ≤ b := by
        have : (k1 + j + 1 : ℤ) ≤ k2 := by omega
        have : ((k1 + j + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast this
        linarith
      have hle_uv : ((k1 + j : ℤ) : ℝ) ≤ ((k1 + j + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hc : ∫ _t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f ((k1 + j + 1 : ℤ) : ℝ) =
          f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on hle_uv (hint _ _ hu hle_uv hv) intervalIntegrable_const ?_
      intro t ht
      exact hmono ⟨hu.trans ht.1, ht.2.trans hv⟩ ⟨hu.trans hle_uv, hv⟩ ht.2
    -- Split ∫ a..b into a..k1 + k1..k2 + k2..b
    have hsplit : ∫ t in a..b, f t =
        (∫ t in a..(k1 : ℝ), f t) + (∫ t in (k1 : ℝ)..(k2 : ℝ), f t) + (∫ t in (k2 : ℝ)..b, f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint a k1 le_rfl ha_k1 (hk1_k2.trans hk2_b)) (hint k1 k2 ha_k1 hk1_k2 hk2_b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint a k2 le_rfl (ha_k1.trans hk1_k2) hk2_b) (hint k2 b (ha_k1.trans hk1_k2) hk2_b le_rfl)
      linarith
    have hleft_nn : 0 ≤ ∫ t in a..(k1 : ℝ), f t :=
      intervalIntegral.integral_nonneg ha_k1 fun t ht => hnn t ⟨ht.1, ht.2.trans (hk1_k2.trans hk2_b)⟩
    have hright_nn : 0 ≤ ∫ t in (k2 : ℝ)..b, f t :=
      intervalIntegral.integral_nonneg hk2_b fun t ht => hnn t ⟨(ha_k1.trans hk1_k2).trans ht.1, ht.2⟩
    have hleft_le : ∫ t in a..(k1 : ℝ), f t ≤ M := by
      have h1 : ∫ t in a..(k1 : ℝ), f t ≤ ∫ _t in a..(k1 : ℝ), M :=
        intervalIntegral.integral_mono_on ha_k1 (hint a k1 le_rfl ha_k1 (hk1_k2.trans hk2_b))
          intervalIntegrable_const fun t ht => hle t ⟨ht.1, ht.2.trans (hk1_k2.trans hk2_b)⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith
    have hright_le : ∫ t in (k2 : ℝ)..b, f t ≤ M := by
      have h1 : ∫ t in (k2 : ℝ)..b, f t ≤ ∫ _t in (k2 : ℝ)..b, M :=
        intervalIntegral.integral_mono_on hk2_b (hint k2 b (ha_k1.trans hk1_k2) hk2_b le_rfl)
          intervalIntegrable_const fun t ht => hle t ⟨(ha_k1.trans hk1_k2).trans ht.1, ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith
    rw [abs_le, hsum_range, hsplit]
    constructor
    · -- Lower bound
      have hsum_ge : ∫ t in (k1 : ℝ)..(k2 : ℝ), f t ≤ ∑ j ∈ Finset.range n, f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [← htel_full]
        exact Finset.sum_le_sum hstep_ge
      have hshift : ∑ j ∈ Finset.range (n + 1), f ((k1 + j : ℤ) : ℝ) =
          f (k1 : ℝ) + ∑ j ∈ Finset.range n, f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      have hf1_nn : 0 ≤ f (k1 : ℝ) := hnn k1 ⟨ha_k1, hk1_k2.trans hk2_b⟩
      linarith
    · -- Upper bound
      rw [Finset.sum_range_succ]
      have hsum_le : ∑ j ∈ Finset.range n, f ((k1 + j : ℤ) : ℝ) ≤ ∫ t in (k1 : ℝ)..(k2 : ℝ), f t := by
        rw [← htel_full]
        exact Finset.sum_le_sum hstep_le
      have hfn_le : f ((k1 + n : ℤ) : ℝ) ≤ M := by
        rw [show ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) by exact_mod_cast hn_eq]
        exact hle k2 ⟨ha_k1.trans hk1_k2, hk2_b⟩
      linarith
  · -- Empty Icc: b - a < 1
    have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty hne
    rw [hemp, Finset.sum_empty, zero_sub, abs_neg]
    have hnn_int : 0 ≤ ∫ t in a..b, f t :=
      intervalIntegral.integral_nonneg hab fun t ht => hnn t ht
    rw [abs_of_nonneg hnn_int]
    have hlen : b - a ≤ 1 := by
      have h1 : ⌊b⌋ + 1 ≤ ⌈a⌉ := by omega
      have h1r : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast h1
      have h2 := Int.lt_floor_add_one b
      have h3 := Int.ceil_lt_add_one a
      have h4 := Int.le_ceil a
      have h5 := Int.floor_le b
      linarith
    have h1 : ∫ t in a..b, f t ≤ ∫ _t in a..b, M :=
      intervalIntegral.integral_mono_on hab (hint a b le_rfl hab le_rfl)
        intervalIntegrable_const fun t ht => hle t ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith

/-- Monotone decreasing sum vs integral bound on `[a, b]`. -/
lemma antitoneOn_sum_sub_integral_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hanti : AntitoneOn f (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ)) - ∫ t in a..b, f t| ≤ 2 * M := by
  let g : ℝ → ℝ := fun x => f (-x)
  have hg_mono : MonotoneOn g (Set.Icc (-b) (-a)) := by
    intro x hx y hy hxy
    exact hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hg_nn : ∀ x ∈ Set.Icc (-b) (-a), 0 ≤ g x := fun x hx =>
    hnn (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hg_le : ∀ x ∈ Set.Icc (-b) (-a), g x ≤ M := fun x hx =>
    hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbound := monotoneOn_sum_sub_integral_le (by linarith : -b ≤ -a) hM hg_mono hg_nn hg_le
  have hsum_eq : ∑ k ∈ Finset.Icc ⌈-b⌉ ⌊-a⌋, g (k : ℝ) = ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      rw [Int.ceil_neg] at h1
      rw [Int.floor_neg] at h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      refine ⟨-k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, neg_neg k⟩
      · rw [Int.ceil_neg]; omega
      · rw [Int.floor_neg]; omega
    · intro k _; simp [g]
  have hint_eq : ∫ t in (-b)..(-a), g t = ∫ t in a..b, f t := by
    simp [g]
  rwa [hsum_eq, hint_eq] at hbound

/-! ### Section 3: Exact 1D calculus for the hyperbolic sector slice -/

/-- Upper hyperbolic curve `hR R c = (-c + √(c² + 4R)) / 2`, solving `v(v + c) = R` for `v > 0`. -/
def hR (R c : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * R)) / 2

lemma hR_pos {R : ℝ} (hRpos : 0 < R) (c : ℝ) : 0 < hR R c := by
  unfold hR
  have hsq : c ^ 2 < c ^ 2 + 4 * R := by linarith
  have h1 : |c| < Real.sqrt (c ^ 2 + 4 * R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  have h2 : c ≤ |c| := le_abs_self c
  linarith

lemma hR_sq_add {R : ℝ} (hRpos : 0 < R) (c : ℝ) : hR R c * (hR R c + c) = R := by
  unfold hR
  have hnn : 0 ≤ c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hsq : Real.sqrt (c ^ 2 + 4 * R) ^ 2 = c ^ 2 + 4 * R := Real.sq_sqrt hnn
  nlinarith

lemma hR_zero {R : ℝ} (hRnn : 0 ≤ R) : hR R 0 = Real.sqrt R := by
  unfold hR
  rw [show (0 : ℝ) ^ 2 + 4 * R = (2 * Real.sqrt R) ^ 2 by rw [mul_pow, Real.sq_sqrt hRnn]; ring,
    Real.sqrt_sq (by positivity)]
  ring

lemma hR_antitone {R : ℝ} (hRpos : 0 < R) : Antitone (hR R) := by
  intro c1 c2 hle
  by_contra hlt
  push Not at hlt
  have h1 := hR_sq_add hRpos c1
  have h2 := hR_sq_add hRpos c2
  have hp1 := hR_pos hRpos c1
  have hp2 := hR_pos hRpos c2
  have h3 : hR R c1 + c1 < hR R c2 + c2 := by linarith
  have h4 : 0 < hR R c1 + c1 := by
    have : hR R c1 * (hR R c1 + c1) = R := h1
    nlinarith
  nlinarith

lemma hR_at_ray {R A : ℝ} (hRpos : 0 < R) (hApos : 0 < A) :
    hR R ((A - 1) * Real.sqrt (R / A)) = Real.sqrt (R / A) := by
  set s := Real.sqrt (R / A)
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hRpos hApos)
  have hssq : s ^ 2 = R / A := Real.sq_sqrt (div_pos hRpos hApos).le
  have hmul : s * (s + (A - 1) * s) = R := by
    calc s * (s + (A - 1) * s) = A * s ^ 2 := by ring
      _ = A * (R / A) := by rw [hssq]
      _ = R := mul_div_cancel₀ R hApos.ne'
  have heq := hR_sq_add hRpos ((A - 1) * s)
  have hp := hR_pos hRpos ((A - 1) * s)
  have hdiff : (hR R ((A - 1) * s) - s) * (hR R ((A - 1) * s) + s + (A - 1) * s) = 0 := by
    linarith
  have hsum_pos : 0 < hR R ((A - 1) * s) + s + (A - 1) * s := by
    have : s + (A - 1) * s = A * s := by ring
    nlinarith [mul_pos hApos hspos]
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · linarith
  · linarith

lemma hasDerivAt_hR {R : ℝ} (hRpos : 0 < R) (c : ℝ) :
    HasDerivAt (hR R) (-hR R c / Real.sqrt (c ^ 2 + 4 * R)) c := by
  have hpos : 0 < c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + 4 * R) (2 * c) c := by
    simpa using (hasDerivAt_pow 2 c).add_const (4 * R)
  have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 4 * R))
      (2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) c := hd1.sqrt hpos.ne'
  have hd3 : HasDerivAt (fun x : ℝ => (-x + Real.sqrt (x ^ 2 + 4 * R)) / 2)
      ((-1 + 2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) / 2) c :=
    ((hasDerivAt_id c).neg.add hd2).div_const 2
  have hderiv_eq : ((-1 + 2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) / 2) =
      -hR R c / Real.sqrt (c ^ 2 + 4 * R) := by
    unfold hR
    have hsr_ne : Real.sqrt (c ^ 2 + 4 * R) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsr_ne]
    ring
  rw [← hderiv_eq]
  exact hd3

lemma hasDerivAt_hR_antideriv {R : ℝ} (hRpos : 0 < R) (c : ℝ) :
    HasDerivAt (fun x : ℝ => -R * Real.log (hR R x) - hR R x ^ 2 / 2) (hR R c) c := by
  have hh := hR_pos hRpos c
  have hd_h := hasDerivAt_hR hRpos c
  have hd_log := (hd_h.log hh.ne').const_mul (-R)
  have hd_sq : HasDerivAt (fun x => hR R x ^ 2 / 2) (hR R c * (-hR R c / Real.sqrt (c ^ 2 + 4 * R))) c := by
    have := (hd_h.pow 2).div_const 2
    convert this using 1; ring
  have hsub := hd_log.sub hd_sq
  convert hsub using 1
  have hpos : 0 < c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hsr_ne : Real.sqrt (c ^ 2 + 4 * R) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (c ^ 2 + 4 * R) = 2 * hR R c + c := by unfold hR; ring
  have hmul := hR_sq_add hRpos c
  have hnum : R + hR R c ^ 2 = hR R c * Real.sqrt (c ^ 2 + 4 * R) := by
    rw [hsq]; linarith
  field_simp [hh.ne', hsr_ne]
  have h4 : c ^ 2 + R * 4 = c ^ 2 + 4 * R := by ring
  rw [h4]; linarith

lemma integral_hR {R : ℝ} (hRpos : 0 < R) (a b : ℝ) :
    ∫ c in a..b, hR R c =
      (-R * Real.log (hR R b) - hR R b ^ 2 / 2) - (-R * Real.log (hR R a) - hR R a ^ 2 / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun c _ => hasDerivAt_hR_antideriv hRpos c) ?_
  apply Continuous.intervalIntegrable
  unfold hR; fun_prop

/-- Slice length of `{(u, v) : v > 0, uv ≤ R, Av ≤ u < Bv}` at `u - v = c ≥ 0` for `1 ≤ A < B`. -/
def sliceLen (R A B c : ℝ) : ℝ :=
  if A = 1 then
    max 0 (hR R c - c / (B - 1))
  else
    max 0 (min (hR R c) (c / (A - 1)) - c / (B - 1))

lemma sliceLen_nonneg (R A B c : ℝ) : 0 ≤ sliceLen R A B c := by
  unfold sliceLen; split_ifs <;> exact le_max_left _ _

lemma sliceLen_le_sqrt {R A B c : ℝ} (hRpos : 0 < R) (hB : 1 < B) (hc : 0 ≤ c) :
    sliceLen R A B c ≤ Real.sqrt R := by
  have hh : hR R c ≤ Real.sqrt R := by
    rw [← hR_zero hRpos.le]; exact hR_antitone hRpos hc
  have hsub : 0 ≤ c / (B - 1) := div_nonneg hc (by linarith)
  unfold sliceLen
  split_ifs
  · exact max_le (Real.sqrt_nonneg R) (by linarith)
  · exact max_le (Real.sqrt_nonneg R) (by linarith [min_le_left (hR R c) (c / (A - 1))])

lemma ray_cutoff_lt {R A B : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) :
    (A - 1) * Real.sqrt (R / A) < (B - 1) * Real.sqrt (R / B) := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hApos.le
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
  have hlt : Real.sqrt A < Real.sqrt B := Real.sqrt_lt_sqrt hApos.le hAB
  have h1 : (A - 1) / Real.sqrt A < (B - 1) / Real.sqrt B := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos)]
    have hmul : 0 < Real.sqrt A * Real.sqrt B := mul_pos (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos)
    have hfactor : (B - 1) * Real.sqrt A - (A - 1) * Real.sqrt B =
        (Real.sqrt B - Real.sqrt A) * (Real.sqrt A * Real.sqrt B + 1) := by
      linear_combination Real.sqrt B * hsqA - Real.sqrt A * hsqB
    nlinarith [hlt, hmul]
  rw [Real.sqrt_div hRpos.le, Real.sqrt_div hRpos.le]
  have hr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  calc (A - 1) * (Real.sqrt R / Real.sqrt A)
      = ((A - 1) / Real.sqrt A) * Real.sqrt R := by ring
    _ < ((B - 1) / Real.sqrt B) * Real.sqrt R := mul_lt_mul_of_pos_right h1 hr
    _ = (B - 1) * (Real.sqrt R / Real.sqrt B) := by ring

lemma sliceLen_eq_on_left {R A B c : ℝ} (hRpos : 0 < R) (hA : 1 < A) (hAB : A < B)
    (hc0 : 0 ≤ c) (hcA : c ≤ (A - 1) * Real.sqrt (R / A)) :
    sliceLen R A B c = c / (A - 1) - c / (B - 1) := by
  unfold sliceLen
  rw [if_neg (ne_of_gt hA)]
  have hmin : min (hR R c) (c / (A - 1)) = c / (A - 1) := by
    apply min_eq_right
    have h1 : c / (A - 1) ≤ Real.sqrt (R / A) := by
      rw [div_le_iff₀ (by linarith : 0 < A - 1)]; linarith
    have h2 : Real.sqrt (R / A) ≤ hR R c := by
      rw [← hR_at_ray hRpos (by linarith : 0 < A)]
      exact hR_antitone hRpos hcA
    linarith
  rw [hmin]
  apply max_eq_right
  have hle : c / (B - 1) ≤ c / (A - 1) :=
    div_le_div_of_nonneg_left hc0 (by linarith) (by linarith)
  linarith

lemma sliceLen_eq_on_right {R A B c : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B)
    (hcA : (A - 1) * Real.sqrt (R / A) ≤ c) (hcB : c ≤ (B - 1) * Real.sqrt (R / B)) :
    sliceLen R A B c = hR R c - c / (B - 1) := by
  have hB : 1 < B := lt_of_le_of_lt hA hAB
  have hge : c / (B - 1) ≤ hR R c := by
    have h1 : c / (B - 1) ≤ Real.sqrt (R / B) := by
      rw [div_le_iff₀ (by linarith : 0 < B - 1)]; linarith
    have h2 : Real.sqrt (R / B) ≤ hR R c := by
      rw [← hR_at_ray hRpos (by linarith : 0 < B)]
      exact hR_antitone hRpos hcB
    linarith
  unfold sliceLen
  split_ifs with hA1
  · exact max_eq_right (by linarith)
  · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
    have hmin : min (hR R c) (c / (A - 1)) = hR R c := by
      apply min_eq_left
      have h1 : Real.sqrt (R / A) ≤ c / (A - 1) := by
        rw [le_div_iff₀ (by linarith : 0 < A - 1)]; linarith
      have h2 : hR R c ≤ Real.sqrt (R / A) := by
        rw [← hR_at_ray hRpos (by linarith : 0 < A)]
        exact hR_antitone hRpos hcA
      linarith
    rw [hmin]
    exact max_eq_right (by linarith)

lemma integral_sliceLen {R A B : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) :
    ∫ c in (0 : ℝ)..((B - 1) * Real.sqrt (R / B)), sliceLen R A B c =
      (R / 2) * Real.log (B / A) := by
  set cA : ℝ := (A - 1) * Real.sqrt (R / A)
  set cB : ℝ := (B - 1) * Real.sqrt (R / B)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have hcA_nn : 0 ≤ cA := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hcAB : cA ≤ cB := (ray_cutoff_lt hRpos hA hAB).le
  have h_hRA : hR R cA = Real.sqrt (R / A) := hR_at_ray hRpos hApos
  have h_hRB : hR R cB = Real.sqrt (R / B) := hR_at_ray hRpos hBpos
  -- Integral on [cA, cB]
  have hint_right : ∫ c in cA..cB, sliceLen R A B c =
      ∫ c in cA..cB, (hR R c - c / (B - 1)) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le hcAB] at hc
    exact sliceLen_eq_on_right hRpos hA hAB hc.1 hc.2
  have h_int_lin : ∀ u v d : ℝ, ∫ c in u..v, c / d = (v ^ 2 - u ^ 2) / (2 * d) := by
    intro u v d
    have h1 : (fun c : ℝ => c / d) = (fun c : ℝ => (1 / d) * c) := by ext c; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hint_right_val : ∫ c in cA..cB, sliceLen R A B c =
      (R / 2) * Real.log (B / A) + R / (2 * A) - R / (2 * B) - (cB ^ 2 - cA ^ 2) / (2 * (B - 1)) := by
    rw [hint_right, intervalIntegral.integral_sub
      (by unfold hR; exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_hR hRpos cA cB, h_int_lin cA cB (B - 1), h_hRA, h_hRB]
    have hsqA : Real.sqrt (R / A) ^ 2 = R / A := Real.sq_sqrt (div_pos hRpos hApos).le
    have hsqB : Real.sqrt (R / B) ^ 2 = R / B := Real.sq_sqrt (div_pos hRpos hBpos).le
    have hlogA : Real.log (Real.sqrt (R / A)) = (Real.log R - Real.log A) / 2 := by
      rw [Real.log_sqrt (div_pos hRpos hApos).le, Real.log_div hRpos.ne' hApos.ne']
    have hlogB : Real.log (Real.sqrt (R / B)) = (Real.log R - Real.log B) / 2 := by
      rw [Real.log_sqrt (div_pos hRpos hBpos).le, Real.log_div hRpos.ne' hBpos.ne']
    rw [hsqA, hsqB, hlogA, hlogB, Real.log_div hBpos.ne' hApos.ne']
    ring
  by_cases hA1 : A = 1
  · subst hA1
    have hcA0 : cA = 0 := by dsimp [cA]; ring
    rw [hcA0] at hint_right_val
    rw [hint_right_val]
    have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
      dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
    rw [hcB2]
    field_simp [hBpos.ne', hB1.ne']
    ring
  · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
    have hA1pos : 0 < A - 1 := by linarith
    have hint_left : ∫ c in (0 : ℝ)..cA, sliceLen R A B c =
        ∫ c in (0 : ℝ)..cA, (c / (A - 1) - c / (B - 1)) := by
      refine intervalIntegral.integral_congr fun c hc => ?_
      rw [Set.uIcc_of_le hcA_nn] at hc
      exact sliceLen_eq_on_left hRpos hAgt hAB hc.1 hc.2
    have hint_left_val : ∫ c in (0 : ℝ)..cA, sliceLen R A B c =
        cA ^ 2 / (2 * (A - 1)) - cA ^ 2 / (2 * (B - 1)) := by
      rw [hint_left, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        h_int_lin 0 cA (A - 1), h_int_lin 0 cA (B - 1)]
      ring
    have hi1 : IntervalIntegrable (sliceLen R A B) volume 0 cA := by
      refine (Continuous.intervalIntegrable
        (u := fun c : ℝ => c / (A - 1) - c / (B - 1)) (by fun_prop) 0 cA).congr ?_
      intro c hc; rw [Set.uIoc_of_le hcA_nn] at hc
      exact (sliceLen_eq_on_left hRpos hAgt hAB hc.1.le hc.2).symm
    have hi2 : IntervalIntegrable (sliceLen R A B) volume cA cB := by
      refine (Continuous.intervalIntegrable
        (u := fun c : ℝ => hR R c - c / (B - 1)) (by unfold hR; fun_prop) cA cB).congr ?_
      intro c hc; rw [Set.uIoc_of_le hcAB] at hc
      exact (sliceLen_eq_on_right hRpos hA hAB hc.1.le hc.2).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint_left_val, hint_right_val]
    have hcA2 : cA ^ 2 = (A - 1) ^ 2 * (R / A) := by
      dsimp [cA]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hApos).le]
    have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
      dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
    rw [hcA2, hcB2]
    field_simp [hApos.ne', hBpos.ne', hA1pos.ne', hB1.ne']
    ring

end

end ZS3Mitsui
