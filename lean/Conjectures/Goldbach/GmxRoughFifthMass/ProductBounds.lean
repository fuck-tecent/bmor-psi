import Conjectures.Goldbach.GmxRoughFifthMass.ProductAnchor
import Conjectures.Goldbach.GmxRoughFifthMass.MertensInputs
import Conjectures.Goldbach.GmxRoughFifthMass.SieveBridge

/-!
Comparison of the sieve product with the prime reciprocal sum. Cancellation
is over the half-open interval of primes [y,x). The difference between the
sums has a fixed sign, so the telescoping loss is charged only on the lower
side. Below the anchor we interpolate between certified jump limits.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Products
open Finset hiding val
open Real Filter
open scoped Topology
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

/-- Products over odd primes strictly below x and at most x, respectively. -/
def strictV (x : ℝ) := V ⌈x⌉₊
def closedV (x : ℝ) := V (⌊x⌋₊+1)

@[simp] theorem strictV_nat (n : ℕ) : strictV n = V n := by
  rw [strictV, Nat.ceil_natCast]

@[simp] theorem closedV_nat (n : ℕ) : closedV n = V (n+1) := by
  rw [closedV, Nat.floor_natCast]

theorem strictV_pos (x : ℝ) : 0 < strictV x := V_pos _
theorem closedV_pos (x : ℝ) : 0 < closedV x := V_pos _

theorem strictV_antitone : Antitone strictV := V_antitone.comp_monotone Nat.ceil_mono
theorem closedV_antitone : Antitone closedV :=
  fun _ _ h => V_antitone (Nat.add_le_add_right (Nat.floor_mono h) 1)

theorem closedV_le_strictV (x : ℝ) : closedV x ≤ strictV x := by
  apply V_antitone
  rw [Nat.ceil_le, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one x).le

theorem strictV_prod (x : ℝ) :
    strictV x = ∏ p ∈ (Ico 3 ⌈x⌉₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1)) := rfl

theorem closedV_prod (x : ℝ) :
    closedV x = ∏ p ∈ (Icc 3 ⌊x⌋₊).filter Nat.Prime, (1 - 1/((p:ℝ)-1)) := by
  have h : Ico 3 (⌊x⌋₊+1) = Icc 3 ⌊x⌋₊ := by
    ext p
    rw [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [closedV, V, before, h]
  rfl

variable {x y : ℝ} {m n p : ℕ}

theorem log_V (n : ℕ) : log (V n) = ∑ p ∈ before n, log (factor p) :=
  Real.log_prod (fun _ hp => (factor_pos (mem_before.mp hp).1).ne')

theorem log_V_diff (hm : 3 ≤ m) (h : m ≤ n) :
    log (V n) - log (V m) = ∑ p ∈ (Ico m n).filter Nat.Prime, log (factor p) := by
  have he : before n \ before m = (Ico m n).filter Nat.Prime := by
    ext p
    rw [Finset.mem_sdiff, mem_before, mem_before, mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h3,hu,hp⟩,hp'⟩
      exact ⟨⟨le_of_not_gt (fun hl => hp' ⟨h3,hl,hp⟩),hu⟩,hp⟩
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨hm.trans hl,hu,hp⟩,fun h' => hl.not_gt h'.2.1⟩
  rw [log_V, log_V, ← sum_sdiff_eq_sub (before_mono h), he]

theorem recip_diff (hyx : y ≤ x) :
    Mertens.recip x - Mertens.recip y =
      ∑ p ∈ (Ico ⌈y⌉₊ ⌈x⌉₊).filter Nat.Prime, (1:ℝ)/p := by
  have he : (range ⌈x⌉₊).filter Nat.Prime \ (range ⌈y⌉₊).filter Nat.Prime =
      (Ico ⌈y⌉₊ ⌈x⌉₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨⟨hu,hp⟩,hp'⟩
      exact ⟨⟨le_of_not_gt (fun hl => hp' ⟨hl,hp⟩),hu⟩,hp⟩
    · rintro ⟨⟨hl,hu⟩,hp⟩
      exact ⟨⟨hu,hp⟩,fun h' => hl.not_gt h'.1⟩
  rw [Mertens.recip, Mertens.recip, ← sum_sdiff_eq_sub
    (filter_subset_filter Nat.Prime (range_mono (Nat.ceil_mono hyx))), he]

def logCorrection (p : ℕ) := -log (factor p) - 1/(p:ℝ)

theorem logCorrection_bounds (hp : 3 ≤ p) :
    0 ≤ logCorrection p ∧ logCorrection p ≤ 2*(1/((p:ℝ)-2)-1/((p:ℝ)-1)) :=
  Mertens.log_product_piece (p := p) (by exact_mod_cast hp)

/-- Dominate the remainder by the *full* integer interval, and telescope. -/
theorem correction_sum (hm : 3 ≤ m) (h : m ≤ n) :
    0 ≤ ∑ p ∈ (Ico m n).filter Nat.Prime, logCorrection p ∧
    (∑ p ∈ (Ico m n).filter Nat.Prime, logCorrection p) ≤ 2/((m:ℝ)-2) := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast hm.trans h
  have h0 : ∀ p ∈ Ico m n, 0 ≤ logCorrection p :=
    fun _ hp => (logCorrection_bounds (hm.trans (mem_Ico.mp hp).1)).1
  refine ⟨sum_nonneg (fun _ hp => h0 _ (mem_filter.mp hp).1), ?_⟩
  let f : ℕ → ℝ := fun p => -(2/((p:ℝ)-2))
  calc
    _ ≤ ∑ p ∈ Ico m n, logCorrection p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => h0 p hp)
    _ ≤ ∑ p ∈ Ico m n, (f (p+1) - f p) := by
      apply sum_le_sum
      intro p hp
      refine (logCorrection_bounds (hm.trans (mem_Ico.mp hp).1)).2.trans_eq ?_
      dsimp [f]
      rw [Nat.cast_add_one, show (p:ℝ)+1-2 = p-1 by ring]
      ring
    _ = f n - f m := sum_Ico_sub f h
    _ ≤ _ := by
      have hp : 0 ≤ 2/((n:ℝ)-2) := div_nonneg (by norm_num) (by linarith)
      dsimp [f]
      linarith

theorem log_product_difference (hy : 3 ≤ y) (hyx : y ≤ x) :
    let r := log (strictV y) - log (strictV x) - (Mertens.recip x - Mertens.recip y)
    0 ≤ r ∧ r ≤ 2/((⌈y⌉₊:ℝ)-2) := by
  have hm : 3 ≤ ⌈y⌉₊ := by exact_mod_cast hy.trans (Nat.le_ceil y)
  have h := Nat.ceil_mono hyx
  have he : log (strictV y) - log (strictV x) - (Mertens.recip x - Mertens.recip y) =
      ∑ p ∈ (Ico ⌈y⌉₊ ⌈x⌉₊).filter Nat.Prime, logCorrection p := by
    rw [recip_diff hyx, strictV, strictV, ← neg_sub (log (V ⌈x⌉₊)) (log (V ⌈y⌉₊)), log_V_diff hm h]
    simp only [logCorrection, sum_sub_distrib, sum_neg_distrib]
  dsimp only
  rw [he]
  exact correction_sum hm h

/- Keep V folded at large numerals during checking. -/

private theorem gap_le : Mertens.gap ≤ val Anchor.gapNum := by
  norm_num [Mertens.gap, Anchor.gapNum, val, up, Q]

private theorem remainder_le : (2:ℝ)/(100000-2) ≤ val Anchor.remainderNum := by
  norm_num [Anchor.remainderNum, val, up, Q]

theorem log_anchor_difference (hx : 100000 ≤ x) :
    let z := log (strictV x * log x) - log (V 100000 * log 100000)
    (-val (Anchor.gapNum+Anchor.remainderNum)) ≤ z ∧ z ≤ val Anchor.gapNum := by
  have hd := abs_le.mp (Mertens.platform_difference hx (by norm_num : (100000:ℝ) ≤ 100000))
  have hc := log_product_difference (by norm_num) hx
  have he : ⌈(100000:ℝ)⌉₊ = 100000 := by norm_num
  dsimp only [strictV] at hc
  rw [he, Nat.cast_ofNat] at hc
  have hl := Real.log_pos (show 1 < x by linarith)
  have ha := Real.log_pos (show (1:ℝ) < 100000 by norm_num)
  dsimp only [strictV]
  rw [log_mul (V_pos _).ne' hl.ne', log_mul (V_pos _).ne' ha.ne', val_add]
  constructor <;> linarith only [hd.1,hd.2,hc.1,hc.2,gap_le,remainder_le]

/-- The narrower interval retained at and beyond the Mertens anchor. -/
private lemma sandwich_aux {a b c d : ℝ} (hp : 0 < b)
    (h1 : -c ≤ log b - log a) (h2 : log b - log a ≤ d)
    (hb1 : 740642051493342/10^15 ≤ a * exp (-c))
    (hb2 : a * exp d ≤ 741510064365603/10^15) :
    740642051493342/10^15 ≤ b ∧ b ≤ 741510064365603/10^15 := by
  have hpos : (0 : ℝ) < 740642051493342/10^15 := by norm_num
  have ha : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le hpos hb1) (exp_pos _).le
  have e1 := exp_le_exp.mpr (le_sub_iff_add_le'.mp h1)
  have e2 := exp_le_exp.mpr (sub_le_iff_le_add'.mp h2)
  rw [exp_add, exp_log ha, exp_log hp] at e1 e2
  exact ⟨by linarith [hb1, e1], by linarith [hb2, e2]⟩

theorem large_product_sandwich (hx : 100000 ≤ x) :
    740642051493342/10^15 ≤ strictV x * log x ∧
    strictV x * log x ≤ 741510064365603/10^15 := by
  have h := log_anchor_difference hx
  have hp := mul_pos (strictV_pos x) (Real.log_pos (by linarith : 1 < x))
  exact sandwich_aux hp h.1 h.2 Anchor.budget.1 Anchor.budget.2

private theorem anchor_upper : V 100000 * log 100000 ≤ 742/1000 := by
  have h := (large_product_sandwich (by norm_num : (100000:ℝ) ≤ 100000)).2
  rw [strictV, show ⌈(100000:ℝ)⌉₊ = 100000 by norm_num] at h
  exact h.trans (by norm_num)

/-- The lower bound uses the right limit at the last prime at most x. -/
theorem finite_lower (hx : 22027 ≤ x) (hb : x < 100000) :
    740/1000 ≤ closedV x * log x := by
  let s := before (⌊x⌋₊+1)
  have hp : 22027 ∈ s := mem_before.mpr
    ⟨by decide, Nat.lt_succ_of_le (Nat.le_floor (by exact_mod_cast hx)), by norm_num⟩
  have hs : s.Nonempty := ⟨_,hp⟩
  let q := s.max' hs
  have hq : 22027 ≤ q := s.le_max' _ hp
  obtain ⟨h3,hu,hpr⟩ := mem_before.mp (s.max'_mem hs)
  have hx0 : 0 ≤ x := by linarith
  have hqx : (q:ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Nat.le_of_lt_succ hu)
  have h100 : q < 100000 := by exact_mod_cast hqx.trans_lt hb
  have he : V (q+1) = closedV x := by
    refine V_gap hu ?_
    intro p hp3 hpr' hqp hp'
    have hle : p ≤ q := s.le_max' p (mem_before.mpr ⟨hp3,hp',hpr'⟩)
    exact hle.not_gt hqp
  rw [← he]
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact ((anchor_checked.2 q h3 h100 hpr).2 hq).1.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hq0 hqx) (V_pos _).le)

/-- The upper bound uses the next prime, with the anchor as a sentinel. -/
theorem finite_upper (hx : 22027 ≤ x) (hb : x ≤ 100000) :
    strictV x * log x ≤ 742/1000 := by
  have hh : ∃ q : ℕ, ⌈x⌉₊ ≤ q ∧ (q = 100000 ∨ q ∈ before 100000) :=
    ⟨100000, Nat.ceil_le.mpr (by exact_mod_cast hb), Or.inl rfl⟩
  let q := Nat.find hh
  obtain ⟨hq,hp⟩ := Nat.find_spec hh
  have hqx : x ≤ (q:ℝ) := Nat.ceil_le.mp hq
  have hl : 22027 ≤ q := by exact_mod_cast hx.trans hqx
  have h100 : q ≤ 100000 := Nat.find_min' hh
    ⟨Nat.ceil_le.mpr (by exact_mod_cast hb), Or.inl rfl⟩
  have he : strictV x = V q := by
    refine V_gap hq ?_
    intro p h3 hpr hle hlt
    exact Nat.find_min hh hlt ⟨hle, Or.inr (mem_before.mpr ⟨h3,hlt.trans_le h100,hpr⟩)⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith : 0 < x) hqx) (V_pos q).le).trans ?_
  rcases hp with hp|hp
  · change q = 100000 at hp
    rw [hp, Nat.cast_ofNat]
    exact anchor_upper
  · obtain ⟨h3,hu,hpr⟩ := mem_before.mp hp
    exact ((anchor_checked.2 q h3 hu hpr).2 hl).2

/-- The strictly truncated odd-prime product. The statement is uniform in
the real cutoff, including every prime itself. -/
theorem product_sandwich (hx : 22027 ≤ x) :
    740/1000 ≤ strictV x * log x ∧ strictV x * log x ≤ 742/1000 := by
  rcases lt_or_ge x 100000 with hb|hb
  · have hl := Real.log_nonneg (by linarith : 1 ≤ x)
    exact ⟨(finite_lower hx hb).trans (mul_le_mul_of_nonneg_right (closedV_le_strictV x) hl),
      finite_upper hx hb.le⟩
  · obtain ⟨hl,hu⟩ := large_product_sandwich hb
    exact ⟨le_trans (by norm_num) hl, hu.trans (by norm_num)⟩

/-- On a sufficiently short interval immediately to the right the set
of factors is exactly the closed set of factors at x. -/
theorem right_limit (hx : 0 ≤ x) : Tendsto strictV (𝓝[>] x) (𝓝 (closedV x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (Nat.lt_floor_add_one x)] with y hy
  have he : ⌈y⌉₊ = ⌊x⌋₊+1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨(Nat.floor_le hx).trans_lt hy.1,hy.2⟩
  rw [closedV, strictV, he]

theorem closed_product_sandwich (hx : 22027 ≤ x) :
    740/1000 ≤ closedV x * log x ∧ closedV x * log x ≤ 742/1000 := by
  have hx0 : 0 < x := by linarith
  have hl := (right_limit hx0.le).mul
    ((Real.continuousAt_log hx0.ne').tendsto.mono_left nhdsWithin_le_nhds)
  have hh : ∀ᶠ y in 𝓝[>] x, 740/1000 ≤ strictV y * log y ∧ strictV y * log y ≤ 742/1000 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact product_sandwich (hx.trans (le_of_lt hy))
  exact ⟨ge_of_tendsto hl (hh.mono (fun _ h => h.1)), le_of_tendsto hl (hh.mono (fun _ h => h.2))⟩

theorem jump_limits (hx : 22027 ≤ x) :
    740/1000 ≤ closedV x * log x ∧ strictV x * log x ≤ 742/1000 :=
  ⟨(closed_product_sandwich hx).1, (product_sandwich hx).2⟩

theorem product_nat (hp : 22027 ≤ p) :
    740/1000 ≤ V (p+1) * log p ∧ V p * log p ≤ 742/1000 := by
  simpa only [strictV_nat, closedV_nat] using jump_limits (x := p) (by exact_mod_cast hp)

theorem shifted_log (hp : 3 ≤ p) (hpr : p.Prime) : V p * log ((p:ℝ)-2) ≤ 742/1000 := by
  rcases lt_or_ge p 100000 with hu|hl
  · exact (anchor_checked.2 _ hp hu hpr).1
  · have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    refine le_trans ?_ (product_nat (p := p) (by omega)).2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (V_pos _).le

end Conjectures.Goldbach.GmxRoughFifthMass.Products
