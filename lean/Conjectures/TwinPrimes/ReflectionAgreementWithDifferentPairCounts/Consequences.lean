import Mathlib
import Conjectures.TwinPrimes.ReflectionAgreementWithDifferentPairCounts.Estimates

namespace R06Model

open Filter Finset Real
open scoped Classical

namespace SignBudget

theorem small_log (k : ℕ) {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, D * log N ^ k ≤ (N : ℝ) ^ a := by
  have hc : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually ((isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound
    (show 0 < D⁻¹ by positivity))] with N h
  change ‖log N ^ (k : ℝ)‖ ≤ D⁻¹ * ‖(N : ℝ) ^ a‖ at h
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) a)] at h
  calc
    _ ≤ D * (D⁻¹ * (N : ℝ) ^ a) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hD.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]

theorem decay {N m : ℕ} {u d : ℝ} (hx : 16 ≤ (N : ℝ)) (hm : m ≤ N ^ 6)
    (hd : 0 < d) (hu : 7 * log N * d ≤ u ^ 2) :
    (m : ℝ) * (2 * exp (-(u ^ 2) / d)) ≤ 1 / 8 := by
  have hx₀ : 0 < (N : ℝ) := by linarith only [hx]
  have he : exp (-(u ^ 2) / d) ≤ ((N : ℝ) ^ 7)⁻¹ := by
    rw [← Real.exp_log (show 0 < (N : ℝ) ^ 7 by positivity), ← Real.exp_neg,
      Real.exp_le_exp, Real.log_pow, div_le_iff₀ hd]
    push_cast
    linarith only [hu]
  calc
    _ ≤ (N : ℝ) ^ 6 * (2 * ((N : ℝ) ^ 7)⁻¹) :=
      mul_le_mul (by exact_mod_cast hm) (mul_le_mul_of_nonneg_left he (by norm_num))
        (by positivity) (by positivity)
    _ = 2 / (N : ℝ) := by field_simp
    _ ≤ _ := (div_le_iff₀ hx₀).mpr (by linarith only [hx])

theorem residual {x : ℝ} (hx : 0 < x) (hl : 4 ≤ log x) :
    7 * log x * (2 * (x / log x ^ 4)) ≤ (sqrt x) ^ 2 := by
  have hl₀ : 0 < log x := by linarith only [hl]
  have ht : 14 ≤ log x ^ 3 := (show (14 : ℝ) ≤ 4 ^ 3 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hl 3)
  rw [Real.sq_sqrt hx.le, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ = 14 * (x * log x) := by ring
    _ ≤ log x ^ 3 * (x * log x) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem large_tail {x d : ℝ} (hx : 0 < x) (hl : 0 ≤ log x)
    (ht : 56 * log x ^ 7 ≤ x ^ (0.5 : ℝ)) (hd : d ≤ 8 * x * (log x ^ 3) ^ 2) :
    7 * log x * d ≤ (x ^ (0.75 : ℝ)) ^ 2 := by
  calc
    _ ≤ 7 * log x * (8 * x * (log x ^ 3) ^ 2) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = 56 * log x ^ 7 * x := by ring
    _ ≤ x ^ (0.5 : ℝ) * x := mul_le_mul_of_nonneg_right ht hx.le
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le,
        show (0.75 : ℝ) * ((2 : ℕ) : ℝ) = 0.5 + 1 by norm_num,
        Real.rpow_add hx, Real.rpow_one]

theorem row_sum {N : ℕ} {W : Finset ℕ} {l : ↥W → ℝ} {B : ℝ}
    (hw : W.card ≤ N) (hl : ∀ i, |l i| ≤ B) :
    (∑ i, l i ^ 2) ≤ (N : ℝ) * B ^ 2 := by
  calc
    _ ≤ ∑ _i : ↥W, B ^ 2 := sum_le_sum fun i _ => sq_le_sq.mpr ((hl i).trans (le_abs_self _))
    _ = (W.card : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (sq_nonneg _)

theorem edits {x : ℝ} (hx : 1 ≤ x) (hb : log x ^ 3 ≤ x ^ (0.09 : ℝ))
    (hc : 4 ≤ x ^ (0.05 : ℝ)) :
    x ^ (0.75 : ℝ) + x ^ (0.61 : ℝ) * log x ^ 3 ≤ x ^ (0.8 : ℝ) ∧
    x ^ (0.75 : ℝ) + log x ^ 3 + 2 * x ^ (0.61 : ℝ) * log x ^ 3 ≤ x ^ (0.8 : ℝ) := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hk : x ^ (0.61 : ℝ) * log x ^ 3 ≤ x ^ (0.75 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx₀.le (0.61 : ℝ))).trans ?_
    rw [← Real.rpow_add hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hb' : log x ^ 3 ≤ x ^ (0.75 : ℝ) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have ht : 4 * x ^ (0.75 : ℝ) ≤ x ^ (0.8 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx₀.le (0.75 : ℝ))).trans_eq ?_
    rw [← Real.rpow_add hx₀, show (0.05 : ℝ) + 0.75 = 0.8 by norm_num]
  constructor
  · linarith only [hk, ht, Real.rpow_nonneg hx₀.le (0.75 : ℝ)]
  · linarith only [hk, hb', ht]

theorem shifted {x : ℝ} (hx : 16 ≤ x) : log (2 * x + 2) ≤ 2 * log x := by
  have hx₀ : 0 < x := by linarith only [hx]
  calc
    _ ≤ log (x ^ 2) := Real.log_le_log (by positivity) (by nlinarith only [hx, sq_nonneg (x - 2)])
    _ = _ := by rw [Real.log_pow]; norm_num

theorem energy_loss {x : ℝ} (hx : 16 ≤ x) (hs : 16 * log x ^ 4 ≤ x ^ (0.17 : ℝ)) :
    (x ^ (0.61 : ℝ)) ^ 3 * log (2 * x + 2) ^ 4 ≤ x ^ 2 := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hb : log (2 * x + 2) ^ 4 ≤ x ^ (0.17 : ℝ) := by
    calc
      _ ≤ (2 * log x) ^ 4 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hx])) (shifted hx) 4
      _ = 16 * log x ^ 4 := by ring
      _ ≤ _ := hs
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ (x ^ (0.61 : ℝ)) ^ 3 by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀,
    show (0.61 : ℝ) * ((3 : ℕ) : ℝ) + 0.17 = 2 by norm_num, Real.rpow_two]

theorem peak {x C : ℝ} {W : Finset ℕ} (hx : 16 ≤ x)
    (hc : (W.card : ℝ) ≤ C * x / log x ^ 2) (a : ℕ → ℝ)
    (ha : ∀ n ∈ W, 1 ≤ a n ∧ a n ≤ 2 * x + 2) :
    32 * (∑ n ∈ W, log (a n) ^ 2) ^ 2 ≤ 32 * (4 * C * x) ^ 2 := by
  have hl : 0 < log x := Real.log_pos (by linarith only [hx])
  have hcard := (le_div_iff₀ (by positivity)).mp hc
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _n ∈ W, (2 * log x) ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := ha n hn
      exact pow_le_pow_left₀ (Real.log_nonneg hn₁)
        ((Real.log_le_log (by linarith only [hn₁]) hn₂).trans (shifted hx)) 2
    _ = 4 * ((W.card : ℝ) * log x ^ 2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * (C * x) := mul_le_mul_of_nonneg_left hcard (by norm_num)
    _ = _ := by ring

end SignBudget

open SignBudget

set_option maxHeartbeats 1200000 in
theorem budget_sign (C : ℝ) (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {J J' J'' : Type} [Fintype J] [Fintype J'] [Fintype J'']
      (W : Finset ℕ) (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
      (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ) (t : J'' → ℕ),
      W ⊆ Finset.Ioc N (2 * N) → (W.card : ℝ) ≤ C * N / (Real.log N) ^ 2 →
      Fintype.card J ≤ N ^ 6 → Fintype.card J' ≤ N ^ 6 → Fintype.card J'' ≤ N ^ 6 →
      (Module.finrank ℝ E : ℝ) ≤ (N : ℝ) ^ (0.08 : ℝ) / 8 →
      (∀ j, ∃ e : ↥W → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ↥W) ∈ E ∧
        (∑ i, (v j i - e i) ^ 2) ≤ (N : ℝ) / (Real.log N) ^ 4) →
      (∀ j i, |v j i| ≤ (Real.log N) ^ 3) → (∀ j i, |l j i| ≤ (Real.log N) ^ 3) →
      (∀ j, ∀ n ∈ W, |b j n| ≤ (Real.log N) ^ 3) →
      ∃ σ : ↥W → ℝ, (∀ i, |σ i| = 1) ∧ R06Edited.LogBlock W σ (H * (N : ℝ) ^ 2) ∧
        (∀ j, |∑ i, σ i * v j i| ≤ 3 * Real.sqrt N) ∧
        (∀ j, |∑ i, σ i * l j i| ≤ (N : ℝ) ^ (0.8 : ℝ)) ∧
        ∀ j, |R06Edits.mixed W W (b j) (t j) σ σ| ≤ (N : ℝ) ^ (0.8 : ℝ) := by
  refine ⟨16 * (32 * (4 * C) ^ 2 + 1), by positivity, ?_⟩
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [R06Joint.eventually_joint_sign.{0,0,0},
    hcast.eventually (eventually_ge_atTop (16 : ℝ)),
    hcast.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4 : ℝ))),
    hcast.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 0.05 by norm_num)).eventually
      (eventually_ge_atTop (4 : ℝ))),
    small_log 7 (by norm_num : (0 : ℝ) < 0.5) (by norm_num : (0 : ℝ) < 56),
    small_log 4 (by norm_num : (0 : ℝ) < 0.17) (by norm_num : (0 : ℝ) < 16),
    small_log 3 (by norm_num : (0 : ℝ) < 0.09) (by norm_num : (0 : ℝ) < 1)]
    with N hsign hx hlog hbig ht hs hsmall
  intro J J' J'' _ _ _ W E v l b t hw hc hJ hJ' hJ'' hdim ha hv hl hb
  rcases W.eq_empty_or_nonempty with hw₀ | hne
  · subst W
    refine ⟨fun _ => 1, fun _ => abs_one, ?_, ?_, ?_, ?_⟩
    · intro j _ I _ T
      simp [Ref06Conv.energy, Ref06Conv.conv, Ref06Conv.pairs, R06Edited.branch,
        R06Edited.moved, R06Edited.weighted]
      positivity
    · intro j
      simp
    · intro j
      simp
      positivity
    · intro j
      simp [R06Edits.mixed]
      positivity
  have hx₁ : 1 ≤ (N : ℝ) := by linarith only [hx]
  have hx₀ : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hx₁
  have hL : 0 < log N := by linarith only [hlog]
  have hB : 0 ≤ log N ^ 3 := by positivity
  have hWN : W.card ≤ N := (card_le_card hw).trans (by rw [Nat.card_Ioc]; omega)
  have hwp : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hbudget : R06Joint.Budget W E v l b ((N : ℝ) ^ (0.08 : ℝ)) (sqrt N)
      ((N : ℝ) / log N ^ 4) ((N : ℝ) * (log N ^ 3) ^ 2)
      ((N : ℝ) ^ (0.75 : ℝ)) (log N ^ 3) ((N : ℝ) ^ (0.75 : ℝ)) := by
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      hB, by positivity, hdim, ha, fun j => row_sum hWN (hl j), hb, ?_, ?_, ?_⟩
    · exact decay hx hJ (by positivity) (residual hx₀ hlog)
    · refine decay hx hJ' (by positivity) (large_tail hx₀ hL.le ht ?_)
      rw [mul_assoc (8 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · refine decay hx hJ'' (by positivity) (large_tail hx₀ hL.le ht ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hWN) (by norm_num)) (sq_nonneg _)
  obtain ⟨w, hraw, σ, hσ, hm, hsv⟩ := hsign W (Icc 0 (4 * N + 4))
    (fun n => log n) (fun n => log ((n : ℝ) + 2)) E v l b t hWN hJ hv hbudget
  obtain ⟨_, _, hl', hb', h₀, h₂⟩ := hraw
  have hfinal := edits hx₁ (by simpa only [one_mul] using hsmall) hbig
  refine ⟨σ, hσ, ?_, hsv, ?_, ?_⟩
  · have hw' : W ⊆ Icc 1 (2 * N) := by
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp (hw hn)
      exact mem_Icc.mpr ⟨by omega, hn₂⟩
    have hr (n : ℕ) (hn : n ∈ W) : 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (N : ℝ) := by
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (hw' hn)
      exact ⟨by exact_mod_cast hn₁, by exact_mod_cast hn₂⟩
    have hp₀ := h₀.trans (peak hx hc (fun n => (n : ℝ)) (by
      intro n hn
      exact ⟨(hr n hn).1, (hr n hn).2.trans (le_add_of_nonneg_right (by norm_num))⟩))
    have hp₂ := h₂.trans (peak hx hc (fun n => (n : ℝ) + 2) (by
      intro n hn
      exact ⟨(hr n hn).1.trans (le_add_of_nonneg_right (by norm_num)),
        by linarith only [(hr n hn).2]⟩))
    have hblock := R06Edited.log_block hw' hp₀ hp₂ hσ hm
    intro j hj I hI T
    refine (hblock j hj I hI T).trans ?_
    calc
      _ ≤ 16 * (32 * (4 * C * (N : ℝ)) ^ 2 + (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (energy_loss hx hs)) (by norm_num)
      _ = _ := by ring
  · intro j
    exact (R06Edits.transfer (R06Edits.linear_error w σ (l j) hm hB (hl j)) (hl' j)).trans hfinal.1
  · intro j
    exact (R06Edits.transfer (R06Edits.reflection_error w σ (b j) (t j) hσ hm hB (hb j))
      (hb' j).le).trans hfinal.2

end R06Model

namespace R06Model
open Filter Finset Real R06Cells
open TwinR06Terminal (I J Kernel conv)
open scoped Classical
noncomputable section

namespace StepTests
open Ref06Edges (g f d)
open R06Edits (logSite logPair liftSign mixed partner)

abbrev Test (k : ℕ) := {z : Fin (2 * scale k + 1) × Fin (8 * scale k + 1) //
  Near k z.1.val ∧ z.2.val ∈ J z.1.val}

abbrev DTest (k : ℕ) := Test k × Fin 3 × Fin 3
abbrev LTest (k : ℕ) := Test k ⊕ Test k ⊕ DTest k

def winX {k : ℕ} (z : Test k) := z.val.1.val
def sumT {k : ℕ} (z : Test k) := z.val.2.val

def test {k X t : ℕ} (hX : Near k X) (ht : t ∈ J X) : Test k :=
  ⟨(⟨X, Nat.lt_succ_of_le hX.2.1⟩, ⟨t, by
    have h := hX.2.1
    have ht' : t ≤ 4 * X := (mem_Ioc.mp ht).2
    omega⟩), hX, ht⟩

def shifts {k j r : ℕ} (z : Test k) (hj : Valid j) (hr : Valid r) : DTest k :=
  (z, ⟨j, by unfold Valid at hj; omega⟩, ⟨r, by unfold Valid at hr; omega⟩)

theorem sizes {k : ℕ} (hk : 5 ≤ scale k) :
    Fintype.card (Test k) ≤ scale k ^ 6 ∧ Fintype.card (LTest k) ≤ scale k ^ 6 ∧
    Fintype.card (DTest k) ≤ scale k ^ 6 := by
  have h : Fintype.card (Test k) ≤ (2 * scale k + 1) * (8 * scale k + 1) := by
    unfold Test
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h' : Fintype.card (Test k) * 11 ≤ scale k ^ 6 := by
    calc
      _ ≤ (3 * scale k) * (9 * scale k) * 11 :=
        Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul (by omega) (by omega)))
      _ = 297 * scale k ^ 2 := by ring
      _ ≤ scale k ^ 4 * scale k ^ 2 := Nat.mul_le_mul_right _
        ((by norm_num : 297 ≤ (5 : ℕ) ^ 4).trans (Nat.pow_le_pow_left hk 4))
      _ = _ := by ring
  simp only [LTest, DTest, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

def lag {k : ℕ} (z : DTest k) := sumT z.1 - z.2.1.val - z.2.2.val

def pairRow {k : ℕ} (z : DTest k) :=
  logPair (I (winX z.1)) z.2.1.val z.2.2.val (lag z)

def linearRows {a : Family} {k : ℕ} (p : Signs a (k - 1)) : LTest k → Signs a k
  | .inl z => fun i => if i.val ∈ I (winX z) then R06Coarse.twinWeight (I (winX z)) i.val else 0
  | .inr (.inl z) => fun i => logSite (I (winX z)) 2 i.val * G a (winX z) (sumT z - (i.val + 2) : ℕ)
  | .inr (.inr z) => fun i => partner (W a (k - 1)) (pairRow z) (lag z) p i.val

theorem log_bound {k : ℕ} (hk : 5 ≤ scale k) (X : ℕ) (hX : Near k X) :
    ∀ n ∈ I X, |log n| ≤ 2 * log (scale k) := by
  intro n hn
  have hx := hX.2.1
  obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnN : n ≤ scale k ^ 2 := by
    rw [sq]
    exact (show n ≤ 4 * scale k by omega).trans (Nat.mul_le_mul_right _ (by omega))
  rw [abs_of_nonneg (log_nonneg hn')]
  calc
    _ ≤ log ((scale k : ℝ) ^ 2) := log_le_log (by linarith) (by exact_mod_cast hnN)
    _ = _ := by rw [log_pow]; norm_num

theorem g_bound (a : Family) {X : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ n ∈ I X, |log n| ≤ L) (n : ℕ) : |G a X n| ≤ L := by
  change |g (I X) (activeSet a) (bgSet a) n| ≤ L
  unfold g
  split
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    split
    · rename_i hn
      linarith only [hl n hn, hL]
    · rwa [abs_zero, zero_div]
  · unfold f
    split
    · rename_i hn
      exact hl _ hn.1
    · rwa [abs_zero]

theorem g_row_bound (a : Family) {X : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ n ∈ I X, |log n| ≤ L) (j m n : ℕ) :
    |logSite (I X) j m * G a X n| ≤ L ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (R06Edits.logSite_bound hL hl j m) (g_bound a hL hl n) (abs_nonneg _) hL

theorem pair_bound {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ X, Near k X → ∀ n ∈ I X, |log n| ≤ L) (z : DTest k) (m : ℕ) :
    |pairRow z m| ≤ L ^ 2 :=
  R06Edits.logPair_bound hL (hl (winX z.1) z.1.property.1) _ _ _ m

theorem linear_bound {a : Family} {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ X, Near k X → ∀ n ∈ I X, |log n| ≤ L) (p : Signs a (k - 1)) (hp : Unit p)
    (z : LTest k) (i : ↥(W a k)) : |linearRows (k := k) p z i| ≤ L ^ 2 := by
  rcases z with z | z | z
  · simp only [linearRows]
    split
    · rename_i hi
      exact R06Coarse.twinWeight_bound (X := winX z)
        (fun n hn => (le_abs_self _).trans (hl _ z.property.1 n hn)) _ hi
    · rw [abs_zero]; exact sq_nonneg _
  · exact g_row_bound a hL (hl (winX z) z.property.1) 2 i.val (sumT z - (i.val + 2))
  · exact R06Edits.partner_bound (pairRow z) (lag z) p i.val hp (sq_nonneg L)
      (fun _ _ => pair_bound hL hl z i.val)

theorem full_sum (X t : ℕ) (u v : Kernel) (hv : ∀ n : ℕ, n ∉ I X → v n = 0) :
    conv X u v t = ∑ n ∈ I X, u n * v (t - n : ℕ) := by
  rw [conv, TwinR06Terminal.D, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : t - n ∈ I X
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, hv _ hn, mul_zero]

theorem g_conv {a : Family} {k : ℕ} (s : Signs a k) (X t j : ℕ) :
    conv X (G a X) (part s j X) t =
      ∑ i : ↥(W a k), s i * (logSite (I X) j i.val * G a X (t - (i.val + j) : ℕ)) := by
  rw [TwinR06Terminal.conv_comm, full_sum X t _ (G a X) (by intro n hn; simp [G, g, f, hn])]
  change (∑ n ∈ I X, d (I X) (W a k) (liftSign s) j n * G a X (t - n : ℕ)) = _
  rw [R06Edits.d_linear_sum (I X) (W a k) (liftSign s) j (fun n => G a X (t - n : ℕ)),
    R06Edits.linear_sum s (fun m => logSite (I X) j m * G a X (t - (m + j) : ℕ))]

theorem parts_eq {a : Family} {k k' X t j r : ℕ} (s : Signs a k) (p : Signs a k')
    (hX : Near k X) (ht : t ∈ J X) (hj : Valid j) (hr : Valid r) :
    conv X (part s j X) (part p r X) t =
      mixed (W a k) (W a k') (logPair (I X) j r (t - j - r)) (t - j - r) s p := by
  rw [full_sum X t _ (part p r X) (by intro n hn; simp [part, R06Coarse.signedX, d, hn])]
  have ht' : 2 * X < t := (mem_Ioc.mp ht).1
  have hjr : j + r ≤ t := by
    have hx := hX.1
    unfold Valid at hj hr
    omega
  have hi : ∀ n ∈ I X, n ≤ t := fun _ hn => (mem_Ioc.mp hn).2.trans ht'.le
  exact R06Edits.d_mixed_eq hjr hi s p

set_option maxHeartbeats 800000 in
theorem realize {a : Family} {k : ℕ} {H : ℝ} (s : Signs a k) (p : Signs a (k - 1))
    (hlog : R06Edited.LogBlock (W a k) s (H * (scale k : ℝ) ^ 2))
    (hv : ∀ z : Test k, |∑ i, s i * Row a k (winX z) (sumT z) i| ≤ 3 * sqrt (scale k))
    (hl : ∀ z : LTest k, |∑ i, s i * linearRows (k := k) p z i| ≤ (scale k : ℝ) ^ (0.8 : ℝ))
    (hb : ∀ z : DTest k, |mixed (W a k) (W a k) (pairRow z) (lag z) s s| ≤
      (scale k : ℝ) ^ (0.8 : ℝ)) : Step a k s p H := by
  refine ⟨hlog, ?_, ?_⟩
  · intro X hX
    have ht : 4 * X ∈ J X := mem_Ioc.mpr ⟨by have := hX.1; omega, le_rfl⟩
    exact hl (.inl (test hX ht))
  · intro X t hX ht
    let z := test hX ht
    rw [g_conv, g_conv]
    refine ⟨hv z, hl (.inr (.inl z)), ?_⟩
    intro j r hj hr
    let q := shifts z hj hr
    constructor
    · rw [parts_eq s s hX ht hj hr]
      exact hb q
    · rw [parts_eq s p hX ht hj hr, R06Edits.mixed_linear]
      exact hl (.inr (.inr q))

end StepTests

open StepTests

set_option maxHeartbeats 1200000 in
theorem step_sign (a : Family) (C : ℝ) (hC : 0 < C) (hc : Sparse a C)
    (ha : ∀ᶠ k : ℕ in atTop, Approx a k)
    (budget_sign : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {J J' J'' : Type} [Fintype J] [Fintype J'] [Fintype J'']
        (W : Finset ℕ) (E : Submodule ℝ (EuclideanSpace ℝ ↥W))
        (v : J → ↥W → ℝ) (l : J' → ↥W → ℝ) (b : J'' → ℕ → ℝ) (t : J'' → ℕ),
        W ⊆ Finset.Ioc N (2 * N) → (W.card : ℝ) ≤ C * N / (Real.log N) ^ 2 →
        Fintype.card J ≤ N ^ 6 → Fintype.card J' ≤ N ^ 6 → Fintype.card J'' ≤ N ^ 6 →
        (Module.finrank ℝ E : ℝ) ≤ (N : ℝ) ^ (0.08 : ℝ) / 8 →
        (∀ j, ∃ e : ↥W → ℝ, (WithLp.toLp 2 e : EuclideanSpace ℝ ↥W) ∈ E ∧
          (∑ i, (v j i - e i) ^ 2) ≤ (N : ℝ) / (Real.log N) ^ 4) →
        (∀ j i, |v j i| ≤ (Real.log N) ^ 3) → (∀ j i, |l j i| ≤ (Real.log N) ^ 3) →
        (∀ j, ∀ n ∈ W, |b j n| ≤ (Real.log N) ^ 3) →
        ∃ σ : ↥W → ℝ, (∀ i, |σ i| = 1) ∧ R06Edited.LogBlock W σ (H * (N : ℝ) ^ 2) ∧
          (∀ j, |∑ i, σ i * v j i| ≤ 3 * Real.sqrt N) ∧
          (∀ j, |∑ i, σ i * l j i| ≤ (N : ℝ) ^ (0.8 : ℝ)) ∧
          ∀ j, |R06Edits.mixed W W (b j) (t j) σ σ| ≤ (N : ℝ) ^ (0.8 : ℝ)) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ k : ℕ in atTop, ∀ p : Signs a (k - 1), R06Model.Unit p →
      ∃ s : Signs a k, R06Model.Unit s ∧ Step a k s p H := by
  obtain ⟨H, hH, hbudget⟩ := budget_sign C hC
  refine ⟨H, hH, ?_⟩
  have hscale : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  filter_upwards [hc, ha, hscale.eventually hbudget, hscale.eventually (eventually_ge_atTop 5),
    hscale.eventually (R06Growth.logTop.eventually_ge_atTop 4)] with k hw hap hb hk hl
  intro p hp
  obtain ⟨E, hE, he⟩ := hap
  obtain ⟨hc₁, hc₂, hc₃⟩ := sizes hk
  change (4 : ℝ) ≤ log (scale k) at hl
  have hL : 0 ≤ 2 * log (scale k) := by linarith only [hl]
  have hsq : (2 * log (scale k)) ^ 2 ≤ log (scale k) ^ 3 := by
    calc
      _ = 4 * (log (scale k)) ^ 2 := by ring
      _ ≤ log (scale k) * (log (scale k)) ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ = _ := by ring
  have hwsub : W a k ⊆ Ioc (scale k) (2 * scale k) := filter_subset _ _
  obtain ⟨s, hs, hlog, hv, hlin, hpair⟩ := hb (J := Test k) (J' := LTest k) (J'' := DTest k)
    (W a k) E (fun z => Row a k (winX z) (sumT z)) (linearRows (k := k) p) pairRow lag
    hwsub hw hc₁ hc₂ hc₃ hE (fun z => he _ _ z.property.1 z.property.2)
    (fun z i => (g_row_bound a hL (log_bound hk (winX z) z.property.1) 0 i.val
      (sumT z - i.val)).trans hsq)
    (fun z i => (linear_bound hL (log_bound hk) p hp z i).trans hsq)
    (fun z n _ => (pair_bound hL (log_bound hk) z n).trans hsq)
  exact ⟨s, hs, realize s p hlog hv hlin hpair⟩

end
end R06Model

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I J Kernel conv conv_comm energy Small power)
open scoped Classical

namespace EnergyJoin
variable {a : Family} {X k : ℕ}

theorem active_index {m j : ℕ} (hm : m ∈ activeSet a) (hj : Valid j) :
    idx (m + j) = idx m := by
  rcases hj with rfl | rfl
  · rfl
  · have he := active_ok mask (tag a) m hm
    have h : coarseKey (start m + 2) = coarseKey m := he.2.1.2.2.2.1
    rw [(start_pair he.1).1] at h
    exact congrArg Prod.fst h

theorem split_site (s : Signing a) (hk : Nat.log 2 X = k) (hX : 0 < X)
    (j : ℕ) (hj : Valid j) (n : ℕ) (hn : n ∈ I X) :
    dX s j X n = part (s k) j X n + part (s (k + 1)) j X n := by
  have hle : j ≤ n := by
    have hl := (mem_Ioc.mp hn).1
    rcases hj with rfl | rfl <;> omega
  simp only [dX, part, R06Coarse.signedX, Int.toNat_natCast, d, shifted, hn, hle,
    true_and, mem_coe]
  by_cases hm : n - j ∈ activeSet a
  · have hidx := active_index hm hj
    rw [Nat.sub_add_cancel hle] at hidx
    have hcases : idx (n - j) = k ∨ idx (n - j) = k + 1 := by
      simpa only [blocks, mem_insert, mem_singleton, hidx, hk] using idx_mem_blocks hX hn
    have hl : 3 < n - j := (active_ok mask (tag a) _ hm).2.1.1
    have hw (i : ℕ) : n - j ∈ W a i ↔ idx (n - j) = i := by
      simp [W, mem_block_iff, hm, show 2 ≤ n - j by omega]
    have hsig (i : ℕ) (hi : idx (n - j) = i) :
        sig s (n - j) = R06Edits.liftSign (s i) (n - j) :=
      congrArg (fun p => R06Edits.liftSign (s p) (n - j)) hi
    rcases hcases with he | he <;> simp [hm, hsig _ he, hw, he]
  · have hw (i : ℕ) : n - j ∉ W a i := fun h => hm (mem_filter.mp h).2
    rw [ite_eq_right hm, ite_eq_right (hw k), ite_eq_right (hw (k + 1)), zero_add]

theorem part_branch (σ : Signs a k) (j n : ℕ) (hn : n ∈ I X) :
    part σ j X n = R06Edited.branch (W a k) σ j n := by
  simp only [part, R06Coarse.signedX, Int.toNat_natCast, d, shifted, hn, true_and, mem_coe,
    R06Edited.branch_apply]
  by_cases h : j ≤ n ∧ n - j ∈ W a k
  · rw [ite_eq_left h, dite_eq_left h, R06Edits.liftSign, dite_eq_left h.2, mul_comm]
  · rw [ite_eq_right h, dite_eq_right h]

theorem conv_sum_right {v w y : Kernel} (hv : ∀ n ∈ I X, v n = w n + y n)
    (u : Kernel) (t : ℕ) : conv X u v t = conv X u w t + conv X u y t := by
  unfold conv
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [hv (t - n) (mem_filter.mp hn).2, mul_add]

theorem two_terms {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) : |x + y| ≤ 2 * B := by
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem four_terms {u u₀ u₁ v v₀ v₁ : Kernel} (hu : ∀ n ∈ I X, u n = u₀ n + u₁ n)
    (hv : ∀ n ∈ I X, v n = v₀ n + v₁ n) (t : ℕ) {B : ℝ}
    (h₀₀ : |conv X u₀ v₀ t| ≤ B) (h₀₁ : |conv X v₁ u₀ t| ≤ B)
    (h₁₀ : |conv X u₁ v₀ t| ≤ B) (h₁₁ : |conv X u₁ v₁ t| ≤ B) :
    |conv X u v t| ≤ 4 * B := by
  rw [conv_sum_right hv, conv_comm X u v₀, conv_comm X u v₁, conv_sum_right hu,
    conv_sum_right hu, conv_comm X v₀ u₀, conv_comm X v₀ u₁, conv_comm X v₁ u₁]
  exact (two_terms (two_terms h₀₀ h₁₀) (two_terms h₀₁ h₁₁)).trans_eq (by ring)

theorem energy_of_sqrt {u v : Kernel}
    (h : ∀ t ∈ J X, |conv X u v t| ≤ 6 * sqrt ((2 * X : ℕ) : ℝ)) :
    energy X u v ≤ 144 * (X : ℝ) ^ 2 := by
  have hcard : (J X).card = 2 * X := by rw [J, Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _t ∈ J X, (6 * sqrt ((2 * X : ℕ) : ℝ)) ^ 2 := by
      unfold energy
      refine sum_le_sum fun t ht => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hcard, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring

theorem power_eventually :
    ∀ᶠ X : ℕ in atTop, 6 * ((2 * X : ℕ) : ℝ) ^ (0.8 : ℝ) ≤ power X := by
  have hc : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hc.eventually
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.19999 by norm_num)).eventually
      (eventually_ge_atTop (12 : ℝ)))] with X hx hy
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  calc
    _ ≤ 6 * (2 * (X : ℝ) ^ (0.8 : ℝ)) :=
      mul_le_mul_of_nonneg_left (rpow_double_le (by norm_num)) (by norm_num)
    _ = 12 * (X : ℝ) ^ (0.8 : ℝ) := by ring
    _ ≤ (X : ℝ) ^ (0.19999 : ℝ) * (X : ℝ) ^ (0.8 : ℝ) :=
      mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hx'.le _)
    _ = power X := by
      rw [power, ← Real.rpow_add hx', show (0.19999 : ℝ) + 0.8 = 0.99999 by norm_num]

set_option maxHeartbeats 800000 in
theorem window {H : ℝ} (s : Signing a) (hk : Nat.log 2 X = k)
    (hn₀ : Near k X) (hn₁ : Near (k + 1) X)
    (hs₀ : Step a k (s k) (s (k - 1)) H) (hs₁ : Step a (k + 1) (s (k + 1)) (s k) H)
    (hp : 6 * ((2 * X : ℕ) : ℝ) ^ (0.8 : ℝ) ≤ power X) :
    Small X (G a X) (dX s 2 X) (dX s 0 X) ∧
    energy X (G a X) (dX s 0 X) ≤ 144 * (X : ℝ) ^ 2 := by
  have hX : 0 < X := lt_of_lt_of_le (by decide : 0 < 2) hn₀.1
  have hsplit (j : ℕ) (hj : Valid j) := split_site s hk hX j hj
  have h0 : Valid 0 := Or.inl rfl
  have h2 : Valid 2 := Or.inr rfl
  let Y : ℝ := ((2 * X : ℕ) : ℝ)
  have hg (t : ℕ) (ht : t ∈ J X) : |conv X (G a X) (dX s 0 X) t| ≤ 6 * sqrt Y := by
    rw [conv_sum_right (hsplit 0 h0)]
    have hc (i : ℕ) (hi : Near i X) : 3 * sqrt (scale i) ≤ 3 * sqrt Y :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hi.2.2)) (by norm_num)
    exact (two_terms ((hs₀.2.2 X t hn₀ ht).1.trans (hc _ hn₀))
      ((hs₁.2.2 X t hn₁ ht).1.trans (hc _ hn₁))).trans_eq (by ring)
  refine ⟨?_, energy_of_sqrt hg⟩
  intro t ht
  obtain ⟨_, hq₀, hd₀⟩ := hs₀.2.2 X t hn₀ ht
  obtain ⟨_, hq₁, hd₁⟩ := hs₁.2.2 X t hn₁ ht
  let B := Y ^ (0.8 : ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change 6 * B ≤ power X at hp
  have hc (i : ℕ) (hi : Near i X) : (scale i : ℝ) ^ (0.8 : ℝ) ≤ B :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hi.2.2) (by norm_num)
  have hd (j r : ℕ) (hj : Valid j) (hr : Valid r) :
      |conv X (dX s j X) (dX s r X) t| ≤ power X := by
    refine (four_terms (hsplit j hj) (hsplit r hr) t
      ((hd₀ j r hj hr).1.trans (hc _ hn₀)) ((hd₁ r j hr hj).2.trans (hc _ hn₁))
      ((hd₁ j r hj hr).2.trans (hc _ hn₁)) ((hd₁ j r hj hr).1.trans (hc _ hn₁))).trans ?_
    linarith only [hB, hp]
  refine ⟨?_, ?_, hd 2 2 h2 h2, hd 0 0 h0 h0, hd 2 0 h2 h0⟩
  · rw [conv_sum_right (hsplit 2 h2)]
    refine (two_terms (hq₀.trans (hc _ hn₀)) (hq₁.trans (hc _ hn₁))).trans ?_
    linarith only [hB, hp]
  · have hy : 1 ≤ Y := by
      change (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ)
      exact_mod_cast (show 1 ≤ 2 * X by omega)
    have hb : sqrt Y ≤ B := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
    exact (hg t ht).trans ((mul_le_mul_of_nonneg_left hb (by norm_num)).trans hp)

theorem mixed {H : ℝ} (s : Signing a) (hh : 0 < H) (hk : Nat.log 2 X = k)
    (hn₀ : Near k X) (hn₁ : Near (k + 1) X)
    (hs₀ : Step a k (s k) (s (k - 1)) H) (hs₁ : Step a (k + 1) (s (k + 1)) (s k) H) :
    energy X (dX s 2 X) (dX s 0 X) ≤ 64 * H * (X : ℝ) ^ 2 := by
  have hX : 0 < X := lt_of_lt_of_le (by decide : 0 < 2) hn₀.1
  have hb (j : ℕ) (hj : Valid j) (n : ℕ) (hn : n ∈ I X) :
      dX s j X n = R06Edited.branch (W a k) (s k) j n +
        R06Edited.branch (W a (k + 1)) (s (k + 1)) j n := by
    rw [split_site s hk hX j hj n hn, part_branch (s k) j n hn, part_branch (s (k + 1)) j n hn]
  refine (R06Edited.terminal_mixed hs₀.1 hs₁.1 X (dX s 2 X) (dX s 0 X)
    (hb 2 (Or.inr rfl)) (hb 0 (Or.inl rfl))).trans ?_
  have he (i : ℕ) (hi : Near i X) : H * (scale i : ℝ) ^ 2 ≤ H * ((2 * X : ℕ) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hi.2.2) 2) hh.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (he _ hn₀) (he _ hn₁))
    (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
  push_cast
  ring

end EnergyJoin

theorem final_energy (a : Family) (s : Signing a) (H : ℝ) (hh : 0 < H) (hs : Steps a s H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      TwinR06Terminal.Small X (G a X) (dX s 2 X) (dX s 0 X) ∧
      TwinR06Terminal.energy X (G a X) (dX s 0 X) ≤ K * (X : ℝ) ^ 2 ∧
      TwinR06Terminal.energy X (dX s 2 X) (dX s 0 X) ≤ K * (X : ℝ) ^ 2 := by
  refine ⟨144 + 64 * H, by positivity, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs.2
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (2 ^ N : ℕ),
    EnergyJoin.power_eventually] with X hX hN' hp
  let k := Nat.log 2 X
  have hNk : N ≤ k := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) hN'
  have hnear (i : ℕ) (hi : i ∈ blocks X) : Near i X :=
    ⟨hX, (scale_bounds (show 0 < X by omega) hi).2⟩
  have h₀ := hnear k (by simp [blocks, k])
  have h₁ := hnear (k + 1) (by simp [blocks, k])
  have hs₀ := hN k hNk
  have hs₁ := hN (k + 1) (by omega)
  obtain ⟨hw, hg⟩ := EnergyJoin.window s rfl h₀ h₁ hs₀ hs₁ hp
  have hm := EnergyJoin.mixed s hh rfl h₀ h₁ hs₀ hs₁
  refine ⟨hw, hg.trans ?_, hm.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (sq_nonneg _)

end R06Model

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I S twinMean power)
open scoped Classical
noncomputable section

theorem sig_signed (a : Family) (s : Signing a) (H : ℝ) (hs : Steps a s H) :
    Ref06Edges.Signed (activeSet a) (sig s) := by
  intro m hm
  have hmR : m ∈ mask := (active_ok mask (tag a) m hm).2.1
  have hm3 : 3 < m := hmR.1
  have hw : m ∈ W a (idx m) := mem_filter.mpr ⟨mem_own_block (by omega), hm⟩
  exact R06Edits.liftSign_signed (s (idx m)) (hs.1 (idx m)) m hw

namespace PairProof
variable {a : Family}

def delta (s : Signing a) (X : ℕ) : ℝ :=
  ∑ m ∈ (I X).filter (fun m => m ∈ activeSet a), sig s m * R06Coarse.twinWeight (I X) m

def piece (s : Signing a) (X k : ℕ) : ℝ :=
  ∑ m ∈ (I X).filter (fun m => m ∈ activeSet a),
    if idx m = k then sig s m * R06Coarse.twinWeight (I X) m else 0

theorem split_delta (s : Signing a) {X : ℕ} (hX : 0 < X) :
    delta s X = ∑ k ∈ blocks X, piece s X k := by
  unfold delta piece
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hk := idx_mem_blocks hX (mem_filter.mp hm).1
  simp [hk]

theorem piece_eq (s : Signing a) {X : ℕ} (hX : 0 < X) (k : ℕ) :
    piece s X k = ∑ i : ↥(W a k),
      s k i * (if i.val ∈ I X then R06Coarse.twinWeight (I X) i.val else 0) := by
  have hset : (W a k).filter (fun m => m ∈ I X) =
      ((I X).filter (fun m => m ∈ activeSet a)).filter (fun m => idx m = k) := by
    ext m
    simp only [W, mem_filter, mem_block_iff]
    constructor
    · rintro ⟨⟨⟨_, he⟩, ha⟩, hm⟩
      exact ⟨⟨hm, ha⟩, he⟩
    · rintro ⟨⟨hm, ha⟩, he⟩
      have hl : X < m := (mem_Ioc.mp hm).1
      exact ⟨⟨⟨by omega, he⟩, ha⟩, hm⟩
  unfold piece
  rw [← sum_filter, ← hset, sum_filter,
    ← R06Edits.linear_sum (s k) (fun m => if m ∈ I X then R06Coarse.twinWeight (I X) m else 0)]
  apply sum_congr rfl
  intro m hm
  have hid : idx m = k := (mem_block_iff.mp (mem_filter.mp hm).1).2
  rw [sig, hid, mul_ite, mul_zero]

theorem piece_bound (s : Signing a) {H : ℝ} {k X : ℕ}
    (hst : Step a k (s k) (s (k-1)) H) (hn : Near k X) :
    |piece s X k| ≤ 2 * power X := by
  have hx : 1 ≤ X := le_trans (by decide : 1 ≤ 2) hn.1
  have hp : (X : ℝ) ^ (0.8 : ℝ) ≤ power X := by
    unfold power
    exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) (by norm_num)
  rw [piece_eq s hx]
  calc
    _ ≤ (scale k : ℝ) ^ (0.8 : ℝ) := hst.2.1 X hn
    _ ≤ ((2 * X : ℕ) : ℝ) ^ (0.8 : ℝ) :=
      rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn.2.2) (by norm_num)
    _ ≤ 2 * (X : ℝ) ^ (0.8 : ℝ) := rpow_double_le (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

theorem delta_bound (s : Signing a) {H : ℝ} (hs : Steps a s H) :
    ∀ᶠ X : ℕ in atTop, |delta s X| ≤ 4 * power X := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hs.2
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop (2 * scale K)] with X hx hX
  have hpos : 0 < X := by omega
  have hb (k : ℕ) (hk : k ∈ blocks X) : |piece s X k| ≤ 2 * power X := by
    have hn : Near k X := ⟨hx, (scale_bounds hpos hk).2⟩
    have hsc : scale K ≤ scale k := by
      have := hn.2.1
      omega
    have hle : K ≤ k := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hsc
    exact piece_bound s (hK k hle) hn
  rw [split_delta s hpos]
  calc
    _ ≤ ∑ k ∈ blocks X, |piece s X k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ blocks X, 2 * power X := sum_le_sum hb
    _ = _ := by rw [sum_const, nsmul_eq_mul, blocks_card]; push_cast; ring

theorem pair_mass (s : Signing a) (hs : Signed (activeSet a) (sig s)) (X : ℕ) :
    2 * (∑ m ∈ I X, f (I X) (B (activeSet a) (bgSet a) (sig s)) m *
      f (I X) (B (activeSet a) (bgSet a) (sig s)) (m + 2)) = total a X + delta s X := by
  have hr : Mask mask := fun _ hm => ⟨hm.1, hm.2.1⟩
  have hw : Active mask (activeSet a) := active_ok mask (tag a)
  have he : Background mask (activeSet a) (bgSet a) := background_ok mask (tag a)
  rw [B_sum hr hw he, total, delta, ← sum_add_distrib, sum_filter, sum_filter, mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases ha : m ∈ activeSet a
  · rcases hs m ha with h | h <;> by_cases hm : m + 2 ∈ I X <;>
      norm_num [ha, hm, h, R06Coarse.twinWeight]
    ring
  · simp [ha]

theorem ratio {t d y L x ε : ℝ} (h : 2 * y = t + d) (hx : 0 < x) (hL : 0 < L)
    (he : 0 < ε) (hl : 5 / (ε * S) ≤ L) (ht : |t - 2 * S * x| ≤ x / L)
    (hd : |d| ≤ 4 * (x / L)) : |y / (S * x) - 1| ≤ ε := by
  have hs : 0 < S := R06Sing.S_pos
  have hp : 0 < S * x := mul_pos hs hx
  have hw : 5 * (x / L) ≤ ε * (S * x) := by
    rw [← mul_div_assoc, div_le_iff₀ hL]
    rw [div_le_iff₀ (mul_pos he hs)] at hl
    calc
      5 * x ≤ L * (ε * S) * x := mul_le_mul_of_nonneg_right hl hx.le
      _ = _ := by ring
  rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith only [h, (abs_le.mp ht).1, (abs_le.mp ht).2,
    (abs_le.mp hd).1, (abs_le.mp hd).2, hw]

end PairProof

theorem final_pairs (a : Family) (s : Signing a) (H : ℝ) (hs : Steps a s H) (hb : Base a) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      |TwinR06Terminal.twinMean X (Ref06Edges.B (activeSet a) (bgSet a) (sig s)) - 1| ≤ ε := by
  intro ε hε
  have hlog : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog.eventually_ge_atTop (5 / (ε * S)),
    hb 1 zero_lt_one, PairProof.delta_bound s hs, TwinR06Terminal.absorb 1] with X hx hl hbX hd hp
  have hxr : (1 : ℝ) < X := by exact_mod_cast hx
  have ht := hbX.1
  rw [Real.rpow_one] at ht hp
  unfold twinMean
  exact PairProof.ratio (PairProof.pair_mass s (sig_signed a s H hs) X)
    (zero_lt_one.trans hxr) (log_pos hxr) hε hl ht
    (hd.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))

end
end R06Model

namespace R06Model
open Filter Finset Real R06Cells Ref06Edges
open TwinR06Terminal (I S Y Supported disparity)
open scoped Classical

namespace FinalSupport

theorem window_weight (a : Family) {X : ℕ} (hX : 0 < X) (hL : 0 ≤ log X) :
    (((I X).filter fun m => m ∈ activeSet a).card : ℝ) * (log X) ^ 2 ≤
      total a X + 2 * (log X) ^ 2 := by
  let T := (I X).filter fun m => m ∈ activeSet a
  let U := T.filter fun m => m + 2 ∈ I X
  have hsub : T ⊆ U ∪ {2 * X - 1, 2 * X} := by
    intro m hm
    rw [mem_union]
    by_cases h : m + 2 ∈ I X
    · exact Or.inl (mem_filter.mpr ⟨hm, h⟩)
    · have hi : X < m ∧ m ≤ 2 * X := mem_Ioc.mp (mem_filter.mp hm).1
      simp only [I, mem_Ioc] at h
      right
      rw [mem_insert, mem_singleton]
      omega
  have hc : T.card ≤ U.card + 2 := by
    have hb : ({2 * X - 1, 2 * X} : Finset ℕ).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hb _))
  have hlog (m : ℕ) (hm : m ∈ I X) : log X ≤ log m :=
    Real.log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp hm).1.le)
  have heq : total a X = ∑ m ∈ U, log m * log (m + 2 : ℕ) := by
    simp only [total, R06Coarse.twinWeight, U, T, sum_filter]
  have hsum : (∑ _m ∈ U, (log X) ^ 2) ≤ total a X := by
    rw [heq]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hmT, hm2⟩ := mem_filter.mp hm
    have hm1 := hlog m (mem_filter.mp hmT).1
    rw [sq]
    exact mul_le_mul hm1 (hlog _ hm2) hL (hL.trans hm1)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hc' : (T.card : ℝ) ≤ (U.card : ℝ) + 2 := by exact_mod_cast hc
  calc
    _ ≤ ((U.card : ℝ) + 2) * (log X) ^ 2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ ≤ _ := by rw [add_mul]; exact add_le_add hsum le_rfl

theorem window_count (a : Family) (ha : Base a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((I X).filter fun m => m ∈ activeSet a).card : ℝ) ≤ C * X / (log X) ^ 2 := by
  refine ⟨2 * |S| + 9, by positivity, ?_⟩
  filter_upwards [ha 1 one_pos, R06Growth.logTop.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with X h hlog hX
  have hL : 0 < log X := lt_of_lt_of_le one_pos hlog
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hupper := (abs_le.mp h.1).2
  rw [Real.rpow_one] at hupper
  have hdiv : (X : ℝ) / log X ≤ X := div_le_self hx.le hlog
  have hsq : (log X) ^ 2 ≤ 4 * (X : ℝ) := by
    have hs : log X ≤ 2 * sqrt X := by
      have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
      rw [Real.log_sqrt hx.le] at ht
      linarith only [ht]
    calc
      _ ≤ (2 * sqrt X) ^ 2 := pow_le_pow_left₀ hL.le hs 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hx.le]; ring
  refine (le_div_iff₀ (pow_pos hL 2)).2 ?_
  linarith only [window_weight a hX hL.le, hsq, hupper, hdiv,
    mul_le_mul_of_nonneg_right (le_abs_self S) hx.le]

theorem supported (a : Family) (s : Signing a) :
    ∀ᶠ X : ℕ in atTop, Supported X (A (activeSet a) (bgSet a) (sig s))
      (B (activeSet a) (bgSet a) (sig s)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp R06Growth.window_rpow_le_cut
  filter_upwards [eventually_ge_atTop (2 * N + 1)] with X hX
  intro n hn hmem p hp
  have hw : Active mask (activeSet a) := active_ok mask (tag a)
  have he : Background mask (activeSet a) (bgSet a) := background_ok mask (tag a)
  obtain ⟨hA, hB⟩ := subsets hw he (sig s)
  have hm : n ∈ mask := Set.union_subset hA hB hmem
  have hc : n.Coprime (R06Rough.prim (scale (idx n))) := hm.2.2.2.2
  have hx : 0 < X := by omega
  obtain ⟨_, hxk, hkx⟩ := scale_bounds hx (idx_mem_blocks hx hn)
  have hcut : Y X ≤ R06Growth.cut (scale (idx n)) := hN _ (by omega) X hkx hxk
  apply lt_of_le_of_lt hcut
  by_contra! hle
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpm : p ∈ R06Rough.sieve (scale (idx n)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le, Nat.le_floor hle⟩, hprime⟩
  have hpd : p ∣ R06Rough.prim (scale (idx n)) := dvd_prod_of_mem (fun q => q) hpm
  have h := Nat.dvd_gcd hd hpd
  rw [hc.gcd_eq_one] at h
  exact hprime.ne_one (Nat.eq_one_of_dvd_one h)

end FinalSupport

theorem sparse_of_base (a : Family) (ha : Base a) : ∃ C : ℝ, 0 < C ∧ Sparse a C := by
  obtain ⟨C, hC, h⟩ := FinalSupport.window_count a ha
  have ht : Tendsto scale atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  exact ⟨C, hC, ht.eventually h⟩

theorem support_count (a : Family) (s : Signing a) (ha : Base a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      TwinR06Terminal.Supported X (Ref06Edges.A (activeSet a) (bgSet a) (sig s))
        (Ref06Edges.B (activeSet a) (bgSet a) (sig s)) ∧
      TwinR06Terminal.disparity X (Ref06Edges.A (activeSet a) (bgSet a) (sig s))
        (Ref06Edges.B (activeSet a) (bgSet a) (sig s)) ≤ K * X / (Real.log X) ^ 2 := by
  obtain ⟨C, hC, h⟩ := FinalSupport.window_count a ha
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, FinalSupport.supported a s] with X hc hs
  refine ⟨hs, ?_⟩
  have hw : Active mask (activeSet a) := active_ok mask (tag a)
  have he : Background mask (activeSet a) (bgSet a) := background_ok mask (tag a)
  unfold disparity
  rw [diff_filter hw he]
  exact hc

end R06Model
