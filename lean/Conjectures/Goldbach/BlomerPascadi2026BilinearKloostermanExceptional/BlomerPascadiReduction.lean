import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

section

/-! Private work towards the bilinear Kloosterman problem. The finite-sum
argument follows the fourth-moment strategy in Blomer–Pascadi, §1.4,
https://arxiv.org/html/2607.24311v1#S1.SS4 . -/

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤
      (∑ i ∈ s, ‖u i‖ ^ 2) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => u i * v i)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖))

/-- Fourth power of the weighted bilinear form, controlled by the squared
norms of all column correlations. The two index sets can have different sizes. -/
theorem bilinear_fourth_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (K : ι → κ → ℂ) :
    ‖∑ i ∈ s, a i * ∑ j ∈ t, b j * K i j‖ ^ 4 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 * (∑ j ∈ t, ‖b j‖ ^ 2) ^ 2 *
        ∑ p ∈ t ×ˢ t, ‖∑ i ∈ s, K i p.1 * star (K i p.2)‖ ^ 2 := by
  classical
  let row (i : ι) := ∑ j ∈ t, b j * K i j
  let gram (p : κ × κ) := ∑ i ∈ s, K i p.1 * star (K i p.2)
  let pair (p : κ × κ) := b p.1 * star (b p.2)
  have hrow (i : ι) : ((‖row i‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ t ×ˢ t, pair p * (K i p.1 * star (K i p.2)) := by
    rw [Finset.sum_product, Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def]
    dsimp only [row, pair]
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul]
    ring
  have hexpand : ((∑ i ∈ s, ‖row i‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ t ×ˢ t, pair p * gram p := by
    rw [Complex.ofReal_sum]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Finset.mul_sum ..).symm
  have hpair : (∑ p ∈ t ×ˢ t, ‖pair p‖ ^ 2) = (∑ j ∈ t, ‖b j‖ ^ 2) ^ 2 := by
    rw [Finset.sum_product, sq (∑ j ∈ t, ‖b j‖ ^ 2), Finset.sum_mul_sum]
    simp only [pair, norm_mul, norm_star, mul_pow]
  have hpos : 0 ≤ ∑ i ∈ s, ‖row i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcol := norm_sum_mul_sq_le (t ×ˢ t) pair gram
  rw [← hexpand, Complex.norm_real, Real.norm_of_nonneg hpos, hpair] at hcol
  have hrowBound := norm_sum_mul_sq_le s a row
  calc
    _ = (‖∑ i ∈ s, a i * row i‖ ^ 2) ^ 2 := by dsimp only [row]; ring
    _ ≤ ((∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖row i‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hrowBound 2
    _ = (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 * (∑ i ∈ s, ‖row i‖ ^ 2) ^ 2 := mul_pow ..
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) ^ 2 *
        ((∑ j ∈ t, ‖b j‖ ^ 2) ^ 2 * ∑ p ∈ t ×ˢ t, ‖gram p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcol (sq_nonneg _)
    _ = _ := (mul_assoc ..).symm

def unitInterval (c L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter (fun n => Nat.Coprime n c)

noncomputable def frozenKernel (c m n : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((m : ℂ) * (x : ℂ) + (n : ℂ) * ((ZMod.val ((x : ZMod c)⁻¹) : ℕ) : ℂ)) / (c : ℂ)))

theorem card_unitInterval_le (c L : ℕ) : (unitInterval c L).card ≤ L := by
  calc
    _ ≤ (Finset.Icc 1 L).card := Finset.card_le_card (Finset.filter_subset ..)
    _ = L := by simp

private theorem masked_energy_le (c L : ℕ) (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∑ i ∈ unitInterval c L, ‖w i‖ ^ 2 ≤ (L : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ unitInterval c L, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
    _ = ((unitInterval c L).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_unitInterval_le c L

theorem norm_sum_le_card_times {ι : Type*} (s : Finset ι) (f : ι → ℂ) (R : ℝ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ R) : ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) * R := by
  calc
    _ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, R := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

private theorem norm_frozenKernel_le (c m n : ℕ) : ‖frozenKernel c m n‖ ≤ (c : ℝ) := by
  let s := (Finset.range c).filter (fun x => Nat.Coprime x c)
  have hcard : s.card ≤ c := (Finset.card_le_card (Finset.filter_subset ..)).trans_eq
    (Finset.card_range c)
  have hphase (x : ℕ) : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((m : ℂ) * (x : ℂ) + (n : ℂ) * ((ZMod.val ((x : ZMod c)⁻¹) : ℕ) : ℂ)) / (c : ℂ)))‖ ≤ 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  exact (norm_sum_le_card_times s _ 1 (fun x _ => hphase x)).trans
    (by simpa only [mul_one] using (show (s.card : ℝ) ≤ (c : ℝ) by exact_mod_cast hcard))

/-- A subrange of the frozen claim with constant one, valid for every modulus. -/
theorem frozen_short_box (c M N : ℕ) (a b : ℕ → ℂ) (ε : ℝ) (hc : 1 ≤ c)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hshort : (M : ℝ) * (N : ℝ) ≤ (c : ℝ) ^ ((15 : ℝ) / 32 + ε)) :
    ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤
      (c : ℝ) ^ ((47 : ℝ) / 32 + ε) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hc)
  have hterm (m n : ℕ) : ‖a m * b n * frozenKernel c m n‖ ≤ (c : ℝ) := by
    rw [norm_mul, norm_mul]
    have hab := mul_le_mul (ha m) (hb n) (norm_nonneg _) zero_le_one
    simpa only [one_mul] using mul_le_mul hab (norm_frozenKernel_le c m n) (norm_nonneg _) (by norm_num)
  have hrow (m : ℕ) : ‖∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤
      (N : ℝ) * (c : ℝ) :=
    (norm_sum_le_card_times _ _ _ (fun n _ => hterm m n)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_unitInterval_le c N) hc0.le)
  calc
    _ ≤ ((unitInterval c M).card : ℝ) * ((N : ℝ) * (c : ℝ)) :=
      norm_sum_le_card_times _ _ _ (fun m _ => hrow m)
    _ ≤ (M : ℝ) * ((N : ℝ) * (c : ℝ)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_unitInterval_le c M) (mul_nonneg (Nat.cast_nonneg _) hc0.le)
    _ = ((M : ℝ) * (N : ℝ)) * (c : ℝ) := (mul_assoc ..).symm
    _ ≤ (c : ℝ) ^ ((15 : ℝ) / 32 + ε) * (c : ℝ) := mul_le_mul_of_nonneg_right hshort hc0.le
    _ = _ := by rw [← Real.rpow_add_one hc0.ne']; congr 1; ring

/-- The exact left-hand side and complex exponential from the frozen task.
The remaining bound concerns only the kernel, with both unit masks retained. -/
theorem frozen_fourth_le (c M N : ℕ) (a b : ℕ → ℂ)
    (hM : M ≤ ⌊Real.sqrt (c : ℝ)⌋₊) (hN : N ≤ ⌊Real.sqrt (c : ℝ)⌋₊)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ^ 4 ≤
      (c : ℝ) ^ 2 * ∑ p ∈ unitInterval c N ×ˢ unitInterval c N,
        ‖∑ m ∈ unitInterval c M, frozenKernel c m p.1 * star (frozenKernel c m p.2)‖ ^ 2 := by
  have hsqrt (L : ℕ) (hL : L ≤ ⌊Real.sqrt (c : ℝ)⌋₊) : (L : ℝ) ≤ Real.sqrt c :=
    (show (L : ℝ) ≤ (⌊Real.sqrt (c : ℝ)⌋₊ : ℕ) by exact_mod_cast hL).trans
      (Nat.floor_le (Real.sqrt_nonneg _))
  have hpos (s : Finset ℕ) (w : ℕ → ℂ) : 0 ≤ ∑ i ∈ s, ‖w i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : (∑ m ∈ unitInterval c M, ‖a m‖ ^ 2) *
      (∑ n ∈ unitInterval c N, ‖b n‖ ^ 2) ≤ (c : ℝ) := by
    calc
      _ ≤ Real.sqrt c * Real.sqrt c :=
        mul_le_mul ((masked_energy_le c M a ha).trans (hsqrt M hM))
          ((masked_energy_le c N b hb).trans (hsqrt N hN)) (hpos _ _) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg c)
  have h := bilinear_fourth_le (unitInterval c M) (unitInterval c N) a b (frozenKernel c)
  have hsum : (∑ m ∈ unitInterval c M, a m * ∑ n ∈ unitInterval c N, b n * frozenKernel c m n) =
      ∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hsum] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (hpos _ _) (hpos _ _)) hprod 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Sufficient analytic input for any one box. The power of the constant is
chosen so that the conclusion has the same constant as its fourth root. -/
theorem frozen_of_gram_estimate (c M N : ℕ) (a b : ℕ → ℂ) (A ε : ℝ)
    (hc : 1 ≤ c) (hA : 0 ≤ A)
    (hM : M ≤ ⌊Real.sqrt (c : ℝ)⌋₊) (hN : N ≤ ⌊Real.sqrt (c : ℝ)⌋₊)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hgram : (∑ p ∈ unitInterval c N ×ˢ unitInterval c N,
      ‖∑ m ∈ unitInterval c M, frozenKernel c m p.1 * star (frozenKernel c m p.2)‖ ^ 2) ≤
        A ^ 4 * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε)) :
    ‖∑ m ∈ unitInterval c M, ∑ n ∈ unitInterval c N, a m * b n * frozenKernel c m n‖ ≤
      A * (c : ℝ) ^ ((47 : ℝ) / 32 + ε) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hc)
  have hp : (c : ℝ) ^ (2 : ℕ) * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε) =
      ((c : ℝ) ^ ((47 : ℝ) / 32 + ε)) ^ (4 : ℕ) := by
    calc
      _ = (c : ℝ) ^ (2 : ℝ) * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε) := by norm_num
      _ = (c : ℝ) ^ (2 + ((31 : ℝ) / 8 + 4 * ε)) := (Real.rpow_add hc0 _ _).symm
      _ = (c : ℝ) ^ (((47 : ℝ) / 32 + ε) * 4) := by congr 1; ring
      _ = _ := by rw [Real.rpow_mul hc0.le]; norm_num
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hc0.le _))
    (by decide : (4 : ℕ) ≠ 0)).mp
  calc
    _ ≤ _ := frozen_fourth_le c M N a b hM hN ha hb
    _ ≤ (c : ℝ) ^ (2 : ℕ) * (A ^ 4 * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε)) :=
      mul_le_mul_of_nonneg_left hgram (sq_nonneg _)
    _ = A ^ 4 * ((c : ℝ) ^ 2 * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε)) := by ring
    _ = _ := by rw [hp, mul_pow]

/-- A uniform estimate for the Gram sums suffices for the full frozen proposition.
The estimate is an explicit hypothesis of this private research lemma. -/
theorem frozen_statement_of_uniform_gram
    (hgram : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ (c M N : ℕ),
      1 ≤ c → 1 ≤ M → M ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → 1 ≤ N → N ≤ ⌊Real.sqrt (c : ℝ)⌋₊ →
      (∑ p ∈ unitInterval c N ×ˢ unitInterval c N,
        ‖∑ m ∈ unitInterval c M, frozenKernel c m p.1 * star (frozenKernel c m p.2)‖ ^ 2) ≤
        A ^ 4 * (c : ℝ) ^ ((31 : ℝ) / 8 + 4 * ε)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (c M N : ℕ) (α β : ℕ → ℂ), 1 ≤ c → 1 ≤ M → M ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → 1 ≤ N → N ≤ ⌊Real.sqrt (c : ℝ)⌋₊ → (∀ m : ℕ, ‖α m‖ ≤ 1) → (∀ n : ℕ, ‖β n‖ ≤ 1) → let S_kl : ℕ → ℕ → ℂ := fun m n => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℂ) * (x : ℂ) + (n : ℂ) * ((ZMod.val ((x : ZMod c)⁻¹) : ℕ) : ℂ)) / (c : ℂ))); ‖∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m c), ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n c), α m * β n * S_kl m n‖ ≤ C * (c : ℝ) ^ ((47 : ℝ) / 32 + ε)) := by
  intro ε hε
  obtain ⟨A, hA, hbound⟩ := hgram ε hε
  refine ⟨A, hA, ?_⟩
  intro c M N a b hc h₁M hM h₁N hN ha hb
  exact frozen_of_gram_estimate c M N a b A ε hc hA.le hM hN ha hb
    (hbound c M N hc h₁M hM h₁N hN)

/-- Multiplication on the right by the matrix with rows (h, -1) and (1, 0).
The two pairs store the rows, avoiding any invertibility assumption on h. -/
private def appendStep {R : Type*} [CommRing R] (A : (R × R) × (R × R)) (h : R) :
    (R × R) × (R × R) :=
  ((A.1.1 * h + A.1.2, -A.1.1), (A.2.1 * h + A.2.2, -A.2.1))

/-- Trace grouping that makes the trace in four shifts affine in the last shift. -/
theorem four_step_trace {R : Type*} [CommRing R] (h₁ h₂ h₃ h₄ : R) :
    let A := appendStep (appendStep (appendStep (appendStep ((1, 0), (0, 1)) h₁) h₂) h₃) h₄
    A.1.1 + A.2.2 = (h₁ * h₂ * h₃ - h₁ - h₃) * h₄ + (2 - (h₁ + h₃) * h₂) := by
  dsimp only [appendStep]
  ring

/-- A fixed point of a determinant-one Möbius transformation supplies a square
root of the trace discriminant. This polynomial identity also holds at 2. -/
theorem fixed_point_discriminant {R : Type*} [CommRing R] (a b c d z : R)
    (hdet : a * d - b * c = 1) (hfix : c * z ^ 2 + (d - a) * z - b = 0) :
    (2 * c * z + (d - a)) ^ 2 = (a + d) ^ 2 - 4 := by
  apply sub_eq_zero.mp
  calc
    _ = 4 * c * (c * z ^ 2 + (d - a) * z - b) - 4 * (a * d - b * c - 1) := by ring
    _ = 0 := by rw [hfix, hdet]; ring

/-- The nondegenerate affine fixed-point count over an odd finite field is one
plus the quadratic character of the trace discriminant. -/
theorem fixed_point_count (F : Type*) [Field F] [Fintype F] [DecidableEq F] [NeZero (2 : F)]
    (hodd : ringChar F ≠ 2) (a b c d : F) (hc : c ≠ 0) (hdet : a * d - b * c = 1) :
    (((Finset.univ.filter (fun z : F => c * z ^ 2 + (d - a) * z - b = 0)).card : ℕ) : ℤ) =
      quadraticChar F ((a + d) ^ 2 - 4) + 1 := by
  classical
  have htwo : (2 : F) ≠ 0 := NeZero.ne _
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero htwo htwo
  have hslope := mul_ne_zero htwo hc
  have key (z : F) : c * z ^ 2 + (d - a) * z - b = 0 ↔
      (2 * c * z + (d - a)) ^ 2 = (a + d) ^ 2 - 4 := by
    refine ⟨fixed_point_discriminant a b c d z hdet, ?_⟩
    intro h
    have hz : 4 * c * (c * z ^ 2 + (d - a) * z - b) = 0 := by
      calc
        _ = (2 * c * z + (d - a)) ^ 2 - ((a + d) ^ 2 - 4) + 4 * (a * d - b * c - 1) := by ring
        _ = 0 := by rw [h, hdet]; ring
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hfour hc)
  have hcard : (Finset.univ.filter (fun z : F => c * z ^ 2 + (d - a) * z - b = 0)).card =
      {y : F | y ^ 2 = (a + d) ^ 2 - 4}.toFinset.card := by
    refine Finset.card_bij (fun z _ => 2 * c * z + (d - a)) ?_ ?_ ?_
    · intro z hz
      exact Set.mem_toFinset.mpr ((key z).mp (Finset.mem_filter.mp hz).2)
    · intro z _ z' _ h
      exact mul_left_cancel₀ hslope (add_right_cancel h)
    · intro y hy
      let z := (y - (d - a)) / (2 * c)
      have hz : 2 * c * z + (d - a) = y := by
        dsimp only [z]
        rw [mul_comm (2 * c), div_mul_cancel₀ _ hslope, sub_add_cancel]
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key z).mpr ?_⟩, hz⟩
      rw [hz]
      exact Set.mem_toFinset.mp hy
  rw [hcard]
  exact quadraticChar_card_sqrts hodd _

/-- The two affine shifts in the complete character sum of §4.3. -/
theorem paired_quadratic_character (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x y h : F) (hx : x ≠ 0) :
    quadraticChar F ((x * h + y) ^ 2 - 4) =
      quadraticChar F (h + (y - 2) / x) * quadraticChar F (h + (y + 2) / x) := by
  have hf : (x * h + y) ^ 2 - 4 = x ^ 2 * (h + (y - 2) / x) * (h + (y + 2) / x) := by
    field_simp [hx]
    ring
  rw [hf, map_mul, map_mul, quadraticChar_sq_one' hx, one_mul]

/-- Distinct ordered shifts have a unique affine preimage in odd characteristic. -/
theorem affine_pair_preimage (F : Type*) [Field F] [NeZero (2 : F)] (u v : F) (huv : u ≠ v) :
    ∃! q : F × F, q.1 ≠ 0 ∧ (q.2 - 2) / q.1 = u ∧ (q.2 + 2) / q.1 = v := by
  have hdiff : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  let x := 4 / (v - u)
  have hx : x ≠ 0 := div_ne_zero hfour hdiff
  have hvu : (v - u) * x = 4 := by
    dsimp only [x]; rw [mul_comm, div_mul_cancel₀ _ hdiff]
  refine ⟨(x, u * x + 2), ⟨hx, ?_, ?_⟩, ?_⟩
  · apply (div_eq_iff hx).mpr; ring
  · apply (div_eq_iff hx).mpr
    linear_combination -hvu
  · rintro ⟨z, y⟩ ⟨hz, h₁, h₂⟩
    change (y - 2) / z = u at h₁
    change (y + 2) / z = v at h₂
    have hy₁ := (div_eq_iff hz).mp h₁
    have hy₂ := (div_eq_iff hz).mp h₂
    have hzx : z = x := by
      apply (eq_div_iff hdiff).mpr
      linear_combination hy₁ - hy₂
    apply Prod.ext hzx
    change y = u * x + 2
    rw [← hzx]
    exact (sub_eq_iff_eq_add).mp hy₁

/-- The nonzero-slope part of the complete two-variable character sum equals
an off-diagonal product of two one-variable sums. -/
theorem complete_character_correlation (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [NeZero (2 : F)] {ι : Type*} (s : Finset ι) (h : ι → F) :
    (∑ q ∈ (Finset.univ : Finset (F × F)).filter (fun q => q.1 ≠ 0),
      ∏ i ∈ s, quadraticChar F ((q.1 * h i + q.2) ^ 2 - 4)) =
    ∑ z ∈ (Finset.univ : Finset (F × F)).filter (fun z => z.1 ≠ z.2),
      (∏ i ∈ s, quadraticChar F (h i + z.1)) * (∏ i ∈ s, quadraticChar F (h i + z.2)) := by
  classical
  let coords (q : F × F) : F × F := ((q.2 - 2) / q.1, (q.2 + 2) / q.1)
  have distinct (q : F × F) (hq : q.1 ≠ 0) : (coords q).1 ≠ (coords q).2 := by
    intro heq
    change (q.2 - 2) / q.1 = (q.2 + 2) / q.1 at heq
    have he : q.2 - 2 = q.2 + 2 := by
      simpa only [div_mul_cancel₀ _ hq] using congrArg (fun z : F => z * q.1) heq
    have hfour : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    apply hfour
    linear_combination -he
  refine Finset.sum_bij (fun q _ => coords q) ?_ ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, distinct q (Finset.mem_filter.mp hq).2⟩
  · intro q hq r hr heq
    have hq0 := (Finset.mem_filter.mp hq).2
    have hr0 := (Finset.mem_filter.mp hr).2
    obtain ⟨w, _, hunique⟩ := affine_pair_preimage F _ _ (distinct q hq0)
    exact (hunique q ⟨hq0, rfl, rfl⟩).trans
      (hunique r ⟨hr0, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩).symm
  · intro z hz
    obtain ⟨q, hq, _⟩ := affine_pair_preimage F _ _ (Finset.mem_filter.mp hz).2
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩, Prod.ext hq.2.1 hq.2.2⟩
  · intro q hq
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ =>
      paired_quadratic_character F q.1 q.2 (h i) (Finset.mem_filter.mp hq).2

/-- Exact one-variable expression for the nonzero-slope part. This also records
the diagonal correction needed before applying a one-variable character bound. -/
theorem complete_character_correlation_as_square (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [NeZero (2 : F)] {ι : Type*} (s : Finset ι) (h : ι → F) :
    let g (z : F) := ∏ i ∈ s, quadraticChar F (h i + z)
    (∑ q ∈ (Finset.univ : Finset (F × F)).filter (fun q => q.1 ≠ 0),
      ∏ i ∈ s, quadraticChar F ((q.1 * h i + q.2) ^ 2 - 4)) =
        (∑ z, g z) ^ 2 - ∑ z, g z ^ 2 := by
  classical
  intro g
  rw [complete_character_correlation]
  have htotal : (∑ q : F × F, g q.1 * g q.2) = (∑ z, g z) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  have hdiag : (∑ q ∈ (Finset.univ : Finset (F × F)).filter (fun q => q.1 = q.2),
      g q.1 * g q.2) = ∑ z, g z ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [sq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (F × F))
    (fun q => q.1 = q.2) (fun q => g q.1 * g q.2)
  rw [hdiag, htotal] at hsplit
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans hsplit)

/-- One term in the paper's equation (1.3) at length at most the square root. -/
private theorem critical_term {c L a b : ℝ} (hc : 1 ≤ c) (hL : 0 ≤ L)
    (hcrit : L ≤ c ^ (1 / 2 : ℝ)) (ha : 0 ≤ a) (hab : 1 / 2 * a - b ≤ -(1 / 32)) :
    L ^ a / c ^ b ≤ c ^ (-(1 / 32 : ℝ)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  calc
    L ^ a / c ^ b ≤ (c ^ (1 / 2 : ℝ)) ^ a / c ^ b :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hL hcrit ha) (Real.rpow_nonneg hc0.le _)
    _ = c ^ (1 / 2 * a - b) := by rw [← Real.rpow_mul hc0.le, Real.rpow_sub hc0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hc hab

/-- The three terms in Theorem 1.1 can all be bounded with the same saving. -/
theorem critical_three_terms {c L : ℝ} (hc : 1 ≤ c) (hL : 0 ≤ L)
    (hcrit : L ≤ c ^ (1 / 2 : ℝ)) :
    L ^ (1 / 8 : ℝ) / c ^ (3 / 32 : ℝ) + L ^ (5 / 16 : ℝ) / c ^ (3 / 16 : ℝ) +
      L ^ (2 / 3 : ℝ) / c ^ (7 / 18 : ℝ) ≤ 3 * c ^ (-(1 / 32 : ℝ)) := by
  have h₁ := critical_term (a := 1 / 8) (b := 3 / 32) hc hL hcrit (by norm_num) (by norm_num)
  have h₂ := critical_term (a := 5 / 16) (b := 3 / 16) hc hL hcrit (by norm_num) (by norm_num)
  have h₃ := critical_term (a := 2 / 3) (b := 7 / 18) hc hL hcrit (by norm_num) (by norm_num)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end BlomerPascadiResearch

end
