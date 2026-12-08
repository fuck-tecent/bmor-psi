import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit7
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring.RingNF

section
namespace Erdos408
open Filter Real
private lemma sum_primesIoc_dyadic (g: ℕ → ℝ) {t: ℝ} (n: ℕ) (h: 1 ≤ t / 2 ^ n) :
    ∑ p ∈ primesIoc 1 t, g p = ∑ p ∈ primesIoc 1 (t / 2 ^ n), g p +
      ∑ i ∈ Finset.range n, ∑ p ∈ dyadicPrimes (t / 2 ^ (i + 1)), g p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 0 < t := by
      have := lt_of_lt_of_le one_pos h
      rwa [div_pos_iff_of_pos_right (by positivity)] at this
    have h2 : t / 2 ^ (n + 1) ≤ t / 2 ^ n := by gcongr <;> norm_num
    have hd : dyadicPrimes (t / 2 ^ (n + 1)) = primesIoc (t / 2 ^ (n + 1)) (t / 2 ^ n) := by
      rw [dyadicPrimes_eq_primesIoc, pow_succ]
      congr 1
      ring
    rw [ih (h.trans h2), Finset.sum_range_succ, hd, ← sum_primesIoc_add g h h2]
    ring
private lemma sum_range_div_two_pow_le (n: ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 2) / 2 ^ (i + 1) ≤ 3 := by
  have key : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((i : ℝ) + 2) / 2 ^ (i + 1) +
      ((n : ℝ) + 3) / 2 ^ n = 3 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have : ((n : ℝ) + 2) / 2 ^ (n + 1) + ((n : ℝ) + 1 + 3) / 2 ^ (n + 1) =
          ((n : ℝ) + 3) / 2 ^ n := by
        field_simp
        ring
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  linarith [key n, (by positivity : 0 ≤ ((n : ℝ) + 3) / 2 ^ n)]
private lemma card_primesIoc_one_le {s: ℝ} (hs: 0 ≤ s): ((primesIoc 1 s).card: ℝ) ≤ s := by
  have h : (primesIoc 1 s).card ≤ ⌊s⌋₊ :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hs)
private lemma sum_F_div_le {E: ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z → |∑ p ∈ primesIoc y z, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    ∑ q ∈ primesIoc y z, (F q : ℝ) / q ≤ (log (z / y) + E) / log 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  calc ∑ q ∈ primesIoc y z, (F q : ℝ) / q ≤ ∑ q ∈ primesIoc y z, log q / q / log 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq0 := (mem_primesIoc.1 hq).1.pos
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right (F_le_log_div_log_two hq0.ne') (by positivity)
    _ = (∑ q ∈ primesIoc y z, log q / q) / log 2 := by rw [Finset.sum_div]
    _ ≤ _ := by
        gcongr
        linarith [(abs_le.mp (hE y z hy hyz)).2]
private lemma harmonicF_sub {E: ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z → |∑ p ∈ primesIoc y z, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ harmonicF z - harmonicF y ∧ harmonicF z - harmonicF y ≤ (log (z / y) + E) / log 2 := by
  have h : harmonicF z - harmonicF y = ∑ q ∈ primesIoc y z, (F q : ℝ) / q := by
    rw [harmonicF, harmonicF, ← sum_primesIoc_add _ hy hyz]
    ring
  rw [h]
  exact ⟨Finset.sum_nonneg fun _ _ => by positivity, sum_F_div_le hE hy hyz⟩
private lemma harmonicFSq_sub {E: ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z → |∑ p ∈ primesIoc y z, log p / p - log (z / y)| ≤ E)
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ harmonicFSq z - harmonicFSq y ∧
      harmonicFSq z - harmonicFSq y ≤ log z * (log (z / y) + E) / log 2 ^ 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h : harmonicFSq z - harmonicFSq y = ∑ q ∈ primesIoc y z, (F q : ℝ) ^ 2 / q := by
    rw [harmonicFSq, harmonicFSq, ← sum_primesIoc_add _ hy hyz]
    ring
  rw [h]
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  calc ∑ q ∈ primesIoc y z, (F q : ℝ) ^ 2 / q
      ≤ ∑ q ∈ primesIoc y z, log z / log 2 * ((F q : ℝ) / q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hq, -, hqz⟩ := mem_primesIoc.1 hq
        have hlq : log q ≤ log z := log_le_log (by exact_mod_cast hq.pos) hqz
        have : (F q : ℝ) ≤ log z / log 2 :=
          (F_le_log_div_log_two hq.ne_zero).trans (by gcongr)
        rw [sq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = log z / log 2 * ∑ q ∈ primesIoc y z, (F q : ℝ) / q := by rw [Finset.mul_sum]
    _ ≤ log z / log 2 * ((log (z / y) + E) / log 2) := by
        gcongr
        · exact div_nonneg (log_nonneg (by linarith)) hl2.le
        · exact sum_F_div_le hE hy hyz
    _ = _ := by ring
private lemma sum_pair_le {E: ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z → |∑ p ∈ primesIoc y z, log p / p - log (z / y)| ≤ E)
    (q : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ primesIoc a b with r ≠ q, (F q : ℝ) * F r / (q * r) ≤
      F q / q * ((log (b / a) + E) / log 2) := by
  calc ∑ r ∈ primesIoc a b with r ≠ q, (F q : ℝ) * F r / (q * r)
      ≤ ∑ r ∈ primesIoc a b, (F q : ℝ) * F r / (q * r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = F q / q * ∑ r ∈ primesIoc a b, (F r : ℝ) / r := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => mul_div_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_F_div_le hE ha hab) (by positivity)
private lemma harmonicFPair_sub {E: ℝ}
    (hE : ∀ y z : ℝ, 1 ≤ y → y ≤ z → |∑ p ∈ primesIoc y z, log p / p - log (z / y)| ≤ E)
    (hE0 : 0 ≤ E) {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    0 ≤ harmonicFPair z - harmonicFPair y ∧
      harmonicFPair z - harmonicFPair y ≤ 2 * (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hzy : 0 ≤ log (z / y) + E := add_nonneg (log_nonneg ((one_le_div (by linarith)).mpr hyz)) hE0
  have hz : 0 ≤ log z + E := add_nonneg (log_nonneg (by linarith)) hE0
  have h : harmonicFPair z - harmonicFPair y =
      ∑ q ∈ primesIoc 1 y, ∑ r ∈ primesIoc (y / q) (z / q) with r ≠ q,
          (F q : ℝ) * F r / (q * r) +
        ∑ q ∈ primesIoc y z, ∑ r ∈ primesIoc 1 (z / q) with r ≠ q,
          (F q : ℝ) * F r / (q * r) := by
    rw [harmonicFPair, harmonicFPair, ← sum_primesIoc_add _ hy hyz]
    have hin : ∀ q ∈ primesIoc 1 y,
        ∑ r ∈ primesIoc 1 (z / q) with r ≠ q, (F q : ℝ) * F r / (q * r) =
          ∑ r ∈ primesIoc 1 (y / q) with r ≠ q, (F q : ℝ) * F r / (q * r) +
            ∑ r ∈ primesIoc (y / q) (z / q) with r ≠ q, (F q : ℝ) * F r / (q * r) := by
      intro q hq
      obtain ⟨hq, -, hqy⟩ := mem_primesIoc.1 hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      simp only [Finset.sum_filter]
      rw [sum_primesIoc_add _ ((one_le_div hq0).mpr hqy) (by gcongr)]
    rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib]
    ring
  have hw : ∀ (q : ℕ) (s : Finset ℕ), 0 ≤ ∑ r ∈ s with r ≠ q, (F q : ℝ) * F r / (q * r) :=
    fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [h]
  refine ⟨add_nonneg (Finset.sum_nonneg fun _ _ => hw _ _)
    (Finset.sum_nonneg fun _ _ => hw _ _), ?_⟩
  have h1 : ∑ q ∈ primesIoc 1 y, ∑ r ∈ primesIoc (y / q) (z / q) with r ≠ q,
      (F q : ℝ) * F r / (q * r) ≤ (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
    calc _ ≤ ∑ q ∈ primesIoc 1 y, (F q : ℝ) / q * ((log (z / y) + E) / log 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq, -, hqy⟩ := mem_primesIoc.1 hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
          have := sum_pair_le hE q ((one_le_div hq0).mpr hqy)
            (div_le_div_of_nonneg_right hyz hq0.le)
          rwa [div_div_div_cancel_right₀ hq0.ne'] at this
      _ = (∑ q ∈ primesIoc 1 y, (F q : ℝ) / q) * ((log (z / y) + E) / log 2) := by
          rw [Finset.sum_mul]
      _ ≤ (log (y / 1) + E) / log 2 * ((log (z / y) + E) / log 2) :=
          mul_le_mul_of_nonneg_right (sum_F_div_le hE le_rfl hy) (by positivity)
      _ ≤ (log z + E) / log 2 * ((log (z / y) + E) / log 2) := by
          rw [div_one]
          gcongr
      _ = _ := by ring
  have h2 : ∑ q ∈ primesIoc y z, ∑ r ∈ primesIoc 1 (z / q) with r ≠ q,
      (F q : ℝ) * F r / (q * r) ≤ (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by
    calc _ ≤ ∑ q ∈ primesIoc y z, (F q : ℝ) / q * ((log z + E) / log 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq, hyq, hqz⟩ := mem_primesIoc.1 hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
          refine (sum_pair_le hE q le_rfl ((one_le_div hq0).mpr hqz)).trans ?_
          rw [div_one]
          gcongr
          · exact div_pos (by linarith) hq0
          · exact div_le_self (by linarith) (by linarith)
      _ = (∑ q ∈ primesIoc y z, (F q : ℝ) / q) * ((log z + E) / log 2) := by
          rw [Finset.sum_mul]
      _ ≤ (log (z / y) + E) / log 2 * ((log z + E) / log 2) :=
          mul_le_mul_of_nonneg_right (sum_F_div_le hE hy hyz) (by positivity)
      _ = _ := by ring
  have : 2 * (log z + E) * (log (z / y) + E) / log 2 ^ 2 =
      (log z + E) * (log (z / y) + E) / log 2 ^ 2 +
        (log z + E) * (log (z / y) + E) / log 2 ^ 2 := by ring
  linarith
private lemma cumulative_of_dyadic (g: ℕ → ℝ) (H: ℝ → ℝ) (k: ℕ) {K M c K₀: ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hc : 0 ≤ c) (hK₀ : 0 ≤ K₀)
    (hπ : ∀ x : ℝ, 2 ≤ x → ((primesIoc 1 x).card : ℝ) ≤ K₀ * x / log x)
    (hg : ∀ p : ℕ, p.Prime → |g p| ≤ c * log p ^ (k + 1)) (hH : H 1 = 0)
    (hvar : ∀ y t : ℝ, 1 ≤ y → y ≤ t → 3 ≤ t →
      |H t - H y| ≤ M * log t ^ k * (log (t / y) + 1))
    (hdy : ∀ᶠ y : ℝ in atTop,
      |∑ p ∈ dyadicPrimes y, g p - (dyadicPrimes y).card * H y| ≤
        K * (dyadicPrimes y).card * log y ^ (k + 1) / log (log y) ^ 6) :
    ∃ K' : ℝ, ∀ᶠ t : ℝ in atTop,
      |∑ p ∈ primesIoc 1 t, g p - (primesIoc 1 t).card * H t| ≤
        K' * t * log t ^ k / log (log t) ^ 6 := by
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hdy
  refine ⟨32 * (c + 2 * M) + 64 * K * K₀ + 12 * K₀ * M, ?_⟩
  have hT6 : ∀ᶠ t : ℝ in atTop, log (log t) ^ 6 ≤ log t := by
    filter_upwards [((isLittleO_pow_log_id_atTop (n := 6)).comp_tendsto
      tendsto_log_atTop).bound one_pos, eventually_ge_atTop 1] with t ht ht1
    simp only [Function.comp, id, one_mul, Real.norm_eq_abs] at ht
    exact (le_abs_self _).trans (ht.trans_eq (abs_of_nonneg (log_nonneg ht1)))
  have hL4 : ∀ᶠ t : ℝ in atTop, log t ^ 4 ≤ 16 * √t := by
    filter_upwards [((isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto
      tendsto_sqrt_atTop).bound one_pos, eventually_ge_atTop 0] with t ht ht0
    simp only [Function.comp, id, one_mul, Real.norm_eq_abs, log_sqrt ht0] at ht
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sqrt_nonneg _), div_pow] at ht
    linarith
  filter_upwards [hT6, hL4, (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually_ge_atTop (max y₀ 3)] with t hT6 hL4 hT hL hst
  simp only [Function.comp] at hT
  set L := log t with hLdef
  set T := log L with hTdef
  have hst3 : 3 ≤ √t := (le_max_right _ _).trans hst
  have hsq : √t * √t = t := mul_self_sqrt (by
    by_contra h
    rw [sqrt_eq_zero_of_nonpos (by linarith)] at hst3
    linarith)
  have ht9 : 9 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by linarith
  have hT60 : 0 < T ^ 6 := pow_pos hT0 6
  have hl2 : log 2 < 1 := log_two_lt_d9.trans (by norm_num)
  have hfl : ⌊√t⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
  set I := Nat.log 2 ⌊√t⌋₊ with hIdef
  have hI1 : (2 : ℝ) ^ I ≤ √t := by
    calc (2 : ℝ) ^ I = ((2 ^ I : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ⌊√t⌋₊ := Nat.cast_le.mpr (Nat.pow_log_le_self 2 hfl)
      _ ≤ √t := Nat.floor_le (sqrt_nonneg _)
  have hI2 : √t ≤ 2 * 2 ^ I := by
    have h' : ((⌊√t⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (I + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) _)
    push_cast at h'
    linarith [Nat.lt_floor_add_one √t, pow_succ (2 : ℝ) I]
  have hs1 : √t ≤ t / 2 ^ I := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg t]
  have hs2 : t / 2 ^ I ≤ 2 * √t := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg t]
  have hs : 1 ≤ t / 2 ^ I := by linarith
  have hy : ∀ i ∈ Finset.range I, √t ≤ t / 2 ^ (i + 1) ∧ t / 2 ^ (i + 1) ≤ t := by
    intro i hi
    refine ⟨hs1.trans (div_le_div_of_nonneg_left ht0.le (by positivity)
      (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hi))), ?_⟩
    exact div_le_self ht0.le (one_le_pow₀ one_le_two)
  have hlog : ∀ y : ℝ, √t ≤ y → L / 2 ≤ log y := fun y hy => by
    rw [← log_sqrt ht0.le]
    exact log_le_log (by linarith) hy
  have hA := sum_primesIoc_dyadic g I hs
  have hN : ((primesIoc 1 t).card : ℝ) = (primesIoc 1 (t / 2 ^ I)).card +
      ∑ i ∈ Finset.range I, ((dyadicPrimes (t / 2 ^ (i + 1))).card : ℝ) := by
    simp only [Finset.cast_card]
    exact sum_primesIoc_dyadic (fun _ => 1) I hs
  have hsplit : ∑ p ∈ primesIoc 1 t, g p - (primesIoc 1 t).card * H t =
      (∑ p ∈ primesIoc 1 (t / 2 ^ I), g p - (primesIoc 1 (t / 2 ^ I)).card * H t) +
        ∑ i ∈ Finset.range I, (∑ p ∈ dyadicPrimes (t / 2 ^ (i + 1)), g p -
          (dyadicPrimes (t / 2 ^ (i + 1))).card * H (t / 2 ^ (i + 1))) +
        ∑ i ∈ Finset.range I, (dyadicPrimes (t / 2 ^ (i + 1))).card *
          (H (t / 2 ^ (i + 1)) - H t) := by
    rw [hA, hN]
    simp only [Finset.sum_sub_distrib, mul_sub, add_mul, Finset.sum_mul]
    ring
  have hhead : |∑ p ∈ primesIoc 1 (t / 2 ^ I), g p - (primesIoc 1 (t / 2 ^ I)).card * H t| ≤
      32 * (c + 2 * M) * (t * L ^ k / T ^ 6) := by
    have hHt : |H t| ≤ 2 * M * L ^ (k + 1) := by
      have := hvar 1 t le_rfl (by linarith) (by linarith)
      rw [hH, sub_zero, div_one] at this
      calc |H t| ≤ M * L ^ k * (L + 1) := this
        _ ≤ M * L ^ k * (2 * L) := by gcongr; linarith
        _ = 2 * M * L ^ (k + 1) := by ring
    have hsum : |∑ p ∈ primesIoc 1 (t / 2 ^ I), g p| ≤
        (primesIoc 1 (t / 2 ^ I)).card * (c * L ^ (k + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_).trans_eq (nsmul_eq_mul _ _))
      obtain ⟨hp, -, hps⟩ := mem_primesIoc.1 hp
      refine (hg p hp).trans ?_
      gcongr
      exact log_le_log (by exact_mod_cast hp.pos)
        (hps.trans (div_le_self ht0.le (one_le_pow₀ one_le_two)))
    have key : 2 * √t * L ≤ 32 * t / T ^ 6 := by
      rw [le_div_iff₀ hT60]
      have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
      calc 2 * √t * L * T ^ 6 ≤ 2 * √t * L * L := by gcongr
        _ = 2 * √t * L ^ 2 := by ring
        _ ≤ 2 * √t * (16 * √t) := by gcongr; linarith
        _ = 32 * t := by linear_combination 32 * hsq
    calc _ ≤ |∑ p ∈ primesIoc 1 (t / 2 ^ I), g p| +
          |((primesIoc 1 (t / 2 ^ I)).card : ℝ) * H t| := abs_sub _ _
      _ ≤ (primesIoc 1 (t / 2 ^ I)).card * (c * L ^ (k + 1)) +
          (primesIoc 1 (t / 2 ^ I)).card * (2 * M * L ^ (k + 1)) := by
        rw [abs_mul, Nat.abs_cast]
        gcongr
      _ = (primesIoc 1 (t / 2 ^ I)).card * ((c + 2 * M) * L ^ (k + 1)) := by ring
      _ ≤ 2 * √t * ((c + 2 * M) * L ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right ((card_primesIoc_one_le (by positivity)).trans hs2)
          (mul_nonneg (by linarith) (by positivity))
      _ = 2 * √t * L * ((c + 2 * M) * L ^ k) := by ring
      _ ≤ 32 * t / T ^ 6 * ((c + 2 * M) * L ^ k) :=
        mul_le_mul_of_nonneg_right key (mul_nonneg (by linarith) (by positivity))
      _ = _ := by ring
  have hmid : |∑ i ∈ Finset.range I, (∑ p ∈ dyadicPrimes (t / 2 ^ (i + 1)), g p -
      (dyadicPrimes (t / 2 ^ (i + 1))).card * H (t / 2 ^ (i + 1)))| ≤
      64 * K * K₀ * (t * L ^ k / T ^ 6) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hK' : 0 ≤ 64 * K * L ^ (k + 1) / T ^ 6 := by
      have := mul_nonneg hK (pow_nonneg hL0.le (k + 1))
      positivity
    calc _ ≤ ∑ i ∈ Finset.range I, 64 * K * L ^ (k + 1) / T ^ 6 *
          (dyadicPrimes (t / 2 ^ (i + 1))).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hy1, hy2⟩ := hy i hi
          set y := t / 2 ^ (i + 1)
          have hly := hlog y hy1
          have hly' : log y ≤ L := log_le_log (by linarith) hy2
          have hTy : T / 2 ≤ log (log y) := by
            have : log (L / 2) ≤ log (log y) := log_le_log (by linarith) hly
            rw [log_div hL0.ne' two_ne_zero] at this
            linarith
          refine (hy₀ y ((le_max_left _ _).trans (hst.trans hy1))).trans ?_
          calc K * (dyadicPrimes y).card * log y ^ (k + 1) / log (log y) ^ 6 =
              K * (dyadicPrimes y).card * (log y ^ (k + 1) / log (log y) ^ 6) := by ring
            _ ≤ K * (dyadicPrimes y).card * (L ^ (k + 1) / (T / 2) ^ 6) := by
              refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
                (pow_le_pow_left₀ (by linarith) hly' _) (by positivity)
                (pow_le_pow_left₀ (by linarith) hTy _)) (mul_nonneg hK (by positivity))
            _ = _ := by ring
      _ = 64 * K * L ^ (k + 1) / T ^ 6 *
          ∑ i ∈ Finset.range I, ((dyadicPrimes (t / 2 ^ (i + 1))).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 64 * K * L ^ (k + 1) / T ^ 6 * (K₀ * t / L) := by
          refine mul_le_mul_of_nonneg_left ?_ hK'
          refine le_trans ?_ (hπ t (by linarith))
          linarith [hN, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (primesIoc 1 (t / 2 ^ I)).card)]
      _ = _ := by
          field_simp
          ring
  have hvar' : |∑ i ∈ Finset.range I, (dyadicPrimes (t / 2 ^ (i + 1))).card *
      (H (t / 2 ^ (i + 1)) - H t)| ≤ 12 * K₀ * M * (t * L ^ k / T ^ 6) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range I, K₀ * M * (4 * t * L ^ k / L) *
          (((i : ℝ) + 2) / 2 ^ (i + 1)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hy1, hy2⟩ := hy i hi
          have hty : t / (t / 2 ^ (i + 1)) = 2 ^ (i + 1) := div_div_cancel₀ ht0.ne'
          set y := t / 2 ^ (i + 1) with hydef
          have hsub : dyadicPrimes y ⊆ primesIoc 1 (2 * y) := by
            rw [dyadicPrimes_eq_primesIoc]
            exact Finset.filter_subset_filter _
              (Finset.Ioc_subset_Ioc_left (Nat.floor_le_floor (by linarith)))
          have hNy : ((dyadicPrimes y).card : ℝ) ≤ K₀ * (2 * y) / (L / 2) := by
            refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
              ((hπ _ (by linarith)).trans ?_)
            refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
            exact (hlog y hy1).trans (log_le_log (by linarith) (by linarith))
          have hHy : |H t - H y| ≤ M * L ^ k * ((i : ℝ) + 2) := by
            refine (hvar y t (by linarith) hy2 (by linarith)).trans ?_
            rw [hty, log_pow]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM (by positivity))
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left hl2.le (by positivity : (0 : ℝ) ≤ i + 1)]
          rw [abs_mul, Nat.abs_cast, abs_sub_comm]
          calc ((dyadicPrimes y).card : ℝ) * |H t - H y| ≤
              K₀ * (2 * y) / (L / 2) * (M * L ^ k * ((i : ℝ) + 2)) :=
                mul_le_mul hNy hHy (abs_nonneg _) (by positivity)
            _ = _ := by
                rw [hydef]
                field_simp
                ring
      _ = K₀ * M * (4 * t * L ^ k / L) *
          ∑ i ∈ Finset.range I, ((i : ℝ) + 2) / 2 ^ (i + 1) := by rw [Finset.mul_sum]
      _ ≤ K₀ * M * (4 * t * L ^ k / L) * 3 :=
          mul_le_mul_of_nonneg_left (sum_range_div_two_pow_le I)
            (mul_nonneg (mul_nonneg hK₀ hM) (by positivity))
      _ = K₀ * M * (12 * (t * L ^ k) / L) := by ring
      _ ≤ K₀ * M * (12 * (t * L ^ k) / T ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hT60 hT6)
            (mul_nonneg hK₀ hM)
      _ = _ := by ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ _ := add_le_add_three hhead hmid hvar'
    _ = _ := by ring
theorem cumulative_moments {K: ℝ}
    (h : ∀ᶠ y : ℝ in Filter.atTop,
      |∑ p ∈ dyadicPrimes y, (F p : ℝ) - (dyadicPrimes y).card * harmonicF y| ≤
          K * (dyadicPrimes y).card * Real.log y / Real.log (Real.log y) ^ 6 ∧
        |∑ p ∈ dyadicPrimes y, (F p : ℝ) ^ 2 -
            (dyadicPrimes y).card * (harmonicFSq y + harmonicFPair y)| ≤
          K * (dyadicPrimes y).card * Real.log y ^ 2 / Real.log (Real.log y) ^ 6) :
    ∃ K' : ℝ, ∀ᶠ t : ℝ in Filter.atTop,
      |primeF t - (primesIoc 1 t).card * harmonicF t| ≤
          K' * t / Real.log (Real.log t) ^ 6 ∧
        |primeFSq t - (primesIoc 1 t).card * (harmonicFSq t + harmonicFPair t)| ≤
          K' * t * Real.log t / Real.log (Real.log t) ^ 6 := by
  obtain ⟨E, hE0, hE⟩ := mertens_first
  obtain ⟨K₀, hK₀, hπ⟩ := card_primesIoc_le
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have h3 : 1 ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact (exp_one_lt_d9.trans (by norm_num)).le
  have hK : ∀ y : ℝ, 1 ≤ y → ∀ n : ℕ, ∀ N : ℕ,
      K * N * log y ^ n / log (log y) ^ 6 ≤ max K 0 * N * log y ^ n / log (log y) ^ 6 :=
    fun y hy n N => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (pow_nonneg (log_nonneg hy) _)) (by positivity)
  obtain ⟨K₁, hK₁⟩ := cumulative_of_dyadic (fun p => (F p : ℝ)) harmonicF 0
    (K := max K 0) (M := (1 + E) / log 2) (c := 1 / log 2) (le_max_right _ _)
    (by positivity) (by positivity) hK₀ hπ
    (fun p hp => by
      rw [abs_of_nonneg (by positivity), zero_add, pow_one, one_div, ← div_eq_inv_mul]
      exact F_le_log_div_log_two hp.ne_zero)
    (by simp [harmonicF, primesIoc, Finset.Ioc_eq_empty_of_le le_rfl])
    (fun y t hy hyt _ => by
      obtain ⟨h0, h1⟩ := harmonicF_sub hE hy hyt
      have hb : 0 ≤ log (t / y) := log_nonneg ((one_le_div (by linarith)).mpr hyt)
      rw [abs_of_nonneg h0, pow_zero, mul_one, div_mul_eq_mul_div]
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hE0 hb]) hl2.le))
    (by
      filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
      exact hy.1.trans (by simpa using hK y hy1 1 (dyadicPrimes y).card))
  obtain ⟨K₂, hK₂⟩ := cumulative_of_dyadic (fun p => (F p : ℝ) ^ 2)
    (fun x => harmonicFSq x + harmonicFPair x) 1
    (K := max K 0) (M := 3 * (1 + E) ^ 2 / log 2 ^ 2) (c := 1 / log 2 ^ 2) (le_max_right _ _)
    (by positivity) (by positivity) hK₀ hπ
    (fun p hp => by
      rw [abs_of_nonneg (by positivity), one_div, ← div_eq_inv_mul, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (F_le_log_div_log_two hp.ne_zero) _)
    (by simp [harmonicFSq, harmonicFPair, primesIoc, Finset.Ioc_eq_empty_of_le le_rfl])
    (fun y t hy hyt ht => by
      obtain ⟨c0, c1⟩ := harmonicFSq_sub hE hy hyt
      obtain ⟨d0, d1⟩ := harmonicFPair_sub hE hE0 hy hyt
      have ha : 1 ≤ log t := h3.trans (log_le_log (by norm_num) ht)
      have hb : 0 ≤ log (t / y) := log_nonneg ((one_le_div (by linarith)).mpr hyt)
      have hsplit : harmonicFSq t + harmonicFPair t - (harmonicFSq y + harmonicFPair y) =
          (harmonicFSq t - harmonicFSq y) + (harmonicFPair t - harmonicFPair y) := by ring
      rw [hsplit, abs_of_nonneg (by linarith), pow_one]
      calc _ ≤ log t * (log (t / y) + E) / log 2 ^ 2 +
            2 * (log t + E) * (log (t / y) + E) / log 2 ^ 2 := add_le_add c1 d1
        _ = (log t * (log (t / y) + E) + 2 * (log t + E) * (log (t / y) + E)) /
            log 2 ^ 2 := by ring
        _ ≤ 3 * (1 + E) ^ 2 * log t * (log (t / y) + 1) / log 2 ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg (mul_nonneg hE0 hb) (sub_nonneg.mpr ha),
            mul_nonneg (mul_nonneg hE0 hE0) (sub_nonneg.mpr ha), mul_nonneg hE0 hb,
            mul_nonneg (mul_nonneg (mul_nonneg hE0 hE0) hb) (by linarith : (0 : ℝ) ≤ log t),
            mul_nonneg hE0 (by linarith : (0 : ℝ) ≤ log t)]
        _ = _ := by ring)
    (by
      filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
      exact hy.2.trans (hK y hy1 2 (dyadicPrimes y).card))
  refine ⟨max K₁ K₂, ?_⟩
  filter_upwards [hK₁, hK₂, eventually_ge_atTop 1] with t h₁ h₂ ht
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · rw [pow_zero, mul_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)) (by positivity)
  · rw [pow_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by linarith)) (log_nonneg ht)) (by positivity)
end Erdos408
end

section
namespace Erdos408
open Finset
private lemma mem_primesIoc_one' {x: ℝ} {p: ℕ} :
    p ∈ primesIoc 1 x ↔ p.Prime ∧ p ≤ ⌊x⌋₊ :=
  mem_primesIoc_one.trans (and_congr_right fun hp => (Nat.le_floor_iff' hp.ne_zero).symm)
private lemma sum_F_Icc (N: ℕ): ∑ n ∈ Icc 1 N, F n = F N.factorial := by
  induction N with
  | zero => simp [F_one]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      F_mul N.succ_ne_zero N.factorial_ne_zero, add_comm]
private lemma F_factorial (x: ℝ) :
    F ⌊x⌋₊.factorial = ∑ q ∈ primesIoc 1 x, ⌊x⌋₊.factorial.factorization q * F q := by
  rw [F_eq_sum_factorization (Nat.factorial_ne_zero _)]
  refine sum_subset (fun q hq => ?_) (fun q _ hq => ?_)
  · have hp := Nat.prime_of_mem_primeFactors hq
    exact mem_primesIoc_one'.2 ⟨hp, hp.dvd_factorial.1 (Nat.dvd_of_mem_primeFactors hq)⟩
  · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]), zero_mul]
private lemma div_le_factorization_factorial {p: ℕ} (hp: p.Prime) (N: ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (by omega : Nat.log p N < Nat.log p N + 2)]
  simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp)
private lemma factorization_factorial_le {x: ℝ} (hx: 0 ≤ x) {p: ℕ} (hp: p.Prime) :
    (⌊x⌋₊.factorial.factorization p : ℝ) ≤ x / p + x / (p * (p - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  have h : ((⌊x⌋₊ / (p - 1) : ℕ) : ℝ) ≤ x / (p - 1) := by
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    exact div_le_div_of_nonneg_right (Nat.floor_le hx) (by linarith)
  calc _ ≤ x / (p - 1) := (Nat.cast_le.2 (Nat.factorization_factorial_le_div_pred hp _)).trans h
    _ = _ := by field_simp; ring
private lemma abs_floor_div_sub_le {x: ℝ} (hx: 0 ≤ x) (d: ℕ) :
    |((⌊x⌋₊ / d : ℕ) : ℝ) - x / d| ≤ 1 := by
  rw [← Nat.floor_div_natCast]
  have h0 : 0 ≤ x / d := div_nonneg hx d.cast_nonneg
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le h0, Nat.lt_floor_add_one (x / d)]
private lemma sum_log_div_mul_pred_le_aux {N: ℕ} (hN: 1 ≤ N) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 - (Real.log N + 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlog : Real.log (N + 1) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (x := (N + 1) / N) (by positivity)
      have h' : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    have hmul : ((N : ℝ) + 1) * (Real.log (N + 1) - Real.log N) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ N + 1)
      have h' : ((N : ℝ) + 1) * (1 / N) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have key : (Real.log N + 2) / N - (Real.log (N + 1) + 2) / (N + 1) -
        Real.log (N + 1) / ((N + 1) * N) =
        (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) := by
      field_simp; ring
    have : 0 ≤ (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) :=
      div_nonneg (by linarith) (by positivity)
    push_cast
    rw [add_sub_cancel_right]
    linarith
private lemma sum_log_div_mul_pred_le (N: ℕ) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have := div_nonneg (by linarith [Real.log_nonneg h1] : 0 ≤ Real.log N + 2)
    (by linarith : (0 : ℝ) ≤ N)
  linarith [sum_log_div_mul_pred_le_aux hN]
private lemma sum_F_div_mul_pred_le (x: ℝ) :
    ∑ q ∈ primesIoc 1 x, (F q : ℝ) / (q * (q - 1)) ≤ 2 / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc _ ≤ ∑ q ∈ primesIoc 1 x, Real.log q / (q * (q - 1)) / Real.log 2 := by
        refine sum_le_sum fun q hq => ?_
        have hp := (mem_primesIoc_one'.1 hq).1
        have : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right (F_le_log_div_log_two hp.ne_zero) (by nlinarith)
    _ = (∑ q ∈ primesIoc 1 x, Real.log q / (q * (q - 1))) / Real.log 2 := by rw [sum_div]
    _ ≤ (∑ n ∈ Icc 2 ⌊x⌋₊, Real.log n / (n * (n - 1))) / Real.log 2 := by
        refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ ?_) h2.le
        · intro q hq
          have := mem_primesIoc_one'.1 hq
          exact mem_Icc.2 ⟨this.1.two_le, this.2⟩
        · intro n hn _
          have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
          exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right (sum_log_div_mul_pred_le _) h2.le
private lemma sum_F_primesIoc_le {x: ℝ} (hx: 0 ≤ x) :
    ∑ q ∈ primesIoc 1 x, (F q : ℝ) ≤ Real.log 4 * x / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc _ ≤ ∑ q ∈ primesIoc 1 x, Real.log q / Real.log 2 :=
        sum_le_sum fun q hq => F_le_log_div_log_two (mem_primesIoc_one'.1 hq).1.ne_zero
    _ = (∑ q ∈ primesIoc 1 x, Real.log q) / Real.log 2 := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_log_primesIoc_le hx) h2.le
private lemma sum_F_error_le {x: ℝ} (hx: 0 ≤ x) :
    ∑ q ∈ primesIoc 1 x, (F q : ℝ) * (x / (q * (q - 1)) + 1) ≤
      (2 + Real.log 4) / Real.log 2 * x := by
  calc _ = x * ∑ q ∈ primesIoc 1 x, (F q : ℝ) / (q * (q - 1)) +
        ∑ q ∈ primesIoc 1 x, (F q : ℝ) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ x * (2 / Real.log 2) + Real.log 4 * x / Real.log 2 := add_le_add (mul_le_mul_of_nonneg_left (sum_F_div_mul_pred_le x) hx)
          (sum_F_primesIoc_le hx)
    _ = _ := by ring
theorem integer_first_moment: ∃ K: ℝ, ∀ x: ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (F n : ℝ) - x * harmonicF x| ≤ K * x := by
  refine ⟨(2 + Real.log 4) / Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h : ∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) - x * harmonicF x =
      ∑ q ∈ primesIoc 1 x, (F q : ℝ) * (⌊x⌋₊.factorial.factorization q - x / q) := by
    rw [← Nat.cast_sum, sum_F_Icc, F_factorial, harmonicF, mul_sum, Nat.cast_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by push_cast; ring
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq => ?_).trans (sum_F_error_le hx0))
  have hp := (mem_primesIoc_one'.1 hq).1
  rw [abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 := factorization_factorial_le hx0 hp
  have h2 : ((⌊x⌋₊ / q : ℕ) : ℝ) ≤ ⌊x⌋₊.factorial.factorization q := by
    exact_mod_cast div_le_factorization_factorial hp _
  have h3 := abs_floor_div_sub_le hx0 q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
  have h4 : 0 ≤ x / (q * (q - 1)) := div_nonneg hx0 (by nlinarith)
  rw [abs_le] at h3 ⊢
  constructor <;> linarith
private noncomputable def distinctF (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors, F q
private lemma distinctF_le_F {n: ℕ} (hn: n ≠ 0): distinctF n ≤ F n := by
  rw [distinctF, F_eq_sum_factorization hn]
  refine sum_le_sum fun q hq => Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ?_)
  exact Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
private lemma primeFactors_eq_filter {x: ℝ} {n: ℕ} (hn: n ∈ Icc 1 ⌊x⌋₊) :
    n.primeFactors = {q ∈ primesIoc 1 x | q ∣ n} := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hn
  ext q
  simp only [Nat.mem_primeFactors, mem_filter, mem_primesIoc_one']
  constructor
  · rintro ⟨hp, hq, -⟩
    exact ⟨⟨hp, (Nat.le_of_dvd h1 hq).trans h2⟩, hq⟩
  · rintro ⟨⟨hp, -⟩, hq⟩
    exact ⟨hp, hq, by omega⟩
private lemma card_filter_dvd_Icc (N d: ℕ): #{n ∈ Icc 1 N | d ∣ n} = N / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div N d]
  rfl
private lemma sum_distinctF (x: ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, distinctF n = ∑ q ∈ primesIoc 1 x, F q * (⌊x⌋₊ / q) := by
  rw [sum_congr rfl fun n hn => by rw [distinctF, primeFactors_eq_filter hn, sum_filter],
    sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, card_filter_dvd_Icc, smul_eq_mul, mul_comm]
private lemma sum_distinctF_sq (x: ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, distinctF n ^ 2 =
      ∑ q ∈ primesIoc 1 x, ∑ r ∈ primesIoc 1 x, F q * F r * (⌊x⌋₊ / Nat.lcm q r) := by
  have h : ∀ n ∈ Icc 1 ⌊x⌋₊, distinctF n ^ 2 = ∑ q ∈ primesIoc 1 x,
      ∑ r ∈ primesIoc 1 x, if Nat.lcm q r ∣ n then F q * F r else 0 := by
    intro n hn
    rw [distinctF, primeFactors_eq_filter hn, sq, sum_mul_sum, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [sum_filter]
      exact sum_congr rfl fun r _ => by simp [Nat.lcm_dvd_iff, hq]
    · simp [Nat.lcm_dvd_iff, hq]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter, sum_const, card_filter_dvd_Icc, smul_eq_mul, mul_comm]
private lemma sum_distinctF_sq_eq (x: ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ^ 2 = ∑ q ∈ primesIoc 1 x,
      ((F q : ℝ) ^ 2 * (⌊x⌋₊ / q : ℕ) +
        ∑ r ∈ primesIoc 1 (x / q) with r ≠ q, (F q : ℝ) * F r * (⌊x⌋₊ / (q * r) : ℕ)) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_distinctF_sq x)
  push_cast at h
  rw [h]
  refine sum_congr rfl fun q hq => ?_
  have hp := (mem_primesIoc_one'.1 hq).1
  rw [← add_sum_erase _ _ hq, Nat.lcm_self, ← filter_ne', sq]
  congr 1
  rw [sum_congr rfl fun r hr => by
    rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes hp (mem_primesIoc_one'.1
      (mem_filter.1 hr).1).1).2 (mem_filter.1 hr).2.symm)]]
  refine (sum_subset (fun r hr => ?_) fun r hr hr' => ?_).symm
  · obtain ⟨hr, hrq⟩ := mem_filter.1 hr
    obtain ⟨hr, hrx⟩ := mem_primesIoc_one'.1 hr
    rw [Nat.floor_div_natCast] at hrx
    exact mem_filter.2 ⟨mem_primesIoc_one'.2 ⟨hr, hrx.trans (Nat.div_le_self _ _)⟩, hrq⟩
  · obtain ⟨hr, hrq⟩ := mem_filter.1 hr
    have hrx : ⌊x⌋₊ / q < r := by
      by_contra hle
      refine hr' (mem_filter.2 ⟨mem_primesIoc_one'.2 ⟨(mem_primesIoc_one'.1 hr).1, ?_⟩, hrq⟩)
      rw [Nat.floor_div_natCast]
      omega
    rw [← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hrx, Nat.cast_zero, mul_zero]
theorem integer_second_moment: ∃ K: ℝ, ∀ x: ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - x * (harmonicFSq x + harmonicFPair x)| ≤
      K * x * Real.log x := by
  obtain ⟨E, hE0, hE⟩ := mertens_first
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K₁ := (2 + Real.log 4) / Real.log 2 with hK₁
  refine ⟨(2 * K₁ + 2 * Real.log 4 / Real.log 2 + Real.log 4 * E / Real.log 2 ^ 2) /
    Real.log 2, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  set L := Real.log x / Real.log 2 with hL
  have hL1 : 1 ≤ L := (one_le_div h2).2 hlogx
  have hFL : ∀ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ≤ L := by
    intro n hn
    obtain ⟨hn1, hnx⟩ := mem_Icc.1 hn
    refine (F_le_log_div_log_two (by omega)).trans (div_le_div_of_nonneg_right ?_ h2.le)
    exact Real.log_le_log (by exact_mod_cast hn1) ((Nat.cast_le.2 hnx).trans (Nat.floor_le hx0))
  have hdiff : ∑ n ∈ Icc 1 ⌊x⌋₊, ((F n : ℝ) - distinctF n) ≤ K₁ * x := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_F_Icc, F_factorial, sum_distinctF,
      Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine (sum_le_sum fun q hq => ?_).trans (sum_F_error_le hx0)
    have hp := (mem_primesIoc_one'.1 hq).1
    have h1 := factorization_factorial_le hx0 hp
    have h3 := (abs_le.1 (abs_floor_div_sub_le hx0 q)).1
    push_cast
    rw [mul_comm _ (F q : ℝ), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hsq : |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - ∑ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ^ 2| ≤
      2 * L * (K₁ * x) := by
    have hle : ∀ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ≤ F n := fun n hn =>
      Nat.cast_le.2 (distinctF_le_F (by have := (mem_Icc.1 hn).1; omega))
    have h0 : 0 ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ((F n : ℝ) ^ 2 - (distinctF n : ℝ) ^ 2) := by
      refine sum_nonneg fun n hn => ?_
      have := hle n hn
      have : (0 : ℝ) ≤ distinctF n := Nat.cast_nonneg _
      nlinarith
    rw [← sum_sub_distrib, abs_of_nonneg h0]
    refine (sum_le_sum fun n hn => ?_).trans
      ((mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left hdiff (by linarith)))
    have := hle n hn
    have := hFL n hn
    have : (0 : ℝ) ≤ distinctF n := Nat.cast_nonneg _
    nlinarith
  have hdiag : ∑ q ∈ primesIoc 1 x, (F q : ℝ) ^ 2 ≤ L * (Real.log 4 * x / Real.log 2) := by
    refine (sum_le_sum fun q hq => ?_).trans ((mul_sum ..).symm.le.trans
      (mul_le_mul_of_nonneg_left (sum_F_primesIoc_le hx0) (by linarith)))
    have hq' := mem_primesIoc_one'.1 hq
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hFL q (mem_Icc.2 ⟨hq'.1.one_lt.le, hq'.2⟩))
      (Nat.cast_nonneg _)
  have hcross : ∑ q ∈ primesIoc 1 x, ∑ r ∈ primesIoc 1 (x / q), (F q : ℝ) * F r ≤
      Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E) := by
    have hM := (abs_le.1 (hE 1 x le_rfl (by linarith))).2
    rw [div_one] at hM
    calc _ ≤ ∑ q ∈ primesIoc 1 x, Real.log 4 * x / Real.log 2 ^ 2 * (Real.log q / q) := by
          refine sum_le_sum fun q hq => ?_
          have hp := (mem_primesIoc_one'.1 hq).1
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
          rw [← mul_sum]
          calc _ ≤ Real.log q / Real.log 2 * (Real.log 4 * (x / q) / Real.log 2) :=
                mul_le_mul (F_le_log_div_log_two hp.ne_zero)
                  (sum_F_primesIoc_le (div_nonneg hx0 hq0.le))
                  (sum_nonneg fun _ _ => Nat.cast_nonneg _)
                  (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) h2.le)
            _ = _ := by ring
      _ = Real.log 4 * x / Real.log 2 ^ 2 * ∑ q ∈ primesIoc 1 x, Real.log q / q := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfloor : |∑ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ^ 2 -
      x * (harmonicFSq x + harmonicFPair x)| ≤ ∑ q ∈ primesIoc 1 x, (F q : ℝ) ^ 2 +
        ∑ q ∈ primesIoc 1 x, ∑ r ∈ primesIoc 1 (x / q), (F q : ℝ) * F r := by
    rw [sum_distinctF_sq_eq, harmonicFSq, harmonicFPair, ← sum_add_distrib, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    have e : (F q : ℝ) ^ 2 * (⌊x⌋₊ / q : ℕ) +
        ∑ r ∈ primesIoc 1 (x / q) with r ≠ q, (F q : ℝ) * F r * (⌊x⌋₊ / (q * r) : ℕ) -
        x * ((F q : ℝ) ^ 2 / q + ∑ r ∈ primesIoc 1 (x / q) with r ≠ q,
          (F q : ℝ) * F r / (q * r)) =
        (F q : ℝ) ^ 2 * ((⌊x⌋₊ / q : ℕ) - x / q) +
        ∑ r ∈ primesIoc 1 (x / q) with r ≠ q,
          (F q : ℝ) * F r * ((⌊x⌋₊ / (q * r) : ℕ) - x / (q * r : ℕ)) := by
      rw [mul_add, mul_sum, add_sub_add_comm, ← sum_sub_distrib]
      congr 1
      · ring
      · exact sum_congr rfl fun r _ => by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_floor_div_sub_le hx0 q)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_floor_div_sub_le hx0 (q * r))
  calc _ ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, (F n : ℝ) ^ 2 - ∑ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ^ 2| +
        |∑ n ∈ Icc 1 ⌊x⌋₊, (distinctF n : ℝ) ^ 2 - x * (harmonicFSq x + harmonicFPair x)| :=
        abs_sub_le _ _ _
    _ ≤ 2 * L * (K₁ * x) + (L * (Real.log 4 * x / Real.log 2) +
        Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E)) := add_le_add hsq (hfloor.trans (add_le_add hdiag hcross))
    _ ≤ _ := by
        have e : (2 * K₁ + 2 * Real.log 4 / Real.log 2 + Real.log 4 * E / Real.log 2 ^ 2) /
            Real.log 2 * x * Real.log x - (2 * L * (K₁ * x) + (L * (Real.log 4 * x /
              Real.log 2) + Real.log 4 * x / Real.log 2 ^ 2 * (Real.log x + E))) =
            Real.log 4 * E * x / Real.log 2 ^ 2 * (L - 1) := by
          rw [hL]
          field_simp
          ring
        have : 0 ≤ Real.log 4 * E * x / Real.log 2 ^ 2 * (L - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
end Erdos408
end

section
namespace Erdos408
noncomputable def margin (x : ℝ) : ℝ :=
  1 / Real.log (Real.log x) ^ 6
noncomputable def meshCount (x : ℝ) : ℕ :=
  ⌈Real.log (Real.log x) ^ 20⌉₊
noncomputable def mesh (x : ℝ) : ℝ :=
  1 / meshCount x
noncomputable def cell (x : ℝ) (j : ℕ) : Finset ℕ :=
  primesIoc (x ^ (margin x + j * mesh x)) (x ^ (margin x + (j + 1) * mesh x))
noncomputable def cellCount₁ (x : ℝ) : ℕ :=
  ⌊(1 - 2 * margin x) / mesh x⌋₊
noncomputable def cellCount₂ (x : ℝ) : ℕ :=
  ⌊(1 - 3 * margin x) / mesh x⌋₊
noncomputable def region₁ (x : ℝ) : Finset ℕ :=
  (Finset.range (cellCount₁ x)).biUnion (cell x)
noncomputable def cellPairs₂ (x : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (cellCount₂ x) ×ˢ Finset.range (cellCount₂ x)).filter
    fun j => j.1 + j.2 + 2 ≤ cellCount₂ x
noncomputable def region₂ (x : ℝ) : Finset (ℕ × ℕ) :=
  (cellPairs₂ x).biUnion fun j => (cell x j.1 ×ˢ cell x j.2).filter fun q => q.1 ≠ q.2
open Filter Real Finset
theorem mem_cell {x: ℝ} (_hx: 0 ≤ x) {j q: ℕ} :
    q ∈ cell x j ↔ q.Prime ∧ x ^ (margin x + j * mesh x) < q ∧
      (q : ℝ) ≤ x ^ (margin x + (j + 1) * mesh x) :=
  mem_primesIoc
theorem mem_cell_iff_log {x: ℝ} (hx: 1 < x) {j q: ℕ} :
    q ∈ cell x j ↔ q.Prime ∧ margin x + j * mesh x < Real.log q / Real.log x ∧
      Real.log q / Real.log x ≤ margin x + (j + 1) * mesh x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [mem_cell (by linarith)]
  refine and_congr_right fun hq => ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  rw [rpow_lt_iff_lt_log (by linarith) hq0, le_rpow_iff_log_le hq0 (by linarith),
    lt_div_iff₀ hL, div_le_iff₀ hL]
theorem eq_of_mem_cell {x: ℝ} (hx: 1 ≤ x) {i j q: ℕ} (hi: q ∈ cell x i)
    (hj : q ∈ cell x j) : i = j := by
  rw [mem_cell (by linarith)] at hi hj
  have hm : 0 ≤ mesh x := by unfold mesh; positivity
  have key : ∀ {k l : ℕ}, k < l →
      x ^ (margin x + (k + 1) * mesh x) ≤ x ^ (margin x + l * mesh x) := fun {k l} h =>
    rpow_le_rpow_of_exponent_le hx
      (by linarith [mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ l by exact_mod_cast h) hm])
  rcases lt_trichotomy i j with h | h | h
  · linarith [key h]
  · exact h
  · linarith [key h]
theorem disjoint_cell {x: ℝ} (hx: 1 ≤ x) {i j: ℕ} (hij: i ≠ j) :
    Disjoint (cell x i) (cell x j) :=
  disjoint_left.2 fun _ hi hj => hij (eq_of_mem_cell hx hi hj)
theorem exists_mem_cell {x: ℝ} (hx: 1 < x) (hm: 0 < mesh x) {q: ℕ} (hq: q.Prime)
    (hxq : x ^ margin x < q) : ∃ j : ℕ, q ∈ cell x j := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have ht : margin x < Real.log q / Real.log x := by
    rwa [rpow_lt_iff_lt_log (by linarith) hq0, ← lt_div_iff₀ hL] at hxq
  set u := (Real.log q / Real.log x - margin x) / mesh x
  have hu : 0 < u := div_pos (by linarith) hm
  have hum : u * mesh x = Real.log q / Real.log x - margin x := div_mul_cancel₀ _ hm.ne'
  have hc : 1 ≤ ⌈u⌉₊ := Nat.ceil_pos.2 hu
  have hcast : ((⌈u⌉₊ - 1 : ℕ) : ℝ) = ⌈u⌉₊ - 1 := by rw [Nat.cast_sub hc, Nat.cast_one]
  refine ⟨⌈u⌉₊ - 1, (mem_cell_iff_log hx).2 ⟨hq, ?_, ?_⟩⟩
  · have h := mul_lt_mul_of_pos_right (show (⌈u⌉₊ : ℝ) - 1 < u by
      linarith [Nat.ceil_lt_add_one hu.le]) hm
    rw [hcast]
    linarith
  · have h := mul_le_mul_of_nonneg_right (Nat.le_ceil u) hm.le
    rw [hcast, sub_add_cancel]
    linarith
theorem exists_abs_sum_cell_sub_mesh_le: ∃ E: ℝ, 0 ≤ E ∧ ∀ x: ℝ, 1 < x → ∀ j: ℕ,
    |∑ q ∈ cell x j, Real.log q / Real.log x / q - mesh x| ≤ E / Real.log x := by
  obtain ⟨E, hE, hmert⟩ := mertens_first
  refine ⟨E, hE, fun x hx j => ?_⟩
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have ha : 0 ≤ margin x := by unfold margin; positivity
  have hm : 0 ≤ mesh x := by unfold mesh; positivity
  have h := hmert (x ^ (margin x + j * mesh x)) (x ^ (margin x + (j + 1) * mesh x))
    (one_le_rpow hx.le (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hm)))
    (rpow_le_rpow_of_exponent_le hx.le (by nlinarith))
  rw [← rpow_sub hx0, log_rpow hx0,
    show margin x + (j + 1) * mesh x - (margin x + j * mesh x) = mesh x by ring] at h
  have hsum : ∑ q ∈ cell x j, Real.log q / Real.log x / q - mesh x =
      (∑ p ∈ cell x j, Real.log p / p - mesh x * Real.log x) / Real.log x := by
    rw [sub_div, sum_div, mul_div_cancel_right₀ _ hL.ne']
    exact congrArg (· - _) (sum_congr rfl fun q _ => div_right_comm _ _ _)
  rw [hsum, abs_div, abs_of_pos hL]
  exact div_le_div_of_nonneg_right h hL.le
private lemma biUnion_range_Ioc {f: ℕ → ℕ} (hf: Monotone f) (n: ℕ) :
    (range n).biUnion (fun j => Ioc (f j) (f (j + 1))) = Ioc (f 0) (f n) := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le le_rfl]
  | succ n ih =>
    rw [range_add_one, biUnion_insert, ih, union_comm,
      Ioc_union_Ioc_eq_Ioc (hf (Nat.zero_le n)) (hf n.le_succ)]
theorem region₁_eq_primesIoc {x: ℝ} (hx: 1 ≤ x) :
    region₁ x = primesIoc (x ^ margin x) (x ^ (margin x + cellCount₁ x * mesh x)) := by
  have hm : 0 ≤ mesh x := by unfold mesh; positivity
  let f : ℕ → ℕ := fun j => ⌊x ^ (margin x + j * mesh x)⌋₊
  have hf : Monotone f := monotone_nat_of_le_succ fun j =>
    Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx (by push_cast; nlinarith))
  have hcell : cell x = fun j => (Ioc (f j) (f (j + 1))).filter Nat.Prime := by
    ext j : 1
    simp only [cell, primesIoc, f, Nat.cast_succ]
  rw [region₁, hcell, ← filter_biUnion, biUnion_range_Ioc hf]
  simp [primesIoc, f]
private lemma sum_range_cast (n: ℕ): ∑ j ∈ range n, (j: ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le le_rfl]
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
private lemma sum_range_affine (a m c: ℝ) (n: ℕ) :
    ∑ j ∈ range n, ((a + j * m) * m - c) =
      a * (n * m) + ((n * m) ^ 2 - n * m * m) / 2 - n * c := by
  induction n with
  | zero => simp [Finset.Ioc_eq_empty_of_le le_rfl]
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
private lemma card_cellPairs₂ (x: ℝ) :
    ((cellPairs₂ x).card : ℝ) = cellCount₂ x * (cellCount₂ x - 1) / 2 := by
  have h : (cellPairs₂ x).card = ∑ j ∈ range (cellCount₂ x), (cellCount₂ x - 1 - j) := by
    rw [cellPairs₂, card_filter, sum_product]
    refine sum_congr rfl fun j hj => ?_
    rw [← card_filter, ← card_range (cellCount₂ x - 1 - j)]
    congr 1
    ext k
    simp only [mem_filter, mem_range] at hj ⊢
    omega
  have hr := sum_range_reflect (fun j => j) (cellCount₂ x)
  rw [h, hr, Nat.cast_sum, sum_range_cast]
private lemma tendsto_loglog: Tendsto (fun x: ℝ => Real.log (Real.log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop
theorem mesh_le_margin_pow: ∀ᶠ x: ℝ in Filter.atTop,
    mesh x ≤ 1 / Real.log (Real.log x) ^ 20 ∧ 1 / (2 * Real.log (Real.log x) ^ 20) ≤ mesh x := by
  filter_upwards [tendsto_loglog.eventually_ge_atTop 1] with x hT
  have hT20 : 1 ≤ Real.log (Real.log x) ^ 20 := one_le_pow₀ hT
  have hN : Real.log (Real.log x) ^ 20 ≤ meshCount x := Nat.le_ceil _
  have hN' : (meshCount x : ℝ) < Real.log (Real.log x) ^ 20 + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨one_div_le_one_div_of_le (by linarith) hN,
    one_div_le_one_div_of_le (by linarith) (by linarith)⟩
private lemma eventually_mul_loglog_pow_le_log (C: ℝ) (n: ℕ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log (Real.log x) ^ n ≤ Real.log x := by
  filter_upwards [tendsto_loglog.eventually ((tendsto_exp_div_pow_atTop n).eventually_ge_atTop C),
    tendsto_loglog.eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0]
    with x hC hT hL
  rwa [le_div_iff₀ (pow_pos hT n), exp_log hL] at hC
private lemma eventually_grid (E: ℝ): ∀ᶠ x: ℝ in atTop, 1 < x ∧ 0 < mesh x ∧
    margin x ≤ 1 / 10 ∧ mesh x ≤ 1 / 10 ∧ E ≤ mesh x ^ 2 * Real.log x ∧
      2 ≤ mesh x ^ 2 * x ^ margin x := by
  filter_upwards [eventually_gt_atTop 1, mesh_le_margin_pow, tendsto_loglog.eventually_ge_atTop 10,
    eventually_mul_loglog_pow_le_log (8 * (|E| + 1)) 46] with x hx ⟨hm₁, hm₂⟩ hT hC
  set T := Real.log (Real.log x)
  have hL : 0 < Real.log x := Real.log_pos hx
  have hT0 : 0 < T := by linarith
  have hT20 : T ≤ T ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hT6 : T ≤ T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hT46 : T ^ 40 ≤ T ^ 46 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm0 : 0 < mesh x := lt_of_lt_of_le (by positivity) hm₂
  have hE : 0 ≤ |E| := abs_nonneg E
  have hmsq : 1 / (4 * T ^ 40) ≤ mesh x ^ 2 := by
    calc 1 / (4 * T ^ 40) = (1 / (2 * T ^ 20)) ^ 2 := by ring
      _ ≤ mesh x ^ 2 := pow_le_pow_left₀ (by positivity) hm₂ 2
  have hxa : Real.log x / T ^ 6 ≤ x ^ margin x := by
    rw [rpow_def_of_pos (by linarith)]
    have h := add_one_le_exp (Real.log x * margin x)
    have h' : Real.log x * margin x = Real.log x / T ^ 6 := by rw [margin, mul_one_div]
    linarith
  refine ⟨hx, hm0, ?_, ?_, ?_, ?_⟩
  · rw [margin, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · calc mesh x ≤ 1 / T ^ 20 := hm₁
      _ ≤ 1 / 10 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have h := mul_le_mul_of_nonneg_left hT46 (by linarith : 0 ≤ 8 * (|E| + 1))
    calc E ≤ 2 * (|E| + 1) := by linarith [le_abs_self E]
      _ ≤ Real.log x / (4 * T ^ 40) := by rw [le_div_iff₀ (by positivity)]; linarith
      _ = 1 / (4 * T ^ 40) * Real.log x := by ring
      _ ≤ mesh x ^ 2 * Real.log x := mul_le_mul_of_nonneg_right hmsq hL.le
  · have h := mul_nonneg hE (pow_pos hT0 46).le
    calc (2 : ℝ) ≤ Real.log x / (4 * T ^ 46) := by rw [le_div_iff₀ (by positivity)]; linarith
      _ = 1 / (4 * T ^ 40) * (Real.log x / T ^ 6) := by field_simp
      _ ≤ mesh x ^ 2 * x ^ margin x :=
        mul_le_mul hmsq hxa (by positivity) (by positivity)
theorem exists_region₁_eq: ∀ᶠ x: ℝ in Filter.atTop, ∃ U: ℝ,
    1 - margin x - mesh x < U ∧ U ≤ 1 - margin x ∧
      region₁ x = primesIoc (x ^ margin x) (x ^ U) := by
  filter_upwards [eventually_grid 0] with x ⟨hx, hm, ha, _, _, _⟩
  have hJ : (cellCount₁ x : ℝ) ≤ (1 - 2 * margin x) / mesh x :=
    Nat.floor_le (div_nonneg (by linarith) hm.le)
  have hJ' : (1 - 2 * margin x) / mesh x < cellCount₁ x + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hm] at hJ
  rw [div_lt_iff₀ hm, add_mul, one_mul] at hJ'
  exact ⟨margin x + cellCount₁ x * mesh x, by linarith, by linarith, region₁_eq_primesIoc hx.le⟩
theorem mem_region₂: ∀ᶠ x: ℝ in Filter.atTop, ∀ Q ∈ region₂ x,
    Q.1 ∈ region₁ x ∧ Q.2 ∈ region₁ x ∧ Q.1 ≠ Q.2 ∧
      x ^ margin x < Q.1 ∧ x ^ margin x < Q.2 ∧
        ((Q.1 * Q.2 : ℕ) : ℝ) ≤ x ^ (1 - margin x) := by
  filter_upwards [eventually_grid 0] with x ⟨hx, hm, ha, _, _, _⟩
  rintro ⟨q, r⟩ hQ
  simp only [region₂, cellPairs₂, mem_biUnion, mem_filter, mem_product, mem_range] at hQ
  obtain ⟨⟨j₁, j₂⟩, ⟨-, hj⟩, ⟨hq, hr⟩, hqr⟩ := hQ
  have ha0 : 0 ≤ margin x := by unfold margin; positivity
  have hJ : cellCount₂ x ≤ cellCount₁ x :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hm.le)
  have hJm : (cellCount₂ x : ℝ) * mesh x ≤ 1 - 3 * margin x :=
    (le_div_iff₀ hm).1 (Nat.floor_le (div_nonneg (by linarith) hm.le))
  have hj' : (j₁ : ℝ) + j₂ + 2 ≤ cellCount₂ x := by exact_mod_cast hj
  have hq' := (mem_cell (by linarith)).1 hq
  have hr' := (mem_cell (by linarith)).1 hr
  have hbot : ∀ j : ℕ, x ^ margin x ≤ x ^ (margin x + j * mesh x) := fun j =>
    rpow_le_rpow_of_exponent_le hx.le (le_add_of_nonneg_right (by positivity))
  refine ⟨mem_biUnion.2 ⟨j₁, mem_range.2 (by omega), hq⟩,
    mem_biUnion.2 ⟨j₂, mem_range.2 (by omega), hr⟩, hqr, (hbot j₁).trans_lt hq'.2.1,
    (hbot j₂).trans_lt hr'.2.1, ?_⟩
  push_cast
  calc (q : ℝ) * r ≤ x ^ (margin x + (j₁ + 1) * mesh x) * x ^ (margin x + (j₂ + 1) * mesh x) :=
        mul_le_mul hq'.2.2 hr'.2.2 (Nat.cast_nonneg _) (by positivity)
    _ = x ^ (2 * margin x + (j₁ + j₂ + 2) * mesh x) := by
        rw [← rpow_add (by linarith)]
        ring_nf
    _ ≤ x ^ (1 - margin x) := rpow_le_rpow_of_exponent_le hx.le
        (by nlinarith [mul_le_mul_of_nonneg_right hj' hm.le])
theorem mem_region₂_of_mul_le: ∀ᶠ x: ℝ in Filter.atTop, ∀ q r: ℕ, q.Prime → r.Prime →
    q ≠ r → x ^ margin x < q → x ^ margin x < r →
      ((q * r : ℕ) : ℝ) ≤ x ^ (1 - margin x - 3 * mesh x) → (q, r) ∈ region₂ x := by
  filter_upwards [eventually_grid 0] with x ⟨hx, hm, ha, _, _, _⟩
  intro q r hq hr hqr hxq hxr hmul
  have hL : 0 < Real.log x := Real.log_pos hx
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  obtain ⟨j₁, hj₁⟩ := exists_mem_cell hx hm hq hxq
  obtain ⟨j₂, hj₂⟩ := exists_mem_cell hx hm hr hxr
  have h₁ := ((mem_cell_iff_log hx).1 hj₁).2.1
  have h₂ := ((mem_cell_iff_log hx).1 hj₂).2.1
  have hsum : Real.log q / Real.log x + Real.log r / Real.log x ≤
      1 - margin x - 3 * mesh x := by
    push_cast at hmul
    rw [le_rpow_iff_log_le (by positivity) (by linarith), Real.log_mul hq0.ne' hr0.ne'] at hmul
    rw [← add_div, div_le_iff₀ hL]
    exact hmul
  have hj : j₁ + j₂ + 2 ≤ cellCount₂ x := by
    rw [cellCount₂, Nat.le_floor_iff (div_nonneg (by linarith) hm.le), le_div_iff₀ hm]
    push_cast
    nlinarith
  simp only [region₂, cellPairs₂, mem_biUnion, mem_filter, mem_product, mem_range]
  exact ⟨(j₁, j₂), ⟨⟨by omega, by omega⟩, hj⟩, ⟨hj₁, hj₂⟩, hqr⟩
theorem region₁_square_model: ∃ K: ℝ, ∀ᶠ x: ℝ in Filter.atTop,
    ((1 - margin x) ^ 2 - margin x ^ 2) / 2 - K * mesh x ≤
      ∑ q ∈ region₁ x, (Real.log q / Real.log x) ^ 2 / q := by
  obtain ⟨E, hE, hcell⟩ := exists_abs_sum_cell_sub_mesh_le
  refine ⟨3, ?_⟩
  filter_upwards [eventually_grid E] with x ⟨hx, hm, ha, hm', hEm, _⟩
  have hL : 0 < Real.log x := Real.log_pos hx
  have ha0 : 0 ≤ margin x := by unfold margin; positivity
  have hJ : (cellCount₁ x : ℝ) * mesh x ≤ 1 - 2 * margin x :=
    (le_div_iff₀ hm).1 (Nat.floor_le (div_nonneg (by linarith) hm.le))
  have hJ' : 1 - 2 * margin x < cellCount₁ x * mesh x + mesh x := by
    have h := Nat.lt_floor_add_one ((1 - 2 * margin x) / mesh x)
    rwa [div_lt_iff₀ hm, add_mul, one_mul] at h
  have hEL : E / Real.log x ≤ mesh x ^ 2 := by rwa [div_le_iff₀ hL]
  have hEL0 : 0 ≤ E / Real.log x := div_nonneg hE hL.le
  have hJE : cellCount₁ x * (E / Real.log x) ≤ mesh x := by
    have h := mul_le_mul_of_nonneg_left hEL (Nat.cast_nonneg (cellCount₁ x))
    nlinarith
  have hcellj : ∀ j ∈ range (cellCount₁ x), (margin x + j * mesh x) * mesh x - E / Real.log x ≤
      ∑ q ∈ cell x j, (Real.log q / Real.log x) ^ 2 / q := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ cellCount₁ x := by exact_mod_cast mem_range.1 hj
    have hamj0 : 0 ≤ margin x + j * mesh x := by positivity
    have hamj1 : margin x + j * mesh x ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hjJ hm.le]
    have hS := (abs_le.1 (hcell x hx j)).1
    calc (margin x + j * mesh x) * mesh x - E / Real.log x
        ≤ (margin x + j * mesh x) * ∑ q ∈ cell x j, Real.log q / Real.log x / q := by
          nlinarith [mul_le_mul_of_nonneg_left (show mesh x - E / Real.log x ≤
            ∑ q ∈ cell x j, Real.log q / Real.log x / q by linarith) hamj0]
      _ = ∑ q ∈ cell x j, (margin x + j * mesh x) * (Real.log q / Real.log x / q) := mul_sum _ _ _
      _ ≤ ∑ q ∈ cell x j, (Real.log q / Real.log x) ^ 2 / q := sum_le_sum fun q hq => by
          have ht := ((mem_cell_iff_log hx).1 hq).2.1
          rw [show (Real.log q / Real.log x) ^ 2 / q =
            Real.log q / Real.log x * (Real.log q / Real.log x / q) by ring]
          exact mul_le_mul_of_nonneg_right ht.le (by
            have := ((mem_cell_iff_log hx).1 hq).1.one_lt
            positivity)
  rw [region₁, sum_biUnion fun i _ j _ hij => disjoint_cell hx.le hij]
  refine le_trans ?_ (sum_le_sum hcellj)
  rw [sum_range_affine]
  have hV := pow_le_pow_left₀ (by linarith) (show 1 - margin x - mesh x ≤
    cellCount₁ x * mesh x + margin x by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_right (show (cellCount₁ x : ℝ) * mesh x ≤ 1 by linarith) hm.le,
    sq_nonneg (mesh x), mul_nonneg ha0 hm.le]
theorem region₂_model: ∃ K: ℝ, ∀ᶠ x: ℝ in Filter.atTop,
    (1 - 3 * margin x) ^ 2 / 2 - K * mesh x ≤
      ∑ Q ∈ region₂ x, Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) /
        (Q.1 * Q.2) := by
  obtain ⟨E, hE, hcell⟩ := exists_abs_sum_cell_sub_mesh_le
  refine ⟨4, ?_⟩
  filter_upwards [eventually_grid (2 * E)] with x ⟨hx, hm, ha, hm', hEm, hxa⟩
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  have ha0 : 0 ≤ margin x := by unfold margin; positivity
  have hJ : (cellCount₂ x : ℝ) * mesh x ≤ 1 - 3 * margin x :=
    (le_div_iff₀ hm).1 (Nat.floor_le (div_nonneg (by linarith) hm.le))
  have hJ' : 1 - 3 * margin x < cellCount₂ x * mesh x + mesh x := by
    have h := Nat.lt_floor_add_one ((1 - 3 * margin x) / mesh x)
    rwa [div_lt_iff₀ hm, add_mul, one_mul] at h
  have hEL : E / Real.log x ≤ mesh x ^ 2 / 2 := by rw [div_le_iff₀ hL]; linarith
  have hEL0 : 0 ≤ E / Real.log x := div_nonneg hE hL.le
  have hELm : E / Real.log x ≤ mesh x := by nlinarith
  have hxa0 : 0 < x ^ margin x := rpow_pos_of_pos hx0 _
  have hxa' : 1 / x ^ margin x ≤ mesh x ^ 2 / 2 := by rw [div_le_iff₀ hxa0]; linarith
  have hS : ∀ j : ℕ, mesh x - E / Real.log x ≤ ∑ q ∈ cell x j, Real.log q / Real.log x / q ∧
      ∑ q ∈ cell x j, Real.log q / Real.log x / q ≤ mesh x + E / Real.log x := fun j => by
    have h := abs_le.1 (hcell x hx j)
    constructor <;> linarith
  have hu : ∀ j : ℕ, j + 1 ≤ cellCount₂ x → ∀ q ∈ cell x j,
      0 ≤ Real.log q / Real.log x / q ∧ Real.log q / Real.log x / q ≤ 1 / x ^ margin x := by
    intro j hj q hq
    have h := (mem_cell_iff_log hx).1 hq
    have h' := (mem_cell hx0.le).1 hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast h.1.pos
    have hjJ : (j : ℝ) + 1 ≤ cellCount₂ x := by exact_mod_cast hj
    have ht1 : Real.log q / Real.log x ≤ 1 :=
      h.2.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hjJ hm.le])
    have ht0 : 0 ≤ Real.log q / Real.log x := div_nonneg (Real.log_natCast_nonneg _) hL.le
    have hxq : x ^ margin x ≤ q := (rpow_le_rpow_of_exponent_le hx.le
      (le_add_of_nonneg_right (by positivity))).trans h'.2.1.le
    refine ⟨div_nonneg ht0 hq0.le, ?_⟩
    calc Real.log q / Real.log x / q ≤ 1 / q := div_le_div_of_nonneg_right ht1 hq0.le
      _ ≤ 1 / x ^ margin x := one_div_le_one_div_of_le hxa0 hxq
  have hF0 : ∀ Q : ℕ × ℕ, 0 ≤ Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) /
      (Q.1 * Q.2) := fun Q => div_nonneg (mul_nonneg (div_nonneg (Real.log_natCast_nonneg _)
        hL.le) (div_nonneg (Real.log_natCast_nonneg _) hL.le)) (by positivity)
  have hpair : ∀ j ∈ cellPairs₂ x, mesh x ^ 2 - 2 * mesh x ^ 3 ≤
      ∑ Q ∈ (cell x j.1 ×ˢ cell x j.2).filter (fun q => q.1 ≠ q.2),
        Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) / (Q.1 * Q.2) := by
    rintro ⟨j₁, j₂⟩ hj
    simp only [cellPairs₂, mem_filter, mem_product, mem_range] at hj
    have hsplit := sum_filter_add_sum_filter_not (cell x j₁ ×ˢ cell x j₂)
      (fun Q : ℕ × ℕ => Q.1 ≠ Q.2)
      fun Q => Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) / (Q.1 * Q.2)
    have hprod : ∑ Q ∈ cell x j₁ ×ˢ cell x j₂,
        Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) / (Q.1 * Q.2) =
          (∑ q ∈ cell x j₁, Real.log q / Real.log x / q) *
            ∑ r ∈ cell x j₂, Real.log r / Real.log x / r := by
      rw [sum_product, sum_mul_sum]
      exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => (div_mul_div_comm _ _ _ _).symm
    have hsub : (cell x j₁ ×ˢ cell x j₂).filter (fun Q : ℕ × ℕ => ¬Q.1 ≠ Q.2) ⊆
        (cell x j₁).image fun q => (q, q) := by
      intro Q hQ
      rw [mem_filter, mem_product, not_not] at hQ
      exact mem_image.2 ⟨Q.1, hQ.1.1, Prod.ext rfl hQ.2⟩
    have hdiag : ∑ Q ∈ (cell x j₁ ×ˢ cell x j₂).filter (fun Q : ℕ × ℕ => ¬Q.1 ≠ Q.2),
        Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) / (Q.1 * Q.2) ≤
          (mesh x + E / Real.log x) * (1 / x ^ margin x) := by
      calc _ ≤ ∑ Q ∈ (cell x j₁).image (fun q => (q, q)),
            Real.log Q.1 / Real.log x * (Real.log Q.2 / Real.log x) / (Q.1 * Q.2) :=
            sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ => hF0 Q
        _ = ∑ q ∈ cell x j₁, Real.log q / Real.log x / q * (Real.log q / Real.log x / q) := by
            rw [sum_image fun a _ b _ h => congrArg Prod.fst h]
            exact sum_congr rfl fun q _ => (div_mul_div_comm _ _ _ _).symm
        _ ≤ ∑ q ∈ cell x j₁, Real.log q / Real.log x / q * (1 / x ^ margin x) :=
            sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hu j₁ (by omega) q hq).2
              (hu j₁ (by omega) q hq).1
        _ = (∑ q ∈ cell x j₁, Real.log q / Real.log x / q) * (1 / x ^ margin x) :=
            (sum_mul _ _ _).symm
        _ ≤ (mesh x + E / Real.log x) * (1 / x ^ margin x) :=
            mul_le_mul_of_nonneg_right (hS j₁).2 (by positivity)
    have hrect := mul_le_mul (hS j₁).1 (hS j₂).1 (by linarith) (by linarith [(hS j₁).1])
    have hA : 2 * mesh x * (E / Real.log x) ≤ mesh x ^ 3 := by nlinarith
    have hB : (mesh x + E / Real.log x) * (1 / x ^ margin x) ≤ mesh x ^ 3 :=
      calc _ ≤ (2 * mesh x) * (mesh x ^ 2 / 2) :=
            mul_le_mul (by nlinarith) hxa' (by positivity) (by positivity)
        _ = mesh x ^ 3 := by ring
    nlinarith
  rw [region₂, sum_biUnion fun i _ j _ hij => disjoint_left.2 fun Q hi hj => hij (by
    rw [mem_filter, mem_product] at hi hj
    exact Prod.ext (eq_of_mem_cell hx.le hi.1.1 hj.1.1) (eq_of_mem_cell hx.le hi.1.2 hj.1.2))]
  refine le_trans ?_ (sum_le_sum hpair)
  rw [sum_const, nsmul_eq_mul, card_cellPairs₂, show (cellCount₂ x : ℝ) * (cellCount₂ x - 1) / 2 *
    (mesh x ^ 2 - 2 * mesh x ^ 3) = ((cellCount₂ x * mesh x) ^ 2 -
      cellCount₂ x * mesh x * mesh x) / 2 * (1 - 2 * mesh x) by ring]
  have hV := pow_le_pow_left₀ (by linarith) (show 1 - 3 * margin x - mesh x ≤
    cellCount₂ x * mesh x by linarith) 2
  have hV1 : (cellCount₂ x * mesh x : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (show (cellCount₂ x : ℝ) * mesh x ≤ 1 by linarith) hm.le,
    mul_le_mul_of_nonneg_left hV1 hm.le, mul_nonneg (mul_nonneg (Nat.cast_nonneg (cellCount₂ x))
      hm.le) (mul_nonneg hm.le hm.le), sq_nonneg (mesh x), mul_nonneg ha0 hm.le]
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def spanLiveAt (g: P.BigGroup) (p: P.Prime g.val) (span: PrimeSpan n)
    (i : Fin (n + 1)) : Prop :=
  i ∈ Q.activeVisits g p ∨ Q.pendingBefore g p span i ∨ Q.pendingAfter g p span i
theorem spanLiveAt_none (g: P.BigGroup) (p: P.Prime g.val)
    (hs : Q.spanValid g p none) (i : Fin (n + 1)) :
    ¬ Q.spanLiveAt g p none i := by
  simp only [spanLiveAt, pendingBefore, pendingAfter, or_false]
  change Q.activeVisits g p = ∅ at hs
  rw [hs]
  simp
theorem spanLiveAt_some (g: P.BigGroup) (p: P.Prime g.val) (b e: Fin (n + 1))
    (hs : Q.spanValid g p (some (b, e))) (i : Fin (n + 1)) :
    Q.spanLiveAt g p (some (b, e)) i ↔ b ≤ i ∧ i ≤ e := by
  constructor
  · rintro (ha | hp | hp)
    · exact hs.2.2.1 i ha
    · exact ⟨le_of_lt hp.1, hp.2.1⟩
    · exact ⟨hp.1, le_of_lt hp.2.1⟩
  · intro hi
    by_cases ha : i ∈ Q.activeVisits g p
    · exact Or.inl ha
    · by_cases hb : b < i
      · exact Or.inr (Or.inl ⟨hb, hi.2, ha⟩)
      · have hib : i = b := le_antisymm (le_of_not_gt hb) hi.1
        have hbe : b ≠ e := by
          intro he
          apply ha
          simpa only [hib] using Q.coincident_span_active g p b e hs he
        have he : i < e := by
          subst i
          exact lt_of_le_of_ne hs.1 hbe
        exact Or.inr (Or.inr ⟨hi.1, he, ha⟩)
theorem span_eq_of_live_iff (g: P.BigGroup) (p: P.Prime g.val)
    (s t : PrimeSpan n) (hs : Q.spanValid g p s) (ht : Q.spanValid g p t)
    (he : ∀ i, Q.spanLiveAt g p s i ↔ Q.spanLiveAt g p t i) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some be =>
      rcases be with ⟨b, e⟩
      have hl := (Q.spanLiveAt_some g p b e ht b).mpr ⟨le_rfl, ht.1⟩
      exact False.elim (Q.spanLiveAt_none g p hs b ((he b).mpr hl))
  | some be =>
    rcases be with ⟨b, e⟩
    cases t with
    | none =>
      have hl := (Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩
      exact False.elim (Q.spanLiveAt_none g p ht b ((he b).mp hl))
    | some bf =>
      rcases bf with ⟨c, d⟩
      have hb := (Q.spanLiveAt_some g p c d ht b).mp
        ((he b).mp ((Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩))
      have hc := (Q.spanLiveAt_some g p b e hs c).mp
        ((he c).mpr ((Q.spanLiveAt_some g p c d ht c).mpr ⟨le_rfl, ht.1⟩))
      have he' := (Q.spanLiveAt_some g p c d ht e).mp
        ((he e).mp ((Q.spanLiveAt_some g p b e hs e).mpr ⟨hs.1, le_rfl⟩))
      have hd := (Q.spanLiveAt_some g p b e hs d).mp
        ((he d).mpr ((Q.spanLiveAt_some g p c d ht d).mpr ⟨ht.1, le_rfl⟩))
      have hbc : b = c := le_antisymm hc.1 hb.1
      have hed : e = d := le_antisymm he'.2 hd.2
      simp [hbc, hed]
theorem lifespan_eq_of_memories (S T: LifespanAssignment P n)
    (hS : Q.lifespanValid S) (hT : Q.lifespanValid T)
    (hb : ∀ i g, Q.memoryBefore S i g = Q.memoryBefore T i g)
    (ha : ∀ i g, Q.memoryAfter S i g = Q.memoryAfter T i g) : S = T := by
  funext g p
  apply Q.span_eq_of_live_iff g p (S g p) (T g p) (hS g p) (hT g p)
  intro i
  have hbefore : Q.pendingBefore g p (S g p) i ↔ Q.pendingBefore g p (T g p) i := by
    have he := congrArg (pendingPrimes (P := P)) (hb i g)
    rw [Q.pendingPrimes_memoryBefore, Q.pendingPrimes_memoryBefore] at he
    have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
    simpa only [pendingBeforePrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm
  have hafter : Q.pendingAfter g p (S g p) i ↔ Q.pendingAfter g p (T g p) i := by
    have he := congrArg (pendingPrimes (P := P)) (ha i g)
    rw [Q.pendingPrimes_memoryAfter, Q.pendingPrimes_memoryAfter] at he
    have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
    simpa only [pendingAfterPrimes, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and] using Iff.of_eq hm
  exact or_congr Iff.rfl (or_congr hbefore hafter)
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
theorem ghostBatchLabels_injective {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  apply List.nodup_ofFn.mp
  rw [Q.ghostBatchLabels_enumeration]
  exact Finset.nodup_toList _
end ResiduePath
abbrev SpanConfiguration (A: Model F P J m) (n: ℕ) :=
  (Q : {Q : ResiduePath A n // Q.Valid}) ×
    (S : {S : LifespanAssignment P n // Q.val.lifespanValid S}) ×
      (y : {y : P.SmallResidues // Q.val.SmallCompatible y}) ×
        (Q.val.reconstructedHistory S.val S.property y.val).BatchOrders
instance (A : Model F P J m) (n : ℕ) : Fintype (SpanConfiguration A n) := inferInstance
namespace SpanConfiguration
variable {A: Model F P J m} {n: ℕ} (c: SpanConfiguration A n)
def history: MemoryHistory A n :=
  (c.1.val.reconstructedHistory c.2.1.val c.2.1.property c.2.2.1.val).reorderBatches c.2.2.2
theorem history_valid (hMem: SpanEdgeMemoryTask)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    c.history.Valid := by
  apply (MemoryHistory.reorderBatches_valid _ _).mpr
  exact c.1.val.reconstructedHistory_valid hMem c.2.1.val c.1.property c.2.1.property
    hk c.2.2.1.val c.2.2.1.property
theorem history_distinct (hBirth: SpanBirthTask)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    c.history.DistinctBirths := by
  apply (MemoryHistory.reorderBatches_distinct _ _).mpr
  exact hBirth F P J m n A c.1.val c.2.1.val c.1.property c.2.1.property hk c.2.2.1.val
theorem history_projection: c.history.toResiduePath = c.1.val := by
  unfold history
  rw [MemoryHistory.reorderBatches_projection, ResiduePath.reconstructedHistory_projection]
theorem history_initialSmall: (c.history.before 0).1 = c.2.2.1.val := by
  change translateSmallResidues (c.1.val.offset 0) c.2.2.1.val = c.2.2.1.val
  rw [ResiduePath.offset_zero, translateSmallResidues_zero]
theorem history_injective: Function.Injective (history (A := A) (n := n)) := by
  intro c d he
  have hq : c.1 = d.1 := Subtype.ext (by
    rw [← c.history_projection, ← d.history_projection, he])
  rcases c with ⟨q, s, y, sigma⟩
  rcases d with ⟨q', s', y', tau⟩
  dsimp only at hq
  cases hq
  have hs : s = s' := Subtype.ext (q.val.lifespan_eq_of_memories s.val s'.val
    s.property s'.property
    (fun i g => congrArg (fun H : MemoryHistory A n => (H.before i).2.2 g) he)
    (fun i g => congrArg (fun H : MemoryHistory A n => (H.after i).2.2 g) he))
  cases hs
  have hy : y = y' := Subtype.ext (by
    have hv := congrArg (fun H : MemoryHistory A n => (H.before 0).1) he
    change translateSmallResidues (q.val.offset 0) y.val =
      translateSmallResidues (q.val.offset 0) y'.val at hv
    simpa only [ResiduePath.offset_zero, translateSmallResidues_zero] using hv)
  cases hy
  have ho : sigma = tau :=
    MemoryHistory.reorderBatches_injective _
      (fun i g => q.val.ghostBatchLabels_injective s.val i g) he
  cases ho
  rfl
end SpanConfiguration
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def LifespanClassificationTask: Prop :=
  HistoryAnchorTask →
    ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
      (H : MemoryHistory A n), H.Valid → H.DistinctBirths →
      ∃ S : LifespanAssignment P n,
        H.toResiduePath.lifespanValid S ∧
        ∀ (i : Fin (n + 1)) (g : P.BigGroup),
          H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
          H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def HistoryReconstructionTask: Prop :=
  LifespanClassificationTask → HistoryAnchorTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (H : MemoryHistory A n),
    0 < n → H.Valid → H.DistinctBirths →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∃ S : LifespanAssignment P n, ∃ hS : H.toResiduePath.lifespanValid S,
      H.toResiduePath.SmallCompatible (H.before 0).1 ∧
      ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders,
        H = (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).reorderBatches sigma
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
structure HistoryStructureProofs : Prop where
  edgeMemory : SpanEdgeMemoryTask
  births : SpanBirthTask
  classification : LifespanClassificationTask
  anchors : HistoryAnchorTask
  reconstruction : HistoryReconstructionTask
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace SpanConfiguration
variable {A: Model F P J m} {n: ℕ}
def toValidHistory (h: HistoryStructureProofs)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (c : SpanConfiguration A n) : ValidDistinctHistory A n :=
  ⟨c.history, c.history_valid h.edgeMemory hk, c.history_distinct h.births hk⟩
theorem toValidHistory_injective (h: HistoryStructureProofs)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    Function.Injective (toValidHistory (n := n) h hk) := by
  intro c d he
  exact history_injective (A := A) (n := n)
    (congrArg (fun H : ValidDistinctHistory A n => H.val) he)
theorem toValidHistory_surjective (h: HistoryStructureProofs) (hn: 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    Function.Surjective (toValidHistory (n := n) h hk) := by
  intro H
  obtain ⟨S, hS, hy, sigma, he⟩ := h.reconstruction h.classification h.anchors
    F P J m n A H.val hn H.property.1 H.property.2 hk
  have hQ := H.val.toResiduePath_valid_of_distinct hn H.property.1 H.property.2
  let c : SpanConfiguration A n :=
    ⟨⟨H.val.toResiduePath, hQ⟩, ⟨S, hS⟩, ⟨(H.val.before 0).1, hy⟩, sigma⟩
  refine ⟨c, Subtype.ext ?_⟩
  exact he.symm
def historyEquiv (h: HistoryStructureProofs) (hn: 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    SpanConfiguration A n ≃ ValidDistinctHistory A n :=
  Equiv.ofBijective (toValidHistory h hk)
    ⟨toValidHistory_injective h hk, toValidHistory_surjective h hn hk⟩
end SpanConfiguration
theorem distinctMemoryExpression_eq_configurations (h: HistoryStructureProofs)
    (A : Model F P J m) (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta =
      ∑ c : SpanConfiguration A n, c.history.Weight rho theta := by
  rw [distinctMemoryExpression_eq_finite_sum]
  exact (Fintype.sum_equiv (SpanConfiguration.historyEquiv h hn hk)
    (fun c => c.history.Weight rho theta) (fun H => H.val.Weight rho theta)
    (fun _ => rfl)).symm
theorem distinctMemoryExpression_eq_lifespans (h: HistoryStructureProofs)
    (A : Model F P J m) (n : ℕ) (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (rho theta : ℝ) :
    distinctMemoryExpression A n rho theta =
      ∑ Q : {Q : ResiduePath A n // Q.Valid},
        ∑ S : {S : LifespanAssignment P n // Q.val.lifespanValid S},
          ∑ y : {y : P.SmallResidues // Q.val.SmallCompatible y},
            ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
              (Q.val.ghostBirthPrimes S.val i g).card.factorial : ℕ) : ℂ) *
              (Q.val.reconstructedHistory S.val S.property y.val).Weight rho theta := by
  rw [distinctMemoryExpression_eq_configurations h A n hn hk rho theta]
  simp only [SpanConfiguration, Fintype.sum_sigma, SpanConfiguration.history]
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro y _
  simpa only [ResiduePath.reconstructedHistory, ResiduePath.reconstructedGhostChoice] using
    (Q.val.reconstructedHistory S.val S.property y.val).reorderBatches_weight_sum rho theta
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem group_operation_product {G I K R: Type*} [Fintype G] [Fintype I] [Fintype K]
    [CommMonoid R] (f0 : G → R) (f1 : I → G → R) (f2 : K → G → R) :
    (∏ g, f0 g) * (∏ i, ∏ g, f1 i g) * (∏ i, ∏ g, f2 i g) =
      ∏ g, f0 g * (∏ i, f1 i g) * (∏ i, f2 i g) := by
  have h1 : (∏ i, ∏ g, f1 i g) = ∏ g, ∏ i, f1 i g := Finset.prod_comm
  have h2 : (∏ i, ∏ g, f2 i g) = ∏ g, ∏ i, f2 i g := Finset.prod_comm
  rw [h1, h2]
  simp only [Finset.prod_mul_distrib]
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
def initialBigGroupFactor (g: P.BigGroup): ℝ :=
  ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)
def freshBigGroupFactor (S: LifespanAssignment P n) (i: Fin n) (g: P.BigGroup): ℝ :=
  ∏ j : Fin (J + F.ell),
    if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
    else tiltedMu F P n g.val (Q.target i g.val j)
theorem all_big_group_weights (hMark: SpanMarkWeightTask) (S: LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) :
    (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      (∏ g : P.BigGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, ∏ g : P.BigGroup,
          (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p)) := by
  rw [group_operation_product]
  calc
    _ = ∏ g : P.BigGroup,
        (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
          (∏ i : Fin n, (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
          ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
      apply Finset.prod_congr rfl
      intro g _
      exact hMark F P J m n A Q S hQ hS hk g (hV g)
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      have hTarget :
          (∏ g : P.BigGroup, ∏ i : Fin n,
            (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) =
          ∏ i : Fin n, ∏ g : P.BigGroup,
            (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ)) := Finset.prod_comm
      rw [hTarget]
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
def ghostFactorial (S: LifespanAssignment P n): ℝ :=
  ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)
def smallEdgeDamping (y: P.SmallResidues) (i: Fin n): ℝ :=
  smallDamping (P := P) F J (translateSmallResidues (Q.offset i.castSucc) y) *
    smallDamping (P := P) F J (translateSmallResidues (Q.offset i.succ) y)
def scalarPathPrefactor (y: P.SmallResidues): ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ * P.markMass (J + F.ell) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
      (A.pattern (Q.pattern i)).auxMass (Q.free i) *
      (A.pattern (Q.pattern i)).physicalTargetMass) *
    ∏ i : Fin n, Q.smallEdgeDamping y i
theorem reconstructedRawWeight_one (S: LifespanAssignment P n)
    (y : P.SmallResidues) (i : Fin n) :
    Q.reconstructedRawWeight S y 1 i =
      (A.pattern (Q.pattern i)).auxMass (Q.free i) *
        (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        smallTargetFactor (P := P) F * Q.smallEdgeDamping y i := by
  dsimp only [reconstructedRawWeight, rawEdgeWeight, permuteActive, stateAfter,
    stateBefore, reconstructedTransferChoice, freshBigFactor, freshBigGroupFactor,
    target, smallEdgeDamping]
  simp only [one_pow, mul_one, Finset.prod_mul_distrib]
  ring
theorem ghost_weight_factorial_product (hGhost: SpanGhostWeightTask)
    (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) :
    (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        Q.ghostFactorial S =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p := by
  unfold ghostFactorial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact hGhost F P J m n A Q S hV hS y i
theorem reconstructedScalarWeight_factorial (hGhost: SpanGhostWeightTask)
    (hMark : SpanMarkWeightTask) (S : LifespanAssignment P n)
    (hQ : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (hV : ∀ g, P.V g ≠ 0) (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    Q.reconstructedScalarWeight S hS y 1 * Q.ghostFactorial S =
      Q.scalarPathPrefactor y *
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanWeight g p (S g p) := by
  have hG := Q.ghost_weight_factorial_product hGhost S hS hV y
  have hM := Q.all_big_group_weights hMark S hQ hS hk (fun g => hV g.val)
  have hStart := Q.reconstructed_initial_mass S y hy
  unfold reconstructedScalarWeight
  rw [hStart]
  simp_rw [Q.reconstructedRawWeight_one S y]
  have he :
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
        (∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          ((A.pattern (Q.pattern i)).auxMass (Q.free i) *
            (∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
              (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
            smallTargetFactor (P := P) F * Q.smallEdgeDamping y i)) * Q.ghostFactorial S =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) *
          (A.pattern (Q.pattern i)).auxMass (Q.free i) * smallTargetFactor (P := P) F *
          Q.smallEdgeDamping y i) *
        ((∏ g : P.BigGroup, Q.initialBigGroupFactor g) *
          (∏ i : Fin n, ∏ g : P.BigGroup, Q.freshBigGroupFactor S i g *
            (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
          ((∏ i : Fin (n + 1), ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i)) *
            Q.ghostFactorial S)) := by
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  dsimp only [initialBigGroupFactor] at he hM
  rw [he, hG, hM]
  unfold scalarPathPrefactor
  rw [markMass_split]
  simp_rw [physicalTargetMass_split]
  simp only [Finset.prod_mul_distrib]
  ac_rfl
end ResiduePath
end Erdos821.S2Core
end
end

section
open scoped BigOperators
noncomputable section
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem anchorInvariant_permute {n: ℕ} {A: Model F P J m} (H: MemoryHistory A n)
    (i : Fin (n + 1)) (s : P.MemoryState (J + F.ell)) (π : P.Permutations (J + F.ell)) :
    H.AnchorInvariant i s ↔ H.AnchorInvariant i (permuteActive π s) := by
  constructor
  · rintro ⟨hact, hpend⟩
    refine ⟨?_, ?_⟩
    · intro g j
      exact hact g ((π g.val) j)
    · intro g z hz
      exact hpend g z hz
  · rintro ⟨hact, hpend⟩
    refine ⟨?_, ?_⟩
    · intro g j
      have hj := hact g (((π g.val).symm) j)
      have he : (π g.val) (((π g.val).symm) j) = j := Equiv.apply_symm_apply (π g.val) j
      have hj2 :
          (H.toResiduePath.offset i : ZMod ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val)) =
            (H.anchorOffset ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val) :
              ZMod ((s.2.1 g.val ((π g.val) (((π g.val).symm) j))).val)) := hj
      rw [he] at hj2
      exact hj2
    · intro g z hz
      exact hpend g z hz
theorem zeroBirthBatch_mem {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g)
    (z : P.Particle g) : z ∈ zeroBirthBatch p ↔ ∃ h : Fin b, z = ⟨p h, 0⟩ := by
  constructor
  · intro hz
    simp only [zeroBirthBatch, Multiset.mem_coe, List.mem_ofFn] at hz
    obtain ⟨h, hh⟩ := hz
    exact ⟨h, hh.symm⟩
  · rintro ⟨h, rfl⟩
    simp only [zeroBirthBatch, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨h, rfl⟩
theorem storedMemory_mem {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g)
    (B : Finset (Fin M)) (z : P.Particle g) :
    z ∈ storedMemory a B ↔ ∃ k ∈ B, z = ⟨a k, 0⟩ := by
  constructor
  · intro hz
    simp only [storedMemory, Multiset.mem_coe, List.mem_map] at hz
    obtain ⟨k, hk, hkz⟩ := hz
    have hkB : k ∈ B := by
      have : k ∈ B.toList := by
        simpa using hk
      simpa [Finset.mem_toList] using this
    exact ⟨k, hkB, hkz.symm⟩
  · rintro ⟨k, hkB, rfl⟩
    simp only [storedMemory, Multiset.mem_coe, List.mem_map]
    exact ⟨k, by simpa [Finset.mem_toList] using hkB, rfl⟩
theorem translateMemory_mem (delta: ℤ) {g: P.Group} (w: P.Memory g)
    (z : P.Particle g) : z ∈ translateMemory delta w ↔ ∃ w0 ∈ w, translateParticle delta w0 = z := by
  simp only [translateMemory, Multiset.mem_map]
theorem anchorsMemoryEntry_mem {g: P.Group} (z: P.Memory g) (k: Fin z.card) :
    memoryEntry z k ∈ z := by
  have hget : z.toList.get ⟨k.val, by simp⟩ ∈ z.toList :=
    List.get_mem _ _
  have hmem : memoryEntry z k ∈ z.toList := hget
  have hcoe : memoryEntry z k ∈ ((z.toList : List (P.Particle g)) : Multiset (P.Particle g)) :=
    Multiset.mem_coe.mpr hmem
  have heq : ((z.toList : List (P.Particle g)) : Multiset (P.Particle g)) = z :=
    Multiset.coe_toList z
  rw [heq] at hcoe
  exact hcoe
theorem edgeDelta_cast_zero (A: Model F P J m)
    (ν : Pattern P J F.ell m) (forward : Bool) (a : P.Labels (J + F.ell)) (u : P.Aux J)
    (p : ℕ) (hdvd : p ∣ ν.D a u) : ((edgeDelta A ν forward a u : ℤ) : ZMod p) = 0 := by
  have hD : ((ν.D a u : ℕ) : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hDz : (((ν.D a u : ℕ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, hD]
  unfold edgeDelta
  split
  · rw [Int.cast_mul, hDz, mul_zero]
  · rw [Int.cast_neg, Int.cast_mul, hDz, mul_zero, neg_zero]
theorem permute_labels_injective {M: ℕ} (a: P.Labels M) (π: P.Permutations M)
    (hinj : ∀ g : P.Group, Function.Injective (a g)) (g : P.Group) :
    Function.Injective ((P.act π a) g) :=
  (hinj g).comp (π g).injective
theorem residue_step_eq_delta {n: ℕ} {A: Model F P J m} (H: MemoryHistory A n)
    (hH : H.Valid) (i : Fin n) :
    H.toResiduePath.step i =
      edgeDelta A (A.pattern (H.edge i).2.2.1) (edgeForward i)
        ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1) (H.edge i).2.2.2.1 := by
  simp only [ResiduePath.step, ResiduePath.source, MemoryHistory.toResiduePath,
    permuteActive]
  have hEq : (H.before i.castSucc).2.1 = (H.after i.castSucc).2.1 :=
    (hH.2.2.1 i.castSucc).2.1
  rw [hEq]
theorem offset_succ_eq_delta {n: ℕ} {A: Model F P J m} (H: MemoryHistory A n)
    (hH : H.Valid) (i : Fin n) :
    H.toResiduePath.offset i.succ =
      H.toResiduePath.offset i.castSucc +
        edgeDelta A (A.pattern (H.edge i).2.2.1) (edgeForward i)
          ((permuteActive (H.edge i).1 (H.after i.castSucc)).2.1) (H.edge i).2.2.2.1 := by
  rw [← residue_step_eq_delta H hH i, residuePath_offset_succ]
theorem anchor_edge_forward {n: ℕ} {A: Model F P J m} (H: MemoryHistory A n)
    (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin n)
    (hInv : H.AnchorInvariant i.castSucc (H.after i.castSucc)) :
    H.AnchorInvariant i.succ (H.before i.succ) := by
  let πs := (H.edge i).1
  let πt := (H.edge i).2.1
  let ν := A.pattern (H.edge i).2.2.1
  let u := (H.edge i).2.2.2.1
  let tr := (H.edge i).2.2.2.2
  let ss := permuteActive πs (H.after i.castSucc)
  let tt := permuteActive πt (H.before i.succ)
  have hInvSS : H.AnchorInvariant i.castSucc ss :=
    (anchorInvariant_permute H i.castSucc _ πs).mp hInv
  have hRaw : rawEdgeValid A ν (edgeForward i) u ss tt tr := (hH.2.2.2 i).1
  have hOffset : H.toResiduePath.offset i.succ =
      H.toResiduePath.offset i.castSucc +
        edgeDelta A ν (edgeForward i) ss.2.1 u :=
    offset_succ_eq_delta H hH i
  have hTT : H.AnchorInvariant i.succ tt := by
    obtain ⟨hactS, hpendS⟩ := hInvSS
    obtain ⟨_, _, hCompat, hBan, _, hG⟩ := hRaw
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hPathValid := H.toResiduePath_valid_of_distinct hn hH hd
    have hinjT : ∀ g : P.Group, Function.Injective (tt.2.1 g) := by
      intro g
      have hBeforeInj : Function.Injective ((H.before i.succ).2.1 g) :=
        hPathValid.1 i.succ g
      have hEq : tt.2.1 g = (H.before i.succ).2.1 g ∘ (πt g) := rfl
      rw [hEq]
      exact hBeforeInj.comp (πt g).injective
    refine ⟨?_, ?_⟩
    ·
      intro g j
      by_cases hShared : ν.shared g.val j
      ·
        have hEqPrime : ss.2.1 g.val j = tt.2.1 g.val j := hCompat g.val j hShared
        have hdvd : (tt.2.1 g.val j).val ∣ ν.D ss.2.1 u := by
          have hIff := target_label_dvd_D_iff ν ss.2.1 tt.2.1 u hinjT hCompat hBan g.val j
          exact hIff.mpr hShared
        have hDeltaZero : ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) :
            ZMod ((tt.2.1 g.val j).val)) = 0 := by
          have hDvd2 : ((tt.2.1 g.val j).val) ∣ ν.D ss.2.1 u := hdvd
          have hz := edgeDelta_cast_zero A ν (edgeForward i) ss.2.1 u
            ((tt.2.1 g.val j).val) hDvd2
          exact hz
        have hSrc := hactS g j
        rw [hEqPrime] at hSrc
        have hOff : (H.toResiduePath.offset i.succ : ZMod ((tt.2.1 g.val j).val)) =
            (H.toResiduePath.offset i.castSucc : ZMod ((tt.2.1 g.val j).val)) +
              ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((tt.2.1 g.val j).val)) := by
          have hInt : H.toResiduePath.offset i.succ =
              H.toResiduePath.offset i.castSucc +
                edgeDelta A ν (edgeForward i) ss.2.1 u := by
            have ho := hOffset
            exact ho
          rw [hInt, Int.cast_add]
        rw [hDeltaZero, add_zero] at hOff
        rw [hOff]
        exact hSrc
      · by_cases hProm : j ∈ tr.2.1 g
        ·
          have hgT := hG g
          obtain ⟨_, _, _, hRetFull, _⟩ := hgT
          have hRet := hRetFull ⟨j, hProm⟩
          obtain ⟨hPrimeEq, hZero, _⟩ := hRet
          set z0 := memoryEntry (ss.2.2 g) (tr.2.2 g ⟨j, hProm⟩) with hz0def
          have hzSS : z0 ∈ ss.2.2 g := anchorsMemoryEntry_mem _ _
          have hPend := hpendS g z0 hzSS
          have hGoalZ : (H.toResiduePath.offset i.succ : ZMod ((z0.1.val))) =
              (H.anchorOffset (z0.1.val) : ZMod ((z0.1.val))) := by
            have hOffZ : (H.toResiduePath.offset i.succ : ZMod ((z0.1.val))) =
                (H.toResiduePath.offset i.castSucc : ZMod ((z0.1.val))) +
                  ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((z0.1.val))) := by
              rw [hOffset, Int.cast_add]
            have hPendZ : z0.2 =
                (H.toResiduePath.offset i.castSucc : ZMod ((z0.1.val))) -
                  (H.anchorOffset (z0.1.val) : ZMod ((z0.1.val))) := by
              rw [hPend, Int.cast_sub]
            have hZeroZ : z0.2 +
                ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((z0.1.val))) = 0 := hZero
            linear_combination hOffZ - hPendZ + hZeroZ
          rw [hPrimeEq] at hGoalZ
          exact hGoalZ
        ·
          have hFreshMem : j ∈ H.freshTargetSlots i g := by
            simp only [MemoryHistory.freshTargetSlots, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨hShared, hProm⟩
          let a : BirthAddress P (J + F.ell) n H.birthBound :=
            .inr (.inl (i, g, j))
          have haPerf : H.addressPerformed H.birthBound a := hFreshMem
          have haVal : H.addressValue H.birthBound a = ((tt.2.1 g.val j).val) := rfl
          have hEq2 := H.anchorOffset_eq_birth hH hd a _ haPerf haVal
          have hBirthOff : H.birthOffset a = H.toResiduePath.offset i.succ := rfl
          have hAnchor : H.anchorOffset ((tt.2.1 g.val j).val) =
              H.toResiduePath.offset i.succ := by
            rw [← hBirthOff, ← hEq2]
          have hGoal : (H.toResiduePath.offset i.succ : ZMod ((tt.2.1 g.val j).val)) =
              (H.anchorOffset ((tt.2.1 g.val j).val) : ZMod ((tt.2.1 g.val j).val)) := by
            rw [hAnchor]
          exact hGoal
    ·
      intro g z hz
      have hgT := hG g
      obtain ⟨_, _, _, _, hMemEq⟩ := hgT
      have hTTeq : tt.2.2 g = translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (ss.2.2 g) (retrievedIndices tr g) +
            storedMemory (ss.2.1 g.val) (tr.1 g)) := hMemEq
      have hzmem : z ∈ translateMemory (edgeDelta A ν (edgeForward i) ss.2.1 u)
          (deleteMemoryIndices (ss.2.2 g) (retrievedIndices tr g) +
            storedMemory (ss.2.1 g.val) (tr.1 g)) := hTTeq ▸ hz
      obtain ⟨w, hwmem, hzEq⟩ := (translateMemory_mem _ _ _).mp hzmem
      rw [Multiset.mem_add] at hwmem
      rcases hwmem with hDel | hStore
      ·
        have hPart := memory_indices_partition (ss.2.2 g) (retrievedIndices tr g)
        have hwSS : w ∈ ss.2.2 g := by
          rw [← hPart]
          exact Multiset.mem_add.mpr (Or.inl hDel)
        have hPendW := hpendS g w hwSS
        subst hzEq
        show (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).2 =
          (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val))))
        have hPrime : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) =
            (w.1.val) := rfl
        have hRes : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).2) =
            w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) := rfl
        have hGoalEq : (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) w).1.val)))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset (w.1.val) : ℤ) : ZMod (w.1.val))) := rfl
        rw [hGoalEq, hRes]
        have hOff : H.toResiduePath.offset i.succ =
            H.toResiduePath.offset i.castSucc +
              edgeDelta A ν (edgeForward i) ss.2.1 u := hOffset
        have hArith : (w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset (w.1.val) : ℤ) : ZMod (w.1.val))) := by
          have hOffZ : (H.toResiduePath.offset i.succ : ZMod (w.1.val)) =
              (H.toResiduePath.offset i.castSucc : ZMod (w.1.val)) +
                ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) := by
            rw [hOff, Int.cast_add]
          have hPendZ : w.2 =
              (H.toResiduePath.offset i.castSucc : ZMod (w.1.val)) -
                (H.anchorOffset (w.1.val) : ZMod (w.1.val)) := by
            rw [hPendW, Int.cast_sub]
          have hEq : w.2 + ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod (w.1.val)) =
              (H.toResiduePath.offset i.succ : ZMod (w.1.val)) -
                (H.anchorOffset (w.1.val) : ZMod (w.1.val)) := by
            linear_combination hPendZ - hOffZ
          rw [hEq, ← Int.cast_sub]
        exact hArith
      ·
        obtain ⟨k, hkMem, hwEq⟩ := (storedMemory_mem _ _ _).mp hStore
        subst hwEq
        subst hzEq
        show (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u) (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).2 =
          (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val))))
        have hActK := hactS g k
        have hPrimeStore : ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
            (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) = ((ss.2.1 g.val k).val) := rfl
        have hResStore : (translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
            (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).2 =
            ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) := by
          show (0 : ZMod ((ss.2.1 g.val k).val)) +
            ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) = _
          rw [zero_add]
        have hGoalStore : (((H.toResiduePath.offset i.succ -
            H.anchorOffset ((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val) : ℤ) :
            ZMod (((translateParticle (edgeDelta A ν (edgeForward i) ss.2.1 u)
              (⟨ss.2.1 g.val k, 0⟩ : P.Particle g.val)).1.val)))) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) := rfl
        rw [hGoalStore, hResStore]
        have hOff : H.toResiduePath.offset i.succ =
            H.toResiduePath.offset i.castSucc +
              edgeDelta A ν (edgeForward i) ss.2.1 u := hOffset
        have hOffZ : (H.toResiduePath.offset i.succ : ZMod ((ss.2.1 g.val k).val)) =
            (H.toResiduePath.offset i.castSucc : ZMod ((ss.2.1 g.val k).val)) +
              ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) := by
          rw [hOff, Int.cast_add]
        have hEq : ((edgeDelta A ν (edgeForward i) ss.2.1 u : ℤ) : ZMod ((ss.2.1 g.val k).val)) =
            (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) := by
          have hSub : (((H.toResiduePath.offset i.succ - H.anchorOffset ((ss.2.1 g.val k).val) : ℤ) :
              ZMod ((ss.2.1 g.val k).val))) =
              (H.toResiduePath.offset i.succ : ZMod ((ss.2.1 g.val k).val)) -
                (H.anchorOffset ((ss.2.1 g.val k).val) : ZMod ((ss.2.1 g.val k).val)) := by
            rw [Int.cast_sub]
          rw [hSub, hOffZ]
          linear_combination -hActK
        exact hEq
  exact (anchorInvariant_permute H i.succ _ πt).mpr hTT
theorem anchor_ghost_forward {n: ℕ} {A: Model F P J m} (H: MemoryHistory A n)
    (hH : H.Valid) (hd : H.DistinctBirths) (i : Fin (n + 1))
    (hInv : H.AnchorInvariant i (H.before i)) : H.AnchorInvariant i (H.after i) := by
  obtain ⟨hactB, hpendB⟩ := hInv
  have hActEq : (H.before i).2.1 = (H.after i).2.1 := (hH.2.2.1 i).2.1
  have hGhost := (hH.2.2.1 i).2.2
  refine ⟨?_, ?_⟩
  · intro g j
    have h := hactB g j
    have heq : (H.before i).2.1 g.val j = (H.after i).2.1 g.val j := by rw [hActEq]
    rw [heq] at h
    exact h
  · intro g z hz
    have hg := hGhost g
    obtain ⟨_, hEq⟩ := hg
    have hAfter : (H.after i).2.2 g =
        deleteMemoryIndices ((H.before i).2.2 g) ((H.ghost i).1 g) +
          zeroBirthBatch ((H.ghost i).2.2 g) := hEq.symm
    have hzmem : z ∈ deleteMemoryIndices ((H.before i).2.2 g) ((H.ghost i).1 g) +
        zeroBirthBatch ((H.ghost i).2.2 g) := hAfter ▸ hz
    rw [Multiset.mem_add] at hzmem
    rcases hzmem with hDel | hBirth
    ·
      have hPart := memory_indices_partition ((H.before i).2.2 g) ((H.ghost i).1 g)
      have hBefore : z ∈ (H.before i).2.2 g := by
        rw [← hPart]
        exact Multiset.mem_add.mpr (Or.inl hDel)
      exact hpendB g z hBefore
    ·
      obtain ⟨h0, hz0⟩ := (zeroBirthBatch_mem _ _).mp hBirth
      subst hz0
      have hAnchor : H.anchorOffset ((((H.ghost i).2.2 g h0).val)) = H.toResiduePath.offset i := by
        have hTrunc : H.Truncated H.birthBound := H.distinct_truncated hH hd
        have hLe : (((H.ghost i).2.1 g).val) ≤ H.birthBound :=
          H.ghostBatch_le H.birthBound hTrunc i g
        have hltB : h0.val < H.birthBound := lt_of_lt_of_le h0.isLt hLe
        let a : BirthAddress P (J + F.ell) n H.birthBound :=
          .inr (.inr (i, g, ⟨h0.val, hltB⟩))
        have haPerf : H.addressPerformed H.birthBound a := h0.isLt
        have haVal : H.addressValue H.birthBound a = (((H.ghost i).2.2 g h0).val) := by
          show (if hh : (⟨h0.val, hltB⟩ : Fin H.birthBound).val < (((H.ghost i).2.1 g).val)
            then ((((H.ghost i).2.2 g ⟨(⟨h0.val, hltB⟩ : Fin H.birthBound).val, hh⟩).val)) else 0) =
            ((((H.ghost i).2.2 g h0).val))
          rw [dite_eq_left h0.isLt]
        have hEq2 := H.anchorOffset_eq_birth hH hd a _ haPerf haVal
        have hBirthOff : H.birthOffset a = H.toResiduePath.offset i := rfl
        rw [hEq2, hBirthOff]
      show (0 : ZMod ((((H.ghost i).2.2 g h0).val))) =
        (((H.toResiduePath.offset i - H.anchorOffset ((((H.ghost i).2.2 g h0).val)) : ℤ) :
          ZMod ((((H.ghost i).2.2 g h0).val))))
      simp [hAnchor]
theorem HistoryAnchorTask_proof: HistoryAnchorTask := by
  intro F P J m n A H hH hd i
  induction i using Fin.induction with
  | zero =>
    have hBefore0 : H.AnchorInvariant 0 (H.before 0) := H.anchorInvariant_initial hH hd
    exact ⟨hBefore0, anchor_ghost_forward H hH hd 0 hBefore0⟩
  | succ i ih =>
    have hBeforeSucc : H.AnchorInvariant i.succ (H.before i.succ) :=
      anchor_edge_forward H hH hd i ih.2
    exact ⟨hBeforeSucc, anchor_ghost_forward H hH hd i.succ hBeforeSucc⟩
end Erdos821.S2Core
end
end

section
open scoped BigOperators
noncomputable section
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem storedMemory_eq_map {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    storedMemory (P := P) a B =
      B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold storedMemory
  have h : ((B.toList.map (fun i => (⟨a i, 0⟩ : P.Particle g))) : Multiset (P.Particle g))
      = B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  exact h
theorem translateMemory_add (delta: ℤ) {g: P.Group} (a b: P.Memory g) :
    translateMemory delta (a + b) = translateMemory delta a + translateMemory delta b := by
  unfold translateMemory
  rw [Multiset.map_add]
theorem translateMemory_map (delta: ℤ) {g: P.Group} {α: Type*}
    (s : Finset α) (f : α → P.Particle g) :
    translateMemory delta (s.val.map f) = s.val.map (fun x => translateParticle delta (f x)) := by
  simp only [translateMemory, Multiset.map_map, Function.comp_def]
theorem edge_cover_iff_aux {n: ℕ} (i: Fin n) (birth stop: Fin (n + 1)) :
    (birth ≤ i.castSucc ∧ i.castSucc < stop) ↔
      (birth < i.succ ∧ i.succ ≤ stop) := by
  simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
theorem source_active_iff (i: Fin n) (g: P.BigGroup) (p: P.Prime g.val) :
    (∃ j : Fin (J + F.ell), Q.source i g.val j = p) ↔
      i.castSucc ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.source, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.sourcePerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.sourcePerm i g.val).symm j₀, ?_⟩
    have he : (Q.sourcePerm i g.val) ((Q.sourcePerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    rw [he]
    exact hj₀
theorem target_active_iff (i: Fin n) (g: P.BigGroup) (p: P.Prime g.val) :
    (∃ j : Fin (J + F.ell), Q.target i g.val j = p) ↔
      i.succ ∈ Q.activeVisits g p := by
  simp only [activeVisits, ResiduePath.target, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(Q.targetPerm i g.val) j, hj⟩
  · rintro ⟨j₀, hj₀⟩
    refine ⟨(Q.targetPerm i g.val).symm j₀, ?_⟩
    have he : (Q.targetPerm i g.val) ((Q.targetPerm i g.val).symm j₀) = j₀ :=
      Equiv.apply_symm_apply _ _
    simp only [PrimeGroups.act] at hj₀ ⊢
    rw [he]
    exact hj₀



theorem pending_edge_iff_inactive (S: LifespanAssignment P n) (i: Fin n)
    (g : P.BigGroup) (p : P.Prime g.val)
    (h0 : i.castSucc ∉ Q.activeVisits g p) (h1 : i.succ ∉ Q.activeVisits g p) :
    Q.pendingAfter g p (S g p) i.castSucc ↔
      Q.pendingBefore g p (S g p) i.succ := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [pendingAfter, pendingBefore]
  · simp only [pendingAfter, pendingBefore, h0, h1, not_false_eq_true,
      and_true]
    exact edge_cover_iff_aux i birth stop


theorem pendingAfter_not_active (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingAfter g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingAfter] at h
  · rw [he] at h
    simp only [pendingAfter] at h
    exact h.2.2
theorem pendingBefore_not_active (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val)
    (h : Q.pendingBefore g p (S g p) i) : i ∉ Q.activeVisits g p := by
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at h
    simp only [pendingBefore] at h
  · rw [he] at h
    simp only [pendingBefore] at h
    exact h.2.2

end ResiduePath
theorem SpanEdgeMemoryTask_proof: SpanEdgeMemoryTask := by
  intro F P J m n A Q S hValid hLife hk i g
  set i0 : Fin (n + 1) := i.castSucc with hi0
  set i1 : Fin (n + 1) := i.succ with hi1
  set off0 : ℤ := Q.offset i0 with hoff0
  set off1 : ℤ := Q.offset i1 with hoff1
  set delta : ℤ := Q.step i with hdelta
  have hOff : off1 = off0 + delta := residuePath_offset_succ Q i
  have hSrcInj : Function.Injective (Q.source i g.val) :=
    Q.source_injective hValid i g.val
  have hTgtInj : Function.Injective (Q.target i g.val) :=
    Q.target_injective hValid i g.val
  have hCompat : (A.pattern (Q.pattern i)).compatible (Q.source i) (Q.target i) :=
    (hValid.2 i).1
  have hBan : (A.pattern (Q.pattern i)).ban (Q.source i) (Q.target i) (Q.free i) :=
    (hValid.2 i).2
  set memAfter : P.Memory g.val := Q.memoryAfter S i0 g with hmemAfter
  set memBeforeNext : P.Memory g.val := Q.memoryBefore S i1 g with hmemBefore
  set store : Finset (Fin (J + F.ell)) := Q.storeSlots S i g with hstore
  set prom : Finset (Fin (J + F.ell)) := Q.promotionSlots S i g with hprom
  set Pafter : Finset (P.Prime g.val) := Q.pendingAfterPrimes S i0 g with hPafter
  set Pbefore : Finset (P.Prime g.val) := Q.pendingBeforePrimes S i1 g with hPbefore
  have hAfterNodup : (pendingPrimes memAfter).Nodup := by
    rw [hmemAfter, Q.pendingPrimes_memoryAfter]
    exact Finset.nodup _
  have hPrimeInj : Function.Injective
      (fun k : Fin memAfter.card => (memoryEntry memAfter k).1) :=
    memoryEntry_prime_injective memAfter hAfterNodup
  set srcEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.source i g.val, hSrcInj⟩ with hsrcEmb
  set tgtEmb : Fin (J + F.ell) ↪ P.Prime g.val := ⟨Q.target i g.val, hTgtInj⟩ with htgtEmb
  set StoreVals : Finset (P.Prime g.val) := store.map srcEmb with hStoreVals
  set PromVals : Finset (P.Prime g.val) := prom.map tgtEmb with hPromVals
  set f0 : P.Prime g.val → P.Particle g.val :=
    fun p => (⟨p, ((off0 - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) with hf0
  set f1 : P.Prime g.val → P.Particle g.val :=
    fun p => (⟨p, ((off1 - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) with hf1
  have hmemAfterEq : memAfter = Pafter.val.map f0 := Q.memoryAfter_eq_map S i0 g
  have hmemBeforeEq : memBeforeNext = Pbefore.val.map f1 := Q.memoryBefore_eq_map S i1 g
  set TR : TransferChoice (Q.stateAfter S (fun _ _ => 0) i0) :=
    Q.reconstructedTransferChoice S (fun _ _ => 0) i with hTR
  have hRdef : retrievedIndices TR g = Finset.univ.image (Q.promotionIndex S i g) := rfl
  have hPromMem : ∀ j : {j : Fin (J + F.ell) // j ∈ prom},
      Q.target i g.val j.val ∈ pendingPrimes memAfter :=
    fun j => Q.promotion_prime_mem S i g j
  have hPromSub : PromVals ⊆ Pafter := by
    intro p hp
    obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
    have hTgtMem : Q.target i g.val j ∈ Pafter :=
      (Finset.mem_filter.mp hjProm).2.2
    have heq' : Q.target i g.val j = p := heq
    rw [← heq']
    exact hTgtMem
  have hStoreSub : StoreVals ⊆ Pbefore := by
    intro p hp
    obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 :=
      (Finset.mem_filter.mp hjStore).2.2
    have hMem : Q.source i g.val j ∈ Pbefore := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hPend⟩
    have heq' : Q.source i g.val j = p := heq
    rw [← heq']
    exact hMem
  have hPromOfActive : ∀ p : P.Prime g.val,
      p ∈ Pafter → i1 ∈ Q.activeVisits g p → p ∈ PromVals := by
    intro p hPafterMem hActive
    obtain ⟨j, hjt⟩ := (Q.target_active_iff i g p).mpr hActive
    have hTgtMem : Q.target i g.val j ∈ Pafter := hjt ▸ hPafterMem
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq : Q.source i g.val j = Q.target i g.val j :=
        hCompat g.val j hSh
      rw [hjt] at hEq
      have hSrcActive : i0 ∈ Q.activeVisits g p := by
        rw [← hEq]
        exact Q.source_activeVisit i g j
      have hNot : i0 ∉ Q.activeVisits g p :=
        Q.pendingAfter_not_active S i0 g p (Finset.mem_filter.mp hPafterMem).2
      exact hNot hSrcActive
    have hjProm : j ∈ prom := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hNotShared, hTgtMem⟩
    apply Finset.mem_map.mpr
    exact ⟨j, hjProm, hjt⟩
  have hStoreOfActive : ∀ p : P.Prime g.val,
      p ∈ Pbefore → i0 ∈ Q.activeVisits g p → p ∈ StoreVals := by
    intro p hPbeforeMem hActive
    obtain ⟨j, hjs⟩ := (Q.source_active_iff i g p).mpr hActive
    have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 := by
      rw [hjs]
      exact (Finset.mem_filter.mp hPbeforeMem).2
    have hNotShared : ¬ (A.pattern (Q.pattern i)).shared g.val j := by
      intro hSh
      have hEq : Q.source i g.val j = Q.target i g.val j :=
        hCompat g.val j hSh
      rw [hjs] at hEq
      have hTgtActive : i1 ∈ Q.activeVisits g p := by
        rw [hEq]
        exact Q.target_activeVisit i g j
      have hNot : i1 ∉ Q.activeVisits g p :=
        Q.pendingBefore_not_active S i1 g p (Finset.mem_filter.mp hPbeforeMem).2
      exact hNot hTgtActive
    have hjStore : j ∈ store := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hNotShared, hPend⟩
    apply Finset.mem_map.mpr
    exact ⟨j, hjStore, hjs⟩
  have hPromIff : ∀ p : P.Prime g.val,
      p ∈ PromVals ↔ (p ∈ Pafter ∧ i1 ∈ Q.activeVisits g p) := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hp
      have hTgtEq : Q.target i g.val j = p := heq
      have hPafterMem : Q.target i g.val j ∈ Pafter :=
        (Finset.mem_filter.mp hjProm).2.2
      have hP : p ∈ Pafter := hTgtEq ▸ hPafterMem
      have hAct : i1 ∈ Q.activeVisits g p := hTgtEq ▸ Q.target_activeVisit i g j
      exact ⟨hP, hAct⟩
    · rintro ⟨hP, hAct⟩
      exact hPromOfActive p hP hAct
  have hStoreIff : ∀ p : P.Prime g.val,
      p ∈ StoreVals ↔ (p ∈ Pbefore ∧ i0 ∈ Q.activeVisits g p) := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hjStore, heq⟩ := Finset.mem_map.mp hp
      have hSrcEq : Q.source i g.val j = p := heq
      have hPend : Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i1 :=
        (Finset.mem_filter.mp hjStore).2.2
      have hP : p ∈ Pbefore := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hSrcEq ▸ hPend⟩
      have hAct : i0 ∈ Q.activeVisits g p := hSrcEq ▸ Q.source_activeVisit i g j
      exact ⟨hP, hAct⟩
    · rintro ⟨hP, hAct⟩
      exact hStoreOfActive p hP hAct
  have hPbeforeEq : Pbefore = (Pafter \ PromVals) ∪ StoreVals := by
    ext p
    constructor
    · intro hPmem
      have hPendBefore := (Finset.mem_filter.mp hPmem).2
      have hNot1 : i1 ∉ Q.activeVisits g p :=
        Q.pendingBefore_not_active S i1 g p hPendBefore
      by_cases h0 : i0 ∈ Q.activeVisits g p
      ·
        have hStoreMem := hStoreOfActive p hPmem h0
        exact Finset.mem_union.mpr (Or.inr hStoreMem)
      ·
        have hPendAfter : Q.pendingAfter g p (S g p) i0 :=
          (Q.pending_edge_iff_inactive S i g p h0 hNot1).mpr hPendBefore
        have hPafterMem : p ∈ Pafter := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hPendAfter⟩
        have hNotProm : p ∉ PromVals := by
          intro hProm
          obtain ⟨_, hAct⟩ := (hPromIff p).mp hProm
          exact hNot1 hAct
        have hSurv : p ∈ Pafter \ PromVals :=
          Finset.mem_sdiff.mpr ⟨hPafterMem, hNotProm⟩
        exact Finset.mem_union.mpr (Or.inl hSurv)
    · intro hMem
      rcases Finset.mem_union.mp hMem with hSurv | hStore
      ·
        have hPafterMem := (Finset.mem_sdiff.mp hSurv).1
        have hNotProm := (Finset.mem_sdiff.mp hSurv).2
        have hPendAfter := (Finset.mem_filter.mp hPafterMem).2
        have hNot0 : i0 ∉ Q.activeVisits g p :=
          Q.pendingAfter_not_active S i0 g p hPendAfter
        have hNot1 : i1 ∉ Q.activeVisits g p := by
          by_contra hAct
          exact hNotProm (hPromOfActive p hPafterMem hAct)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Q.pending_edge_iff_inactive S i g p hNot0 hNot1).mp hPendAfter⟩
      · exact hStoreSub hStore
  have hDisj : Disjoint (Pafter \ PromVals) StoreVals := by
    apply Finset.disjoint_left.mpr
    intro p hSurv hStore
    have hPafterMem := (Finset.mem_sdiff.mp hSurv).1
    have hPendAfter := (Finset.mem_filter.mp hPafterMem).2
    have hNot0 : i0 ∉ Q.activeVisits g p :=
      Q.pendingAfter_not_active S i0 g p hPendAfter
    obtain ⟨_, hAct⟩ := (hStoreIff p).mp hStore
    exact hNot0 hAct
  have hRetFilter : retrievedIndices TR g =
      Finset.univ.filter (fun k : Fin memAfter.card =>
        (memoryEntry memAfter k).1 ∈ PromVals) := by
    ext k
    constructor
    · intro hkMem
      obtain ⟨a, _, haEq⟩ := Finset.mem_image.mp (hRdef ▸ hkMem)
      have hPrimeEq : (memoryEntry memAfter k).1 = Q.target i g.val a.val := by
        rw [← haEq]
        exact Q.promotionIndex_spec S i g a
      have hProm : Q.target i g.val a.val ∈ PromVals := by
        apply Finset.mem_map.mpr
        exact ⟨a.val, a.property, rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hPrimeEq ▸ hProm⟩
    · intro hkMem
      have hkPrime : (memoryEntry memAfter k).1 ∈ PromVals :=
        (Finset.mem_filter.mp hkMem).2
      obtain ⟨j, hjProm, heq⟩ := Finset.mem_map.mp hkPrime
      have hi : (memoryEntry memAfter k).1 = Q.target i g.val j := heq.symm
      have hmemHp : Q.target i g.val j ∈ pendingPrimes memAfter :=
        Q.promotion_prime_mem S i g ⟨j, hjProm⟩
      have hUniq : Q.promotionIndex S i g ⟨j, hjProm⟩ = k :=
        primeIndex_unique memAfter hAfterNodup _ hmemHp k hi
      apply hRdef ▸ Finset.mem_image.mpr
      exact ⟨⟨j, hjProm⟩, Finset.mem_univ _, hUniq⟩
  have hEntryEq : ∀ k : Fin memAfter.card,
      memoryEntry memAfter k = f0 ((memoryEntry memAfter k).1) := by
    intro k
    have hmem := memoryEntry_mem memAfter k
    obtain ⟨p, hpPafter, heq⟩ := Q.memoryAfter_member_form S i0 g _ hmem
    have heqF0 : memoryEntry memAfter k = f0 p := by
      rw [heq]
    have hPrime : p = (memoryEntry memAfter k).1 := by
      rw [heqF0]
    calc memoryEntry memAfter k = f0 p := heqF0
      _ = f0 ((memoryEntry memAfter k).1) := by rw [← hPrime]
  set primeEmb : Fin memAfter.card ↪ P.Prime g.val :=
    ⟨fun k => (memoryEntry memAfter k).1, hPrimeInj⟩ with hprimeEmb
  have hUnivMap : Finset.univ.map primeEmb = Pafter := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, heq⟩
      have hPrimeMem : (memoryEntry memAfter k).1 ∈ Pafter := by
        have hpend : (memoryEntry memAfter k).1 ∈ pendingPrimes memAfter := by
          apply Multiset.mem_map.mpr
          exact ⟨memoryEntry memAfter k, memoryEntry_mem memAfter k, rfl⟩
        rw [Q.pendingPrimes_memoryAfter] at hpend
        exact hpend
      exact heq ▸ hPrimeMem
    · intro hPafterMem
      have hpend : p ∈ pendingPrimes memAfter := by
        rw [Q.pendingPrimes_memoryAfter]
        exact Finset.mem_val.mpr hPafterMem
      obtain ⟨k, hk⟩ := (pendingPrime_mem_iff memAfter p).mp hpend
      exact ⟨k, hk⟩
  have hRMap : (retrievedIndices TR g).map primeEmb = PromVals := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hkR, heq⟩ := Finset.mem_map.mp hp
      have hPrimeProm : (memoryEntry memAfter k).1 ∈ PromVals := by
        have hkMem : k ∈ Finset.univ.filter
            (fun k : Fin memAfter.card => (memoryEntry memAfter k).1 ∈ PromVals) := by
          rw [← hRetFilter]
          exact hkR
        exact (Finset.mem_filter.mp hkMem).2
      exact heq ▸ hPrimeProm
    · intro hPromMem
      have hPromMem' : p ∈ prom.map tgtEmb := hPromVals ▸ hPromMem
      obtain ⟨j, hjProm, heqTgt⟩ := Finset.mem_map.mp hPromMem'
      apply Finset.mem_map.mpr
      refine ⟨Q.promotionIndex S i g ⟨j, hjProm⟩, ?_, ?_⟩
      ·
        apply hRdef ▸ Finset.mem_image.mpr
        exact ⟨⟨j, hjProm⟩, Finset.mem_univ _, rfl⟩
      ·
        have hSpec := Q.promotionIndex_spec S i g ⟨j, hjProm⟩
        have heqTgt' : Q.target i g.val j = p := heqTgt
        have hEq : (memoryEntry memAfter (Q.promotionIndex S i g ⟨j, hjProm⟩)).1 = p :=
          hSpec.trans heqTgt'
        exact hEq
  have hMapSdiff : ((Finset.univ \ retrievedIndices TR g).map primeEmb) =
      ((Finset.univ.map primeEmb) \ ((retrievedIndices TR g).map primeEmb)) :=
    Finset.map_sdiff _ _
  have hSurvMap : (Finset.univ \ retrievedIndices TR g).map primeEmb =
      Pafter \ PromVals := by
    rw [hMapSdiff, hUnivMap, hRMap]
  have hEqMap : deleteMemoryIndices memAfter (retrievedIndices TR g) =
      ((Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter)) :=
    deleteMemoryIndices_eq_map _ _
  have hDeleteEq : deleteMemoryIndices memAfter (retrievedIndices TR g) =
      (Pafter \ PromVals).val.map f0 := by
    rw [hEqMap]
    have hMapEntry : ((Finset.univ \ retrievedIndices TR g).val.map (memoryEntry memAfter)) =
        (((Finset.univ \ retrievedIndices TR g).map primeEmb).val.map f0) := by
      have hmv : ((((Finset.univ \ retrievedIndices TR g).map primeEmb).val)) =
          (((Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb)) :=
        Finset.map_val _ _
      have hmm : ((((Finset.univ \ retrievedIndices TR g).val.map ⇑primeEmb).map f0)) =
          (((Finset.univ \ retrievedIndices TR g).val.map (f0 ∘ ⇑primeEmb))) :=
        Multiset.map_map _ _ _
      rw [hmv, hmm]
      apply Multiset.map_congr rfl
      intro k _
      exact hEntryEq k
    rw [hMapEntry, hSurvMap]
  have hTransSurv : translateMemory delta ((Pafter \ PromVals).val.map f0) =
      (Pafter \ PromVals).val.map f1 := by
    rw [translateMemory_map]
    apply Multiset.map_congr rfl
    intro p _
    have hZ : (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) + ((delta : ℤ):ZMod p.val) =
        (((off1 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) := by
      have e1 : off1 - Q.spanAnchor (S g p) = (off0 - Q.spanAnchor (S g p)) + delta := by
        linear_combination hOff
      rw [e1, Int.cast_add]
    show translateParticle delta (f0 p) = f1 p
    have e0 : f0 p = (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ :
        P.Particle g.val) := rfl
    have e1' : f1 p = (⟨p, (((off1 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ :
        P.Particle g.val) := rfl
    have et : translateParticle delta
        (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val)⟩ : P.Particle g.val) =
        (⟨p, (((off0 - Q.spanAnchor (S g p) : ℤ)):ZMod p.val) + ((delta : ℤ):ZMod p.val)⟩ :
          P.Particle g.val) := rfl
    rw [e0, e1', et]
    exact congrArg (fun r : ZMod p.val => (⟨p, r⟩ : P.Particle g.val)) hZ
  have hStoreResidue : ∀ j : Fin (J + F.ell),
      ((((off0 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
        ZMod (Q.source i g.val j).val)) = 0 :=
    fun j => Q.span_active_hit S hLife i0 g _ (Q.source_activeVisit i g j)
  have hStorePt : ∀ j ∈ store,
      translateParticle delta (⟨Q.source i g.val j, 0⟩ : P.Particle g.val) =
        f1 (Q.source i g.val j) := by
    intro j _
    have hHit := hStoreResidue j
    have hZj : (0 : ZMod (Q.source i g.val j).val) + ((delta : ℤ):ZMod _) =
        (((off1 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
          ZMod (Q.source i g.val j).val) := by
      rw [← hHit, ← Int.cast_add]
      congr 1
      linear_combination -hOff
    have e1' : f1 (Q.source i g.val j) =
        (⟨Q.source i g.val j,
          (((off1 - Q.spanAnchor (S g (Q.source i g.val j)) : ℤ)) :
            ZMod (Q.source i g.val j).val)⟩ : P.Particle g.val) := rfl
    have et : translateParticle delta
        (⟨Q.source i g.val j, 0⟩ : P.Particle g.val) =
        (⟨Q.source i g.val j, (0 : ZMod (Q.source i g.val j).val) + ((delta : ℤ):ZMod _)⟩ :
          P.Particle g.val) := rfl
    rw [et, e1']
    exact congrArg (fun r : ZMod (Q.source i g.val j).val =>
      (⟨Q.source i g.val j, r⟩ : P.Particle g.val)) hZj
  have hStoreTrans : translateMemory delta (storedMemory (Q.source i g.val) store) =
      StoreVals.val.map f1 := by
    rw [storedMemory_eq_map, translateMemory_map]
    have hSV : StoreVals.val = store.val.map ⇑srcEmb := Finset.map_val _ _
    have hmmS : ((store.val.map ⇑srcEmb).map f1) =
        (store.val.map (f1 ∘ ⇑srcEmb)) :=
      Multiset.map_map _ _ _
    rw [hStoreVals] at hSV
    rw [hSV, hmmS]
    apply Multiset.map_congr rfl
    intro j hj
    exact hStorePt j (Finset.mem_val.mp hj)
  have huVal : (Pafter \ PromVals).val + StoreVals.val = Pbefore.val := by
    rw [hPbeforeEq, Finset.union_val]
    apply Multiset.add_eq_union_iff_disjoint.mpr
    apply Multiset.disjoint_left.mpr
    intro p hp ht
    exact Finset.disjoint_left.mp hDisj hp ht
  rw [hmemBeforeEq, translateMemory_add, hDeleteEq, hTransSurv, hStoreTrans,
    ← Multiset.map_add, huVal]
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph

namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
theorem reconstructedHistory_valid_of_lifespans (S: LifespanAssignment P n)
    (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y : P.SmallResidues) (hy : Q.SmallCompatible y) :
    (Q.reconstructedHistory S hS y).Valid :=
  Q.reconstructedHistory_valid SpanEdgeMemoryTask_proof S hq hS hk y hy
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def pendingZeroCount {M: ℕ} (s: P.MemoryState M): ℕ :=
  ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card
theorem rawEdgeWeight_rho_factor (A: Model F P J m) (n: ℕ) (rho: ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J) (s t : P.MemoryState (J + F.ell))
    (c : TransferChoice s) :
    rawEdgeWeight A n rho ν u s t c =
      rho ^ (pendingZeroCount s + pendingZeroCount t) * rawEdgeWeight A n 1 ν u s t c := by
  simp only [rawEdgeWeight, pendingZeroCount, one_pow, mul_one]
  ring
theorem edgeChoiceCoefficient_rho_factor (A: Model F P J m) (n: ℕ)
    (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    edgeChoiceCoefficient A n rho theta i s t c =
      (rho ^ (pendingZeroCount s + pendingZeroCount t) : ℝ) *
        edgeChoiceCoefficient A n 1 theta i s t c := by
  dsimp only [edgeChoiceCoefficient]
  have he := rawEdgeWeight_rho_factor A n rho (A.pattern c.2.2.1) c.2.2.2.1
    (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2
  rw [he]
  simp only [pendingZeroCount, permuteActive, Complex.ofReal_mul]
  ring
theorem interleaved_product {R: Type*} [CommMonoid R] (n: ℕ)
    (u v g : Fin (n + 1) → R) (e : Fin n → R) (hu : u 0 = 1) (hv : v (Fin.last n) = 1) :
    (∏ i, g i) * (∏ i : Fin n, v i.castSucc * e i * u i.succ) =
      (∏ i, u i * g i * v i) * (∏ i, e i) := by
  have hU : (∏ i, u i) = ∏ i : Fin n, u i.succ := by
    rw [Fin.prod_univ_succ, hu, one_mul]
  have hV : (∏ i, v i) = ∏ i : Fin n, v i.castSucc := by
    rw [Fin.prod_univ_castSucc, hv, mul_one]
  simp only [Finset.prod_mul_distrib]
  rw [hU, hV]
  ac_rfl
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
end MemoryHistory
end Erdos821.S2Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
