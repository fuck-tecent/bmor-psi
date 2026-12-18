import Conjectures.TriangleLogSaving.Pc04.KernExplicit
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
import Mathlib.NumberTheory.Chebyshev

namespace Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section

/-! ### Part 1: Elementary summation, integral, and norm inequalities -/

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    have h1 : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma norm_add5_sq_le (a b c d e : ℂ) :
    ‖a + b + c + d + e‖ ^ 2 ≤ 5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
  have htri : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
    have h1 := norm_add_le (a + b + c + d) e
    have h2 := norm_add_le (a + b + c) d
    have h3 := norm_add_le (a + b) c
    have h4 := norm_add_le a b
    linarith
  have hsq : ‖a + b + c + d + e‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖) ^ 2 ≤
      5 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 + ‖e‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
      sq_nonneg (‖a‖ - ‖e‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
      sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖c‖ - ‖d‖), sq_nonneg (‖c‖ - ‖e‖),
      sq_nonneg (‖d‖ - ‖e‖)]
  linarith

private lemma sum_vonMangoldt_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, Λ n) ≤ 6 * (N : ℝ) := by
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc]
    simp only [Nat.floor_natCast]
    have hsp : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsp, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [← hpsi]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (Nat.cast_nonneg N)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_exp_neg_nat {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) ≤ 1 / (1 - Real.exp (-r)) := by
  have hq_pos : 0 < Real.exp (-r) := Real.exp_pos _
  have hq_lt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrew : ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) =
      ∑ k ∈ Finset.range M, (Real.exp (-r)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hrew, geom_sum_eq hq_lt1.ne]
  have h1 : 1 - Real.exp (-r) ^ M ≤ 1 := by linarith [pow_nonneg hq_pos.le M]
  have hden : 0 < 1 - Real.exp (-r) := by linarith
  have heq : (Real.exp (-r) ^ M - 1) / (Real.exp (-r) - 1) =
      (1 - Real.exp (-r) ^ M) / (1 - Real.exp (-r)) := by
    field_simp [hden.ne', (show Real.exp (-r) - 1 ≠ 0 by linarith)]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right h1 hden.le

private lemma linear_exp_decay {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-r * u) ≤ (1 + 2 / r) * Real.exp (-(r / 2) * u) := by
  have h1 : 1 + (r / 2) * u ≤ Real.exp ((r / 2) * u) := by
    linarith [Real.add_one_le_exp ((r / 2) * u)]
  have h2 : u * Real.exp (-(r / 2) * u) ≤ 2 / r := by
    rw [show -(r / 2) * u = -((r / 2) * u) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hr]
    nlinarith
  have h3 : (1 + u) * Real.exp (-(r / 2) * u) ≤ 1 + 2 / r := by
    have he1 : Real.exp (-(r / 2) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [show (1 + u) * Real.exp (-(r / 2) * u) =
      Real.exp (-(r / 2) * u) + u * Real.exp (-(r / 2) * u) by ring]
  calc
    (1 + u) * Real.exp (-r * u)
      = ((1 + u) * Real.exp (-(r / 2) * u)) * Real.exp (-(r / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (1 + 2 / r) * Real.exp (-(r / 2) * u) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

private lemma sum_shift_linear_exp {r : ℝ} (hr : 0 < r) {L : ℝ} (hL : 0 ≤ L) (M : ℕ) :
    ∑ k ∈ Finset.range M,
      (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|) ≤
      2 * (1 + 2 / r) / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep : 0 < r * Real.log 2 / 2 := by positivity
  let k0 : ℕ := ⌊L / Real.log 2⌋₊
  have hk0_le : (k0 : ℝ) * Real.log 2 ≤ L := by
    have h := Nat.floor_le (show 0 ≤ L / Real.log 2 by positivity)
    exact (le_div_iff₀ hl2).mp h
  have hk0_gt : L < ((k0 : ℝ) + 1) * Real.log 2 := by
    have h := Nat.lt_floor_add_one (L / Real.log 2)
    exact (div_lt_iff₀ hl2).mp h
  have hpt : ∀ k : ℕ,
      (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|) ≤
      (1 + 2 / r) * Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) :=
    fun k => linear_exp_decay hr (abs_nonneg _)
  have hle_split :
      ∑ k ∈ Finset.range M, Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
      2 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => k ≤ k0)]
    have hlo : ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
        Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
      have hterm : ∀ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
          Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
          Real.exp (-(r * Real.log 2 / 2) * ((k0 - k : ℕ) : ℝ)) := by
        intro k hk
        have hle : k ≤ k0 := (Finset.mem_filter.mp hk).2
        have hsub : ((k0 - k : ℕ) : ℝ) = (k0 : ℝ) - (k : ℝ) := Nat.cast_sub hle
        have habs : ((k0 - k : ℕ) : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
          rw [hsub]
          have h1 : ((k0 : ℝ) - (k : ℝ)) * Real.log 2 ≤ L - (k : ℝ) * Real.log 2 := by
            nlinarith
          have h2 : L - (k : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
            have := neg_le_abs ((k : ℝ) * Real.log 2 - L)
            linarith
          linarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hinj : ∀ a ∈ (Finset.range M).filter (fun k => k ≤ k0),
          ∀ b ∈ (Finset.range M).filter (fun k => k ≤ k0),
            k0 - a = k0 - b → a = b := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hmaps : ((Finset.range M).filter (fun k => k ≤ k0)).image (fun k => k0 - k) ⊆
          Finset.range (k0 + 1) := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hk' := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      calc
        ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
            Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|)
          ≤ ∑ k ∈ (Finset.range M).filter (fun k => k ≤ k0),
              Real.exp (-(r * Real.log 2 / 2) * ((k0 - k : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ d ∈ ((Finset.range M).filter (fun k => k ≤ k0)).image (fun k => k0 - k),
              Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            (Finset.sum_image (f := fun d : ℕ => Real.exp (-(r * Real.log 2 / 2) * (d : ℝ))) hinj).symm
        _ ≤ ∑ d ∈ Finset.range (k0 + 1), Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ 1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := sum_exp_neg_nat hstep (k0 + 1)
    have hhi : ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
        Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := by
      have hterm : ∀ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
          Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) ≤
          Real.exp (-(r * Real.log 2 / 2) * ((k - (k0 + 1) : ℕ) : ℝ)) := by
        intro k hk
        have hgt : k0 + 1 ≤ k := by have := (Finset.mem_filter.mp hk).2; omega
        have hsub : ((k - (k0 + 1) : ℕ) : ℝ) = (k : ℝ) - ((k0 : ℝ) + 1) := by
          rw [Nat.cast_sub hgt]; push_cast; ring
        have habs : ((k - (k0 + 1) : ℕ) : ℝ) * Real.log 2 ≤ |(k : ℝ) * Real.log 2 - L| := by
          rw [hsub]
          have h1 : ((k : ℝ) - ((k0 : ℝ) + 1)) * Real.log 2 ≤ (k : ℝ) * Real.log 2 - L := by
            nlinarith
          exact h1.trans (le_abs_self _)
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hinj : ∀ a ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
          ∀ b ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
            a - (k0 + 1) = b - (k0 + 1) → a = b := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
      have hmaps : ((Finset.range M).filter (fun k => ¬ k ≤ k0)).image (fun k => k - (k0 + 1)) ⊆
          Finset.range M := by
        intro d hd
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        have hkM := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_range.mpr (by omega)
      calc
        ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
            Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|)
          ≤ ∑ k ∈ (Finset.range M).filter (fun k => ¬ k ≤ k0),
              Real.exp (-(r * Real.log 2 / 2) * ((k - (k0 + 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ∑ d ∈ ((Finset.range M).filter (fun k => ¬ k ≤ k0)).image (fun k => k - (k0 + 1)),
              Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            (Finset.sum_image (f := fun d : ℕ => Real.exp (-(r * Real.log 2 / 2) * (d : ℝ))) hinj).symm
        _ ≤ ∑ d ∈ Finset.range M, Real.exp (-(r * Real.log 2 / 2) * (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => (Real.exp_pos _).le)
        _ ≤ 1 / (1 - Real.exp (-(r * Real.log 2 / 2))) := sum_exp_neg_nat hstep M
    linarith [show (2 : ℝ) / (1 - Real.exp (-(r * Real.log 2 / 2))) =
      1 / (1 - Real.exp (-(r * Real.log 2 / 2))) +
        1 / (1 - Real.exp (-(r * Real.log 2 / 2))) by ring]
  calc
    ∑ k ∈ Finset.range M,
        (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-r * |(k : ℝ) * Real.log 2 - L|)
      ≤ ∑ k ∈ Finset.range M, (1 + 2 / r) * Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (1 + 2 / r) * ∑ k ∈ Finset.range M, Real.exp (-(r / 2) * |(k : ℝ) * Real.log 2 - L|) := by
        rw [Finset.mul_sum]
    _ ≤ (1 + 2 / r) * (2 / (1 - Real.exp (-(r * Real.log 2 / 2)))) :=
        mul_le_mul_of_nonneg_left hle_split (by positivity)
    _ = 2 * (1 + 2 / r) / (1 - Real.exp (-(r * Real.log 2 / 2))) := by ring

private lemma sum_int_linear_exp (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|) ≤ 20 := by
  have h1 : ∀ k : ℤ,
      (1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|) ≤ 3 * Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) := by
    intro k
    have h := linear_exp_decay (r := (1 : ℝ)) (u := |(k : ℝ)|) zero_lt_one (abs_nonneg _)
    simpa only [neg_mul, one_mul, div_one, show (1 : ℝ) + 2 = 3 by norm_num] using h
  have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
      (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)) := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h0 : 0 ≤ k
    · left; exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · right; exact ⟨(-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  have hpos_sum : ∑ m ∈ Finset.range (N + 1), Real.exp (-(1 / 2 : ℝ) * (m : ℝ)) ≤ 3 := by
    have h := sum_exp_neg_nat (r := (1 / 2 : ℝ)) (by norm_num) (N + 1)
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hge
      linarith [show ((3 / 2 : ℝ))⁻¹ = 2 / 3 by norm_num]
    have hinv : 1 / (1 - Real.exp (-(1 / 2 : ℝ))) ≤ 3 := by
      rw [div_le_iff₀ (by linarith [Real.exp_pos (-(1 / 2 : ℝ))])]
      linarith
    exact h.trans hinv
  have ha : ∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)),
      Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) =
      ∑ m ∈ Finset.range (N + 1), Real.exp (-(1 / 2 : ℝ) * (m : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun m _ => by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  have hb : ∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
      Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) =
      ∑ m ∈ Finset.range (N + 1), Real.exp (-(1 / 2 : ℝ) * (m : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
    refine Finset.sum_congr rfl fun m _ => by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  have hu : ∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
      Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) ≤
      (∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)),
        Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|)) +
      ∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
        Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) := by
    have h := Finset.sum_union_inter
      (s₁ := (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)))
      (s₂ := (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)))
      (f := fun k : ℤ => Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|))
    have hnn : 0 ≤ ∑ k ∈ (Finset.range (N + 1)).image (fun m : ℕ => (m : ℤ)) ∩
        (Finset.range (N + 1)).image (fun m : ℕ => -(m : ℤ)),
        Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    linarith
  calc
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)
      ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 3 * Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = 3 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|) := by
        rw [Finset.mul_sum]
    _ ≤ 3 * (3 + 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsplit
          (f := fun k : ℤ => Real.exp (-(1 / 2 : ℝ) * |(k : ℝ)|))
          (fun _ _ _ => (Real.exp_pos _).le)
        linarith
    _ ≤ 20 := by norm_num

private lemma integral_inv_one_add_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + s) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => -1 / (1 + t)) ((1 : ℝ) / (1 + x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
    have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + t) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.1])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show -1 / (1 + T) - -1 / (1 + (0 : ℝ)) = 1 - 1 / (1 + T) by ring]

private lemma integral_inv_one_add_sub_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + (T - s)) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => 1 / (1 + (T - t))) ((1 : ℝ) / (1 + (T - x)) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + (T - x) ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (T - t)) (-1) x := by
      have h1 : HasDerivAt (fun t : ℝ => T - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub T
      simpa using h1.const_add (1 : ℝ)
    have h := (hasDerivAt_const x (1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + (T - t)) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.2])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show 1 / (1 + (T - T)) - 1 / (1 + (T - (0 : ℝ))) = 1 - 1 / (1 + T) by ring]

private lemma integrableOn_inv_one_add_sq_Ioi :
    IntegrableOn (fun u : ℝ => (1 : ℝ) / (1 + u) ^ 2) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) (Ioi (0 : ℝ)) := by
    have h := (integrable_inv_one_add_sq).integrableOn (s := Ioi (0 : ℝ))
    simpa only [one_div] using h
  have hcont : ContinuousOn (fun u : ℝ => (1 : ℝ) / (1 + u) ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun u hu => by
      change (1 + u) ^ 2 ≠ 0
      exact pow_ne_zero 2 (by linarith [show (0 : ℝ) < u from hu])
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private lemma integral_inv_one_add_sq_Ioi :
    (∫ u in Ioi (0 : ℝ), (1 : ℝ) / (1 + u) ^ 2) = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -1 / (1 + t)) ((1 : ℝ) / (1 + x) ^ 2) x := by
    intro x hx
    have hne : (1 : ℝ) + x ≠ 0 := by linarith [show (0 : ℝ) ≤ x from hx]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
    have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have htend : Tendsto (fun t : ℝ => -1 / (1 + t)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ => (1 : ℝ) + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
    exact tendsto_const_nhds.div_atTop hadd
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrableOn_inv_one_add_sq_Ioi htend]
  norm_num

/-! ### Part 2: Prime-side `L^2` bound via Montgomery-Vaughan 1974 -/

private def coeff (L : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Λ n * hKern L (Real.log n) / Real.sqrt n : ℝ) : ℂ)

private lemma dirTerm_eq_coeff (L s : ℝ) {n : ℕ} (hn : n ≠ 0) :
    dirTerm L s n = coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I)) := by
  simp [dirTerm, coeff, hn]

private lemma norm_nat_cpow_imag {n : ℕ} (hn : n ≠ 0) (s : ℝ) :
    ‖(n : ℂ) ^ (-(s : ℂ) * Complex.I)‖ = 1 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hnpos.le]
  have hre : (((Real.log n : ℝ) : ℂ) * (-(s : ℂ) * Complex.I)).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero]

private lemma coeff_sq_sum_le :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, ‖coeff L n‖ ^ 2) ≤ C1 * (L + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cblk : ℝ := 2 * (1 + 2 / (4 : ℝ)) / (1 - Real.exp (-(4 * Real.log 2 / 2)))
  have hden_pos : 0 < 1 - Real.exp (-(4 * Real.log 2 / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(4 * Real.log 2 / 2) < 0)]
  have hCblk_pos : 0 < Cblk := by unfold Cblk; positivity
  refine ⟨19200 * Cblk, by positivity, fun L hL N _ => ?_⟩
  let K : ℕ := Nat.log 2 N + 1
  have hmaps : ∀ n ∈ Finset.Icc 1 N, Nat.log 2 n ∈ Finset.range K := by
    intro n hn
    have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle))
  calc
    ∑ n ∈ Finset.Icc 1 N, ‖coeff L n‖ ^ 2
      = ∑ k ∈ Finset.range K,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k), ‖coeff L n‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range K,
          19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
            Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let B := (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k)
        have hB_sub : B ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hlt : n < 2 ^ (k + 1) := by
            rw [← hkn]
            exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          exact Finset.mem_Icc.mpr ⟨hn1, hlt.le⟩
        have hterm : ∀ n ∈ B,
            ‖coeff L n‖ ^ 2 ≤
            Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
              (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hn0 : n ≠ 0 := by omega
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hlo : (2 : ℝ) ^ k ≤ (n : ℝ) := by
            rw [← hkn]
            exact_mod_cast Nat.pow_log_le_self 2 hn0
          have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have hlt : n < 2 ^ (k + 1) := by
              rw [← hkn]
              exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
            exact_mod_cast hlt.le
          have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log n := by
            have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hlo
            rwa [Real.log_pow] at h
          have hlog_hi : Real.log n ≤ ((k : ℝ) + 1) * Real.log 2 := by
            have h := Real.log_le_log hnpos hhi
            rw [Real.log_pow] at h
            simpa [Nat.cast_add, Nat.cast_one] using h
          have hlog_gap : |(k : ℝ) * Real.log 2 - L| - Real.log 2 ≤ |Real.log n - L| := by
            have h1 : |Real.log n - (k : ℝ) * Real.log 2| ≤ Real.log 2 := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            have h2 := abs_sub_le ((k : ℝ) * Real.log 2) (Real.log n) L
            rw [abs_sub_comm ((k : ℝ) * Real.log 2) (Real.log n)] at h2
            linarith
          have hlog_le_prod : Real.log n ≤ (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) := by
            have hlog2_le1 : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (k : ℝ) * Real.log 2 - L ≤ |(k : ℝ) * Real.log 2 - L| := le_abs_self _
            nlinarith [abs_nonneg ((k : ℝ) * Real.log 2 - L)]
          have hh_sq : |hKern L (Real.log n)| ^ 2 ≤
              1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
            have h1 := hKern_abs_le (u := Real.log n) hL
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            have h3 : (10 * Real.exp (-2 * |Real.log n - L|)) ^ 2 =
                100 * Real.exp (-4 * |Real.log n - L|) := by
              rw [mul_pow, ← Real.exp_nat_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
              congr 2
              push_cast
              ring
            have h4 : Real.exp (-4 * |Real.log n - L|) ≤
                16 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
              have h16 : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
                rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
                    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
                norm_num
              rw [h16, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            nlinarith
          have hnorm_sq : ‖coeff L n‖ ^ 2 = (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2 / (n : ℝ) := by
            simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt hnpos.le]
          rw [hnorm_sq]
          have hlam : (Λ n) ^ 2 ≤ Λ n * Real.log n := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log
              ArithmeticFunction.vonMangoldt_nonneg
          calc
            (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2 / (n : ℝ)
              ≤ (Λ n * Real.log n) * (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) /
                  (2 : ℝ) ^ k := by
                have hnum : (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2 ≤
                    (Λ n * Real.log n) * (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) :=
                  mul_le_mul hlam hh_sq (sq_nonneg _)
                    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                      (Real.log_nonneg (by exact_mod_cast hn1)))
                exact (div_le_div_of_nonneg_right hnum hnpos.le).trans
                  (div_le_div_of_nonneg_left
                    (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                      (Real.log_nonneg (by exact_mod_cast hn1))) (by positivity))
                    (by positivity) hlo)
            _ ≤ (Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|))) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hlog_le_prod ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k) := by ring
        have hsum_lam : ∑ n ∈ B, Λ n ≤ 12 * (2 : ℝ) ^ k := by
          have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n) hB_sub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          have hch := sum_vonMangoldt_Icc_le (2 ^ (k + 1))
          have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
            push_cast; rw [pow_succ]; ring
          linarith
        calc
          ∑ n ∈ B, ‖coeff L n‖ ^ 2
            ≤ ∑ n ∈ B, Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k) :=
              Finset.sum_le_sum hterm
          _ = (∑ n ∈ B, Λ n) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k) := by
              rw [← Finset.sum_mul]
          _ ≤ (12 * (2 : ℝ) ^ k) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hsum_lam (by positivity)
          _ = 19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
              have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [h2k]
              ring
    _ = (19200 * (L + 1)) * ∑ k ∈ Finset.range K,
          (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (19200 * (L + 1)) * Cblk :=
        mul_le_mul_of_nonneg_left (sum_shift_linear_exp (r := 4) (by norm_num) hL K)
          (by positivity)
    _ = (19200 * Cblk) * (L + 1) := by ring

private lemma coeff_weighted_sq_sum_le :
    ∃ C2 : ℝ, 0 < C2 ∧ ∀ L : ℝ, 0 ≤ L → ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff L n‖ ^ 2) ≤ C2 * Real.exp L * (L + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cblk : ℝ := 2 * (1 + 2 / (3 : ℝ)) / (1 - Real.exp (-(3 * Real.log 2 / 2)))
  have hden_pos : 0 < 1 - Real.exp (-(3 * Real.log 2 / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -(3 * Real.log 2 / 2) < 0)]
  have hCblk_pos : 0 < Cblk := by unfold Cblk; positivity
  refine ⟨19200 * Cblk, by positivity, fun L hL N _ => ?_⟩
  let K : ℕ := Nat.log 2 N + 1
  have hmaps : ∀ n ∈ Finset.Icc 1 N, Nat.log 2 n ∈ Finset.range K := by
    intro n hn
    have hle : n ≤ N := (Finset.mem_Icc.mp hn).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hle))
  calc
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖coeff L n‖ ^ 2
      = ∑ k ∈ Finset.range K,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k), (n : ℝ) * ‖coeff L n‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ k ∈ Finset.range K,
          19200 * Real.exp L * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
            Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let B := (Finset.Icc 1 N).filter (fun n => Nat.log 2 n = k)
        have hB_sub : B ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hlt : n < 2 ^ (k + 1) := by
            rw [← hkn]
            exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          exact Finset.mem_Icc.mpr ⟨hn1, hlt.le⟩
        have hterm : ∀ n ∈ B,
            (n : ℝ) * ‖coeff L n‖ ^ 2 ≤
            Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
              (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by
          intro n hn
          obtain ⟨hnI, hkn⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
          have hn0 : n ≠ 0 := by omega
          have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hlo : (2 : ℝ) ^ k ≤ (n : ℝ) := by
            rw [← hkn]
            exact_mod_cast Nat.pow_log_le_self 2 hn0
          have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            have hlt : n < 2 ^ (k + 1) := by
              rw [← hkn]
              exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
            exact_mod_cast hlt.le
          have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log n := by
            have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hlo
            rwa [Real.log_pow] at h
          have hlog_hi : Real.log n ≤ ((k : ℝ) + 1) * Real.log 2 := by
            have h := Real.log_le_log hnpos hhi
            rw [Real.log_pow] at h
            simpa [Nat.cast_add, Nat.cast_one] using h
          have hlog_gap : |(k : ℝ) * Real.log 2 - L| - Real.log 2 ≤ |Real.log n - L| := by
            have h1 : |Real.log n - (k : ℝ) * Real.log 2| ≤ Real.log 2 := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            have h2 := abs_sub_le ((k : ℝ) * Real.log 2) (Real.log n) L
            rw [abs_sub_comm ((k : ℝ) * Real.log 2) (Real.log n)] at h2
            linarith
          have hlog_le_prod : Real.log n ≤ (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) := by
            have hlog2_le1 : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : (k : ℝ) * Real.log 2 - L ≤ |(k : ℝ) * Real.log 2 - L| := le_abs_self _
            nlinarith [abs_nonneg ((k : ℝ) * Real.log 2 - L)]
          have hh_sq : |hKern L (Real.log n)| ^ 2 ≤
              1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
            have h1 := hKern_abs_le (u := Real.log n) hL
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            have h3 : (10 * Real.exp (-2 * |Real.log n - L|)) ^ 2 =
                100 * Real.exp (-4 * |Real.log n - L|) := by
              rw [mul_pow, ← Real.exp_nat_mul, show (10 : ℝ) ^ 2 = 100 by norm_num]
              congr 2
              push_cast
              ring
            have h4 : Real.exp (-4 * |Real.log n - L|) ≤
                16 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) := by
              have h16 : (16 : ℝ) = Real.exp (4 * Real.log 2) := by
                rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
                    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
                norm_num
              rw [h16, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            nlinarith
          have hnorm_sq : (n : ℝ) * ‖coeff L n‖ ^ 2 = (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2 := by
            simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt hnpos.le]
            field_simp [hnpos.ne']
          rw [hnorm_sq]
          have hlam : (Λ n) ^ 2 ≤ Λ n * Real.log n := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log
              ArithmeticFunction.vonMangoldt_nonneg
          calc
            (Λ n) ^ 2 * |hKern L (Real.log n)| ^ 2
              ≤ (Λ n * Real.log n) * (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) :=
                mul_le_mul hlam hh_sq (sq_nonneg _)
                  (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
                    (Real.log_nonneg (by exact_mod_cast hn1)))
            _ ≤ (Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|))) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hlog_le_prod ArithmeticFunction.vonMangoldt_nonneg)
                  (by positivity)
            _ = Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                  (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by ring
        have hsum_lam : ∑ n ∈ B, Λ n ≤ 12 * (2 : ℝ) ^ k := by
          have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n) hB_sub
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          have hch := sum_vonMangoldt_Icc_le (2 ^ (k + 1))
          have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
            push_cast; rw [pow_succ]; ring
          linarith
        have h2k_exp : (2 : ℝ) ^ k * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|) ≤
            Real.exp L * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
          have h2e : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [h2e, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h1 : (k : ℝ) * Real.log 2 - L ≤ |(k : ℝ) * Real.log 2 - L| := le_abs_self _
          linarith
        calc
          ∑ n ∈ B, (n : ℝ) * ‖coeff L n‖ ^ 2
            ≤ ∑ n ∈ B, Λ n * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) :=
              Finset.sum_le_sum hterm
          _ = (∑ n ∈ B, Λ n) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) := by
              rw [← Finset.sum_mul]
          _ ≤ (12 * (2 : ℝ) ^ k) * ((L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (1600 * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|))) :=
              mul_le_mul_of_nonneg_right hsum_lam (by positivity)
          _ = 19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                ((2 : ℝ) ^ k * Real.exp (-4 * |(k : ℝ) * Real.log 2 - L|)) := by ring
          _ ≤ 19200 * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                (Real.exp L * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|)) :=
              mul_le_mul_of_nonneg_left h2k_exp (by positivity)
          _ = 19200 * Real.exp L * (L + 1) * (1 + |(k : ℝ) * Real.log 2 - L|) *
                Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by ring
    _ = (19200 * Real.exp L * (L + 1)) * ∑ k ∈ Finset.range K,
          (1 + |(k : ℝ) * Real.log 2 - L|) * Real.exp (-3 * |(k : ℝ) * Real.log 2 - L|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (19200 * Real.exp L * (L + 1)) * Cblk :=
        mul_le_mul_of_nonneg_left (sum_shift_linear_exp (r := 3) (by norm_num) hL K)
          (by positivity)
    _ = (19200 * Cblk) * Real.exp L * (L + 1) := by ring

private lemma coeff_norm_summable {L : ℝ} (hL : 0 ≤ L) :
    Summable (fun n : ℕ => ‖coeff L n‖) := by
  have hdom : Summable (fun n : ℕ => (20 * Real.exp (2 * L)) * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
  by_cases hn0 : n = 0
  · simp [coeff, hn0]
  · by_cases hn1 : n = 1
    · subst hn1
      simp [coeff, hKern_zero]
      positivity
    · have hn2 : 2 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hh := hKern_exp_decay hL hlog_pos
      have hexp_log : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [show -2 * Real.log (n : ℝ) = -((2 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnpos, one_div]
      rw [hexp_log] at hh
      have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hnpos)
        rw [Real.log_sqrt hnpos.le] at h1
        linarith
      simp only [coeff, ite_eq_right hn0, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
      calc
        Λ n * |hKern L (Real.log n)| / Real.sqrt n
          ≤ (2 * Real.sqrt n) * (10 * Real.exp (2 * L) * (1 / (n : ℝ) ^ 2)) / Real.sqrt n := by
            refine div_le_div_of_nonneg_right ?_ hsqpos.le
            exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans hlog_sq) hh
              (abs_nonneg _) (by positivity)
        _ = (20 * Real.exp (2 * L)) * (1 / (n : ℝ) ^ 2) := by
            field_simp [hsqpos.ne']
            ring

private lemma prime_L2_bound :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ L T : ℝ, 0 ≤ L → 0 < T →
      IntegrableOn (fun s : ℝ => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) (Icc 0 T) ∧
      (∫ s in Icc (0 : ℝ) T, ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) ≤ Cp * (T + Real.exp L) * (L + 1) := by
  obtain ⟨Cmv, hCmv, hMV⟩ := Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
  obtain ⟨C1, hC1, hS1⟩ := coeff_sq_sum_le
  obtain ⟨C2, hC2, hS2⟩ := coeff_weighted_sq_sum_le
  refine ⟨max C1 (Cmv * C2), by positivity, fun L T hL hT => ?_⟩
  let P : ℕ → ℝ → ℂ := fun N s =>
    ∑ n ∈ Finset.Icc 1 (N + 1), coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I))
  let Plim : ℝ → ℂ := fun s => ∑' n : ℕ, dirTerm L s n
  let M : ℝ := ∑' n : ℕ, ‖coeff L n‖
  have hcsum := coeff_norm_summable hL
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hP_eq_range : ∀ N s, P N s = ∑ n ∈ Finset.range (N + 2), dirTerm L s n := by
    intro N s
    have hsp : Finset.range (N + 2) = insert 0 (Finset.Icc 1 (N + 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : dirTerm L s 0 = 0 := by simp [dirTerm]
    rw [hsp, Finset.sum_insert (by simp), h0, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    exact (dirTerm_eq_coeff L s hn0).symm
  have htend : ∀ s : ℝ, Tendsto (fun N : ℕ => ‖P N s‖ ^ 2) atTop (𝓝 (‖Plim s‖ ^ 2)) := by
    intro s
    have hnorm_eq : ∀ n : ℕ, ‖dirTerm L s n‖ = ‖coeff L n‖ := by
      intro n
      by_cases hn : n = 0
      · simp [dirTerm, coeff, hn]
      · rw [dirTerm_eq_coeff L s hn, norm_mul, norm_nat_cpow_imag hn, mul_one]
    have hs_sum : Summable (dirTerm L s) :=
      Summable.of_norm (by simpa only [hnorm_eq] using hcsum)
    have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, dirTerm L s n) atTop (𝓝 (Plim s)) :=
      hs_sum.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ => P N s) atTop (𝓝 (Plim s)) :=
      (hlim1.comp (tendsto_add_atTop_nat 2)).congr fun N => (hP_eq_range N s).symm
    exact (hlim2.norm).pow 2
  have hcont_P : ∀ N : ℕ, Continuous (fun s : ℝ => ‖P N s‖ ^ 2) := by
    intro N
    have hc : Continuous (P N) := by
      refine continuous_finset_sum' _ _ fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      refine continuous_const.mul ?_
      have heq : (fun s : ℝ => (n : ℂ) ^ (-(s : ℂ) * Complex.I)) =
          fun s : ℝ => Complex.exp (Complex.log (n : ℂ) * (-(s : ℂ) * Complex.I)) := by
        ext s; exact Complex.cpow_def_of_ne_zero hne _
      rw [heq]
      fun_prop
    exact hc.norm.pow 2
  have hmeas_lim : AEStronglyMeasurable (fun s : ℝ => ‖Plim s‖ ^ 2) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (hcont_P N).aestronglyMeasurable) (ae_of_all _ htend)
  have hbd_P : ∀ N : ℕ, ∀ s : ℝ, ‖‖P N s‖ ^ 2‖ ≤ M ^ 2 := by
    intro N s
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hleM : ‖P N s‖ ≤ M := by
      calc
        ‖P N s‖
          ≤ ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n * ((n : ℂ) ^ (-(s : ℂ) * Complex.I))‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n‖ := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
            rw [norm_mul, norm_nat_cpow_imag hn0, mul_one]
        _ ≤ M := hcsum.sum_le_tsum (Finset.Icc 1 (N + 1)) (fun _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hleM 2
  have hbound_int : IntegrableOn (fun _ : ℝ => M ^ 2) (Icc (0 : ℝ) T) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint_lim : IntegrableOn (fun s : ℝ => ‖Plim s‖ ^ 2) (Icc 0 T) := by
    refine hbound_int.mono' hmeas_lim (ae_of_all _ fun s => ?_)
    exact le_of_tendsto (htend s).norm (Filter.Eventually.of_forall fun N => hbd_P N s)
  have htend_int : Tendsto (fun N : ℕ => ∫ s in Icc (0 : ℝ) T, ‖P N s‖ ^ 2) atTop
      (𝓝 (∫ s in Icc (0 : ℝ) T, ‖Plim s‖ ^ 2)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun N => (hcont_P N).aestronglyMeasurable) hbound_int
      (fun N => ae_of_all _ fun s => hbd_P N s) (ae_of_all _ htend)
  refine ⟨hint_lim, le_of_tendsto htend_int (Filter.Eventually.of_forall fun N => ?_)⟩
  have hmv := (abs_le.mp (hMV T hT (N + 1) (Nat.succ_pos N) (coeff L))).2
  have hs1 := hS1 L hL (N + 1) (Nat.succ_pos N)
  have hs2 := hS2 L hL (N + 1) (Nat.succ_pos N)
  have hmax1 : C1 ≤ max C1 (Cmv * C2) := le_max_left _ _
  have hmax2 : Cmv * C2 ≤ max C1 (Cmv * C2) := le_max_right _ _
  have hL1 : 0 ≤ L + 1 := by linarith
  have hexp_nn : 0 ≤ Real.exp L := (Real.exp_pos L).le
  have h1 : T * ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n‖ ^ 2 ≤
      max C1 (Cmv * C2) * T * (L + 1) := by
    calc
      T * ∑ n ∈ Finset.Icc 1 (N + 1), ‖coeff L n‖ ^ 2
        ≤ T * (C1 * (L + 1)) := mul_le_mul_of_nonneg_left hs1 hT.le
      _ ≤ T * (max C1 (Cmv * C2) * (L + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax1 hL1) hT.le
      _ = max C1 (Cmv * C2) * T * (L + 1) := by ring
  have h2 : Cmv * ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℝ) * ‖coeff L n‖ ^ 2 ≤
      max C1 (Cmv * C2) * Real.exp L * (L + 1) := by
    calc
      Cmv * ∑ n ∈ Finset.Icc 1 (N + 1), (n : ℝ) * ‖coeff L n‖ ^ 2
        ≤ Cmv * (C2 * Real.exp L * (L + 1)) := mul_le_mul_of_nonneg_left hs2 hCmv.le
      _ = (Cmv * C2) * (Real.exp L * (L + 1)) := by ring
      _ ≤ max C1 (Cmv * C2) * (Real.exp L * (L + 1)) :=
          mul_le_mul_of_nonneg_right hmax2 (by positivity)
      _ = max C1 (Cmv * C2) * Real.exp L * (L + 1) := by ring
  dsimp only [P]
  linarith [show max C1 (Cmv * C2) * (T + Real.exp L) * (L + 1) =
    max C1 (Cmv * C2) * T * (L + 1) + max C1 (Cmv * C2) * Real.exp L * (L + 1) by ring]

/-! ### Part 3: Pointwise explicit-formula error bounds and `F2` upper bound -/

def S_in (Z : ZetaZeroEnumeration) (L T s : ℝ) : ℂ :=
  ∑ n ∈ posNum Z T,
    ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
      Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I)

def F2 (Z : ZetaZeroEnumeration) (T L : ℝ) : ℝ :=
  ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
    (16 / (16 + ((Z.zero m).im - (Z.zero n).im) ^ 2)) *
      Real.cos (((Z.zero m).im - (Z.zero n).im) * L)

def F1 (Z : ZetaZeroEnumeration) (T L : ℝ) : ℝ :=
  ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
    (4 / (4 + ((Z.zero m).im - (Z.zero n).im) ^ 2)) *
      Real.cos (((Z.zero m).im - (Z.zero n).im) * L)

private lemma norm_sum_sq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * starRingEnd ℂ (f j)).re := by
  have h1 : ‖∑ i ∈ s, f i‖ ^ 2 = ((∑ i ∈ s, f i) * starRingEnd ℂ (∑ j ∈ s, f j)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma S_in_norm_sq_expand (Z : ZetaZeroEnumeration) (L T s : ℝ) :
    ‖S_in Z L T s‖ ^ 2 =
      ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
        ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
          Real.cos (((Z.zero m).im - (Z.zero n).im) * L) := by
  unfold S_in
  rw [norm_sum_sq_re]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have hconj : starRingEnd ℂ
      (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) =
      ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  have hmul :
      (((4 / (4 + ((Z.zero m).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((L * (Z.zero m).im : ℝ) : ℂ) * Complex.I)) *
      (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I)) =
      (((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((((Z.zero m).im - (Z.zero n).im) * L : ℝ) : ℂ) * Complex.I) := by
    have hexp :
        Complex.exp (((L * (Z.zero m).im : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(L * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((((Z.zero m).im - (Z.zero n).im) * L : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_mul_mul_comm, hexp, ← Complex.ofReal_mul]
  rw [hmul, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma integrable_cauchy_prod (y z : ℝ) :
    Integrable (fun s : ℝ => (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) := by
  have hdom : Integrable (fun s : ℝ => (4 : ℝ) * ((1 : ℝ) / (4 + (s - y) ^ 2))) :=
    (integrable_cauchy_shift y).const_mul 4
  have hcont : Continuous (fun s : ℝ => (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun s => by change (4 : ℝ) + (s - y) ^ 2 ≠ 0; positivity)
    · exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun s => by change (4 : ℝ) + (s - z) ^ 2 ≠ 0; positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : 4 / (4 + (s - z) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (s - z)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / (4 + (s - y) ^ 2) by positivity)
  linarith [show (4 : ℝ) * (1 / (4 + (s - y) ^ 2)) = 4 / (4 + (s - y) ^ 2) * 1 by ring]

private lemma integral_norm_S_in_sq (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Integrable (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) ∧
    (∫ s : ℝ, ‖S_in Z L T s‖ ^ 2) = Real.pi * F2 Z T L := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun s : ℝ =>
        ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
          Real.cos (((Z.zero m).im - (Z.zero n).im) * L)) := by
    intro m n
    have h := (integrable_cauchy_prod (Z.zero m).im (Z.zero n).im).mul_const
      (Real.cos (((Z.zero m).im - (Z.zero n).im) * L))
    refine h.congr (Filter.Eventually.of_forall fun s => ?_)
    have h1 : (s - (Z.zero m).im) ^ 2 = ((Z.zero m).im - s) ^ 2 := by ring
    have h2 : (s - (Z.zero n).im) ^ 2 = ((Z.zero n).im - s) ^ 2 := by ring
    dsimp only
    rw [h1, h2]
  have hint : Integrable (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) := by
    have heq : (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) =
        fun s : ℝ => ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T,
          ((4 / (4 + ((Z.zero m).im - s) ^ 2)) * (4 / (4 + ((Z.zero n).im - s) ^ 2))) *
            Real.cos (((Z.zero m).im - (Z.zero n).im) * L) :=
      funext (S_in_norm_sq_expand Z L T)
    rw [heq]
    exact integrable_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n
  refine ⟨hint, ?_⟩
  simp_rw [S_in_norm_sq_expand]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_mul_const]
  have hsym : (∫ s : ℝ, (4 / (4 + ((Z.zero m).im - s) ^ 2)) *
      (4 / (4 + ((Z.zero n).im - s) ^ 2))) =
      ∫ s : ℝ, (4 / (4 + (s - (Z.zero m).im) ^ 2)) *
        (4 / (4 + (s - (Z.zero n).im) ^ 2)) := by
    congr 1; ext s
    have h1 : ((Z.zero m).im - s) ^ 2 = (s - (Z.zero m).im) ^ 2 := by ring
    have h2 : ((Z.zero n).im - s) ^ 2 = (s - (Z.zero n).im) ^ 2 := by ring
    rw [h1, h2]
  rw [hsym, integral_cauchy_prod]
  ring

private lemma pole_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    ‖hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I)‖ ≤ 24 * Real.exp (L / 2) / (1 + s ^ 2) := by
  set w : ℂ := (1 / 2 : ℂ) - (s : ℂ) * Complex.I
  have h2p_sq : ‖(2 : ℂ) + w‖ ^ 2 = 25 / 4 + s ^ 2 := by
    have hre : ((2 : ℂ) + w).re = 5 / 2 := by simp [w]; norm_num
    have him : ((2 : ℂ) + w).im = -s := by simp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have h2m_sq : ‖(2 : ℂ) - w‖ ^ 2 = 9 / 4 + s ^ 2 := by
    have hre : ((2 : ℂ) - w).re = 3 / 2 := by simp [w]; norm_num
    have him : ((2 : ℂ) - w).im = s := by simp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
  have h3m : (1 : ℝ) ≤ ‖(3 : ℂ) - w‖ := by
    have hre : ((3 : ℂ) - w).re = 5 / 2 := by simp [w]; norm_num
    have h1 : |((3 : ℂ) - w).re| ≤ ‖(3 : ℂ) - w‖ := Complex.abs_re_le_norm _
    rw [hre, abs_of_pos (by norm_num)] at h1
    linarith
  have hprod : 1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := by
    have hsq : (1 + s ^ 2) ^ 2 ≤ (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) ^ 2 := by
      rw [mul_pow, h2p_sq, h2m_sq]
      nlinarith [sq_nonneg s]
    exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h4w : 1 + s ^ 2 ≤ ‖(4 : ℂ) - w ^ 2‖ := by
    rw [show (4 : ℂ) - w ^ 2 = ((2 : ℂ) + w) * ((2 : ℂ) - w) by ring, norm_mul]
    exact hprod
  have hexp1 : ‖Complex.exp (w * (L : ℂ))‖ = Real.exp (L / 2) := by
    rw [Complex.norm_exp]
    have hre : (w * (L : ℂ)).re = L / 2 := by simp [w, Complex.mul_re]; ring
    rw [hre]
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ Real.exp (L / 2) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2)‖ ≤
      4 * Real.exp (L / 2) / (1 + s ^ 2) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, hexp1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4w
  have ht2 : ‖20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))‖ ≤
      20 * Real.exp (L / 2) / (1 + s ^ 2) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : 1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ := by
      calc
        1 + s ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := hprod
        _ = (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) * 1 := (mul_one _).symm
        _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ :=
            mul_le_mul_of_nonneg_left h3m (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  linarith [show 24 * Real.exp (L / 2) / (1 + s ^ 2) =
    4 * Real.exp (L / 2) / (1 + s ^ 2) + 20 * Real.exp (L / 2) / (1 + s ^ 2) by ring]

private lemma triv_term_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (n : ℕ) :
    ‖hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      24 / ((n : ℝ) + 1) ^ 2 := by
  set w : ℂ := (trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I
  have hwre : w.re = -(2 * (n : ℝ) + 5 / 2) := by
    simp [w, trivialZetaZero]; ring
  have h2p : ((n : ℝ) + 1) / 2 ≤ ‖(2 : ℂ) + w‖ := by
    have h1 : |((2 : ℂ) + w).re| ≤ ‖(2 : ℂ) + w‖ := Complex.abs_re_le_norm _
    have hre : ((2 : ℂ) + w).re = -(2 * (n : ℝ) + 1 / 2) := by simp [hwre]; ring
    rw [hre, abs_neg, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2m : 2 * ((n : ℝ) + 1) ≤ ‖(2 : ℂ) - w‖ := by
    have h1 : |((2 : ℂ) - w).re| ≤ ‖(2 : ℂ) - w‖ := Complex.abs_re_le_norm _
    have hre : ((2 : ℂ) - w).re = 2 * (n : ℝ) + 9 / 2 := by simp [hwre]; ring
    rw [hre, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3m : (1 : ℝ) ≤ ‖(3 : ℂ) - w‖ := by
    have h1 : |((3 : ℂ) - w).re| ≤ ‖(3 : ℂ) - w‖ := Complex.abs_re_le_norm _
    have hre : ((3 : ℂ) - w).re = 2 * (n : ℝ) + 11 / 2 := by simp [hwre]; ring
    rw [hre, abs_of_pos (by positivity)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod : ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := by
    calc
      ((n : ℝ) + 1) ^ 2 = (((n : ℝ) + 1) / 2) * (2 * ((n : ℝ) + 1)) := by ring
      _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := mul_le_mul h2p h2m (by positivity) (norm_nonneg _)
  have h4w : ((n : ℝ) + 1) ^ 2 ≤ ‖(4 : ℂ) - w ^ 2‖ := by
    rw [show (4 : ℂ) - w ^ 2 = ((2 : ℂ) + w) * ((2 : ℂ) - w) by ring, norm_mul]
    exact hprod
  have hexp1 : ‖Complex.exp (w * (L : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (w * (L : ℂ)).re = w.re * L := by simp [Complex.mul_re]
    rw [hre, hwre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hexp2 : ‖Complex.exp ((-2 * L : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (by linarith)
  unfold hHat
  refine (norm_sub_le _ _).trans ?_
  have ht1 : ‖4 * Complex.exp (w * (L : ℂ)) / (4 - w ^ 2)‖ ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) h4w)
  have ht2 : ‖20 * Complex.exp ((-2 * L : ℝ) : ℂ) / ((2 + w) * (2 - w) * (3 - w))‖ ≤
      20 / ((n : ℝ) + 1) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ := hprod
        _ = (‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖) * 1 := (mul_one _).symm
        _ ≤ ‖(2 : ℂ) + w‖ * ‖(2 : ℂ) - w‖ * ‖(3 : ℂ) - w‖ :=
            mul_le_mul_of_nonneg_left h3m (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  linarith [show (24 : ℝ) / ((n : ℝ) + 1) ^ 2 = 4 / ((n : ℝ) + 1) ^ 2 + 20 / ((n : ℝ) + 1) ^ 2 by ring]

private lemma triv_sum_norm_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    ‖∑' n : ℕ, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤ 48 := by
  have hsum_dom : Summable (fun n : ℕ => (24 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    have hmul := h.mul_left (24 : ℝ)
    refine hmul.congr fun n => ?_
    simp [Function.comp, Nat.cast_succ, div_eq_mul_inv]
  have hsum_f : Summable (fun n : ℕ => ‖hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (triv_term_norm_le hL s) hsum_dom
  have hle1 : ‖∑' n : ℕ, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, (24 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
    (norm_tsum_le_tsum_norm hsum_f).trans
      (hsum_f.tsum_le_tsum (triv_term_norm_le hL s) hsum_dom)
  refine hle1.trans (Real.tsum_le_of_sum_le (fun _ => by positivity) fun F => ?_)
  let M : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.range M := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    ∑ n ∈ F, (24 : ℝ) / ((n : ℝ) + 1) ^ 2
      ≤ ∑ n ∈ Finset.range M, (24 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 24 * ∑ n ∈ Finset.range M, (1 : ℝ) / (1 + 0 + (n : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ 24 * (2 / (1 + 0)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le 0 le_rfl M) (by norm_num)
    _ = 48 := by norm_num

private lemma hHat_imag_split (L d : ℝ) :
    hHat L ((d : ℂ) * Complex.I) =
      ((4 / (4 + d ^ 2) : ℝ) : ℂ) * Complex.exp (((L * d : ℝ) : ℂ) * Complex.I) -
      (20 * Complex.exp ((-2 * L : ℝ) : ℂ)) /
        (((4 + d ^ 2 : ℝ) : ℂ) * ((3 : ℂ) - (d : ℂ) * Complex.I)) := by
  unfold hHat
  have h4 : (4 : ℂ) - ((d : ℂ) * Complex.I) ^ 2 = ((4 + d ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, Complex.I_sq]; ring
  have h22 : ((2 : ℂ) + (d : ℂ) * Complex.I) * ((2 : ℂ) - (d : ℂ) * Complex.I) =
      ((4 + d ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((d : ℂ) ^ 2) * Complex.I_sq
  have hLd : ((d : ℂ) * Complex.I) * (L : ℂ) = ((L * d : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h4, h22, hLd]
  congr 1
  push_cast
  ring

private lemma F2_Icc_bound (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {Cp Cz Cout : ℝ} (hCp : 0 < Cp) (hCz : 0 < Cz) (hCout : 0 < Cout)
    (hP : ∀ L T : ℝ, 0 ≤ L → 0 < T →
      IntegrableOn (fun s : ℝ => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) (Icc 0 T) ∧
      (∫ s in Icc (0 : ℝ) T, ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) ≤ Cp * (T + Real.exp L) * (L + 1))
    (hCauchy : ∀ s : ℝ,
      Summable (fun n : ℕ => (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)) ∧
      (∑' n : ℕ, (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cz * Real.log (|s| + 3))
    (hOut : ∀ T : ℝ, 2 ≤ T → ∀ s ∈ Icc (0 : ℝ) T,
      (∑' n : ℕ, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0
        else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
      Cout * (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T))
    {L T : ℝ} (hL : 0 ≤ L) (hT : 2 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2) ≤
      5 * (Cp * (T + Real.exp L) * (L + 1) +
        24 ^ 2 * Real.pi * Real.exp L +
        T * (48 ^ 2 + (20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L)) +
        9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2) := by
  have _ := hCp
  have _ := hCout
  have hTpos : 0 < T := by linarith
  have hlogT_ge : 1 ≤ Real.log (T + 3) := by
    have h3 : (3 : ℝ) ≤ T + 3 := by linarith
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3]
  obtain ⟨hint_P, hbd_P⟩ := hP L T hL hTpos
  have hpt_Icc : ∀ s ∈ Icc (0 : ℝ) T,
      ‖S_in Z L T s‖ ^ 2 ≤
        5 * (‖∑' n : ℕ, dirTerm L s n‖ ^ 2 +
          (24 * Real.exp (L / 2) / (1 + s ^ 2)) ^ 2 +
          (48 : ℝ) ^ 2 +
          (20 * Cz * Real.exp (-2 * L) * Real.log (T + 3)) ^ 2 +
          (Cout * (Real.log (T + 3) / (1 + s) +
            Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) ^ 2) := by
    intro s hs
    obtain ⟨_, _, _, hExp⟩ := mont_explicit_pointwise Z hRH hL s
    let mainTerm : ℕ → ℂ := fun n =>
      ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
        Complex.exp (((L * ((Z.zero n).im - s) : ℝ) : ℂ) * Complex.I)
    let corrTerm : ℕ → ℂ := fun n =>
      (20 * Complex.exp ((-2 * L : ℝ) : ℂ)) /
        (((4 + ((Z.zero n).im - s) ^ 2 : ℝ) : ℂ) *
          ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I))
    have hsplit_n : ∀ n : ℕ,
        hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I) = mainTerm n - corrTerm n :=
      fun n => hHat_imag_split L ((Z.zero n).im - s)
    obtain ⟨hC_sum, hC_bd⟩ := hCauchy s
    have hnorm_main : ∀ n : ℕ, ‖mainTerm n‖ = 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
      intro n
      dsimp only [mainTerm]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmain_sum : Summable mainTerm := by
      refine Summable.of_norm ?_
      simp_rw [hnorm_main]
      have := hC_sum.mul_left 4
      refine this.congr fun n => by ring
    have hcorr_norm : ∀ n : ℕ,
        ‖corrTerm n‖ ≤ (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) := by
      intro n
      dsimp only [corrTerm]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.ofReal_re,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h3ge : (1 : ℝ) ≤ ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖ := by
        have h1 := Complex.abs_re_le_norm ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)
        have hre : ((3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I).re = 3 := by simp
        rw [hre, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
        linarith
      have hden : 4 + ((Z.zero n).im - s) ^ 2 ≤
          (4 + ((Z.zero n).im - s) ^ 2) *
            ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖ :=
        le_mul_of_one_le_right (by positivity) h3ge
      calc
        20 * Real.exp (-2 * L) /
            ((4 + ((Z.zero n).im - s) ^ 2) *
              ‖(3 : ℂ) - (((Z.zero n).im - s : ℝ) : ℂ) * Complex.I‖)
          ≤ 20 * Real.exp (-2 * L) / (4 + ((Z.zero n).im - s) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) := by ring
    have hcorr_sum_norm : Summable (fun n : ℕ => ‖corrTerm n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcorr_norm (hC_sum.mul_left _)
    have hcorr_sum : Summable corrTerm := Summable.of_norm hcorr_sum_norm
    let inTerm : ℕ → ℂ := fun n => if n ∈ posNum Z T then mainTerm n else 0
    let outTerm : ℕ → ℂ := fun n => if n ∈ posNum Z T then 0 else mainTerm n
    have hin_sum : Summable inTerm :=
      summable_of_ne_finset_zero (s := posNum Z T) fun n hn => ite_eq_right hn
    have hout_sum : Summable outTerm := by
      have heq : outTerm = fun n => mainTerm n - inTerm n := by
        ext n; dsimp only [inTerm, outTerm]; split_ifs <;> ring
      rw [heq]
      exact hmain_sum.sub hin_sum
    have hmain_eq : (∑' n, mainTerm n) = (∑ n ∈ posNum Z T, mainTerm n) + (∑' n, outTerm n) := by
      have h1 : (∑' n, mainTerm n) = (∑' n, inTerm n) + (∑' n, outTerm n) := by
        rw [← hin_sum.tsum_add hout_sum]
        congr 1; ext n; dsimp only [inTerm, outTerm]; split_ifs <;> ring
      rw [h1, tsum_eq_sum (s := posNum Z T) (fun n hn => ite_eq_right hn)]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ite_eq_left hn
    have hSin_rot : Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s =
        ∑ n ∈ posNum Z T, mainTerm n := by
      unfold S_in
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [mainTerm]
      have hexp :
          Complex.exp (((-(L * s) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((L * ((Z.zero n).im - s) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        Complex.exp ((-(L * s) : ℝ) * Complex.I) *
            (((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
              Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I))
          = ((4 / (4 + ((Z.zero n).im - s) ^ 2) : ℝ) : ℂ) *
              (Complex.exp (((-(L * s) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((L * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
        _ = _ := by rw [hexp]
    have hZ_tsum : (∑' n, hHat L ((((Z.zero n).im - s : ℝ) : ℂ) * Complex.I)) =
        (∑ n ∈ posNum Z T, mainTerm n) + (∑' n, outTerm n) - (∑' n, corrTerm n) := by
      simp_rw [hsplit_n]
      rw [hmain_sum.tsum_sub hcorr_sum, hmain_eq]
    have hId : Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s =
        (-(∑' n, dirTerm L s n)) +
        hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I) +
        (-(∑' n, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I))) +
        (∑' n, corrTerm n) +
        (-(∑' n, outTerm n)) := by
      rw [hSin_rot]
      rw [hZ_tsum] at hExp
      linear_combination hExp
    have hSin_norm : ‖S_in Z L T s‖ = ‖Complex.exp ((-(L * s) : ℝ) * Complex.I) * S_in Z L T s‖ := by
      rw [norm_mul, show ((-(L * s) : ℝ) : ℂ) * Complex.I = (((-(L * s) : ℝ) : ℂ) * Complex.I) from rfl,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hSin_norm, hId]
    refine (norm_add5_sq_le _ _ _ _ _).trans ?_
    simp only [norm_neg]
    have hb_pole : ‖hHat L ((1 / 2 : ℂ) - (s : ℂ) * Complex.I)‖ ^ 2 ≤
        (24 * Real.exp (L / 2) / (1 + s ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (pole_norm_le hL s) 2
    have hb_triv : ‖∑' n, hHat L ((trivialZetaZero n - 1 / 2) - (s : ℂ) * Complex.I)‖ ^ 2 ≤
        (48 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (triv_sum_norm_le hL s) 2
    have hb_corr : ‖∑' n, corrTerm n‖ ^ 2 ≤
        (20 * Cz * Real.exp (-2 * L) * Real.log (T + 3)) ^ 2 := by
      have h1 : ‖∑' n, corrTerm n‖ ≤ 20 * Cz * Real.exp (-2 * L) * Real.log (T + 3) := by
        have hs_abs : |s| ≤ T := by rw [abs_of_nonneg hs.1]; exact hs.2
        have hls : Real.log (|s| + 3) ≤ Real.log (T + 3) :=
          Real.log_le_log (by linarith [abs_nonneg s]) (by linarith)
        calc
          ‖∑' n, corrTerm n‖
            ≤ ∑' n, ‖corrTerm n‖ := norm_tsum_le_tsum_norm hcorr_sum_norm
          _ ≤ ∑' n, (20 * Real.exp (-2 * L)) * (1 / (4 + ((Z.zero n).im - s) ^ 2)) :=
              hcorr_sum_norm.tsum_le_tsum hcorr_norm (hC_sum.mul_left _)
          _ = (20 * Real.exp (-2 * L)) * ∑' n, (1 / (4 + ((Z.zero n).im - s) ^ 2)) :=
              tsum_mul_left
          _ ≤ (20 * Real.exp (-2 * L)) * (Cz * Real.log (|s| + 3)) :=
              mul_le_mul_of_nonneg_left hC_bd (by positivity)
          _ ≤ (20 * Real.exp (-2 * L)) * (Cz * Real.log (T + 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hls hCz.le) (by positivity)
          _ = 20 * Cz * Real.exp (-2 * L) * Real.log (T + 3) := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hb_out : ‖∑' n, outTerm n‖ ^ 2 ≤
        (Cout * (Real.log (T + 3) / (1 + s) +
          Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) ^ 2 := by
      have hnorm_out : ∀ n : ℕ, ‖outTerm n‖ =
          if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0 else 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
        intro n
        dsimp only [outTerm]
        by_cases hm : n ∈ posNum Z T
        · rw [ite_eq_left hm, norm_zero, ite_eq_left ((mem_posNum_iff Z T n).mp hm)]
        · rw [ite_eq_right hm, hnorm_main,
              ite_eq_right (fun h => hm ((mem_posNum_iff Z T n).mpr h))]
      have hout_norm_sum : Summable (fun n : ℕ => ‖outTerm n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa [div_eq_mul_inv] using hC_sum.mul_left 4 : Summable (fun n : ℕ => 4 / (4 + ((Z.zero n).im - s) ^ 2)))
        rw [hnorm_out]
        split_ifs
        · positivity
        · exact le_rfl
      have h1 : ‖∑' n, outTerm n‖ ≤
          Cout * (Real.log (T + 3) / (1 + s) +
            Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := by
        calc
          ‖∑' n, outTerm n‖ ≤ ∑' n, ‖outTerm n‖ := norm_tsum_le_tsum_norm hout_norm_sum
          _ = ∑' n, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then 0
                else 4 / (4 + ((Z.zero n).im - s) ^ 2) := by simp_rw [hnorm_out]
          _ ≤ Cout * (Real.log (T + 3) / (1 + s) +
                Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := hOut T hT s hs
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hS_int_Icc : IntegrableOn (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) (Icc 0 T) :=
    (integral_norm_S_in_sq Z L T).1.integrableOn
  let fPole : ℝ → ℝ := fun s => (24 * Real.exp (L / 2) / (1 + s ^ 2)) ^ 2
  let fConst : ℝ → ℝ := fun _ => (48 : ℝ) ^ 2 + (20 * Cz * Real.exp (-2 * L) * Real.log (T + 3)) ^ 2
  let fOut : ℝ → ℝ := fun s =>
    (Cout * (Real.log (T + 3) / (1 + s) +
      Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) ^ 2
  have hint_Pole : IntegrableOn fPole (Icc 0 T) := by
    have hc : Continuous fPole := by
      unfold fPole
      refine (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun s => by change (1 : ℝ) + s ^ 2 ≠ 0; positivity)).pow 2
    exact hc.integrableOn_Icc
  have hint_Const : IntegrableOn fConst (Icc 0 T) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have hint_Out : IntegrableOn fOut (Icc 0 T) := by
    have hc : ContinuousOn fOut (Icc 0 T) := by
      unfold fOut
      refine (continuousOn_const.mul ((continuousOn_const.div
        (continuousOn_const.add continuousOn_id) (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).add
        (continuousOn_const.div
          (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
          (fun s hs => by change 1 + (T - s) ≠ 0; linarith [hs.2])) |>.add continuousOn_const)).pow 2
    exact hc.integrableOn_compact isCompact_Icc
  have hbd_Pole : (∫ s in Icc (0 : ℝ) T, fPole s) ≤ 24 ^ 2 * Real.pi * Real.exp L := by
    have hdom : Integrable (fun s : ℝ => (24 ^ 2 * Real.exp L) * ((1 : ℝ) / (1 + s ^ 2) ^ 2)) := by
      have h1 : Integrable (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2) ^ 2) := by
        have hc : Continuous (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2) ^ 2) :=
          continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
            (fun s => by change ((1 : ℝ) + s ^ 2) ^ 2 ≠ 0; positivity)
        have hi0 : Integrable (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2)) := by
          simpa [one_div] using integrable_inv_one_add_sq
        refine hi0.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [sq_nonneg s]
      exact h1.const_mul _
    have hfeq : ∀ s : ℝ, fPole s = (24 ^ 2 * Real.exp L) * ((1 : ℝ) / (1 + s ^ 2) ^ 2) := by
      intro s
      unfold fPole
      have hexp : (Real.exp (L / 2)) ^ 2 = Real.exp L := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_pow, mul_pow, hexp]
      ring
    calc
      (∫ s in Icc (0 : ℝ) T, fPole s)
        ≤ ∫ s : ℝ, fPole s :=
          setIntegral_le_integral (by simpa only [← hfeq] using hdom)
            (Filter.Eventually.of_forall fun s => sq_nonneg _)
      _ = (24 ^ 2 * Real.exp L) * ∫ s : ℝ, (1 : ℝ) / (1 + s ^ 2) ^ 2 := by
          simp_rw [hfeq]; rw [integral_const_mul]
      _ = (24 ^ 2 * Real.exp L) * (Real.pi / 2) := by rw [integral_inv_one_add_sq_sq]
      _ ≤ 24 ^ 2 * Real.pi * Real.exp L := by nlinarith [Real.pi_pos, Real.exp_pos L]
  have hbd_Const : (∫ s in Icc (0 : ℝ) T, fConst s) =
      T * (48 ^ 2 + (20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hexp : (Real.exp (-2 * L)) ^ 2 = Real.exp (-4 * L) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc
      (T - 0) * ((48 : ℝ) ^ 2 + (20 * Cz * Real.exp (-2 * L) * Real.log (T + 3)) ^ 2)
        = T * (48 ^ 2 + (20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * (Real.exp (-2 * L)) ^ 2) := by ring
      _ = _ := by rw [hexp]
  have hbd_Out : (∫ s in Icc (0 : ℝ) T, fOut s) ≤ 9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g1 : ℝ → ℝ := fun s => (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + s) ^ 2)
    let g2 : ℝ → ℝ := fun s => (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (T - s)) ^ 2)
    let g3 : ℝ → ℝ := fun _ => (1 : ℝ) / T
    have hg1 : IntegrableOn g1 (Icc 0 T) := by
      have hc : ContinuousOn g1 (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.div
          ((continuousOn_const.add continuousOn_id).pow 2)
          (fun s hs => by change (1 + s) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.1])))
      exact hc.integrableOn_compact isCompact_Icc
    have hg2 : IntegrableOn g2 (Icc 0 T) := by
      have hc : ContinuousOn g2 (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.div
          ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2)
          (fun s hs => by change (1 + (T - s)) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.2])))
      exact hc.integrableOn_compact isCompact_Icc
    have hg3 : IntegrableOn g3 (Icc 0 T) :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hg12 : IntegrableOn (fun s => g1 s + g2 s) (Icc 0 T) := hg1.add hg2
    have hle_out : ∀ s ∈ Icc (0 : ℝ) T, fOut s ≤ (3 * Cout ^ 2) * (g1 s + g2 s + g3 s) := by
      intro s _
      dsimp only [fOut, g1, g2, g3]
      set a := Real.log (T + 3) / (1 + s)
      set b := Real.log (T + 3) / (1 + (T - s))
      set c := 1 / Real.sqrt T
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hc2 : c ^ 2 = 1 / T := by
        dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt hTpos.le]
      have ha2 : a ^ 2 = (Real.log (T + 3)) ^ 2 * (1 / (1 + s) ^ 2) := by
        dsimp only [a]; rw [div_pow]; ring
      have hb2 : b ^ 2 = (Real.log (T + 3)) ^ 2 * (1 / (1 + (T - s)) ^ 2) := by
        dsimp only [b]; rw [div_pow]; ring
      rw [mul_pow, ← ha2, ← hb2, ← hc2]
      nlinarith [sq_nonneg Cout]
    have hi1 : (∫ s in Icc (0 : ℝ) T, g1 s) ≤ (Real.log (T + 3)) ^ 2 := by
      dsimp only [g1]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_inv_one_add_sq_Icc hTpos.le) (sq_nonneg _)).trans_eq
        (mul_one _)
    have hi2 : (∫ s in Icc (0 : ℝ) T, g2 s) ≤ (Real.log (T + 3)) ^ 2 := by
      dsimp only [g2]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_inv_one_add_sub_sq_Icc hTpos.le) (sq_nonneg _)).trans_eq
        (mul_one _)
    have hi3 : (∫ s in Icc (0 : ℝ) T, g3 s) = 1 := by
      dsimp only [g3]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0)]
      field_simp [hTpos.ne']
      ring
    calc
      (∫ s in Icc (0 : ℝ) T, fOut s)
        ≤ ∫ s in Icc (0 : ℝ) T, (3 * Cout ^ 2) * (g1 s + g2 s + g3 s) :=
          setIntegral_mono_on hint_Out ((hg12.add hg3).const_mul _) measurableSet_Icc hle_out
      _ = (3 * Cout ^ 2) * ((∫ s in Icc (0 : ℝ) T, g1 s) + (∫ s in Icc (0 : ℝ) T, g2 s) +
            (∫ s in Icc (0 : ℝ) T, g3 s)) := by
          rw [integral_const_mul,
              integral_add (f := fun s => g1 s + g2 s) (g := g3) hg12 hg3,
              integral_add (f := g1) (g := g2) hg1 hg2]
      _ ≤ (3 * Cout ^ 2) * ((Real.log (T + 3)) ^ 2 + (Real.log (T + 3)) ^ 2 + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ ≤ 9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2 := by
          have h1le : (1 : ℝ) ≤ (Real.log (T + 3)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg Cout]
  have hi12 : IntegrableOn (fun s => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s) (Icc 0 T) :=
    hint_P.add hint_Pole
  have hi123 : IntegrableOn
      (fun s => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s + fConst s) (Icc 0 T) :=
    hi12.add hint_Const
  have hrhs_int : IntegrableOn
      (fun s => 5 * (‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s + fConst s + fOut s)) (Icc 0 T) :=
    (hi123.add hint_Out).const_mul 5
  have hpt' : ∀ s ∈ Icc (0 : ℝ) T,
      ‖S_in Z L T s‖ ^ 2 ≤ 5 * (‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s + fConst s + fOut s) := by
    intro s hs
    have h := hpt_Icc s hs
    dsimp only [fPole, fConst, fOut]
    linarith
  calc
    (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2)
      ≤ ∫ s in Icc (0 : ℝ) T, 5 * (‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s + fConst s + fOut s) :=
        setIntegral_mono_on hS_int_Icc hrhs_int measurableSet_Icc hpt'
    _ = 5 * ((∫ s in Icc (0 : ℝ) T, ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) +
          (∫ s in Icc (0 : ℝ) T, fPole s) +
          (∫ s in Icc (0 : ℝ) T, fConst s) +
          (∫ s in Icc (0 : ℝ) T, fOut s)) := by
        rw [integral_const_mul,
            integral_add (f := fun s => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s + fConst s)
              (g := fOut) hi123 hint_Out,
            integral_add (f := fun s => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2 + fPole s)
              (g := fConst) hi12 hint_Const,
            integral_add (f := fun s => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) (g := fPole) hint_P hint_Pole]
    _ ≤ _ := by linarith [hbd_P, hbd_Pole, hbd_Const, hbd_Out]

private lemma F2_outside_bound (Z : ZetaZeroEnumeration) {Cin L T : ℝ}
    (hIn_neg : ∀ s : ℝ, s < 0 →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (-s)))
    (hIn_pos : ∀ s : ℝ, T < s →
      (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ Cin * Real.log (T + 3) / (1 + (s - T))) :
    (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) + (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2) ≤
      2 * Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
  have hS_int_all := (integral_norm_S_in_sq Z L T).1
  have hS_le_sum : ∀ s : ℝ, ‖S_in Z L T s‖ ≤ ∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2) := by
    intro s
    unfold S_in
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hNeg_bound : (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) ≤ Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g : ℝ → ℝ := fun s => (Cin * Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (-s)) ^ 2)
    have h1_int : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (-s)) ^ 2) (Iio (0 : ℝ)) := by
      have hdom : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2)) (Iio (0 : ℝ)) := by
        simpa [one_div] using integrable_inv_one_add_sq.integrableOn (s := Iio (0 : ℝ))
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / (1 + (-s)) ^ 2) (Iio (0 : ℝ)) :=
        continuousOn_const.div ((continuousOn_const.add continuousOn_id.neg).pow 2) fun s hs => by
          change (1 + -s) ^ 2 ≠ 0
          exact pow_ne_zero 2 (by linarith [show s < 0 from hs])
      refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Iio) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      have hs0 : s < 0 := hs
      have h1s : 0 < 1 + (-s) := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hg_int : IntegrableOn g (Iio (0 : ℝ)) := h1_int.const_mul _
    have hg_val : (∫ s in Iio (0 : ℝ), g s) = (Cin * Real.log (T + 3)) ^ 2 := by
      dsimp only [g]
      rw [integral_const_mul, ← integral_Iic_eq_integral_Iio]
      have h := integral_comp_neg_Ioi (f := fun u : ℝ => (1 : ℝ) / (1 + (-u)) ^ 2) (c := (0 : ℝ))
      simp only [neg_zero, neg_neg] at h
      rw [← h, integral_inv_one_add_sq_Ioi, mul_one]
    have hpt : ∀ s ∈ Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2 ≤ g s := by
      intro s hs
      have h1 := (hS_le_sum s).trans (hIn_neg s hs)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [g]
      have hsq : (Cin * Real.log (T + 3) / (1 + -s)) ^ 2 =
          (Cin * Real.log (T + 3)) ^ 2 * (1 / (1 + -s) ^ 2) := by rw [div_pow]; ring
      linarith
    calc
      (∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2)
        ≤ ∫ s in Iio (0 : ℝ), g s :=
          setIntegral_mono_on hS_int_all.integrableOn hg_int measurableSet_Iio hpt
      _ = (Cin * Real.log (T + 3)) ^ 2 := hg_val
      _ = Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by ring
  have hPos_bound : (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2) ≤ Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g : ℝ → ℝ := fun s => (Cin * Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (s - T)) ^ 2)
    have h1_int : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T)) ^ 2) (Ioi T) := by
      have hdom : IntegrableOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T) ^ 2)) (Ioi T) := by
        have hi0 : Integrable (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) := by
          simpa [one_div] using integrable_inv_one_add_sq
        exact (hi0.comp_sub_right T).integrableOn
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / (1 + (s - T)) ^ 2) (Ioi T) :=
        continuousOn_const.div
          ((continuousOn_const.add (continuousOn_id.sub continuousOn_const)).pow 2) fun s hs => by
          change (1 + (s - T)) ^ 2 ≠ 0
          exact pow_ne_zero 2 (by linarith [show T < s from hs])
      refine hdom.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsT : T < s := hs
      have h1s : 0 < 1 + (s - T) := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hg_int : IntegrableOn g (Ioi T) := h1_int.const_mul _
    have hg_val : (∫ s in Ioi T, g s) = (Cin * Real.log (T + 3)) ^ 2 := by
      dsimp only [g]
      rw [integral_const_mul]
      have hderiv : ∀ x ∈ Ici T,
          HasDerivAt (fun t : ℝ => -1 / (1 + (t - T))) ((1 : ℝ) / (1 + (x - T)) ^ 2) x := by
        intro x hx
        have hne : (1 : ℝ) + (x - T) ≠ 0 := by linarith [show T ≤ x from hx]
        have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (t - T)) 1 x := by
          simpa using ((hasDerivAt_id' x).sub_const T).const_add (1 : ℝ)
        have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
        convert h using 1
        field_simp [hne]
        ring
      have htend : Tendsto (fun t : ℝ => -1 / (1 + (t - T))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => t - T) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-T) tendsto_id
        have h2 : Tendsto (fun t : ℝ => (1 : ℝ) + (t - T)) atTop atTop :=
          tendsto_atTop_add_const_left atTop (1 : ℝ) h1
        exact tendsto_const_nhds.div_atTop h2
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h1_int htend]
      norm_num
    have hpt : ∀ s ∈ Ioi T, ‖S_in Z L T s‖ ^ 2 ≤ g s := by
      intro s hs
      have h1 := (hS_le_sum s).trans (hIn_pos s hs)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [g]
      have hsq : (Cin * Real.log (T + 3) / (1 + (s - T))) ^ 2 =
          (Cin * Real.log (T + 3)) ^ 2 * (1 / (1 + (s - T)) ^ 2) := by rw [div_pow]; ring
      linarith
    calc
      (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2)
        ≤ ∫ s in Ioi T, g s :=
          setIntegral_mono_on hS_int_all.integrableOn hg_int measurableSet_Ioi hpt
      _ = (Cin * Real.log (T + 3)) ^ 2 := hg_val
      _ = Cin ^ 2 * (Real.log (T + 3)) ^ 2 := by ring
  linarith

theorem F2_upper_bound (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ L T : ℝ, 0 ≤ L → 2 ≤ T →
      F2 Z T L ≤ CF * ((T + Real.exp L) * (L + 1) +
        T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L) + (Real.log (T + 3)) ^ 2) := by
  obtain ⟨Cp, hCp, hP⟩ := prime_L2_bound
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hRH
  obtain ⟨Cout, hCout, hOut⟩ := out_cauchy_pointwise Z hRH
  obtain ⟨Cin, hCin, hIn⟩ := in_cauchy_outside_pointwise Z hRH
  let A0 : ℝ := 5 * (Cp + 24 ^ 2 * Real.pi + 48 ^ 2 + (20 * Cz) ^ 2 + 9 * Cout ^ 2) + 2 * Cin ^ 2
  refine ⟨A0 / Real.pi, by positivity, fun L T hL hT => ?_⟩
  have hS_int_all := (integral_norm_S_in_sq Z L T).1
  have hIcc_bound := F2_Icc_bound Z hRH hCp hCz hCout hP hCauchy hOut hL hT
  obtain ⟨hIn_neg, hIn_pos⟩ := hIn T hT
  have hOut_bound := F2_outside_bound Z (L := L) hIn_neg hIn_pos
  have hcompl : (Icc (0 : ℝ) T)ᶜ = Iio (0 : ℝ) ∪ Ioi T := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h0 : s < 0
      · exact Or.inl h0
      · push Not at h0
        exact Or.inr (lt_of_not_ge fun hle => h ⟨h0, hle⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi T) := Set.disjoint_left.mpr fun s h1 h2 => by
    have : s < 0 := h1
    have : T < s := h2
    linarith
  have htotal : Real.pi * F2 Z T L =
      (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2) +
      ((∫ s in Iio (0 : ℝ), ‖S_in Z L T s‖ ^ 2) +
       (∫ s in Ioi T, ‖S_in Z L T s‖ ^ 2)) := by
    rw [← (integral_norm_S_in_sq Z L T).2, ← integral_add_compl measurableSet_Icc hS_int_all,
        hcompl, setIntegral_union hdisj measurableSet_Ioi
          hS_int_all.integrableOn hS_int_all.integrableOn]
  set X1 : ℝ := (T + Real.exp L) * (L + 1)
  set X2 : ℝ := T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L)
  set X3 : ℝ := (Real.log (T + 3)) ^ 2
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hX3 : 0 ≤ X3 := sq_nonneg _
  have hT_le : T ≤ X1 := by dsimp only [X1]; nlinarith [Real.exp_pos L]
  have hE_le : Real.exp L ≤ X1 := by dsimp only [X1]; nlinarith [Real.exp_pos L]
  have h1 : 5 * (Cp * X1) ≤ (5 * Cp) * (X1 + X2 + X3) := by
    have := mul_le_mul_of_nonneg_left (show X1 ≤ X1 + X2 + X3 by linarith) (by positivity : 0 ≤ 5 * Cp)
    linarith
  have h2 : 5 * (24 ^ 2 * Real.pi * Real.exp L) ≤ (5 * (24 ^ 2 * Real.pi)) * (X1 + X2 + X3) := by
    have := mul_le_mul_of_nonneg_left (hE_le.trans (by linarith : X1 ≤ X1 + X2 + X3))
      (by positivity : 0 ≤ 5 * (24 ^ 2 * Real.pi))
    linarith
  have h3 : 5 * (T * 48 ^ 2) ≤ (5 * 48 ^ 2) * (X1 + X2 + X3) := by
    have := mul_le_mul_of_nonneg_left (hT_le.trans (by linarith : X1 ≤ X1 + X2 + X3))
      (by positivity : 0 ≤ 5 * (48 : ℝ) ^ 2)
    linarith
  have h4 : 5 * (T * ((20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L))) ≤
      (5 * (20 * Cz) ^ 2) * (X1 + X2 + X3) := by
    have heq : 5 * (T * ((20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L))) =
        (5 * (20 * Cz) ^ 2) * X2 := by dsimp only [X2]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 5 * (9 * Cout ^ 2 * X3) ≤ (5 * (9 * Cout ^ 2)) * (X1 + X2 + X3) := by
    have := mul_le_mul_of_nonneg_left (show X3 ≤ X1 + X2 + X3 by linarith)
      (by positivity : 0 ≤ 5 * (9 * Cout ^ 2))
    linarith
  have h6 : 2 * Cin ^ 2 * X3 ≤ (2 * Cin ^ 2) * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpi_F2 : Real.pi * F2 Z T L ≤ A0 * (X1 + X2 + X3) := by
    have hA : A0 * (X1 + X2 + X3) =
        (5 * Cp) * (X1 + X2 + X3) + (5 * (24 ^ 2 * Real.pi)) * (X1 + X2 + X3) +
        (5 * 48 ^ 2) * (X1 + X2 + X3) + (5 * (20 * Cz) ^ 2) * (X1 + X2 + X3) +
        (5 * (9 * Cout ^ 2)) * (X1 + X2 + X3) + (2 * Cin ^ 2) * (X1 + X2 + X3) := by
      dsimp only [A0]; ring
    have hsplit_icc : 5 * (Cp * X1 + 24 ^ 2 * Real.pi * Real.exp L +
        T * (48 ^ 2 + (20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L)) +
        9 * Cout ^ 2 * X3) =
        5 * (Cp * X1) + 5 * (24 ^ 2 * Real.pi * Real.exp L) + 5 * (T * 48 ^ 2) +
        5 * (T * ((20 * Cz) ^ 2 * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * L))) +
        5 * (9 * Cout ^ 2 * X3) := by ring
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  linarith

/-! ### Part 4: Shift upgrade from `F2` to `F1` and final Montgomery upper bound -/

private def D_fn (Z : ZetaZeroEnumeration) (T u : ℝ) : ℝ :=
  ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T, Real.cos (((Z.zero m).im - (Z.zero n).im) * u)

private lemma D_fn_nonneg (Z : ZetaZeroEnumeration) (T u : ℝ) : 0 ≤ D_fn Z T u := by
  have heq : D_fn Z T u =
      ‖∑ m ∈ posNum Z T, Complex.exp (((u * (Z.zero m).im : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sum_sq_re]
    unfold D_fn
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    have hconj : starRingEnd ℂ (Complex.exp (((u * (Z.zero n).im : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-(u * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, ← Complex.exp_add]
    have he : (((u * (Z.zero m).im : ℝ) : ℂ) * Complex.I +
        ((-(u * (Z.zero n).im) : ℝ) : ℂ) * Complex.I) =
        (((((Z.zero m).im - (Z.zero n).im) * u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [heq]
  exact sq_nonneg _

private lemma D_fn_le (Z : ZetaZeroEnumeration) (T u : ℝ) :
    D_fn Z T u ≤ ((posNum Z T).card : ℝ) ^ 2 := by
  unfold D_fn
  calc
    ∑ m ∈ posNum Z T, ∑ n ∈ posNum Z T, Real.cos (((Z.zero m).im - (Z.zero n).im) * u)
      ≤ ∑ _m ∈ posNum Z T, ∑ _n ∈ posNum Z T, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Real.cos_le_one _
    _ = ((posNum Z T).card : ℝ) ^ 2 := by simp [sq]

private lemma D_fn_continuous (Z : ZetaZeroEnumeration) (T : ℝ) : Continuous (D_fn Z T) := by
  unfold D_fn
  refine continuous_finset_sum' _ _ fun m _ => continuous_finset_sum' _ _ fun n _ => ?_
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma integral_exp_abs_sin {a : ℝ} (_ha : 0 < a) (d : ℝ) :
    (∫ t : ℝ, Real.exp (-a * |t|) * Real.sin (d * t)) = 0 := by
  have hodd : ∀ t : ℝ, Real.exp (-a * |-t|) * Real.sin (d * (-t)) =
      -(Real.exp (-a * |t|) * Real.sin (d * t)) := fun t => by simp [abs_neg, mul_neg]
  have h := MeasureTheory.integral_neg_eq_self (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t)) volume
  simp_rw [hodd, integral_neg] at h
  linarith

private lemma integrable_exp_abs_mul_const {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|) * c) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-a * |t|)) (Iio (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => Real.exp (-a * |-t|)) (Iio (0 : ℝ)) := by
      simpa only [Set.neg_Ioi, neg_zero] using hpos.comp_neg
    exact h.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Iio
  have hall : Integrable (fun t : ℝ => Real.exp (-a * |t|)) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
    refine integrableOn_union.mpr ⟨hpos, ?_⟩
    rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio]
    exact hneg
  exact hall.mul_const c

private lemma integral_exp_abs_cos_shift {a : ℝ} (ha : 0 < a) (d u : ℝ) :
    (∫ t : ℝ, Real.exp (-a * |t|) * Real.cos (d * (u + t))) =
      (2 * a / (a ^ 2 + d ^ 2)) * Real.cos (d * u) := by
  have hsplit : ∀ t : ℝ, Real.exp (-a * |t|) * Real.cos (d * (u + t)) =
      Real.cos (d * u) * (Real.exp (-a * |t|) * Real.cos (d * t)) -
      Real.sin (d * u) * (Real.exp (-a * |t|) * Real.sin (d * t)) := by
    intro t
    rw [mul_add, Real.cos_add]
    ring
  have hint_c : Integrable (fun t : ℝ => Real.exp (-a * |t|) * Real.cos (d * t)) := by
    refine (integrable_exp_abs_mul_const ha 1).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * |t|) * Real.cos (d * t))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hint_s : Integrable (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t)) := by
    refine (integrable_exp_abs_mul_const ha 1).mono'
      (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * |t|) * Real.sin (d * t))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  simp_rw [hsplit]
  rw [integral_sub (hint_c.const_mul _) (hint_s.const_mul _),
      integral_const_mul, integral_const_mul, integral_exp_abs_cos ha d,
      integral_exp_abs_sin ha d, mul_zero, sub_zero, mul_comm]

private lemma integrable_exp_abs_D {a : ℝ} (ha : 0 < a) (Z : ZetaZeroEnumeration) (T u : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-a * |t|) * D_fn Z T (u + t)) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-a * |t|) * D_fn Z T (u + t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      ((D_fn_continuous Z T).comp (continuous_const.add continuous_id))
  refine (integrable_exp_abs_mul_const ha (((posNum Z T).card : ℝ) ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (D_fn_nonneg Z T _))]
  exact mul_le_mul_of_nonneg_left (D_fn_le Z T _) (Real.exp_pos _).le

private lemma F1_eq_integral_D (Z : ZetaZeroEnumeration) (T L : ℝ) :
    F1 Z T L = ∫ t : ℝ, Real.exp (-2 * |t|) * D_fn Z T (L + t) := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun t : ℝ => Real.exp (-2 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (L + t))) := by
    intro m n
    have hc : Continuous (fun t : ℝ => Real.exp (-2 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (L + t))) := by fun_prop
    refine (integrable_exp_abs_mul_const (a := 2) (by norm_num) 1).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold D_fn
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_exp_abs_cos_shift (a := 2) (by norm_num)]
  norm_num

private lemma F2_eq_two_mul_integral_D (Z : ZetaZeroEnumeration) (T u : ℝ) :
    F2 Z T u = 2 * ∫ t : ℝ, Real.exp (-4 * |t|) * D_fn Z T (u + t) := by
  have hterm_int : ∀ m n : ℕ,
      Integrable (fun t : ℝ => Real.exp (-4 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (u + t))) := by
    intro m n
    have hc : Continuous (fun t : ℝ => Real.exp (-4 * |t|) *
        Real.cos (((Z.zero m).im - (Z.zero n).im) * (u + t))) := by fun_prop
    refine (integrable_exp_abs_mul_const (a := 4) (by norm_num) 1).mono'
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold D_fn
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_real _ _ fun m _ => integrable_finset_sum_real _ _ fun n _ => hterm_int m n]
  unfold F2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finset_sum_real _ _ fun n _ => hterm_int m n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_exp_abs_cos_shift (a := 4) (by norm_num)]
  ring

private lemma F2_abs_eq (Z : ZetaZeroEnumeration) (T u : ℝ) : F2 Z T |u| = F2 Z T u := by
  unfold F2
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, mul_neg, Real.cos_neg]

private lemma integral_exp_tail_compl (N : ℕ) :
    (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) := by
  have hcompl : (Icc (-(N : ℝ)) (N : ℝ))ᶜ = Iio (-(N : ℝ)) ∪ Ioi (N : ℝ) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases h1 : t < -(N : ℝ)
      · exact Or.inl h1
      · push Not at h1
        exact Or.inr (lt_of_not_ge fun h2 => h ⟨h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Iio (-(N : ℝ))) (Ioi (N : ℝ)) := Set.disjoint_left.mpr fun t h1 h2 => by
    have : t < -(N : ℝ) := h1
    have : (N : ℝ) < t := h2
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hint := integrable_exp_abs_mul_const (a := 2) (by norm_num) 1
  simp only [mul_one] at hint
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hpos : (∫ t in Ioi (N : ℝ), Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) / 2 := by
    have heq : ∀ t ∈ Ioi (N : ℝ), Real.exp (-2 * |t|) = Real.exp ((-2 : ℝ) * t) := by
      intro t ht
      have h0 : 0 ≤ t := (Nat.cast_nonneg N).trans (le_of_lt ht)
      rw [abs_of_nonneg h0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_exp_mul_Ioi (by norm_num) (N : ℝ)]
    ring
  have hneg : (∫ t in Iio (-(N : ℝ)), Real.exp (-2 * |t|)) = Real.exp (-2 * (N : ℝ)) / 2 := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_comp_neg_Ioi (f := fun t : ℝ => Real.exp (-2 * |t|)) (c := (N : ℝ))
    simp only [abs_neg] at h
    rw [← h, hpos]
  linarith

private lemma F1_le_F2_shifts (Z : ZetaZeroEnumeration) (L T : ℝ) (N : ℕ)
    (hN : ((posNum Z T).card : ℝ) ^ 2 * Real.exp (-2 * (N : ℝ)) ≤ 1) :
    F1 Z T L ≤ 1 + (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
  rw [F1_eq_integral_D]
  have hint1 := integrable_exp_abs_D (a := 2) (by norm_num) Z T L
  rw [← integral_add_compl (s := Icc (-(N : ℝ)) (N : ℝ)) measurableSet_Icc hint1]
  -- Tail outside [-N, N]
  have htail : (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * D_fn Z T (L + t)) ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-2 * |t|) * ((posNum Z T).card : ℝ) ^ 2)
        (Icc (-(N : ℝ)) (N : ℝ))ᶜ :=
      (integrable_exp_abs_mul_const (a := 2) (by norm_num) (((posNum Z T).card : ℝ) ^ 2)).integrableOn
    calc
      (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * D_fn Z T (L + t))
        ≤ ∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|) * ((posNum Z T).card : ℝ) ^ 2 :=
          setIntegral_mono_on hint1.integrableOn hdom measurableSet_Icc.compl
            fun t _ => mul_le_mul_of_nonneg_left (D_fn_le Z T _) (Real.exp_pos _).le
      _ = (∫ t in (Icc (-(N : ℝ)) (N : ℝ))ᶜ, Real.exp (-2 * |t|)) * ((posNum Z T).card : ℝ) ^ 2 :=
          integral_mul_const _ _
      _ = ((posNum Z T).card : ℝ) ^ 2 * Real.exp (-2 * (N : ℝ)) := by
          rw [integral_exp_tail_compl]; ring
      _ ≤ 1 := hN
  -- Body on [-N, N]
  have hkern_pt : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
      Real.exp (-2 * |t|) ≤ Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |t - (k : ℝ)|) := by
    intro t ht
    let k0 : ℤ := ⌊t⌋
    have hk0_mem : k0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by exact_mod_cast ht.1), ?_⟩
      have hlt : t < ((N : ℤ) : ℝ) + 1 := by push_cast; linarith [ht.2]
      exact Int.floor_le_iff.mpr hlt
    have hdiff : |t - (k0 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
      linarith [Int.lt_floor_add_one t]
    have hk0_abs : |(k0 : ℝ)| ≤ |t| + 1 := by
      have h1 := abs_sub_le (k0 : ℝ) t 0
      rw [sub_zero, sub_zero, abs_sub_comm] at h1
      linarith
    have hsingle : Real.exp (-2 * |t|) ≤
        Real.exp 6 * (Real.exp (-2 * |(k0 : ℝ)|) * Real.exp (-4 * |t - (k0 : ℝ)|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine hsingle.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact Finset.single_le_sum
      (f := fun k : ℤ => Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |t - (k : ℝ)|))
      (fun _ _ => by positivity) hk0_mem
  have hterm_int : ∀ k : ℤ,
      Integrable (fun t : ℝ =>
        Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t))) := by
    intro k
    have h := ((integrable_exp_abs_D (a := 4) (by norm_num) Z T (L + (k : ℝ))).comp_sub_right
      (k : ℝ)).const_mul (Real.exp (-2 * |(k : ℝ)|))
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    congr 3
    ring
  have hsum_int : Integrable (fun t : ℝ => Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t))) :=
    (integrable_finset_sum_real _ _ fun k _ => hterm_int k).const_mul _
  have hbody : (∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp (-2 * |t|) * D_fn Z T (L + t)) ≤
      (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
    calc
      (∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp (-2 * |t|) * D_fn Z T (L + t))
        ≤ ∫ t in Icc (-(N : ℝ)) (N : ℝ), Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) := by
          refine setIntegral_mono_on hint1.integrableOn hsum_int.integrableOn measurableSet_Icc
            fun t ht => ?_
          have h := mul_le_mul_of_nonneg_right (hkern_pt t ht) (D_fn_nonneg Z T (L + t))
          rw [mul_assoc, Finset.sum_mul] at h
          refine h.trans_eq ?_
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∫ t : ℝ, Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * (Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) :=
          setIntegral_le_integral hsum_int (Filter.Eventually.of_forall fun t =>
            mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun k _ =>
              mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (D_fn_nonneg Z T _))))
      _ = Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) *
              (∫ t : ℝ, Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) := by
          rw [integral_const_mul, integral_finset_sum_real _ _ fun k _ => hterm_int k]
          congr 1
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ = (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| := by
          have hshift : ∀ k : ℤ,
              (∫ t : ℝ, Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) =
                F2 Z T |L + (k : ℝ)| / 2 := by
            intro k
            have h := integral_sub_right_eq_self (μ := volume)
              (fun u : ℝ => Real.exp (-4 * |u|) * D_fn Z T ((L + (k : ℝ)) + u)) (k : ℝ)
            have hrew : (fun t : ℝ => Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T (L + t)) =
                fun t : ℝ => Real.exp (-4 * |t - (k : ℝ)|) * D_fn Z T ((L + (k : ℝ)) + (t - (k : ℝ))) := by
              ext t; congr 2; ring
            rw [hrew, h, F2_abs_eq, F2_eq_two_mul_integral_D]
            ring
          simp_rw [hshift]
          rw [show (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| =
            Real.exp 6 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              Real.exp (-2 * |(k : ℝ)|) * (F2 Z T |L + (k : ℝ)| / 2) by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring]
  linarith

theorem montgomery_F_upper_general (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → x ≤ T →
      ∀ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < AM110Seed.ord y) →
        (∑ y ∈ Γ, ∑ z ∈ Γ, ((AM110Seed.ord y * AM110Seed.ord z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
          C * (T * Real.log x + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨CF, hCF, hF2⟩ := F2_upper_bound Z hRH
  refine ⟨1 + 120 * Real.exp 6 * CF, by positivity, fun x T hx hxT Γ hΓ => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT2 : 2 ≤ T := by linarith
  set L : ℝ := Real.log x
  have hL_ge : (1 / 2 : ℝ) ≤ L := by
    have h1 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
    linarith [Real.log_two_gt_d9]
  have hL_nn : 0 ≤ L := by linarith
  have hexpL : Real.exp L = x := Real.exp_log hx_pos
  -- Rewrite double sum over Γ as F1 Z T L
  have hF1_eq : (∑ y ∈ Γ, ∑ z ∈ Γ, ((AM110Seed.ord y * AM110Seed.ord z : ℕ) : ℝ) *
      (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L)) = F1 Z T L := by
    unfold F1
    have h1 := posNum_sum_eq_full Z hRH hΓ
      (fun y => ∑ n ∈ posNum Z T, (4 / (4 + (y - (Z.zero n).im) ^ 2)) * Real.cos ((y - (Z.zero n).im) * L))
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 := posNum_sum_eq_full Z hRH hΓ
      (fun z => (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * L))
    rw [h2, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [hF1_eq]
  -- Pick cutoff N so M^2 * exp(-2N) ≤ 1
  let M : ℝ := ((posNum Z T).card : ℝ)
  let N : ℕ := ⌈Real.log (M ^ 2 + 1)⌉₊ + 1
  have hN : M ^ 2 * Real.exp (-2 * (N : ℝ)) ≤ 1 := by
    have hM1 : 1 ≤ M ^ 2 + 1 := by linarith [sq_nonneg M]
    have hlog_le : Real.log (M ^ 2 + 1) ≤ (N : ℝ) := by
      dsimp only [N]
      have h1 : Real.log (M ^ 2 + 1) ≤ (⌈Real.log (M ^ 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have h2N : Real.log (M ^ 2 + 1) ≤ 2 * (N : ℝ) := by
      linarith [Real.log_nonneg hM1]
    have hexp_ge : M ^ 2 + 1 ≤ Real.exp (2 * (N : ℝ)) := by
      rw [← Real.exp_log (by linarith : 0 < M ^ 2 + 1)]
      exact Real.exp_le_exp.mpr h2N
    rw [show -2 * (N : ℝ) = -(2 * (N : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
    linarith
  have hshift := F1_le_F2_shifts Z L T N hN
  -- Bound each shifted term exp(-2|k|) * F2 Z T |L + k|
  have hterm : ∀ k : ℤ,
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| ≤
        CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) *
          ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by
    intro k
    have hf2 := hF2 |L + (k : ℝ)| T (abs_nonneg _) hT2
    have hLk_le : |L + (k : ℝ)| + 1 ≤ 3 * L * (1 + |(k : ℝ)|) := by
      have htri : |L + (k : ℝ)| ≤ L + |(k : ℝ)| := by
        simpa [abs_of_nonneg hL_nn] using abs_add_le L (k : ℝ)
      nlinarith [abs_nonneg (k : ℝ)]
    have he1 : Real.exp (-2 * |(k : ℝ)|) ≤ Real.exp (-|(k : ℝ)|) :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg (k : ℝ)])
    have he2 : Real.exp (-2 * |(k : ℝ)|) * Real.exp |L + (k : ℝ)| ≤
        x * Real.exp (-|(k : ℝ)|) := by
      rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : |L + (k : ℝ)| ≤ L + |(k : ℝ)| := by
        simpa [abs_of_nonneg hL_nn] using abs_add_le L (k : ℝ)
      linarith
    have he3 : Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |L + (k : ℝ)|) ≤
        (1 / x) * Real.exp (-|(k : ℝ)|) := by
      have hinvx : (1 : ℝ) / x = Real.exp (-L) := by rw [← hexpL, Real.exp_neg, one_div]
      rw [hinvx, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : L ≤ |L + (k : ℝ)| + |(k : ℝ)| := by
        have h := abs_sub_le (L + (k : ℝ)) 0 (k : ℝ)
        simp only [sub_zero, add_sub_cancel_right, abs_of_nonneg hL_nn] at h
        have h' := abs_sub_le L (-((k : ℝ))) 0
        have := abs_add_le (L + (k : ℝ)) (-(k : ℝ))
        simpa [add_neg_cancel_right, abs_neg, abs_of_nonneg hL_nn] using this
      linarith [abs_nonneg (L + (k : ℝ)), abs_nonneg (k : ℝ)]
    have hp1 : Real.exp (-2 * |(k : ℝ)|) * ((T + Real.exp |L + (k : ℝ)|) * (|L + (k : ℝ)| + 1)) ≤
        (6 * T * L) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by
      have hA : Real.exp (-2 * |(k : ℝ)|) * (T + Real.exp |L + (k : ℝ)|) ≤
          2 * T * Real.exp (-|(k : ℝ)|) := by
        rw [mul_add]
        have hT1 := mul_le_mul_of_nonneg_right he1 (by linarith : 0 ≤ T)
        nlinarith [Real.exp_pos (-|(k : ℝ)|)]
      calc
        Real.exp (-2 * |(k : ℝ)|) * ((T + Real.exp |L + (k : ℝ)|) * (|L + (k : ℝ)| + 1))
          = (Real.exp (-2 * |(k : ℝ)|) * (T + Real.exp |L + (k : ℝ)|)) * (|L + (k : ℝ)| + 1) := by ring
        _ ≤ (2 * T * Real.exp (-|(k : ℝ)|)) * (3 * L * (1 + |(k : ℝ)|)) :=
            mul_le_mul hA hLk_le (by positivity) (by positivity)
        _ = (6 * T * L) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by ring
    have hp2 : Real.exp (-2 * |(k : ℝ)|) *
        (T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * |L + (k : ℝ)|)) ≤
        (T * (Real.log (T + 3)) ^ 2 / x) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by
      have h1 : Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |L + (k : ℝ)|) ≤
          (1 / x) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by
        refine he3.trans ?_
        have h1k : (1 : ℝ) ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.exp_pos _).le h1k) (by positivity)
      calc
        Real.exp (-2 * |(k : ℝ)|) * (T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * |L + (k : ℝ)|))
          = (T * (Real.log (T + 3)) ^ 2) * (Real.exp (-2 * |(k : ℝ)|) * Real.exp (-4 * |L + (k : ℝ)|)) := by ring
        _ ≤ (T * (Real.log (T + 3)) ^ 2) * ((1 / x) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (T * (Real.log (T + 3)) ^ 2 / x) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by ring
    have hp3 : Real.exp (-2 * |(k : ℝ)|) * (Real.log (T + 3)) ^ 2 ≤
        (Real.log (T + 3)) ^ 2 * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by
      have : Real.exp (-2 * |(k : ℝ)|) ≤ (1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|) := by
        have h1 : 1 ≤ 1 + |(k : ℝ)| := by linarith [abs_nonneg (k : ℝ)]
        nlinarith [Real.exp_pos (-|(k : ℝ)|)]
      nlinarith [sq_nonneg (Real.log (T + 3))]
    calc
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)|
        ≤ Real.exp (-2 * |(k : ℝ)|) * (CF * ((T + Real.exp |L + (k : ℝ)|) * (|L + (k : ℝ)| + 1) +
            T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * |L + (k : ℝ)|) +
            (Real.log (T + 3)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hf2 (Real.exp_pos _).le
      _ = CF * (Real.exp (-2 * |(k : ℝ)|) * ((T + Real.exp |L + (k : ℝ)|) * (|L + (k : ℝ)| + 1)) +
            Real.exp (-2 * |(k : ℝ)|) * (T * (Real.log (T + 3)) ^ 2 * Real.exp (-4 * |L + (k : ℝ)|)) +
            Real.exp (-2 * |(k : ℝ)|) * (Real.log (T + 3)) ^ 2) := by ring
      _ ≤ CF * ((6 * T * L) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) +
            (T * (Real.log (T + 3)) ^ 2 / x) * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) +
            (Real.log (T + 3)) ^ 2 * ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (by linarith) hCF.le
      _ = CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) *
            ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) := by ring
  have hsum_bd : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| ≤
      20 * CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) := by
    calc
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) *
              ((1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) *
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + |(k : ℝ)|) * Real.exp (-|(k : ℝ)|) := by
          rw [← Finset.mul_sum]
      _ ≤ CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) * 20 :=
          mul_le_mul_of_nonneg_left (sum_int_linear_exp N) (by positivity)
      _ = 20 * CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) := by ring
  have h1_le : (1 : ℝ) ≤ T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2 := by
    have hTL : 1 ≤ T * L := by nlinarith
    have hnn1 : 0 ≤ T * (Real.log (T + 3)) ^ 2 / x := by positivity
    have hnn2 : 0 ≤ (Real.log (T + 3)) ^ 2 := sq_nonneg _
    linarith
  have h6_le : 6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2 ≤
      6 * (T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) := by
    have hnn1 : 0 ≤ T * (Real.log (T + 3)) ^ 2 / x := by positivity
    have hnn2 : 0 ≤ (Real.log (T + 3)) ^ 2 := sq_nonneg _
    linarith
  have he6_pos : 0 < Real.exp 6 := Real.exp_pos 6
  set W : ℝ := T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2
  have hW_nn : 0 ≤ W := by positivity
  have hstep1 : (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)| ≤
      (60 * Real.exp 6 * CF) * W := by
    calc
      (Real.exp 6 / 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          Real.exp (-2 * |(k : ℝ)|) * F2 Z T |L + (k : ℝ)|
        ≤ (Real.exp 6 / 2) * (20 * CF * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (10 * Real.exp 6 * CF) * (6 * T * L + T * (Real.log (T + 3)) ^ 2 / x + (Real.log (T + 3)) ^ 2) := by ring
      _ ≤ (10 * Real.exp 6 * CF) * (6 * W) := mul_le_mul_of_nonneg_left h6_le (by positivity)
      _ = (60 * Real.exp 6 * CF) * W := by ring
  have hstep2 : (60 * Real.exp 6 * CF) * W ≤ (120 * Real.exp 6 * CF) * W := by
    have : 0 ≤ Real.exp 6 * CF * W := by positivity
    linarith [show (60 * Real.exp 6 * CF) * W = 60 * (Real.exp 6 * CF * W) by ring,
              show (120 * Real.exp 6 * CF) * W = 120 * (Real.exp 6 * CF * W) by ring]
  linarith [show (1 + 120 * Real.exp 6 * CF) * W = W + (120 * Real.exp 6 * CF) * W by ring]

theorem montgomery_F_upper (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → x ≤ T → T ≤ 8 * x ^ 2 →
      ∀ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < AM110Seed.ord y) →
        (∑ y ∈ Γ, ∑ z ∈ Γ, ((AM110Seed.ord y * AM110Seed.ord z : ℕ) : ℝ) *
          (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
          C * T * Real.log x := by
  obtain ⟨Cg, hCg, hgen⟩ := montgomery_F_upper_general hRH
  refine ⟨Cg * 289, by positivity, fun x T hx hxT hTx2 Γ hΓ => ?_⟩
  have h := hgen x T hx hxT Γ hΓ
  have hL_ge : (1 / 2 : ℝ) ≤ Real.log x := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hL_le_x : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)]
  have hlogT_le : Real.log (T + 3) ≤ 12 * Real.log x := by
    have h1 : T + 3 ≤ x ^ 12 := by
      have hx2 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
      have hx10 : (1024 : ℝ) ≤ x ^ 10 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 10
        norm_num at h
        exact h
      have hx12 : x ^ 12 = x ^ 10 * x ^ 2 := by ring
      nlinarith
    calc
      Real.log (T + 3) ≤ Real.log (x ^ 12) := Real.log_le_log (by linarith) h1
      _ = 12 * Real.log x := by rw [Real.log_pow]; norm_num
  have hsq : (Real.log (T + 3)) ^ 2 ≤ 144 * (Real.log x) ^ 2 := by
    have hlogT_nn : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
    have h2 := pow_le_pow_left₀ hlogT_nn hlogT_le 2
    linarith [show (12 * Real.log x) ^ 2 = 144 * (Real.log x) ^ 2 by ring]
  have hterm2 : T * (Real.log (T + 3)) ^ 2 / x ≤ 144 * T * Real.log x := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < x)]
    have h1 : (Real.log x) ^ 2 ≤ x * Real.log x := by nlinarith
    nlinarith
  have hterm3 : (Real.log (T + 3)) ^ 2 ≤ 144 * T * Real.log x := by
    have h1 : (Real.log x) ^ 2 ≤ T * Real.log x := by nlinarith
    linarith
  nlinarith

end

end Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
