import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace A061Aux

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private lemma sum_four_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((4 : ℝ) ^ k) ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ m := by
  have hexact : ∑ k ∈ Finset.range (m + 1), ((4 : ℝ) ^ k) = ((4 : ℝ) ^ (m + 1) - 1) / 3 := by
    induction m with
    | zero => simp; norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]
      ring
  rw [hexact, pow_succ]
  linarith

private lemma sum_inv_four_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
  have hexact : ∑ k ∈ Finset.range n, ((1 / 4 : ℝ) ^ k) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact]
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

end A061Aux

theorem Conjectures.TriangleLogSaving.A061 : (∀ (C1 C2 : ℝ), 0 < C1 → 0 < C2 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (Lh : ℕ → ℝ),
      16 ≤ N →
      let H1 : ℝ := Real.rpow (Real.log (N : ℝ)) (3 / 2 : ℝ)
      let H2 : ℝ := (N : ℝ) / H1
      (∀ i : ℕ, 2 * (2 ^ i) ≤ N → ((2 ^ i : ℕ) : ℝ) ≤ H1 →
        |Lh (2 ^ i)| ≤ C1 * (N : ℝ) * (((2 ^ i : ℕ) : ℝ) + Real.log (N : ℝ))) →
      (∀ i : ℕ, 2 * (2 ^ i) ≤ N → H2 < ((2 ^ i : ℕ) : ℝ) →
        |Lh (2 ^ i)| ≤ C2 * ((N : ℝ) ^ 2) / ((2 ^ i : ℕ) : ℝ)) →
      (∑ i ∈ (Finset.range N).filter (fun i =>
          2 * (2 ^ i) ≤ N ∧ (((2 ^ i : ℕ) : ℝ) ≤ H1 ∨ H2 < ((2 ^ i : ℕ) : ℝ))),
        (Lh (2 ^ i)) ^ 2)
        ≤ C * ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3) := by
  intro C1 C2 hC1 hC2
  refine ⟨12 * C1 ^ 2 + 2 * C2 ^ 2, by positivity, ?_⟩
  intro N Lh hN H1 H2 hlo hhi
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
    have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16_eq, Real.log_pow] at h1
    push_cast at h1
    linarith [A061Aux.half_le_log_two]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hH1_pos : 0 < H1 := Real.rpow_pos_of_pos hlogN_pos _
  have hH1_sq : H1 ^ 2 = (Real.log (N : ℝ)) ^ 3 := by
    dsimp only [H1]
    rw [sq]
    change (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) =
      (Real.log (N : ℝ)) ^ (3 : ℕ)
    rw [← Real.rpow_add hlogN_pos, ← Real.rpow_natCast]
    congr 1; norm_num
  set S := (Finset.range N).filter (fun i =>
      2 * (2 ^ i) ≤ N ∧ (((2 ^ i : ℕ) : ℝ) ≤ H1 ∨ H2 < ((2 ^ i : ℕ) : ℝ)))
  set S_lo := (Finset.range N).filter (fun i => 2 * (2 ^ i) ≤ N ∧ ((2 ^ i : ℕ) : ℝ) ≤ H1)
  set S_hi := (Finset.range N).filter (fun i => 2 * (2 ^ i) ≤ N ∧ H2 < ((2 ^ i : ℕ) : ℝ))
  have hsub_union : S ⊆ S_lo ∪ S_hi := by
    intro i hi
    simp only [S, S_lo, S_hi, Finset.mem_filter, Finset.mem_union] at hi ⊢
    rcases hi with ⟨hr, h2, hlo' | hhi'⟩
    · exact Or.inl ⟨hr, h2, hlo'⟩
    · exact Or.inr ⟨hr, h2, hhi'⟩
  have hsplit : (∑ i ∈ S, (Lh (2 ^ i)) ^ 2) ≤
      (∑ i ∈ S_lo, (Lh (2 ^ i)) ^ 2) + (∑ i ∈ S_hi, (Lh (2 ^ i)) ^ 2) := by
    have h1 : (∑ i ∈ S, (Lh (2 ^ i)) ^ 2) ≤ ∑ i ∈ S_lo ∪ S_hi, (Lh (2 ^ i)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ => sq_nonneg _)
    have h2 : (∑ i ∈ S_lo ∪ S_hi, (Lh (2 ^ i)) ^ 2) ≤
        (∑ i ∈ S_lo, (Lh (2 ^ i)) ^ 2) + (∑ i ∈ S_hi, (Lh (2 ^ i)) ^ 2) := by
      have hu := Finset.sum_union_inter (s₁ := S_lo) (s₂ := S_hi) (f := fun i => (Lh (2 ^ i)) ^ 2)
      have hinter : 0 ≤ ∑ i ∈ S_lo ∩ S_hi, (Lh (2 ^ i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    linarith
  -- Bound S_lo
  have hSlo_le : (∑ i ∈ S_lo, (Lh (2 ^ i)) ^ 2) ≤ 12 * C1 ^ 2 * ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by
    by_cases hne : S_lo.Nonempty
    · set m := S_lo.max' hne
      have hm_mem : m ∈ S_lo := Finset.max'_mem S_lo hne
      have hm_H1 : ((2 ^ m : ℕ) : ℝ) ≤ H1 := (Finset.mem_filter.mp hm_mem).2.2
      have hSlo_sub : S_lo ⊆ Finset.range (m + 1) := by
        intro i hi
        rw [Finset.mem_range]
        have := Finset.le_max' S_lo i hi
        omega
      have hm_log : (m : ℝ) ≤ 3 * Real.log (N : ℝ) := by
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hle1 : (2 : ℝ) ^ m ≤ H1 := by exact_mod_cast hm_H1
        have hlog1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log H1 := Real.log_le_log h2m_pos hle1
        rw [Real.log_pow] at hlog1
        have hlogH1 : Real.log H1 = (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) := by
          dsimp only [H1]
          change Real.log ((Real.log (N : ℝ)) ^ (3 / 2 : ℝ)) = (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ))
          rw [Real.log_rpow hlogN_pos]
        rw [hlogH1] at hlog1
        have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
          le_trans (Real.log_le_sub_one_of_pos hlogN_pos) (by linarith)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith [A061Aux.half_le_log_two]
      have hpt : ∀ i ∈ S_lo, (Lh (2 ^ i)) ^ 2 ≤
          2 * C1 ^ 2 * ((N : ℝ) ^ 2) * ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2) := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have habs := hlo i hi'.2.1 hi'.2.2
        have hsq : (Lh (2 ^ i)) ^ 2 ≤ (C1 * (N : ℝ) * (((2 ^ i : ℕ) : ℝ) + Real.log (N : ℝ))) ^ 2 := by
          rw [← sq_abs (Lh (2 ^ i))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have h2i_sq : (((2 ^ i : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ i := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have haux : (((2 ^ i : ℕ) : ℝ) + Real.log (N : ℝ)) ^ 2 ≤
            2 * ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2) := by
          nlinarith [sq_nonneg (((2 ^ i : ℕ) : ℝ) - Real.log (N : ℝ)), h2i_sq]
        have hmul := mul_le_mul_of_nonneg_left haux (by positivity : 0 ≤ (C1 * (N : ℝ)) ^ 2)
        have heq1 : (C1 * (N : ℝ) * (((2 ^ i : ℕ) : ℝ) + Real.log (N : ℝ))) ^ 2 =
            (C1 * (N : ℝ)) ^ 2 * (((2 ^ i : ℕ) : ℝ) + Real.log (N : ℝ)) ^ 2 := by ring
        have heq2 : (C1 * (N : ℝ)) ^ 2 * (2 * ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2)) =
            2 * C1 ^ 2 * ((N : ℝ) ^ 2) * ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2) := by ring
        linarith
      have hsum4 : (∑ i ∈ S_lo, (4 : ℝ) ^ i) ≤ (4 / 3 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        have h1 : (∑ i ∈ S_lo, (4 : ℝ) ^ i) ≤ ∑ i ∈ Finset.range (m + 1), (4 : ℝ) ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hSlo_sub (fun _ _ _ => by positivity)
        have h2 := A061Aux.sum_four_pow_le m
        have h4m : (4 : ℝ) ^ m ≤ (Real.log (N : ℝ)) ^ 3 := by
          have h4eq : (4 : ℝ) ^ m = (((2 ^ m : ℕ) : ℝ)) ^ 2 := by
            push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4eq, ← hH1_sq]
          exact pow_le_pow_left₀ (by positivity) hm_H1 2
        linarith
      have hcard_le : (S_lo.card : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        have h1 : S_lo.card ≤ m + 1 := by
          simpa [Finset.card_range] using Finset.card_le_card hSlo_sub
        have h1' : (S_lo.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hsum_comb : (∑ i ∈ S_lo, ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2)) ≤
          6 * (Real.log (N : ℝ)) ^ 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        have h2 : (S_lo.card : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 4 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
        have h3 : 4 * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 = 4 * (Real.log (N : ℝ)) ^ 3 := by ring
        nlinarith [pow_pos hlogN_pos 3]
      calc ∑ i ∈ S_lo, (Lh (2 ^ i)) ^ 2
          ≤ ∑ i ∈ S_lo, 2 * C1 ^ 2 * ((N : ℝ) ^ 2) * ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = 2 * C1 ^ 2 * ((N : ℝ) ^ 2) * ∑ i ∈ S_lo, ((4 : ℝ) ^ i + (Real.log (N : ℝ)) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * C1 ^ 2 * ((N : ℝ) ^ 2) * (6 * (Real.log (N : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_comb (by positivity)
        _ = 12 * C1 ^ 2 * ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  -- Bound S_hi
  have hShi_le : (∑ i ∈ S_hi, (Lh (2 ^ i)) ^ 2) ≤ 2 * C2 ^ 2 * ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by
    by_cases hne : S_hi.Nonempty
    · set m := S_hi.min' hne
      have hm_mem : m ∈ S_hi := Finset.min'_mem S_hi hne
      have hm_H2 : H2 < ((2 ^ m : ℕ) : ℝ) := (Finset.mem_filter.mp hm_mem).2.2
      have hH2_pos : 0 < H2 := by dsimp only [H2]; positivity
      have hShi_sub : S_hi ⊆ (Finset.range N).image (fun k => m + k) := by
        intro i hi
        have hi_lt : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hi_ge : m ≤ i := Finset.min'_le S_hi i hi
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨i - m, by omega, by omega⟩
      have hpt : ∀ i ∈ S_hi, (Lh (2 ^ i)) ^ 2 ≤ C2 ^ 2 * ((N : ℝ) ^ 4) * ((1 / 4 : ℝ) ^ i) := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have habs := hhi i hi'.2.1 hi'.2.2
        have hsq : (Lh (2 ^ i)) ^ 2 ≤ (C2 * ((N : ℝ) ^ 2) / ((2 ^ i : ℕ) : ℝ)) ^ 2 := by
          rw [← sq_abs (Lh (2 ^ i))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have heq : (C2 * ((N : ℝ) ^ 2) / ((2 ^ i : ℕ) : ℝ)) ^ 2 =
            C2 ^ 2 * ((N : ℝ) ^ 4) * ((1 / 4 : ℝ) ^ i) := by
          have h2i_sq : (((2 ^ i : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ i := by
            push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, h2i_sq, one_div_pow, div_eq_mul_inv]
          ring
        linarith
      have hsum_inv : (∑ i ∈ S_hi, ((1 / 4 : ℝ) ^ i)) ≤ (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ m) := by
        calc ∑ i ∈ S_hi, ((1 / 4 : ℝ) ^ i)
            ≤ ∑ i ∈ (Finset.range N).image (fun k => m + k), ((1 / 4 : ℝ) ^ i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hShi_sub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ (m + k)) :=
              Finset.sum_image (fun a _ b _ h => by omega)
          _ = ((1 / 4 : ℝ) ^ m) * ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [pow_add]
          _ ≤ ((1 / 4 : ℝ) ^ m) * (4 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left (A061Aux.sum_inv_four_pow_le N) (by positivity)
          _ = (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ m) := by ring
      have hinv4m : ((1 / 4 : ℝ) ^ m) ≤ (Real.log (N : ℝ)) ^ 3 / ((N : ℝ) ^ 2) := by
        have h4eq : (4 : ℝ) ^ m = (((2 ^ m : ℕ) : ℝ)) ^ 2 := by
          push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hH2_sq : H2 ^ 2 ≤ (4 : ℝ) ^ m := by
          rw [h4eq]; exact pow_le_pow_left₀ hH2_pos.le hm_H2.le 2
        have hinv : ((4 : ℝ) ^ m)⁻¹ ≤ (H2 ^ 2)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hH2_sq
        have hH2_inv : (H2 ^ 2)⁻¹ = (Real.log (N : ℝ)) ^ 3 / ((N : ℝ) ^ 2) := by
          dsimp only [H2]
          rw [div_pow, inv_div, hH1_sq]
        rw [one_div_pow, one_div]
        exact hinv.trans_eq hH2_inv
      have hcomb : (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ m) ≤ 2 * ((Real.log (N : ℝ)) ^ 3 / ((N : ℝ) ^ 2)) := by
        have hnn : 0 ≤ (Real.log (N : ℝ)) ^ 3 / ((N : ℝ) ^ 2) := by positivity
        linarith
      calc ∑ i ∈ S_hi, (Lh (2 ^ i)) ^ 2
          ≤ ∑ i ∈ S_hi, C2 ^ 2 * ((N : ℝ) ^ 4) * ((1 / 4 : ℝ) ^ i) := Finset.sum_le_sum hpt
        _ = C2 ^ 2 * ((N : ℝ) ^ 4) * ∑ i ∈ S_hi, ((1 / 4 : ℝ) ^ i) := by rw [← Finset.mul_sum]
        _ ≤ C2 ^ 2 * ((N : ℝ) ^ 4) * (2 * ((Real.log (N : ℝ)) ^ 3 / ((N : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_inv hcomb) (by positivity)
        _ = 2 * C2 ^ 2 * ((N : ℝ) ^ 2) * (Real.log (N : ℝ)) ^ 3 := by
            field_simp [hN_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  linarith
