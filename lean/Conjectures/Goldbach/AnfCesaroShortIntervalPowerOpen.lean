import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnfCesaroAverageGoldbachRhScaleOpen
import Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.SelbergGrhMeanSquare

open scoped Classical

namespace AnfCesaroShortPow

private lemma cesaro_lambda (m : ℕ) :
    (if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime
     then Real.log (m.minFac : ℝ) else 0) = ArithmeticFunction.vonMangoldt m := by
  have h : (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime) ↔ IsPrimePow m := by
    constructor
    · rintro ⟨k, hk, he, hp⟩
      exact (isPrimePow_nat_iff m).mpr ⟨m.minFac, k, hp, (Finset.mem_Icc.mp hk).1, he⟩
    · intro hm
      obtain ⟨k, hlog, hk, he⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp hm
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk, hlog.trans (Nat.log_le_self 2 m)⟩,
        he.symm, Nat.minFac_prime hm.ne_one⟩
  simp only [ArithmeticFunction.vonMangoldt_apply, h]

private noncomputable def err (n H : ℕ) : ℝ :=
  |(∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m) - (H : ℝ)|

private noncomputable def moment (X H : ℕ) (x : ℝ) : ℝ :=
  ‖(∑ m ∈ Finset.Icc 1 (4 * X),
     if x < (m : ℝ) ∧ (m : ℝ) ≤ x + (H : ℝ) then (ArithmeticFunction.vonMangoldt m : ℂ) else 0) -
    (H : ℂ)‖ ^ 2

private lemma moment_cell {X H n : ℕ} (hn : n < 2 * X) (hH : H ≤ X)
    {x : ℝ} (hx : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) : moment X H x = (err n H) ^ 2 := by
  have heq : (Finset.Icc 1 (4 * X)).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) ≤ x + (H : ℝ)) =
      Finset.Ioc n (n + H) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, hm, hm'⟩
      have hnm : n < m := by exact_mod_cast (hx.1.trans hm)
      refine ⟨hnm, ?_⟩
      by_contra! hh
      have hlt : ((n : ℝ) + (H : ℝ)) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
      linarith [hx.2]
    · rintro ⟨hm, hm'⟩
      have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hm)
      have hend : (m : ℝ) ≤ (n : ℝ) + (H : ℝ) := by exact_mod_cast hm'
      exact ⟨⟨by omega, by omega⟩, hx.2.trans_le hnm, by linarith [hx.1]⟩
  unfold moment err
  rw [← Finset.sum_filter, heq, ← Complex.ofReal_sum]
  rw [show (H : ℂ) = ((H : ℝ) : ℂ) by simp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma dyadic_err_sq_bound :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ X H : ℕ, 1000 ≤ X → 1 ≤ H → 100 * H ≤ X →
      ∑ n ∈ Finset.Ico X (2 * X), (err n H) ^ 2 ≤ C_S * (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_S, hCS, hs⟩ := SingleN2sSelberg.selberg_primitive_mean_square LFunction_eq_zero_re
  refine ⟨C_S, hCS, ?_⟩
  intro X H hX hH hHX
  have hXR : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hHR : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHXR : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have : (100 : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast hHX
    linarith
  have h := hs 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    (X : ℝ) (H : ℝ) hXR (by norm_num; linarith) hHR hHXR
  have hi := SingleN2sSelberg.intervalIntegrable_S_sharp (1 : DirichletCharacter ℂ 1)
    (X := (X : ℝ)) (h := (H : ℝ)) (by positivity)
  have hmax : ⌊4 * (X : ℝ)⌋₊ = 4 * X := by
    rw [show 4 * (X : ℝ) = ((4 * X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1), map_one]
  dsimp only [] at h hi
  simp only [hmax, hχ, one_mul, ite_true, Complex.ofReal_natCast] at h hi
  have hi_mom : IntervalIntegrable (moment X H) MeasureTheory.volume ((X : ℝ) / 8) (2 * (X : ℝ)) := hi
  have hcell : ∀ n ∈ Finset.Ico X (2 * X),
      (err n H) ^ 2 = ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), moment X H x := by
    intro n hn
    rw [Nat.cast_succ]
    have hcongr := intervalIntegral.integral_congr_Ioo_of_le (μ := MeasureTheory.volume)
      (f := moment X H) (g := fun _ => (err n H) ^ 2)
      (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
      (fun x hx => moment_cell (Finset.mem_Ico.mp hn).2 (by omega) hx)
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hsum_int : ∑ n ∈ Finset.Ico X (2 * X), (err n H) ^ 2 =
      ∫ x in (X : ℝ)..((2 * X : ℕ) : ℝ), moment X H x := by
    rw [Finset.sum_congr rfl hcell,
      intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) (by omega : X ≤ 2 * X)]
    intro k hk
    have hk1 : (X : ℝ) / 8 ≤ (k : ℝ) := by
      have : (X : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      have hlt : k < 2 * X := hk.2
      have hle : k + 1 ≤ 2 * X := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hle
      have h2x : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
      linarith
    have hk3 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ k)
    refine hi_mom.mono_set ?_
    rw [Set.uIcc_of_le hk3, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc hk1 hk2
  have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  rw [hsum_int, hcast]
  have hmono : ∫ x in (X : ℝ)..(2 * (X : ℝ)), moment X H x ≤
      ∫ x in ((X : ℝ) / 8)..(2 * (X : ℝ)), moment X H x := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (le_refl _)
    · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
    · exact hi_mom
  exact hmono.trans h

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

private lemma total_err_sq_bound :
    ∃ C_tot : ℝ, 0 < C_tot ∧ ∀ N H : ℕ, 4 ≤ N → 1 ≤ H → H * H ≤ N →
      ∑ n ∈ Finset.range N, (err n H) ^ 2 ≤
        C_tot * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  obtain ⟨C_S, hCS, hdyad⟩ := dyadic_err_sq_bound
  refine ⟨1200 + 3 * C_S, by positivity, ?_⟩
  intro N H hN hH hH2
  let M : ℕ := max 1000 (200 * H)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHN : H ≤ N := by nlinarith
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hsmall_term : ∀ n < N, err n H ≤ (H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
    intro n hn
    unfold err
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hsum_ub : ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m ≤
        (H : ℝ) * Real.log (2 * (N : ℝ)) := by
      calc
        ∑ m ∈ Finset.Ioc n (n + H), ArithmeticFunction.vonMangoldt m
            ≤ ∑ _m ∈ Finset.Ioc n (n + H), Real.log (2 * (N : ℝ)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1 : 1 ≤ m := by
                have := (Finset.mem_Ioc.mp hm).1
                omega
              have hm2 : m ≤ 2 * N := by
                have := (Finset.mem_Ioc.mp hm).2
                omega
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := m)
              exact h1.trans (Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
                (by exact_mod_cast hm2))
        _ = ((Finset.Ioc n (n + H)).card : ℝ) * Real.log (2 * (N : ℝ)) := by simp
        _ = (H : ℝ) * Real.log (2 * (N : ℝ)) := by
              have hcard : (Finset.Ioc n (n + H)).card = H := by simp
              rw [hcard]
    rw [abs_le]
    constructor <;> nlinarith
  have hsmall_sum : ∑ n ∈ (Finset.range N).filter (fun n => n < M), (err n H) ^ 2 ≤
      1200 * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
    have hM_le : (M : ℝ) ≤ 1200 * (H : ℝ) := by
      have : M ≤ 1200 * H := by
        dsimp only [M]
        omega
      exact_mod_cast this
    have hH2R : (H : ℝ) * (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hH2
    have hcard : ((Finset.range N).filter (fun n => n < M)).card ≤ M := by
      calc
        ((Finset.range N).filter (fun n => n < M)).card ≤ (Finset.range M).card :=
          Finset.card_le_card (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
        _ = M := Finset.card_range M
    have hcardR : (((Finset.range N).filter (fun n => n < M)).card : ℝ) ≤ 1200 * (H : ℝ) :=
      (by exact_mod_cast hcard : (((Finset.range N).filter (fun n => n < M)).card : ℝ) ≤ (M : ℝ)).trans hM_le
    have hsq_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := sq_nonneg _
    have hsq_le_cube : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
      have h1 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 * 1 ≤
          (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left hlog_ge1 hsq_nn
      linarith
    calc
      ∑ n ∈ (Finset.range N).filter (fun n => n < M), (err n H) ^ 2
          ≤ ∑ _n ∈ (Finset.range N).filter (fun n => n < M),
              ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact pow_le_pow_left₀ (abs_nonneg _) (hsmall_term n (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)) 2
      _ = (((Finset.range N).filter (fun n => n < M)).card : ℝ) *
            ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 := by simp
      _ ≤ (1200 * (H : ℝ)) * ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
      _ = 1200 * (H : ℝ) * ((H : ℝ) * (H : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ ≤ 1200 * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            have h1 : 1200 * (H : ℝ) * ((H : ℝ) * (H : ℝ)) ≤ 1200 * (H : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hH2R (by positivity)
            exact mul_le_mul_of_nonneg_right h1 hsq_nn
      _ ≤ 1200 * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left hsq_le_cube (by positivity)
  let Kset := (Finset.range (Nat.log 2 N + 1)).filter (fun k => M * 2 ^ k < N)
  have hcover : (Finset.range N).filter (fun n => ¬ n < M) ⊆
      Kset.biUnion (fun k => Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnN, hnM⟩
    have hn_lt : n < N := Finset.mem_range.mp hnN
    have hM_le_n : M ≤ n := by omega
    have hMpos : 0 < M := by dsimp only [M]; omega
    let k := Nat.log 2 (n / M)
    have hdiv_pos : 0 < n / M := Nat.div_pos hM_le_n hMpos
    have h2k_le : 2 ^ k ≤ n / M := Nat.pow_log_le_self 2 (by omega)
    have hlt_2k1 : n / M < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (n / M)
    have hMk_le_n : M * 2 ^ k ≤ n := by
      have h1 : M * 2 ^ k ≤ M * (n / M) := Nat.mul_le_mul_left M h2k_le
      exact h1.trans (Nat.mul_div_le n M)
    have hn_lt_2Mk : n < 2 * (M * 2 ^ k) := by
      have h1 : n < M * (n / M + 1) := by
        have := Nat.lt_mul_div_succ n hMpos
        linarith
      have h2 : n / M + 1 ≤ 2 ^ (k + 1) := hlt_2k1
      have h3 : M * (n / M + 1) ≤ M * 2 ^ (k + 1) := Nat.mul_le_mul_left M h2
      have h4 : M * 2 ^ (k + 1) = 2 * (M * 2 ^ k) := by ring
      omega
    have hk_le_logN : k ≤ Nat.log 2 N :=
      Nat.log_mono_right ((Nat.div_le_self n M).trans (by omega))
    refine Finset.mem_biUnion.mpr ⟨k, ?_, Finset.mem_Ico.mpr ⟨hMk_le_n, hn_lt_2Mk⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hlarge_sum : ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < M), (err n H) ^ 2 ≤
      3 * C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
    have h1 : ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < M), (err n H) ^ 2 ≤
        ∑ n ∈ Kset.biUnion (fun k => Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k))), (err n H) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => sq_nonneg _)
    have h2 : ∑ n ∈ Kset.biUnion (fun k => Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k))), (err n H) ^ 2 ≤
        ∑ k ∈ Kset, ∑ n ∈ Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k)), (err n H) ^ 2 :=
      sum_biUnion_le_of_nonneg Kset _ (fun n => (err n H) ^ 2) (fun _ => sq_nonneg _)
    have hblock : ∀ k ∈ Kset,
        ∑ n ∈ Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k)), (err n H) ^ 2 ≤
          C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      intro k hk
      have hMkN : M * 2 ^ k < N := (Finset.mem_filter.mp hk).2
      have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hM1000 : 1000 ≤ M * 2 ^ k := by
        have hM1 : 1000 ≤ M := le_max_left _ _
        nlinarith
      have h100H : 100 * H ≤ M * 2 ^ k := by
        have hM2 : 200 * H ≤ M := le_max_right _ _
        nlinarith
      have hbd := hdyad (M * 2 ^ k) H hM1000 hH h100H
      have hMkR : ((M * 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMkN.le
      have hlog_le : Real.log ((M * 2 ^ k : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
        have hpos : (0 : ℝ) < ((M * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast (show 0 < M * 2 ^ k by omega)
        have hl : Real.log ((M * 2 ^ k : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log hpos (by linarith)
        linarith
      have hlog_nn : 0 ≤ Real.log ((M * 2 ^ k : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * 2 ^ k by omega))
      have hlogsq : (Real.log ((M * 2 ^ k : ℕ) : ℝ)) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have hmul1 : C_S * (H : ℝ) * ((M * 2 ^ k : ℕ) : ℝ) ≤ C_S * (H : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hMkR (by positivity)
      exact hbd.trans (mul_le_mul hmul1 hlogsq (sq_nonneg _) (by positivity))
    have hKcard : (Kset.card : ℝ) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
      have hc1 : Kset.card ≤ Nat.log 2 N + 1 := by
        calc
          Kset.card ≤ (Finset.range (Nat.log 2 N + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Nat.log 2 N + 1 := Finset.card_range _
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
      have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (by positivity) hpow2
        rwa [Real.log_pow] at this
      have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hNpos (by linarith)
      have hc1R : (Kset.card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by exact_mod_cast hc1
      nlinarith
    calc
      ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < M), (err n H) ^ 2
          ≤ ∑ k ∈ Kset, ∑ n ∈ Finset.Ico (M * 2 ^ k) (2 * (M * 2 ^ k)), (err n H) ^ 2 := h1.trans h2
      _ ≤ ∑ _k ∈ Kset, (C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
            Finset.sum_le_sum hblock
      _ = (Kset.card : ℝ) * (C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by simp
      _ ≤ (3 * (Real.log (2 * (N : ℝ)) + 1)) *
            (C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hKcard (by positivity)
      _ = 3 * C_S * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun n => n < M) (fun n => (err n H) ^ 2)).symm
  rw [hsplit]
  linarith

private lemma psi_grh_err_bound :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ N : ℕ, 2 ≤ N →
      |(∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m) - (N : ℝ)| ≤
        C_p * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hzero : 0 ∉ Finset.Icc 1 N := by simp
  have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  simpa [Finset.sum_filter, Nat.mod_one, hr, Finset.sum_insert hzero] using
    hAP 1 0 N (by decide) (by decide) hN

private lemma short_sum_rewrite (N H : ℕ) :
    ∑ n ∈ Finset.Icc (N + 1) (N + H),
      ∑ a ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) =
    (∑ a ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) +
    (∑ a ∈ Finset.Icc (N + 1) (N + H),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b) := by
  have hL : ∀ n ∈ Finset.Icc (N + 1) (N + H),
      ∑ a ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) =
      ∑ a ∈ Finset.Icc 1 (N + H),
        if a < n then ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) else 0 := by
    intro n hn
    have hnNH : n ≤ N + H := (Finset.mem_Icc.mp hn).2
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha hna
      have han : a = n := by omega
      subst han
      simp
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  have hpart : Finset.Icc 1 (N + H) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + H) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + H)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    have haIcc := Finset.mem_Icc.mp ha
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨a + b, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n _
      rfl
  · refine Finset.sum_congr rfl fun a ha => ?_
    have haIcc := Finset.mem_Icc.mp ha
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n - a) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    · intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨a + b, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n _
      rfl

private lemma log_poly_le_rpow (α : ℝ) (hα : 0 < α) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → (Real.log (2 * x) + 1) ^ k ≤ K * x ^ α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let β := α / ((k : ℝ) + 1)
  have hβ : 0 < β := by positivity
  refine ⟨(2 ^ β / β + 1) ^ k, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have h2x1 : 1 ≤ 2 * x := by linarith
  have hlog := Real.log_le_rpow_div (by positivity : 0 ≤ 2 * x) hβ
  have hxβ1 : 1 ≤ x ^ β := Real.one_le_rpow (by linarith) hβ.le
  have hstep : Real.log (2 * x) + 1 ≤ (2 ^ β / β + 1) * x ^ β := by
    rw [Real.mul_rpow (by norm_num) hx0.le] at hlog
    have h1 : (2 : ℝ) ^ β * x ^ β / β = (2 ^ β / β) * x ^ β := by ring
    rw [h1] at hlog
    linarith
  have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg h2x1]) hstep k
  rw [mul_pow, ← Real.rpow_natCast (x ^ β), ← Real.rpow_mul hx0.le] at hpow
  have hexp : β * (k : ℝ) ≤ α := by
    dsimp only [β]
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    nlinarith
  have hrpow_le : x ^ (β * (k : ℝ)) ≤ x ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  exact hpow.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

private lemma case_large_theta (θ ε : ℝ) (hθ_big : (1 : ℝ) / 2 < θ) (hθ1 : θ < 1) (hε0 : 0 < ε) :
    let Λ : ℕ → ℝ := fun m =>
      if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
        Real.log (m.minFac : ℝ)
      else 0
    let R : ℕ → ℝ := fun n =>
      (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let H : ℕ := ⌊(N : ℝ) ^ θ⌋₊
        (1 - ε) * (H : ℝ) * (N : ℝ) ≤ (Finset.Icc (N + 1) (N + H)).sum R ∧
        (Finset.Icc (N + 1) (N + H)).sum R ≤ (1 + ε) * (H : ℝ) * (N : ℝ) := by
  intro Λ R
  let δ : ℝ := (θ - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C, hC, havg⟩ := Conjectures.Goldbach.AnfCesaroAverageGoldbachRhScaleOpen δ hδ
  let γ : ℝ := min (1 - θ) (θ - (1 / 2 + δ))
  have hγ : 0 < γ := by
    dsimp only [γ, δ]
    exact lt_min (by linarith) (by linarith)
  let Mreal : ℝ := max 16 ((max 4 ((2 + 16 * C) / ε)) ^ (1 / γ))
  refine ⟨max 16 (⌈Mreal⌉₊ + 1), by omega, ?_⟩
  intro N hN
  dsimp only
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNgeM : Mreal ≤ (N : ℝ) := by
    have h1 : ⌈Mreal⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Mreal ≤ (⌈Mreal⌉₊ : ℝ) := Nat.le_ceil Mreal
    have h3 : ((⌈Mreal⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNγ_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos γ
  have hNγ : max 4 ((2 + 16 * C) / ε) ≤ (N : ℝ) ^ γ := by
    have hbase : 0 ≤ max 4 ((2 + 16 * C) / ε) := by positivity
    have h1 : (max 4 ((2 + 16 * C) / ε)) ^ (1 / γ) ≤ (N : ℝ) := (le_max_right _ _).trans hNgeM
    have h2 := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
    exact h2
  have hNθ_ge : 4 ≤ (N : ℝ) ^ θ := by
    have hγ_le_θ : γ ≤ θ := by
      dsimp only [γ, δ]
      exact (min_le_right _ _).trans (by linarith)
    exact (le_max_left _ _).trans (hNγ.trans (Real.rpow_le_rpow_of_exponent_le hN1 hγ_le_θ))
  let H : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hH_ge : (N : ℝ) ^ θ - 1 < (H : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ θ)
    linarith
  have hH_half : (1 / 2 : ℝ) * (N : ℝ) ^ θ ≤ (H : ℝ) := by linarith
  have hH_le_N : (H : ℝ) ≤ (N : ℝ) :=
    hH_le.trans ((Real.rpow_le_rpow_of_exponent_le hN1 hθ1.le).trans (by simp))
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hdiff_sum : (Finset.Icc (N + 1) (N + H)).sum R =
      (Finset.Icc 1 (N + H)).sum R - (Finset.Icc 1 N).sum R := by
    have hU : Finset.Icc 1 (N + H) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (N + H) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hD : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (N + H)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hU, Finset.sum_union hD]
    ring
  have hb1 := havg (N + H) (by omega)
  have hb2 := havg N (by omega)
  have hNH_le : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    linarith
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ 4 := by
    have h1 : (2 : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [δ]; linarith)
    have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    linarith
  have hNH_pow : ((N + H : ℕ) : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    have h1 : ((N + H : ℕ) : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (2 * (N : ℝ)) ^ ((3 : ℝ) / 2 + δ) :=
      Real.rpow_le_rpow (by positivity) hNH_le (by positivity)
    rw [Real.mul_rpow (by norm_num) hNpos.le] at h1
    have hnn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2 + δ) := by positivity
    nlinarith
  have hmain_diff : ((N + H : ℕ) : ℝ) ^ 2 / 2 - (N : ℝ) ^ 2 / 2 =
      (H : ℝ) * (N : ℝ) + (H : ℝ) ^ 2 / 2 := by
    push_cast
    ring
  have herr_total : |(Finset.Icc (N + 1) (N + H)).sum R - (H : ℝ) * (N : ℝ)| ≤
      (H : ℝ) ^ 2 / 2 + 5 * C * (N : ℝ) ^ ((3 : ℝ) / 2 + δ) := by
    rw [hdiff_sum]
    have hrearr :
        ((Finset.Icc 1 (N + H)).sum R - (Finset.Icc 1 N).sum R) - (H : ℝ) * (N : ℝ) =
        (((Finset.Icc 1 (N + H)).sum R - ((N + H : ℕ) : ℝ) ^ 2 / 2) -
          ((Finset.Icc 1 N).sum R - (N : ℝ) ^ 2 / 2)) + (H : ℝ) ^ 2 / 2 := by
      linarith [hmain_diff]
    rw [hrearr]
    have h1 := abs_add_le
      (((Finset.Icc 1 (N + H)).sum R - ((N + H : ℕ) : ℝ) ^ 2 / 2) -
        ((Finset.Icc 1 N).sum R - (N : ℝ) ^ 2 / 2)) ((H : ℝ) ^ 2 / 2)
    have h2 := abs_sub
      ((Finset.Icc 1 (N + H)).sum R - ((N + H : ℕ) : ℝ) ^ 2 / 2)
      ((Finset.Icc 1 N).sum R - (N : ℝ) ^ 2 / 2)
    have habsH : |(H : ℝ) ^ 2 / 2| = (H : ℝ) ^ 2 / 2 := abs_of_nonneg (by positivity)
    rw [habsH] at h1
    nlinarith [h1, h2, hb1, hb2, hNH_pow]
  have hH2_small : (H : ℝ) ^ 2 / 2 ≤ (H : ℝ) * (N : ℝ) * ((2 : ℝ) / (N : ℝ) ^ γ) := by
    have hle : (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ]; linarith [min_le_left (1 - θ) (θ - (1 / 2 + δ))])
    have hsub : (N : ℝ) ^ (1 - γ) = (N : ℝ) / (N : ℝ) ^ γ := by
      rw [Real.rpow_sub hNpos, Real.rpow_one]
    have hH_le2 : (H : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ γ := hH_le.trans (hle.trans_eq hsub)
    have hmul : (H : ℝ) * (H : ℝ) ≤ (H : ℝ) * ((N : ℝ) / (N : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left hH_le2 hH_pos.le
    have hnn : 0 ≤ (H : ℝ) * ((N : ℝ) / (N : ℝ) ^ γ) := by positivity
    have heq : (H : ℝ) * (N : ℝ) * ((2 : ℝ) / (N : ℝ) ^ γ) = 2 * ((H : ℝ) * ((N : ℝ) / (N : ℝ) ^ γ)) := by ring
    rw [heq, sq]
    linarith
  have hC_small : 5 * C * (N : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (H : ℝ) * (N : ℝ) * (10 * C / (N : ℝ) ^ γ) := by
    have hle : (N : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (N : ℝ) ^ (θ - γ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ]; linarith [min_le_right (1 - θ) (θ - (1 / 2 + δ))])
    have hsub : (N : ℝ) ^ (θ - γ) = (N : ℝ) ^ θ / (N : ℝ) ^ γ := Real.rpow_sub hNpos θ γ
    have hsplit : (N : ℝ) ^ ((3 : ℝ) / 2 + δ) = (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
      rw [show ((3 : ℝ) / 2 + δ) = 1 + ((1 : ℝ) / 2 + δ) by ring, Real.rpow_add hNpos, Real.rpow_one]
    have h1 : (N : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (N : ℝ) * ((N : ℝ) ^ θ / (N : ℝ) ^ γ) := by
      rw [hsplit, ← hsub]
      exact mul_le_mul_of_nonneg_left hle hNpos.le
    have h2 : (N : ℝ) ^ θ / (N : ℝ) ^ γ ≤ 2 * (H : ℝ) / (N : ℝ) ^ γ :=
      div_le_div_of_nonneg_right (by linarith [hH_half]) hNγ_pos.le
    have h3 : (N : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ (N : ℝ) * (2 * (H : ℝ) / (N : ℝ) ^ γ) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hNpos.le)
    have h4 : 5 * C * (N : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤ 5 * C * ((N : ℝ) * (2 * (H : ℝ) / (N : ℝ) ^ γ)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith [hC])
    have h5 : 5 * C * ((N : ℝ) * (2 * (H : ℝ) / (N : ℝ) ^ γ)) = (H : ℝ) * (N : ℝ) * (10 * C / (N : ℝ) ^ γ) := by
      ring
    linarith only [h4, h5]
  have hcoeff_le : (2 : ℝ) / (N : ℝ) ^ γ + 10 * C / (N : ℝ) ^ γ ≤ ε := by
    have hNγ_ge : (2 + 16 * C) / ε ≤ (N : ℝ) ^ γ := (le_max_right _ _).trans hNγ
    have hmul : 2 + 16 * C ≤ (N : ℝ) ^ γ * ε := (div_le_iff₀ hε0).mp hNγ_ge
    rw [← add_div, div_le_iff₀ hNγ_pos]
    linarith
  have hfinal : |(Finset.Icc (N + 1) (N + H)).sum R - (H : ℝ) * (N : ℝ)| ≤ ε * (H : ℝ) * (N : ℝ) := by
    have h1 : (H : ℝ) ^ 2 / 2 + 5 * C * (N : ℝ) ^ ((3 : ℝ) / 2 + δ) ≤
        (H : ℝ) * (N : ℝ) * ((2 : ℝ) / (N : ℝ) ^ γ + 10 * C / (N : ℝ) ^ γ) := by linarith
    have h2 : (H : ℝ) * (N : ℝ) * ((2 : ℝ) / (N : ℝ) ^ γ + 10 * C / (N : ℝ) ^ γ) ≤
        (H : ℝ) * (N : ℝ) * ε :=
      mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
    linarith [herr_total, h1, h2]
  rcases abs_le.mp hfinal with ⟨hl, hu⟩
  constructor <;> linarith

private lemma case_small_theta (θ ε : ℝ) (hθ0 : 0 < θ) (hθ_le : θ ≤ (1 : ℝ) / 2) (hε0 : 0 < ε) :
    let Λ : ℕ → ℝ := fun m =>
      if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
        Real.log (m.minFac : ℝ)
      else 0
    let R : ℕ → ℝ := fun n =>
      (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let H : ℕ := ⌊(N : ℝ) ^ θ⌋₊
        (1 - ε) * (H : ℝ) * (N : ℝ) ≤ (Finset.Icc (N + 1) (N + H)).sum R ∧
        (Finset.Icc (N + 1) (N + H)).sum R ≤ (1 + ε) * (H : ℝ) * (N : ℝ) := by
  intro Λ R
  obtain ⟨C_tot, hCtot, hvar⟩ := total_err_sq_bound
  obtain ⟨C_p, hCp, hpsi_err⟩ := psi_grh_err_bound
  obtain ⟨K1, hK1, hlog1⟩ := log_poly_le_rpow (θ / 4) (by positivity) 2
  obtain ⟨K2, hK2, hlog2⟩ := log_poly_le_rpow (1 / 4) (by norm_num) 2
  let C_lin : ℝ := 1 + C_p * K2
  let C_cs : ℝ := Real.sqrt (C_lin * C_tot) * K1
  let C_tail : ℝ := K1
  let C_psi : ℝ := C_p * K2
  let γ : ℝ := θ / 4
  have hγ : 0 < γ := by positivity
  let B_big : ℝ := max 4 ((C_psi + 2 * C_cs + 2 * C_tail + 1) / ε)
  let Mreal : ℝ := max 16 (B_big ^ (1 / γ))
  refine ⟨max 16 (⌈Mreal⌉₊ + 1), by omega, ?_⟩
  intro N hN
  dsimp only
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNgeM : Mreal ≤ (N : ℝ) := by
    have h1 : ⌈Mreal⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Mreal ≤ (⌈Mreal⌉₊ : ℝ) := Nat.le_ceil Mreal
    have h3 : ((⌈Mreal⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hNγ_pos : 0 < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNpos γ
  have hNγ : B_big ≤ (N : ℝ) ^ γ := by
    have hbase : 0 ≤ B_big := by positivity
    have h1 : B_big ^ (1 / γ) ≤ (N : ℝ) := (le_max_right _ _).trans hNgeM
    have h2 := Real.rpow_le_rpow (by positivity) h1 hγ.le
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hγ.ne', Real.rpow_one] at h2
    exact h2
  have hNθ_ge : 4 ≤ (N : ℝ) ^ θ := by
    have hγ_le_θ : γ ≤ θ := by dsimp only [γ]; linarith
    exact (le_max_left _ _).trans (hNγ.trans (Real.rpow_le_rpow_of_exponent_le hN1 hγ_le_θ))
  let H : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hH_le : (H : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hH_ge : (N : ℝ) ^ θ - 1 < (H : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ θ)
    linarith
  have hH_half : (1 / 2 : ℝ) * (N : ℝ) ^ θ ≤ (H : ℝ) := by linarith
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith
  have hH_ge1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH2_le : H * H ≤ N := by
    have h1 : ((H * H : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hsq : (H : ℝ) * (H : ℝ) ≤ (N : ℝ) ^ θ * (N : ℝ) ^ θ :=
        mul_le_mul hH_le hH_le hH_pos.le (by positivity)
      rw [← Real.rpow_add hNpos] at hsq
      have hle1 : (N : ℝ) ^ (θ + θ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hθ_le])
      rw [Real.rpow_one] at hle1
      exact hsq.trans hle1
    exact_mod_cast h1
  have hR_rew : (Finset.Icc (N + 1) (N + H)).sum R =
      (∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) +
      (∑ a ∈ Finset.Icc (N + 1) (N + H),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b) := by
    have hR : ∀ n, R n = ∑ a ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a) := by
      intro n
      dsimp only [R, Λ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [cesaro_lambda, cesaro_lambda]
    simp_rw [hR]
    exact short_sum_rewrite N H
  rw [hR_rew]
  have hpsiN_err : |(∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ)| ≤
      C_psi * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := hpsi_err N (by omega)
    have h2 := hlog2 (N : ℝ) hN2
    have hlog_le : (Real.log (2 * (N : ℝ))) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (by linarith) 2
    have h3 : (Real.log (2 * (N : ℝ))) ^ 2 ≤ K2 * (N : ℝ) ^ ((1 : ℝ) / 4) := hlog_le.trans h2
    have h4 : Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
      norm_num
    calc
      _ ≤ C_p * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := h1
      _ ≤ C_p * Real.sqrt (N : ℝ) * (K2 * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_p * K2 * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = C_psi * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [h4]
  have hpsiN_ub : ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a ≤ C_lin * (N : ℝ) := by
    have hle := (abs_le.mp hpsiN_err).2
    have hpow : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      rwa [Real.rpow_one] at h1
    have hCpsi_nn : 0 ≤ C_psi := mul_nonneg hCp.le hK2.le
    have hmul : C_psi * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ C_psi * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hCpsi_nn
    have hdef : C_lin * (N : ℝ) = (N : ℝ) + C_psi * (N : ℝ) := by
      dsimp only [C_lin, C_psi]
      ring
    linarith only [hle, hmul, hdef]
  have htail_nn : 0 ≤ ∑ a ∈ Finset.Icc (N + 1) (N + H),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b := by
    refine Finset.sum_nonneg fun a _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_
    exact Finset.sum_nonneg fun b _ => ArithmeticFunction.vonMangoldt_nonneg
  have htail_ub : ∑ a ∈ Finset.Icc (N + 1) (N + H),
      ArithmeticFunction.vonMangoldt a *
        ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b ≤
      (H : ℝ) * (N : ℝ) * (2 * C_tail / (N : ℝ) ^ γ) := by
    have hH_le_N : H ≤ N := by nlinarith
    have hterm : ∀ a ∈ Finset.Icc (N + 1) (N + H),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b ≤
        (H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      intro a ha
      have haIcc := Finset.mem_Icc.mp ha
      have ha_ub : ArithmeticFunction.vonMangoldt a ≤ Real.log (2 * (N : ℝ)) + 1 := by
        have h1 := ArithmeticFunction.vonMangoldt_le_log (n := a)
        have h2 : Real.log (a : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast (show a ≤ 2 * N by omega))
        linarith
      have hb_ub : ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b ≤
          (H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
        calc
          _ ≤ ∑ _b ∈ Finset.Icc 1 (N + H - a), (Real.log (2 * (N : ℝ)) + 1) := by
                refine Finset.sum_le_sum fun b hb => ?_
                have hbIcc := Finset.mem_Icc.mp hb
                have h1 := ArithmeticFunction.vonMangoldt_le_log (n := b)
                have h2 : Real.log (b : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < b by omega))
                    (by exact_mod_cast (show b ≤ 2 * N by omega))
                linarith
          _ = ((Finset.Icc 1 (N + H - a)).card : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by linarith)])
                have hc : (Finset.Icc 1 (N + H - a)).card ≤ H := by
                  simp only [Nat.card_Icc]
                  omega
                exact_mod_cast hc
      have hmul := mul_le_mul ha_ub hb_ub
        (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by linarith)])
      linarith
    have h1 : ∑ a ∈ Finset.Icc (N + 1) (N + H),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b ≤
        (H : ℝ) * ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
      calc
        _ ≤ ∑ _a ∈ Finset.Icc (N + 1) (N + H), ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
              Finset.sum_le_sum hterm
        _ = ((Finset.Icc (N + 1) (N + H)).card : ℝ) * ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by simp
        _ = (H : ℝ) * ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
              have hc : (Finset.Icc (N + 1) (N + H)).card = H := by
                simp only [Nat.card_Icc]
                omega
              rw [hc]
    have hH2R : (H : ℝ) * (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hH2_le
    have hlog_bd := hlog1 (N : ℝ) hN2
    have hH_inv : (N : ℝ) ^ (θ / 4) ≤ 2 * (H : ℝ) / (N : ℝ) ^ γ := by
      have hsub : (N : ℝ) ^ (θ - γ) = (N : ℝ) ^ θ / (N : ℝ) ^ γ := Real.rpow_sub hNpos θ γ
      have hle : (N : ℝ) ^ (θ / 4) ≤ (N : ℝ) ^ (θ - γ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [γ]; linarith)
      have hdiv : (N : ℝ) ^ θ / (N : ℝ) ^ γ ≤ 2 * (H : ℝ) / (N : ℝ) ^ γ :=
        div_le_div_of_nonneg_right (by linarith [hH_half]) hNγ_pos.le
      exact hle.trans (hsub.trans_le hdiv)
    calc
      _ ≤ (H : ℝ) * ((H : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := h1
      _ = ((H : ℝ) * (H : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ ≤ (N : ℝ) * (K1 * (N : ℝ) ^ (θ / 4)) :=
            mul_le_mul hH2R hlog_bd (sq_nonneg _) hNpos.le
      _ ≤ (N : ℝ) * (K1 * (2 * (H : ℝ) / (N : ℝ) ^ γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_inv hK1.le) hNpos.le
      _ = (H : ℝ) * (N : ℝ) * (2 * C_tail / (N : ℝ) ^ γ) := by dsimp only [C_tail]; ring
  have hcs_err : |(∑ a ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt a *
        ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ)))| ≤
      (H : ℝ) * (N : ℝ) * (2 * C_cs / (N : ℝ) ^ γ) := by
    have hsq_cs : (∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a * err (N - a) H) ^ 2 ≤
        (∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a) ^ 2) *
        (∑ a ∈ Finset.Icc 1 N, (err (N - a) H) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hfac1 : ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a) ^ 2 ≤
        C_lin * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      calc
        ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt a) ^ 2
            ≤ ∑ a ∈ Finset.Icc 1 N,
                ArithmeticFunction.vonMangoldt a * (Real.log (2 * (N : ℝ)) + 1) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haIcc := Finset.mem_Icc.mp ha
              rw [sq]
              refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
              have h1 := ArithmeticFunction.vonMangoldt_le_log (n := a)
              have h2 : Real.log (a : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
                Real.log_le_log (by exact_mod_cast (show 0 < a by omega))
                  (by exact_mod_cast (show a ≤ 2 * N by omega))
              linarith
        _ = (∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) * (Real.log (2 * (N : ℝ)) + 1) := by
              rw [← Finset.sum_mul]
        _ ≤ (C_lin * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_right hpsiN_ub (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by linarith)])
    have hfac2 : ∑ a ∈ Finset.Icc 1 N, (err (N - a) H) ^ 2 ≤
        C_tot * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
      have hbij : ∑ a ∈ Finset.Icc 1 N, (err (N - a) H) ^ 2 =
          ∑ n ∈ Finset.range N, (err n H) ^ 2 := by
        refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
          omega
        · intro a1 ha1 a2 ha2 heq
          simp only [Finset.mem_Icc] at ha1 ha2
          omega
        · intro n hn
          simp only [Finset.mem_range] at hn
          refine ⟨N - n, ?_, by omega⟩
          simp only [Finset.mem_Icc]
          omega
        · intro a _
          rfl
      rw [hbij]
      exact hvar N H (by omega) hH_ge1 hH2_le
    have hprod_le : (∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a * err (N - a) H) ^ 2 ≤
        (Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) ^ 2 := by
      have hrhs : (Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) ^ 2 =
          (C_lin * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) *
          (C_tot * (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hH_pos.le]
        ring
      rw [hrhs]
      have hfac1_nn : 0 ≤ C_lin * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
        have hClin_nn : 0 ≤ C_lin := by dsimp only [C_lin]; positivity
        have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by linarith)]
        exact mul_nonneg (mul_nonneg hClin_nn hNpos.le) hlog_nn
      exact hsq_cs.trans (mul_le_mul hfac1 hfac2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hfac1_nn)
    have habs_le_sum : |(∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a *
          ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ)))| ≤
        ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a * err (N - a) H := by
      calc
        _ ≤ ∑ a ∈ Finset.Icc 1 N,
              |ArithmeticFunction.vonMangoldt a *
                ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a * err (N - a) H := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              rfl
    have hsqrt_le : ∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a * err (N - a) H ≤
        Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hNpos.le) (sq_nonneg _)
      exact le_of_sq_le_sq hprod_le hnn
    have hlog_bd := hlog1 (N : ℝ) hN2
    have hsqrtH_lb : (N : ℝ) ^ (θ / 4) * (N : ℝ) ^ γ ≤ 2 * Real.sqrt (H : ℝ) := by
      have h1 : (N : ℝ) ^ (θ / 4) * (N : ℝ) ^ γ = (N : ℝ) ^ (θ / 2) := by
        dsimp only [γ]
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      rw [h1]
      have hsq : ((N : ℝ) ^ (θ / 2)) ^ 2 ≤ (2 * Real.sqrt (H : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hH_pos.le, ← Real.rpow_natCast ((N : ℝ) ^ (θ / 2)),
          ← Real.rpow_mul hNpos.le]
        have h2 : θ / 2 * ((2 : ℕ) : ℝ) = θ := by push_cast; ring
        rw [h2]
        linarith only [hH_half]
      exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have hstep : Real.sqrt (H : ℝ) * (N : ℝ) ^ (θ / 4) ≤ (H : ℝ) * (2 / (N : ℝ) ^ γ) := by
      rw [← mul_div_assoc, le_div_iff₀ hNγ_pos]
      have h1 := mul_le_mul_of_nonneg_left hsqrtH_lb (Real.sqrt_nonneg (H : ℝ))
      have h2 : Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ)) = 2 * (H : ℝ) := by
        have hself := Real.mul_self_sqrt hH_pos.le
        linarith only [hself]
      have h3 : Real.sqrt (H : ℝ) * (N : ℝ) ^ (θ / 4) * (N : ℝ) ^ γ =
          Real.sqrt (H : ℝ) * ((N : ℝ) ^ (θ / 4) * (N : ℝ) ^ γ) := by ring
      linarith only [h1, h2, h3]
    have hCcs_nn : 0 ≤ C_cs := mul_nonneg (Real.sqrt_nonneg _) hK1.le
    calc
      _ ≤ Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
            habs_le_sum.trans hsqrt_le
      _ ≤ Real.sqrt (C_lin * C_tot) * Real.sqrt (H : ℝ) * (N : ℝ) * (K1 * (N : ℝ) ^ (θ / 4)) :=
            mul_le_mul_of_nonneg_left hlog_bd
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hNpos.le)
      _ = C_cs * (N : ℝ) * (Real.sqrt (H : ℝ) * (N : ℝ) ^ (θ / 4)) := by dsimp only [C_cs]; ring
      _ ≤ C_cs * (N : ℝ) * ((H : ℝ) * (2 / (N : ℝ) ^ γ)) :=
            mul_le_mul_of_nonneg_left hstep (mul_nonneg hCcs_nn hNpos.le)
      _ = (H : ℝ) * (N : ℝ) * (2 * C_cs / (N : ℝ) ^ γ) := by ring
  have hpsi_H_err : |(H : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ))| ≤
      (H : ℝ) * (N : ℝ) * (C_psi / (N : ℝ) ^ γ) := by
    rw [abs_mul, abs_of_nonneg hH_pos.le]
    have hγ14 : γ ≤ 1 / 4 := by dsimp only [γ]; linarith
    have hpow : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / (N : ℝ) ^ γ := by
      have hsub : (N : ℝ) ^ (1 - γ) = (N : ℝ) / (N : ℝ) ^ γ := by
        rw [Real.rpow_sub hNpos, Real.rpow_one]
      rw [← hsub]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc
      (H : ℝ) * |(∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ)|
          ≤ (H : ℝ) * (C_psi * (N : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hpsiN_err hH_pos.le
      _ ≤ (H : ℝ) * (C_psi * ((N : ℝ) / (N : ℝ) ^ γ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hH_pos.le
      _ = (H : ℝ) * (N : ℝ) * (C_psi / (N : ℝ) ^ γ) := by ring
  have hrearr :
      ((∑ a ∈ Finset.Icc 1 N,
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) +
        (∑ a ∈ Finset.Icc (N + 1) (N + H),
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b)) -
        (H : ℝ) * (N : ℝ) =
      ((H : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ))) +
      (∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a *
          ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ))) +
      (∑ a ∈ Finset.Icc (N + 1) (N + H),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b) := by
    have hmul_sum : ∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a *
          ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ)) =
        (∑ a ∈ Finset.Icc 1 N,
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) -
        (H : ℝ) * (∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (H : ℝ)]
    linarith
  have htotal_abs : |((∑ a ∈ Finset.Icc 1 N,
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) +
        (∑ a ∈ Finset.Icc (N + 1) (N + H),
          ArithmeticFunction.vonMangoldt a *
            ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b)) -
        (H : ℝ) * (N : ℝ)| ≤
      ε * (H : ℝ) * (N : ℝ) := by
    rw [hrearr]
    have h1 := abs_add_le
      (((H : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ))) +
        (∑ a ∈ Finset.Icc 1 N,
          ArithmeticFunction.vonMangoldt a *
            ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ))))
      (∑ a ∈ Finset.Icc (N + 1) (N + H),
        ArithmeticFunction.vonMangoldt a *
          ∑ b ∈ Finset.Icc 1 (N + H - a), ArithmeticFunction.vonMangoldt b)
    have h2 := abs_add_le
      ((H : ℝ) * ((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a) - (N : ℝ)))
      (∑ a ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt a *
          ((∑ b ∈ Finset.Ioc (N - a) (N - a + H), ArithmeticFunction.vonMangoldt b) - (H : ℝ)))
    rw [abs_of_nonneg htail_nn] at h1
    have hcoeff_le : C_psi / (N : ℝ) ^ γ + 2 * C_cs / (N : ℝ) ^ γ + 2 * C_tail / (N : ℝ) ^ γ ≤ ε := by
      have hNγ_ge : (C_psi + 2 * C_cs + 2 * C_tail + 1) / ε ≤ (N : ℝ) ^ γ := (le_max_right _ _).trans hNγ
      have hmul : C_psi + 2 * C_cs + 2 * C_tail + 1 ≤ (N : ℝ) ^ γ * ε := (div_le_iff₀ hε0).mp hNγ_ge
      rw [← add_div, ← add_div, div_le_iff₀ hNγ_pos]
      linarith only [hmul]
    have hcomb : (H : ℝ) * (N : ℝ) * (C_psi / (N : ℝ) ^ γ) +
        (H : ℝ) * (N : ℝ) * (2 * C_cs / (N : ℝ) ^ γ) +
        (H : ℝ) * (N : ℝ) * (2 * C_tail / (N : ℝ) ^ γ) ≤
        (H : ℝ) * (N : ℝ) * ε := by
      have hfac : (H : ℝ) * (N : ℝ) * (C_psi / (N : ℝ) ^ γ) +
          (H : ℝ) * (N : ℝ) * (2 * C_cs / (N : ℝ) ^ γ) +
          (H : ℝ) * (N : ℝ) * (2 * C_tail / (N : ℝ) ^ γ) =
          (H : ℝ) * (N : ℝ) * (C_psi / (N : ℝ) ^ γ + 2 * C_cs / (N : ℝ) ^ γ + 2 * C_tail / (N : ℝ) ^ γ) := by
        ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hcoeff_le (mul_nonneg hH_pos.le hNpos.le)
    linarith only [h1, h2, hpsi_H_err, hcs_err, htail_ub, hcomb]
  rcases abs_le.mp htotal_abs with ⟨hl, hu⟩
  constructor <;> linarith only [hl, hu]

end AnfCesaroShortPow

theorem Conjectures.Goldbach.AnfCesaroShortIntervalPowerOpen : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ N₀ : ℕ, 4 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            let H : ℕ := ⌊(N : ℝ) ^ θ⌋₊
            (1 - ε) * (H : ℝ) * (N : ℝ) ≤ (Finset.Icc (N + 1) (N + H)).sum R ∧
            (Finset.Icc (N + 1) (N + H)).sum R ≤ (1 + ε) * (H : ℝ) * (N : ℝ)) := by
  classical
  intro Λ R θ hθ0 hθ1 ε hε0 _hε1
  by_cases hθ_big : (1 : ℝ) / 2 < θ
  · exact AnfCesaroShortPow.case_large_theta θ ε hθ_big hθ1 hε0
  · exact AnfCesaroShortPow.case_small_theta θ ε hθ0 (le_of_not_gt hθ_big) hε0
