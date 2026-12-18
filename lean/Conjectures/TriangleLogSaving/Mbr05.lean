import Conjectures.TriangleLogSaving.Mbr05.Comb
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Conjectures.TriangleLogSaving.Mbr05Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Auxiliary inequalities and factorization for Mbr05 -/

lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      calc
        (∑ j ∈ s, (f i - f j) ^ 2)
          = ∑ j ∈ s, ((f i ^ 2 - 2 * f i * f j) + f j ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j ∈ s, (f i ^ 2 - 2 * f i * f j)) + ∑ j ∈ s, f j ^ 2 := Finset.sum_add_distrib
        _ = ((∑ _j ∈ s, f i ^ 2) - ∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j)) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith only [h0, hexp]

lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert j s hj ih =>
    have h1 : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [h1]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | insert j s hj ih =>
    have h1 : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [h1, Finset.sum_insert hj]
    have hs_int := intervalIntegrable_finset_sum_real s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hs_int,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma E_nat_mul_two_pi (m : ℕ) : E ((m : ℝ) * (2 * Real.pi)) = 1 := by
  unfold E
  have h : Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (m : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

lemma norm_mul_sub_mul_le (a b a0 b0 : ℂ) :
    ‖a * b - a0 * b0‖ ≤ ‖a - a0‖ * ‖b‖ + ‖a0‖ * ‖b - b0‖ := by
  rw [show a * b - a0 * b0 = (a - a0) * b + a0 * (b - b0) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]

lemma sum_k_add_two_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 2) * q ^ (k + 1)) ≤ q * (2 - q) / (1 - q) ^ 2 := by
  have h1mq : 0 < 1 - q := by linarith only [hq1]
  have h1mq_ne : (1 - q) ≠ 0 := h1mq.ne'
  have hid : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ((k : ℝ) + 2) * q ^ (k + 1)) =
        (q * (2 - q) - ((n : ℝ) + 2 - ((n : ℝ) + 1) * q) * q ^ (n + 1)) / (1 - q) ^ 2 := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, one_mul, pow_one]
      field_simp [h1mq_ne]; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp [h1mq_ne]
      ring
  rw [hid N]
  have hrem_nn : 0 ≤ ((N : ℝ) + 2 - ((N : ℝ) + 1) * q) * q ^ (N + 1) := by
    have h1 : 0 ≤ (N : ℝ) + 2 - ((N : ℝ) + 1) * q := by
      have hmul : ((N : ℝ) + 1) * q ≤ ((N : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left hq1.le (by positivity)
      linarith only [hmul]
    exact mul_nonneg h1 (pow_nonneg hq0 _)
  exact div_le_div_of_nonneg_right (by linarith only [hrem_nn]) (sq_nonneg _)

/-! ### L² bound on S_r for Patterson sets and m >= 1 mid-term series bound -/

lemma mbr05_Sr_l2_bound {T K : ℕ} (hT : 100 ≤ T) (hK : 1 ≤ K)
    {x₀ L ω Δ R : ℝ} (_hL : 30 ≤ L) (hω_pos : 0 < ω) (hΔ_def : Δ = 2 * Real.pi / ω)
    (hstep_le : 5 * Δ ≤ 1 / 2) (hR_pos : 0 < R)
    (hKstep : (K : ℝ) * (5 * Δ) ≤ 2 * R * (T : ℝ))
    (hω_def : ω = 3 * Real.log (T : ℝ) - Real.log 2)
    (Bfn : Fin 8 → ℕ)
    (hX_rad : ∀ j : Fin (32 * K), |patPoint x₀ L Δ Bfn j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (r : ℕ) :
    let X := patPoint x₀ L Δ Bfn (K := K)
    (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T r X (1 / 2 + t)‖ ^ 2) ≤
      16384 * (2 * (r : ℝ) + 1) * ((K : ℝ) / (5 * Δ)) * (R / 3) ^ (2 * r) := by
  intro X
  set step : ℝ := 5 * Δ
  have hΔpos : 0 < Δ := by rw [hΔ_def]; positivity
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  let α : Fin 4 × Fin 8 → ℝ := fun q =>
    x₀ + (A_val q.1 : ℝ) / (10 * L) + (Bfn q.2 : ℝ) * (Δ / 4)
  let Gf : Fin 4 × Fin 8 → ℝ → ℂ := fun q t =>
    ∑ k ∈ Finset.range K, (wFn T (α q + (k : ℝ) * step)) ^ r * E ((k : ℝ) * step * Real.log (1 + 2 * t))
  have hlog_eq : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
      3 * Real.log (T : ℝ) + Real.log (1 / 2 + t) = ω + Real.log (1 + 2 * t) := by
    intro t ht
    have hpos : 0 < 1 + 2 * t := by linarith only [ht.1]
    have hdiv : (1 / 2 : ℝ) + t = (1 + 2 * t) / 2 := by ring
    rw [hdiv, Real.log_div hpos.ne' (by norm_num), hω_def]; ring
  have hSr_le : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8),
      ‖S_r T r X (1 / 2 + t)‖ ^ 2 ≤ 32 * ∑ q : Fin 4 × Fin 8, ‖Gf q t‖ ^ 2 := by
    intro t ht
    have hSr_eq : S_r T r X (1 / 2 + t) =
        ∑ q : Fin 4 × Fin 8, E (α q * (ω + Real.log (1 + 2 * t))) * Gf q t := by
      unfold S_r
      rw [← (e3 K).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hX_val : ∀ y : Fin K, X (e3 K (q, y)) = α q + (y.val : ℝ) * step := fun y => by
        dsimp only [X, α, step]; rw [patPoint_apply]
      simp_rw [hX_val]
      rw [Fin.sum_univ_eq_sum_range (fun k => (wFn T (α q + (k : ℝ) * step)) ^ r *
          E ((α q + (k : ℝ) * step) * (3 * Real.log (T : ℝ) + Real.log (1 / 2 + t))))]
      dsimp only [Gf]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlog_eq t ht]
      have hE_split : E ((α q + (k : ℝ) * step) * (ω + Real.log (1 + 2 * t))) =
          E (α q * (ω + Real.log (1 + 2 * t))) * E ((k : ℝ) * step * Real.log (1 + 2 * t)) := by
        have hstep_ω : (k : ℝ) * step * ω = ((5 * k : ℕ) : ℝ) * (2 * Real.pi) := by
          dsimp only [step]; rw [hΔ_def]; push_cast; field_simp [hω_pos.ne']
        calc
          E ((α q + (k : ℝ) * step) * (ω + Real.log (1 + 2 * t)))
            = E (α q * (ω + Real.log (1 + 2 * t)) + ((k : ℝ) * step * ω + (k : ℝ) * step * Real.log (1 + 2 * t))) := by
                congr 1; ring
          _ = E (α q * (ω + Real.log (1 + 2 * t))) *
                (E ((k : ℝ) * step * ω) * E ((k : ℝ) * step * Real.log (1 + 2 * t))) := by
                rw [E_add, E_add]
          _ = E (α q * (ω + Real.log (1 + 2 * t))) * E ((k : ℝ) * step * Real.log (1 + 2 * t)) := by
                rw [hstep_ω, E_nat_mul_two_pi, one_mul]
      rw [hE_split]; ring
    have hnorm_le : ‖S_r T r X (1 / 2 + t)‖ ≤ ∑ q : Fin 4 × Fin 8, ‖Gf q t‖ := by
      rw [hSr_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, norm_E, one_mul]
    have hsq1 : ‖S_r T r X (1 / 2 + t)‖ ^ 2 ≤ (∑ q : Fin 4 × Fin 8, ‖Gf q t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4 × Fin 8)) (fun q => ‖Gf q t‖)
    have hcard : ((Finset.univ : Finset (Fin 4 × Fin 8)).card : ℝ) = 32 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
    rw [hcard] at hcs
    exact hsq1.trans hcs
  have hlog_cont : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hlog2_cont : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hSr_cont : ContinuousOn (fun t => ‖S_r T r X (1 / 2 + t)‖ ^ 2) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    refine ((continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_).norm).pow 2
    unfold E
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog2_cont))))
  have hGf_cont : ∀ q : Fin 4 × Fin 8,
      ContinuousOn (fun t => ‖Gf q t‖ ^ 2) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    intro q
    refine ((continuousOn_finset_sum' (Finset.range K) fun k _ => continuousOn_const.mul ?_).norm).pow 2
    unfold E
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog_cont)))
  have hSr_int : IntervalIntegrable (fun t => ‖S_r T r X (1 / 2 + t)‖ ^ 2) volume (-3 / 8) (3 / 8) :=
    hSr_cont.intervalIntegrable_of_Icc (by norm_num)
  have hGf_int : ∀ q : Fin 4 × Fin 8,
      IntervalIntegrable (fun t => ‖Gf q t‖ ^ 2) volume (-3 / 8) (3 / 8) :=
    fun q => (hGf_cont q).intervalIntegrable_of_Icc (by norm_num)
  have hrhs_int : IntervalIntegrable (fun t => 32 * ∑ q : Fin 4 × Fin 8, ‖Gf q t‖ ^ 2) volume (-3 / 8) (3 / 8) :=
    ((continuousOn_finset_sum' Finset.univ fun q _ => hGf_cont q).const_mul 32).intervalIntegrable_of_Icc
      (by norm_num)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8) hSr_int hrhs_int hSr_le
  rw [intervalIntegral.integral_const_mul,
      integral_finset_sum_real Finset.univ fun q _ => hGf_int q] at hmono
  have hq_bd : ∀ q : Fin 4 × Fin 8,
      (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖Gf q t‖ ^ 2) ≤
        16 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) := by
    intro q
    refine ap_weighted_l2_bound hT hK hstep_pos hstep_le hR_pos hKstep ?_ r
    intro k hk
    have hEq : α q + (k : ℝ) * step = X (e3 K (q, ⟨k, hk⟩)) := by
      dsimp only [X, α, step]; rw [patPoint_apply]
    rw [hEq]
    exact hX_rad (e3 K (q, ⟨k, hk⟩))
  have hsum_le : (∑ q : Fin 4 × Fin 8, ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖Gf q t‖ ^ 2) ≤
      32 * (16 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r)) := by
    refine (Finset.sum_le_sum fun q _ => hq_bd q).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 32)
  have hfin := hmono.trans hmul
  linarith only [hfin,
    show 32 * (32 * (16 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r))) =
      16384 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) by ring]

lemma mbr05_mge1_bound {T K : ℕ} (hT : 100 ≤ T) (hK : 1 ≤ K)
    {x₀ L ω Δ : ℝ} (hL : 30 ≤ L) (hω_pos : 0 < ω) (hΔ_def : Δ = 2 * Real.pi / ω)
    (hstep_le : 5 * Δ ≤ 1 / 2)
    (hKstep : (K : ℝ) * (5 * Δ) ≤ 2 * (2 / 1000 : ℝ) * (T : ℝ))
    (hω_def : ω = 3 * Real.log (T : ℝ) - Real.log 2)
    (Bfn : Fin 8 → ℕ)
    (hX_mem : ∀ j : Fin (32 * K), patPoint x₀ L Δ Bfn j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_rad : ∀ j : Fin (32 * K), |patPoint x₀ L Δ Bfn j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 1000 : ℝ) * (T : ℝ)) :
    let X := patPoint x₀ L Δ Bfn (K := K)
    ‖(∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_mid T (X i) (X j)) - midTerm T 0 X‖ ≤
      180 * ((K : ℝ) / (5 * Δ)) / (3 * (T : ℝ)) := by
  intro X
  set R : ℝ := 2 / 1000
  set step : ℝ := 5 * Δ
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hΔpos : 0 < Δ := by rw [hΔ_def]; positivity
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hR_pos : 0 < R := by dsimp only [R]; norm_num
  have hSr_l2 : ∀ r : ℕ,
      (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T r X (1 / 2 + t)‖ ^ 2) ≤
        16384 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r) :=
    fun r => mbr05_Sr_l2_bound hT hK hL hω_pos hΔ_def hstep_le hR_pos hKstep hω_def Bfn hX_rad r
  have hmid_bd : ∀ m : ℕ, 1 ≤ m →
      ‖midTerm T m X‖ ≤
        (65536 * ((K : ℝ) / step) / (3 * (T : ℝ))) * ((m : ℝ) + 1) * (2 * R / 3) ^ m := by
    intro m _hm
    unfold midTerm
    rw [norm_mul, norm_div, norm_one]
    have hden_ge : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
      rwa [abs_of_pos (by positivity)] at h
    have hinv_le : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (3 * (T : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden_ge
    have hsum_le :
        ‖∑ r ∈ Finset.range (m + 1), ((Nat.choose m r : ℕ) : ℂ) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)‖ ≤
          65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (2 * R / 3) ^ m := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ‖((Nat.choose m r : ℕ) : ℂ) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)‖ ≤
            (Nat.choose m r : ℝ) * (65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m) := by
        intro r hr
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        -- Change variables u = 1/2 + t on [-3/8, 3/8]
        have hsub :
            (∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)) =
            ∫ t in (-3 / 8 : ℝ)..(3 / 8),
              ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
                S_r T r X (1 / 2 + t) * S_r T (m - r) X (1 / 2 - t) := by
          have h := intervalIntegral.integral_comp_add_left
            (fun u => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u))
            (1 / 2 : ℝ) (a := -3 / 8) (b := 3 / 8)
          rw [show (1 / 2 : ℝ) + -3 / 8 = 1 / 8 by norm_num,
              show (1 / 2 : ℝ) + 3 / 8 = 7 / 8 by norm_num] at h
          rw [← h]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show 1 - (1 / 2 + t) = 1 / 2 - t by ring]
        rw [hsub]
        have hlogp : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
          Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
            fun t ht => ne_of_gt (by linarith only [ht.1])
        have hlogm : ContinuousOn (fun t : ℝ => Real.log (1 / 2 - t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
          Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
            fun t ht => ne_of_gt (by linarith only [ht.2])
        have hSp : ContinuousOn (fun t => ‖S_r T r X (1 / 2 + t)‖) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
          refine (continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_).norm
          unfold E
          exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlogp))))
        have hSm : ContinuousOn (fun t => ‖S_r T (m - r) X (1 / 2 - t)‖) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
          refine (continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_).norm
          unfold E
          exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlogm))))
        have hint_rhs : IntervalIntegrable (fun t => 4 * (‖S_r T r X (1 / 2 + t)‖ * ‖S_r T (m - r) X (1 / 2 - t)‖))
            volume (-3 / 8) (3 / 8) :=
          ((hSp.mul hSm).const_mul 4).intervalIntegrable_of_Icc (by norm_num)
        refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)
          (Filter.Eventually.of_forall fun t ht => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hpos : 0 < Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) :=
              Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))
            have hge : 1 / 4 ≤ Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) := by
              rw [Real.le_sqrt (by norm_num) (by nlinarith only [ht.1, ht.2])]; nlinarith only [ht.1, ht.2]
            have hwt : |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| ≤ 4 := by
              rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds _).1, div_le_iff₀ hpos]
              linarith only [(χ_bounds (1 / 2 + t)).2, hge]
            have hm1 := mul_le_mul_of_nonneg_right hwt (mul_nonneg (norm_nonneg (S_r T r X (1 / 2 + t))) (norm_nonneg (S_r T (m - r) X (1 / 2 - t))))
            linarith only [hm1, show |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| *
              (‖S_r T r X (1 / 2 + t)‖ * ‖S_r T (m - r) X (1 / 2 - t)‖) =
              |χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))| *
              ‖S_r T r X (1 / 2 + t)‖ * ‖S_r T (m - r) X (1 / 2 - t)‖ by ring])
          hint_rhs).trans ?_
        rw [intervalIntegral.integral_const_mul]
        have hcs := intervalIntegral_cauchy_schwarz (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8) hSp hSm
        have hneg_eq : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T (m - r) X (1 / 2 - t)‖ ^ 2) =
            ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T (m - r) X (1 / 2 + t)‖ ^ 2 := by
          have h := intervalIntegral.integral_comp_neg (fun t => ‖S_r T (m - r) X (1 / 2 + t)‖ ^ 2)
            (a := -3 / 8) (b := 3 / 8)
          rw [show -(-3 / 8 : ℝ) = 3 / 8 by norm_num, show -(3 / 8 : ℝ) = -3 / 8 by norm_num] at h
          rw [← h]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring]
        rw [hneg_eq] at hcs
        have hI1 := hSr_l2 r
        have hI2 := hSr_l2 (m - r)
        have hI1_nn : 0 ≤ ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T r X (1 / 2 + t)‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        have hI2_nn : 0 ≤ ∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T (m - r) X (1 / 2 + t)‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        have hprod_le := hcs.trans (mul_le_mul hI1 hI2 hI2_nn (by positivity))
        have hpow_eq : (R / 3) ^ (2 * r) * (R / 3) ^ (2 * (m - r)) = ((R / 3) ^ m) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          congr 1; omega
        have hamgm : (2 * (r : ℝ) + 1) * (2 * ((m - r : ℕ) : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ 2 := by
          have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
          rw [hcast]
          nlinarith only [sq_nonneg ((r : ℝ) - ((m : ℝ) - (r : ℝ)))]
        have hsq_le : (∫ t in (-3 / 8 : ℝ)..(3 / 8), ‖S_r T r X (1 / 2 + t)‖ * ‖S_r T (m - r) X (1 / 2 - t)‖) ^ 2 ≤
            (16384 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m) ^ 2 := by
          refine hprod_le.trans ?_
          have hrew :
              (16384 * (2 * (r : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * r)) *
              (16384 * (2 * ((m - r : ℕ) : ℝ) + 1) * ((K : ℝ) / step) * (R / 3) ^ (2 * (m - r))) =
              ((2 * (r : ℝ) + 1) * (2 * ((m - r : ℕ) : ℝ) + 1)) *
              (16384 ^ 2 * ((K : ℝ) / step) ^ 2 * ((R / 3) ^ (2 * r) * (R / 3) ^ (2 * (m - r)))) := by ring
          rw [hrew, hpow_eq]
          have hm1 := mul_le_mul_of_nonneg_right hamgm (by positivity : 0 ≤ 16384 ^ 2 * ((K : ℝ) / step) ^ 2 * ((R / 3) ^ m) ^ 2)
          linarith only [hm1, show ((m : ℝ) + 1) ^ 2 * (16384 ^ 2 * ((K : ℝ) / step) ^ 2 * ((R / 3) ^ m) ^ 2) =
            (16384 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m) ^ 2 by ring]
        have hlin := le_of_sq_le_sq hsq_le (by positivity)
        have hm4 := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [hm4, show 4 * (16384 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m) =
          65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m by ring]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hbinom : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) = 2 ^ m := by
        have h := Nat.sum_range_choose m
        exact_mod_cast h
      rw [hbinom]
      have hpow2 : (2 : ℝ) ^ m * (R / 3) ^ m = (2 * R / 3) ^ m := by
        rw [← mul_pow]; congr 1; ring
      have heq : (2 : ℝ) ^ m * (65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (R / 3) ^ m) =
          65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (2 * R / 3) ^ m := by
        rw [← hpow2]; ring
      exact le_of_eq heq
    have hm := mul_le_mul hinv_le hsum_le (norm_nonneg _) (by positivity)
    linarith only [hm, show 1 / (3 * (T : ℝ)) * (65536 * ((K : ℝ) / step) * ((m : ℝ) + 1) * (2 * R / 3) ^ m) =
      65536 * ((K : ℝ) / step) / (3 * (T : ℝ)) * ((m : ℝ) + 1) * (2 * R / 3) ^ m by ring]
  -- Pass from finite sums to the limit via sum_K_mid_eq_tendsto
  have htend := sum_K_mid_eq_tendsto hT hX_mem
  have htend_sub : Filter.Tendsto
      (fun M : ℕ => ‖(∑ m ∈ Finset.range (M + 1), midTerm T m X) - midTerm T 0 X‖)
      Filter.atTop (nhds ‖(∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_mid T (X i) (X j)) - midTerm T 0 X‖) := by
    have h1 := (htend.comp (Filter.tendsto_add_atTop_nat 1)).sub_const (midTerm T 0 X)
    exact h1.norm
  have hpart : ∀ M : ℕ,
      ‖(∑ m ∈ Finset.range (M + 1), midTerm T m X) - midTerm T 0 X‖ ≤
        180 * ((K : ℝ) / step) / (3 * (T : ℝ)) := by
    intro M
    have hsplit : (∑ m ∈ Finset.range (M + 1), midTerm T m X) - midTerm T 0 X =
        ∑ k ∈ Finset.range M, midTerm T (k + 1) X := by
      rw [Finset.sum_range_succ', add_sub_cancel_right]
    rw [hsplit]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hmid_bd (k + 1) (by omega)).trans ?_
    have hrew : (∑ k ∈ Finset.range M,
        65536 * ((K : ℝ) / step) / (3 * (T : ℝ)) * (((k + 1 : ℕ) : ℝ) + 1) * (2 * R / 3) ^ (k + 1)) =
        (65536 * ((K : ℝ) / step) / (3 * (T : ℝ))) *
          ∑ k ∈ Finset.range M, ((k : ℝ) + 2) * (2 * R / 3) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hrew]
    have hq_sum := sum_k_add_two_mul_pow_le (q := 2 * R / 3)
      (by dsimp only [R]; norm_num) (by dsimp only [R]; norm_num) M
    have hnum : (2 * R / 3) * (2 - 2 * R / 3) / (1 - 2 * R / 3) ^ 2 ≤ 27 / 10000 := by
      dsimp only [R]; norm_num
    have hm1 := mul_le_mul_of_nonneg_left (hq_sum.trans hnum) (by positivity : 0 ≤ 65536 * ((K : ℝ) / step) / (3 * (T : ℝ)))
    have hconst : (65536 : ℝ) * (27 / 10000 : ℝ) ≤ 180 := by norm_num
    have hm2 := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ ((K : ℝ) / step) / (3 * (T : ℝ)))
    linarith only [hm1, hm2,
      show 65536 * ((K : ℝ) / step) / (3 * (T : ℝ)) * (27 / 10000 : ℝ) =
        65536 * (27 / 10000 : ℝ) * (((K : ℝ) / step) / (3 * (T : ℝ))) by ring,
      show 180 * (((K : ℝ) / step) / (3 * (T : ℝ))) = 180 * ((K : ℝ) / step) / (3 * (T : ℝ)) by ring]
  exact le_of_tendsto htend_sub (Filter.Eventually.of_forall hpart)

/-! ### Main term (m = 0) asymptotic evaluation for Mbr05 -/

lemma mbr05_m0_eq {T K : ℕ} (hK : 1 ≤ K)
    {x₀ L ω Δ : ℝ} (hω_pos : 0 < ω)
    (hω_def : ω = 3 * Real.log (T : ℝ) - Real.log 2)
    (hΔ_def : Δ = 2 * Real.pi / ω) :
    let X := patPoint x₀ L Δ B0_val (K := K)
    let Y := patPoint x₀ L Δ B0_rev (K := K)
    let step : ℝ := 5 * Δ
    let SA_t : ℝ → ℂ := fun t => ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t)))
    let SB_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_val b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
    let SBr_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_rev b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
    let S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
    let W : ℝ → ℂ := fun t =>
      E (2 * x₀ * ω) * E (x₀ * Real.log (1 - 4 * t ^ 2)) *
        (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)))
    let D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
    ContinuousOn W (Set.Icc (-3 / 8 : ℝ) (3 / 8)) ∧
    midTerm T 0 X - midTerm T 0 Y =
      (1 / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t) := by
  intro X Y step SA_t SB_t SBr_t S_K W D0
  have _hK := hK
  -- Express midTerm T 0 X - midTerm T 0 Y via W and S_K
  have hSr_factor : ∀ (Bfn : Fin 8 → ℕ) (t : ℝ), t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) →
      S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 / 2 + t) =
        E (x₀ * (ω + Real.log (1 + 2 * t))) * SA_t t *
        (∑ b : Fin 8, E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))) * S_K t := by
    intro Bfn t ht
    have hlog : 3 * Real.log (T : ℝ) + Real.log (1 / 2 + t) = ω + Real.log (1 + 2 * t) := by
      have hpos : 0 < 1 + 2 * t := by linarith only [ht.1]
      rw [show (1 / 2 : ℝ) + t = (1 + 2 * t) / 2 by ring, Real.log_div hpos.ne' (by norm_num), hω_def]; ring
    unfold S_r
    simp only [pow_zero, one_mul]
    rw [← (e3 K).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ (a : Fin 4) (b : Fin 8),
        (∑ k : Fin K, E (patPoint x₀ L Δ Bfn (e3 K ((a, b), k)) * (3 * Real.log (T : ℝ) + Real.log (1 / 2 + t)))) =
        E (x₀ * (ω + Real.log (1 + 2 * t))) *
        E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
        E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t))) * S_K t := by
      intro a b
      have hpt_eq : ∀ y : Fin K, patPoint x₀ L Δ Bfn (e3 K ((a, b), y)) =
          x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (y.val : ℝ) * (5 * Δ) :=
        fun y => patPoint_apply x₀ L Δ Bfn a b y
      simp_rw [hpt_eq]
      rw [Fin.sum_univ_eq_sum_range (fun k => E ((x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k : ℝ) * (5 * Δ)) *
          (3 * Real.log (T : ℝ) + Real.log (1 / 2 + t))))]
      dsimp only [S_K]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlog]
      have hstep_ω : (k : ℝ) * step * ω = ((5 * k : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [step]; rw [hΔ_def]; push_cast; field_simp [hω_pos.ne']
      have hrew : (x₀ + (A_val a : ℝ) / (10 * L) + (Bfn b : ℝ) * (Δ / 4) + (k : ℝ) * (5 * Δ)) *
            (ω + Real.log (1 + 2 * t)) =
          x₀ * (ω + Real.log (1 + 2 * t)) +
          ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t)) +
          ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)) +
          ((k : ℝ) * step * ω + (k : ℝ) * step * Real.log (1 + 2 * t)))) := by
        dsimp only [step]; ring
      rw [hrew, E_add, E_add, E_add, E_add, hstep_ω, E_nat_mul_two_pi, one_mul]; ring
    simp_rw [hinner]
    dsimp only [SA_t]
    have hstep1 : ∀ a : Fin 4,
        (∑ b : Fin 8, E (x₀ * (ω + Real.log (1 + 2 * t))) *
          E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
          E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t))) * S_K t) =
        E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
          (E (x₀ * (ω + Real.log (1 + 2 * t))) *
          (∑ b : Fin 8, E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))) * S_K t) := by
      intro a
      calc
        (∑ b : Fin 8, E (x₀ * (ω + Real.log (1 + 2 * t))) *
            E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
            E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t))) * S_K t)
          = ∑ b : Fin 8, (E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
              E (x₀ * (ω + Real.log (1 + 2 * t))) * S_K t) *
              E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t))) :=
            Finset.sum_congr rfl fun b _ => by ring
        _ = (E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t))) *
              E (x₀ * (ω + Real.log (1 + 2 * t))) * S_K t) *
              ∑ b : Fin 8, E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t))) := by
            rw [← Finset.mul_sum]
        _ = _ := by ring
    simp_rw [hstep1, ← Finset.sum_mul]
    ring
  have hlog_cont_p : ContinuousOn (fun t : ℝ => Real.log (1 + 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.1])
  have hlog_cont_m : ContinuousOn (fun t : ℝ => Real.log (1 - 2 * t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun t ht => ne_of_gt (by linarith only [ht.2])
  have hlog_cont_sq : ContinuousOn (fun t : ℝ => Real.log (1 - 4 * t ^ 2)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    Real.continuousOn_log.comp (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
      fun t ht => ne_of_gt (by nlinarith only [ht.1, ht.2])
  have hE_comp : ∀ (c : ℝ) (g : ℝ → ℝ), ContinuousOn g (Set.Icc (-3 / 8 : ℝ) (3 / 8)) →
      ContinuousOn (fun t => E (c * g t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
    intro c g hg
    unfold E
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hg)))
  have hSAt_cont : ContinuousOn SA_t (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' Finset.univ fun a _ => hE_comp _ _ (continuousOn_const.add hlog_cont_p)
  have hSBt_cont : ContinuousOn SB_t (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' Finset.univ fun b _ => hE_comp _ _ (continuousOn_const.add hlog_cont_p)
  have hSBrt_cont : ContinuousOn SBr_t (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    continuousOn_finset_sum' Finset.univ fun b _ => hE_comp _ _ (continuousOn_const.add hlog_cont_p)
  have hneg_maps : Set.MapsTo (fun t : ℝ => -t) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hW_cont : ContinuousOn W (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
    ((continuousOn_const.mul (hE_comp _ _ hlog_cont_sq)).mul
      ((hSAt_cont.mul (hSAt_cont.comp continuous_neg.continuousOn hneg_maps)).mul
        ((hSBt_cont.mul (hSBt_cont.comp continuous_neg.continuousOn hneg_maps)).sub
          (hSBrt_cont.mul (hSBrt_cont.comp continuous_neg.continuousOn hneg_maps)))))
  have hm0_eq : midTerm T 0 X - midTerm T 0 Y =
      (1 / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t) := by
    have hmid_one : ∀ Bfn : Fin 8 → ℕ,
        midTerm T 0 (patPoint x₀ L Δ Bfn (K := K)) =
        (1 / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
          ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
          S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 / 2 + t) *
          S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 / 2 - t) := by
      intro Bfn
      unfold midTerm
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_zero]
      refine congrArg (fun z => (1 / D0) * z) ?_
      have h := intervalIntegral.integral_comp_add_left
        (fun u => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
          S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) u * S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 - u))
        (1 / 2 : ℝ) (a := -3 / 8) (b := 3 / 8)
      rw [show (1 / 2 : ℝ) + -3 / 8 = 1 / 8 by norm_num,
          show (1 / 2 : ℝ) + 3 / 8 = 7 / 8 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show 1 - (1 / 2 + t) = 1 / 2 - t by ring]
    rw [hmid_one B0_val, hmid_one B0_rev, ← mul_sub]
    refine congrArg (fun z => (1 / D0) * z) ?_
    have hwt_cont : ContinuousOn (fun t : ℝ =>
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuous_χ.comp (continuous_const.add continuous_id)).continuousOn.div
          (Real.continuous_sqrt.comp ((continuous_const.add continuous_id).mul
            (continuous_const.sub continuous_id))).continuousOn
          fun t ht => (Real.sqrt_pos.mpr (mul_pos (by linarith only [ht.1]) (by linarith only [ht.2]))).ne')
    have hSK_cont : ContinuousOn S_K (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      continuousOn_finset_sum' (Finset.range K) fun k _ => hE_comp _ _ hlog_cont_p
    have hSKm_cont : ContinuousOn (fun t => S_K (-t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
      hSK_cont.comp continuous_neg.continuousOn hneg_maps
    have hSr_cont_fn : ∀ Bfn : Fin 8 → ℕ,
        ContinuousOn (fun t => S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 / 2 + t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
      intro Bfn
      refine continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_
      have hl : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) :=
        Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          fun t ht => ne_of_gt (by linarith only [ht.1])
      exact hE_comp _ _ (continuousOn_const.add hl)
    have hSr_cont_m : ∀ Bfn : Fin 8 → ℕ,
        ContinuousOn (fun t => S_r T 0 (patPoint x₀ L Δ Bfn (K := K)) (1 / 2 - t)) (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := by
      intro Bfn
      have hcomp := (hSr_cont_fn Bfn).comp continuous_neg.continuousOn hneg_maps
      exact hcomp.congr fun t _ => by simp only [Function.comp_apply, show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring]
    have hintX : IntervalIntegrable (fun t =>
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
        S_r T 0 X (1 / 2 + t) * S_r T 0 X (1 / 2 - t)) volume (-3 / 8) (3 / 8) :=
      ((hwt_cont.mul (hSr_cont_fn B0_val)).mul (hSr_cont_m B0_val)).intervalIntegrable_of_Icc (by norm_num)
    have hintY : IntervalIntegrable (fun t =>
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
        S_r T 0 Y (1 / 2 + t) * S_r T 0 Y (1 / 2 - t)) volume (-3 / 8) (3 / 8) :=
      ((hwt_cont.mul (hSr_cont_fn B0_rev)).mul (hSr_cont_m B0_rev)).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hintX hintY]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)] at ht
    have htm : -t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := hneg_maps ht
    have hX1 := hSr_factor B0_val t ht
    have hX2 : S_r T 0 X (1 / 2 - t) = E (x₀ * (ω + Real.log (1 + 2 * (-t)))) * SA_t (-t) * SB_t (-t) * S_K (-t) := by
      have h := hSr_factor B0_val (-t) htm
      rwa [show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring] at h
    have hY1 := hSr_factor B0_rev t ht
    have hY2 : S_r T 0 Y (1 / 2 - t) = E (x₀ * (ω + Real.log (1 + 2 * (-t)))) * SA_t (-t) * SBr_t (-t) * S_K (-t) := by
      have h := hSr_factor B0_rev (-t) htm
      rwa [show (1 / 2 : ℝ) + -t = 1 / 2 - t by ring] at h
    have hEx0 : E (x₀ * (ω + Real.log (1 + 2 * t))) * E (x₀ * (ω + Real.log (1 + 2 * (-t)))) =
        E (2 * x₀ * ω) * E (x₀ * Real.log (1 - 4 * t ^ 2)) := by
      rw [← E_add, ← E_add]
      congr 1
      have hp1 : 0 < 1 + 2 * t := by linarith only [ht.1]
      have hp2 : 0 < 1 + 2 * (-t) := by linarith only [ht.2]
      have hml : Real.log (1 + 2 * t) + Real.log (1 + 2 * (-t)) = Real.log (1 - 4 * t ^ 2) := by
        rw [← Real.log_mul hp1.ne' hp2.ne']; congr 1; ring
      linear_combination x₀ * hml
    rw [hX1, hX2, hY1, hY2]
    dsimp only [W]
    linear_combination
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) *
      (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t))) * (S_K t * S_K (-t)) * hEx0
  exact ⟨hW_cont, hm0_eq⟩

lemma mbr05_W_bounds {T K : ℕ} (hT_big : (10 : ℝ) ^ 18 ≤ (T : ℝ)) (hK : 1 ≤ K)
    {x₀ L ω Δ : ℝ} (hL : 40 ≤ L) (hω_lo : 29 / 10 * L ≤ ω) (hω_hi : ω ≤ 3 * L)
    (hΔ_def : Δ = 2 * Real.pi / ω)
    (hKstep_lo : (1 / 1000 : ℝ) * (T : ℝ) ≤ (K : ℝ) * (5 * Δ))
    (hx₀_nn : 0 ≤ x₀) (hx₀_hi : x₀ ≤ 2 * (T : ℝ)) :
    let step : ℝ := 5 * Δ
    let SA : ℂ := ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)
    let SB : ℂ := ∑ b : Fin 8, E ((B0_val b : ℝ) * (Real.pi / 2))
    let SBr : ℂ := ∑ b : Fin 8, E ((B0_rev b : ℝ) * (Real.pi / 2))
    let SA_t : ℝ → ℂ := fun t => ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t)))
    let SB_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_val b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
    let SBr_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_rev b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
    let W : ℝ → ℂ := fun t =>
      E (2 * x₀ * ω) * E (x₀ * Real.log (1 - 4 * t ^ 2)) *
        (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)))
    let C0 : ℂ := E (2 * x₀ * ω) * SA ^ 2 * (SB ^ 2 - SBr ^ 2)
    let R₀ : ℝ := 2000 / ((K : ℝ) * step)
    (∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), ‖W t‖ ≤ 2048) ∧
    (∀ t ∈ Set.Icc (-R₀) R₀, ‖W t - C0‖ ≤ 1 / 2) := by
  intro step SA SB SBr SA_t SB_t SBr_t W C0 R₀
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 18)]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hLpos : 0 < L := by linarith only [hL]
  have hω_pos : 0 < ω := by linarith only [hω_lo, hL]
  have hΔpos : 0 < Δ := by rw [hΔ_def]; positivity
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hΔ_le : Δ ≤ 1 / 10 := by
    rw [hΔ_def, div_le_iff₀ hω_pos]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith only [hpi, hω_lo, hL]
  -- Verify uniform bound M_W = 2048 and Lipschitz error L_W = 1/2 for W
  have hSAt_bd : ∀ t : ℝ, ‖SA_t t‖ ≤ 4 := fun t => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc
      (∑ a : Fin 4, ‖E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t)))‖)
        = ∑ _a : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
      _ = 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hSBt_bd : ∀ t : ℝ, ‖SB_t t‖ ≤ 8 := fun t => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc
      (∑ b : Fin 8, ‖E ((B0_val b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))‖)
        = ∑ _b : Fin 8, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
      _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hSBrt_bd : ∀ t : ℝ, ‖SBr_t t‖ ≤ 8 := fun t => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    calc
      (∑ b : Fin 8, ‖E ((B0_rev b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))‖)
        = ∑ _b : Fin 8, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
      _ = 8 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hW_bd : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), ‖W t‖ ≤ 2048 := by
    intro t _
    dsimp only [W]
    rw [norm_mul, norm_mul, norm_E, norm_E, one_mul, one_mul, norm_mul, norm_mul]
    have hA1 := hSAt_bd t; have hA2 := hSAt_bd (-t)
    have hB1 := hSBt_bd t; have hB2 := hSBt_bd (-t)
    have hBr1 := hSBrt_bd t; have hBr2 := hSBrt_bd (-t)
    have hBdiff : ‖SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)‖ ≤ 128 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 := mul_le_mul hB1 hB2 (norm_nonneg _) (by norm_num)
      have h2 := mul_le_mul hBr1 hBr2 (norm_nonneg _) (by norm_num)
      linarith only [h1, h2]
    have hAA := mul_le_mul hA1 hA2 (norm_nonneg _) (by norm_num)
    have htot := mul_le_mul hAA hBdiff (norm_nonneg _) (by norm_num)
    linarith only [htot]
  have hR₀_le : R₀ ≤ 2000000 / (T : ℝ) := by
    dsimp only [R₀]
    have h1 : 2000 / ((K : ℝ) * step) ≤ 2000 / ((1 / 1000 : ℝ) * (T : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hKstep_lo
    linarith only [h1, show 2000 / ((1 / 1000 : ℝ) * (T : ℝ)) = 2000000 / (T : ℝ) by ring]
  have hR₀_tiny : R₀ ≤ 1 / 10 ^ 10 := by
    refine hR₀_le.trans ?_
    rw [div_le_iff₀ hTpos]
    have h1 : (2000000 : ℝ) ≤ (1 / 10 ^ 10 : ℝ) * (10 : ℝ) ^ 18 := by norm_num
    have h2 := mul_le_mul_of_nonneg_left hT_big (by positivity : 0 ≤ (1 / 10 ^ 10 : ℝ))
    linarith only [h1, h2]
  have hW_lip : ∀ t ∈ Set.Icc (-R₀) R₀, ‖W t - C0‖ ≤ 1 / 2 := by
    intro t ht
    have ht_abs : |t| ≤ R₀ := abs_le.mpr ht
    have ht_38 : |t| ≤ 3 / 8 := ht_abs.trans (hR₀_tiny.trans (by norm_num))
    have hlog_bd : ∀ s : ℝ, |s| ≤ R₀ → |Real.log (1 + 2 * s)| ≤ 8 * R₀ := by
      intro s hs
      have h1 := (abs_log_one_add_two_t (hs.trans (hR₀_tiny.trans (by norm_num)))).2
      linarith only [h1, hs]
    have hSA_diff : ∀ s : ℝ, |s| ≤ R₀ → ‖SA_t s - SA‖ ≤ 1 / 10 ^ 6 := by
      intro s hs
      dsimp only [SA_t, SA]
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ a : Fin 4,
          ‖E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * s))) - E ((A_val a : ℝ) / (10 * L) * ω)‖ ≤
            1 / (4 * 10 ^ 6) := by
        intro a
        have hfac : E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * s))) - E ((A_val a : ℝ) / (10 * L) * ω) =
            E ((A_val a : ℝ) / (10 * L) * ω) * (E ((A_val a : ℝ) / (10 * L) * Real.log (1 + 2 * s)) - 1) := by
          rw [mul_sub, mul_one, ← E_add]; congr 2; ring
        rw [hfac, norm_mul, norm_E, one_mul]
        refine (norm_E_sub_one_le _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (A_val a : ℝ) / (10 * L))]
        have hA_le : (A_val a : ℝ) / (10 * L) ≤ 1 := by
          have h4 : (A_val a : ℝ) ≤ 4 := by exact_mod_cast A_val_le a
          rw [div_le_one (by positivity)]; linarith only [h4, hL]
        have hm := mul_le_mul hA_le (hlog_bd s hs) (abs_nonneg _) (by norm_num)
        linarith only [hm, hR₀_tiny]
      refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hSB_diff : ∀ (Bfn : Fin 8 → ℕ), (∀ b, Bfn b ≤ 16) → ∀ s : ℝ, |s| ≤ R₀ →
        ‖(∑ b : Fin 8, E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * s)))) -
          (∑ b : Fin 8, E ((Bfn b : ℝ) * (Real.pi / 2)))‖ ≤ 1 / 10 ^ 6 := by
      intro Bfn hBle s hs
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ b : Fin 8,
          ‖E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * s))) - E ((Bfn b : ℝ) * (Real.pi / 2))‖ ≤
            1 / (8 * 10 ^ 6) := by
        intro b
        have hΔω : (Bfn b : ℝ) * (Δ / 4) * ω = (Bfn b : ℝ) * (Real.pi / 2) := by
          rw [hΔ_def]; field_simp [hω_pos.ne']; ring
        have hfac : E ((Bfn b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * s))) - E ((Bfn b : ℝ) * (Real.pi / 2)) =
            E ((Bfn b : ℝ) * (Real.pi / 2)) * (E ((Bfn b : ℝ) * (Δ / 4) * Real.log (1 + 2 * s)) - 1) := by
          rw [mul_sub, mul_one, ← E_add, ← hΔω]; congr 2; ring
        rw [hfac, norm_mul, norm_E, one_mul]
        refine (norm_E_sub_one_le _).trans ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Bfn b : ℝ) * (Δ / 4))]
        have hB_le : (Bfn b : ℝ) * (Δ / 4) ≤ 1 := by
          have h16 : (Bfn b : ℝ) ≤ 16 := by exact_mod_cast hBle b
          nlinarith only [h16, hΔ_le, hΔpos]
        have hm := mul_le_mul hB_le (hlog_bd s hs) (abs_nonneg _) (by norm_num)
        linarith only [hm, hR₀_tiny]
      refine (Finset.sum_le_sum fun b _ => hpt b).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hEx_diff : ‖E (x₀ * Real.log (1 - 4 * t ^ 2)) - 1‖ ≤ 2 / 10 ^ 4 := by
      refine (norm_E_sub_one_le _).trans ?_
      rw [abs_mul, abs_of_nonneg hx₀_nn]
      have hlg := abs_log_one_sub_four_sq ht_38
      have ht2 : t ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
      have h1 : x₀ * |Real.log (1 - 4 * t ^ 2)| ≤ (2 * (T : ℝ)) * (16 * R₀ ^ 2) :=
        mul_le_mul hx₀_hi (hlg.trans (by linarith only [ht2])) (abs_nonneg _) (by positivity)
      have hR2 : R₀ ^ 2 ≤ (2000000 / (T : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [R₀]; positivity) hR₀_le 2
      have h2 : (2 * (T : ℝ)) * (16 * R₀ ^ 2) ≤ 32 * 2000000 ^ 2 / (T : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hR2 (by positivity : 0 ≤ 32 * (T : ℝ))
        have heq : 32 * (T : ℝ) * (2000000 / (T : ℝ)) ^ 2 = 32 * 2000000 ^ 2 / (T : ℝ) := by
          field_simp [hTpos.ne']
        linarith only [hm, heq, show (2 * (T : ℝ)) * (16 * R₀ ^ 2) = 32 * (T : ℝ) * R₀ ^ 2 by ring]
      have h3 : 32 * (2000000 : ℝ) ^ 2 / (T : ℝ) ≤ 2 / 10 ^ 4 := by
        rw [div_le_iff₀ hTpos]
        have ha : 32 * (2000000 : ℝ) ^ 2 ≤ (2 / 10 ^ 4 : ℝ) * (10 : ℝ) ^ 18 := by norm_num
        have hb := mul_le_mul_of_nonneg_left hT_big (by positivity : 0 ≤ (2 / 10 ^ 4 : ℝ))
        linarith only [ha, hb]
      linarith only [h1, h2, h3]
    have hSA_norm : ‖SA‖ ≤ 4 := (SA_bounds (by linarith only [hL]) hω_pos.le hω_hi).2
    have hSB_norm : ‖SB‖ ≤ 8 := by
      dsimp only [SB]; rw [sum_E_B0]
      have h1 := norm_add_le (4 : ℂ) (4 * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat] at h1; linarith only [h1]
    have hSBr_norm : ‖SBr‖ ≤ 8 := by
      dsimp only [SBr]; rw [sum_E_B0_rev]
      have h1 := norm_sub_le (4 : ℂ) (4 * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat] at h1; linarith only [h1]
    have hSAsq : ‖SA_t t * SA_t (-t) - SA ^ 2‖ ≤ 8 / 10 ^ 6 := by
      rw [sq]
      have h := norm_mul_sub_mul_le (SA_t t) (SA_t (-t)) SA SA
      have h1 := mul_le_mul (hSA_diff t ht_abs) (hSAt_bd (-t)) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hSA_norm (hSA_diff (-t) (by rwa [abs_neg])) (norm_nonneg _) (by norm_num)
      linarith only [h, h1, h2]
    have hSBsq : ‖SB_t t * SB_t (-t) - SB ^ 2‖ ≤ 16 / 10 ^ 6 := by
      rw [sq]
      have h := norm_mul_sub_mul_le (SB_t t) (SB_t (-t)) SB SB
      have h1 := mul_le_mul (hSB_diff B0_val B0_val_le t ht_abs) (hSBt_bd (-t)) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hSB_norm (hSB_diff B0_val B0_val_le (-t) (by rwa [abs_neg])) (norm_nonneg _) (by norm_num)
      linarith only [h, h1, h2]
    have hSBrsq : ‖SBr_t t * SBr_t (-t) - SBr ^ 2‖ ≤ 16 / 10 ^ 6 := by
      rw [sq]
      have h := norm_mul_sub_mul_le (SBr_t t) (SBr_t (-t)) SBr SBr
      have h1 := mul_le_mul (hSB_diff B0_rev B0_rev_le t ht_abs) (hSBrt_bd (-t)) (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hSBr_norm (hSB_diff B0_rev B0_rev_le (-t) (by rwa [abs_neg])) (norm_nonneg _) (by norm_num)
      linarith only [h, h1, h2]
    have hB_both : ‖(SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)) - (SB ^ 2 - SBr ^ 2)‖ ≤ 32 / 10 ^ 6 := by
      rw [show (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)) - (SB ^ 2 - SBr ^ 2) =
        (SB_t t * SB_t (-t) - SB ^ 2) - (SBr_t t * SBr_t (-t) - SBr ^ 2) by ring]
      linarith only [norm_sub_le (SB_t t * SB_t (-t) - SB ^ 2) (SBr_t t * SBr_t (-t) - SBr ^ 2), hSBsq, hSBrsq]
    have hAB_diff :
        ‖SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)) - SA ^ 2 * (SB ^ 2 - SBr ^ 2)‖ ≤
          2000 / 10 ^ 6 := by
      have h := norm_mul_sub_mul_le (SA_t t * SA_t (-t)) (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t))
        (SA ^ 2) (SB ^ 2 - SBr ^ 2)
      have hB_t_bd : ‖SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)‖ ≤ 128 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul (hSBt_bd t) (hSBt_bd (-t)) (norm_nonneg _) (by norm_num)
        have h2 := mul_le_mul (hSBrt_bd t) (hSBrt_bd (-t)) (norm_nonneg _) (by norm_num)
        linarith only [h1, h2]
      have hSA2_bd : ‖SA ^ 2‖ ≤ 16 := by
        rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hSA_norm 2).trans (by norm_num)
      have h1 := mul_le_mul hSAsq hB_t_bd (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hSA2_bd hB_both (norm_nonneg _) (by norm_num)
      linarith only [h, h1, h2]
    dsimp only [W, C0]
    rw [show E (2 * x₀ * ω) * E (x₀ * Real.log (1 - 4 * t ^ 2)) *
          (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t))) -
          E (2 * x₀ * ω) * SA ^ 2 * (SB ^ 2 - SBr ^ 2) =
        E (2 * x₀ * ω) *
          (E (x₀ * Real.log (1 - 4 * t ^ 2)) *
            (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t))) -
          1 * (SA ^ 2 * (SB ^ 2 - SBr ^ 2))) by ring]
    rw [norm_mul, norm_E, one_mul]
    have hcomb := norm_mul_sub_mul_le (E (x₀ * Real.log (1 - 4 * t ^ 2)))
      (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)))
      1 (SA ^ 2 * (SB ^ 2 - SBr ^ 2))
    rw [norm_one, one_mul] at hcomb
    have hAB_t_bd : ‖SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t))‖ ≤ 2048 := by
      rw [norm_mul, norm_mul]
      have hAA := mul_le_mul (hSAt_bd t) (hSAt_bd (-t)) (norm_nonneg _) (by norm_num)
      have hB_t_bd : ‖SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)‖ ≤ 128 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 := mul_le_mul (hSBt_bd t) (hSBt_bd (-t)) (norm_nonneg _) (by norm_num)
        have h2 := mul_le_mul (hSBrt_bd t) (hSBrt_bd (-t)) (norm_nonneg _) (by norm_num)
        linarith only [h1, h2]
      have ht2 := mul_le_mul hAA hB_t_bd (norm_nonneg _) (by norm_num)
      linarith only [ht2]
    have hm1 := mul_le_mul hEx_diff hAB_t_bd (norm_nonneg _) (by positivity)
    rw [one_mul]
    linarith only [hcomb, hm1, hAB_diff]
  exact ⟨hW_bd, hW_lip⟩

lemma mbr05_m0_diff_lower {T K : ℕ} (hT_big : (10 : ℝ) ^ 18 ≤ (T : ℝ)) (hK : 1 ≤ K)
    {x₀ L ω Δ : ℝ} (hL : 40 ≤ L) (hω_lo : 29 / 10 * L ≤ ω) (hω_hi : ω ≤ 3 * L)
    (hω_def : ω = 3 * Real.log (T : ℝ) - Real.log 2)
    (hΔ_def : Δ = 2 * Real.pi / ω)
    (hKstep_lo : (1 / 1000 : ℝ) * (T : ℝ) ≤ (K : ℝ) * (5 * Δ))
    (hx₀_nn : 0 ≤ x₀) (hx₀_hi : x₀ ≤ 2 * (T : ℝ))
    (hphase : E (2 * x₀ * ω) * (∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)) ^ 2 =
      ((‖∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)‖ ^ 2 : ℝ) : ℂ)) :
    let X := patPoint x₀ L Δ B0_val (K := K)
    let Y := patPoint x₀ L Δ B0_rev (K := K)
    910 * ((K : ℝ) / (5 * Δ)) / (3 * (T : ℝ)) ≤ (midTerm T 0 X - midTerm T 0 Y).re := by
  intro X Y
  set step : ℝ := 5 * Δ
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 18)]
  have hT100 : (100 : ℝ) ≤ (T : ℝ) := by linarith only [hT_big, (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 18)]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hLpos : 0 < L := by linarith only [hL]
  have hω_pos : 0 < ω := by linarith only [hω_lo, hL]
  have hΔpos : 0 < Δ := by rw [hΔ_def]; positivity
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hΔ_le : Δ ≤ 1 / 10 := by
    rw [hΔ_def, div_le_iff₀ hω_pos]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    linarith only [hpi, hω_lo, hL]
  have hstep_le : step ≤ 1 / 2 := by dsimp only [step]; linarith only [hΔ_le]
  set SA : ℂ := ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)
  set SB : ℂ := ∑ b : Fin 8, E ((B0_val b : ℝ) * (Real.pi / 2))
  set SBr : ℂ := ∑ b : Fin 8, E ((B0_rev b : ℝ) * (Real.pi / 2))
  set SA_t : ℝ → ℂ := fun t => ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * (ω + Real.log (1 + 2 * t)))
  set SB_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_val b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
  set SBr_t : ℝ → ℂ := fun t => ∑ b : Fin 8, E ((B0_rev b : ℝ) * (Δ / 4) * (ω + Real.log (1 + 2 * t)))
  set S_K : ℝ → ℂ := fun t => ∑ k ∈ Finset.range K, E ((k : ℝ) * step * Real.log (1 + 2 * t))
  set W : ℝ → ℂ := fun t =>
    E (2 * x₀ * ω) * E (x₀ * Real.log (1 - 4 * t ^ 2)) *
      (SA_t t * SA_t (-t) * (SB_t t * SB_t (-t) - SBr_t t * SBr_t (-t)))
  set C0 : ℂ := E (2 * x₀ * ω) * SA ^ 2 * (SB ^ 2 - SBr ^ 2)
  set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
  set R₀ : ℝ := 2000 / ((K : ℝ) * step)
  have hm0_pair := mbr05_m0_eq (T := T) hK (x₀ := x₀) (L := L) hω_pos hω_def hΔ_def
  dsimp only at hm0_pair
  have hW_cont : ContinuousOn W (Set.Icc (-3 / 8 : ℝ) (3 / 8)) := hm0_pair.1
  have hm0_eq : midTerm T 0 X - midTerm T 0 Y =
      (1 / D0) * ∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t) :=
    hm0_pair.2
  have hW_pair := mbr05_W_bounds hT_big hK hL hω_lo hω_hi hΔ_def hKstep_lo hx₀_nn hx₀_hi
  dsimp only at hW_pair
  have hW_bd : ∀ t ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8), ‖W t‖ ≤ 2048 := hW_pair.1
  have hW_lip : ∀ t ∈ Set.Icc (-R₀) R₀, ‖W t - C0‖ ≤ 1 / 2 := hW_pair.2
  -- Invoke ap_slow_weighted_integral!
  have hap := ap_slow_weighted_integral
    (by linarith only [hT_big, (by norm_num : (10 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 18)])
    hK hstep_pos hstep_le hKstep_lo (M_W := 2048) (L_W := 1 / 2)
    (by norm_num) (by norm_num) hW_cont hW_bd hW_lip
  dsimp only at hap
  set M_int : ℝ := ∫ t in (-R₀)..R₀, (1 / Real.sqrt ((1 / 2 + t) * (1 / 2 - t))) * ‖S_K t‖ ^ 2
  have hM_lo : (19 / 10 : ℝ) * ((K : ℝ) / step) ≤ M_int := hap.1
  have herr_int : ‖(∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) -
      C0 * (M_int : ℂ)‖ ≤ ((128 / 2000 : ℝ) * 2048 + 48 * (1 / 2 : ℝ) + (1 / 100 : ℝ) * ‖C0‖) * ((K : ℝ) / step) :=
    hap.2.2
  -- Compute C0 explicitly and evaluate Re((1 / D0) * C0 * M_int)
  have hSB_diff_sq : SB ^ 2 - SBr ^ 2 = 64 * Complex.I := by
    dsimp only [SB, SBr]
    rw [sum_E_B0, sum_E_B0_rev]
    linear_combination 0 * Complex.I_sq
  have hC0_eq : C0 = ((64 * ‖SA‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [C0]
    rw [hphase, hSB_diff_sq]
    push_cast; ring
  have hSA_bds := SA_bounds (by linarith only [hL]) hω_pos.le hω_hi
  have hC0_norm : ‖C0‖ ≤ 1024 := by
    rw [hC0_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have h4 : ‖SA‖ ^ 2 ≤ 16 := (pow_le_pow_left₀ (norm_nonneg _) hSA_bds.2 2).trans (by norm_num)
    linarith only [h4]
  have hlead_re : 1080 * ((K : ℝ) / step) / (3 * (T : ℝ)) ≤ ((1 / D0) * (C0 * (M_int : ℂ))).re := by
    have h1D_C0 : ((1 / D0) * C0).re = 3 * (T : ℝ) * (64 * ‖SA‖ ^ 2) / (1 + 9 * (T : ℝ) ^ 2) := by
      rw [hC0_eq]
      have hden_pos : (0 : ℝ) < 1 + 9 * (T : ℝ) ^ 2 := by positivity
      have hmul : (1 / D0) * (((64 * ‖SA‖ ^ 2 : ℝ) : ℂ) * Complex.I) =
          (((3 * (T : ℝ) * (64 * ‖SA‖ ^ 2) : ℝ) : ℂ) + ((64 * ‖SA‖ ^ 2 : ℝ) : ℂ) * Complex.I) /
            ((1 + 9 * (T : ℝ) ^ 2 : ℝ) : ℂ) := by
        have hD0_ne : D0 ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp [D0] at hre
        have hden_ne : ((1 + 9 * (T : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
        rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff hD0_ne hden_ne]
        dsimp only [D0]
        push_cast
        linear_combination -(64 * (‖SA‖ : ℂ) ^ 2 * (3 * (T : ℂ))) * Complex.I_sq
      rw [hmul, Complex.div_ofReal_re]
      simp [Complex.add_re, Complex.mul_re, -Complex.ofReal_pow]
    have hmul_M : ((1 / D0) * (C0 * (M_int : ℂ))).re = ((1 / D0) * C0).re * M_int := by
      rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hmul_M, h1D_C0]
    have hSA2_ge : (9 : ℝ) ≤ ‖SA‖ ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num) hSA_bds.1 2
      linarith only [h]
    have hfrac : (99 / 100 : ℝ) / (3 * (T : ℝ)) ≤ 3 * (T : ℝ) / (1 + 9 * (T : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hT2 : (10000 : ℝ) ≤ (T : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num) hT100 2; linarith only [h]
      linarith only [hT2]
    have hcoef : 570 / (3 * (T : ℝ)) ≤ 3 * (T : ℝ) * (64 * ‖SA‖ ^ 2) / (1 + 9 * (T : ℝ) ^ 2) := by
      have h1 : (99 / 100 : ℝ) / (3 * (T : ℝ)) * (64 * 9) ≤
          (3 * (T : ℝ) / (1 + 9 * (T : ℝ) ^ 2)) * (64 * ‖SA‖ ^ 2) :=
        mul_le_mul hfrac (by linarith only [hSA2_ge]) (by norm_num) (by positivity)
      have h2 : 570 / (3 * (T : ℝ)) ≤ (99 / 100 : ℝ) / (3 * (T : ℝ)) * (64 * 9) := by
        have hpos3 : 0 < 1 / (3 * (T : ℝ)) := by positivity
        linarith only [hpos3,
          show 570 / (3 * (T : ℝ)) = 570 * (1 / (3 * (T : ℝ))) by ring,
          show (99 / 100 : ℝ) / (3 * (T : ℝ)) * (64 * 9) = (99 * 64 * 9 / 100 : ℝ) * (1 / (3 * (T : ℝ))) by ring]
      linarith only [h1, h2,
        show (3 * (T : ℝ) / (1 + 9 * (T : ℝ) ^ 2)) * (64 * ‖SA‖ ^ 2) =
          3 * (T : ℝ) * (64 * ‖SA‖ ^ 2) / (1 + 9 * (T : ℝ) ^ 2) by ring]
    have htot := mul_le_mul hcoef hM_lo (by positivity) (by positivity)
    linarith only [htot,
      show 570 / (3 * (T : ℝ)) * (19 / 10 * ((K : ℝ) / step)) =
        1083 * ((K : ℝ) / step) / (3 * (T : ℝ)) by ring,
      (by positivity : 0 ≤ ((K : ℝ) / step) / (3 * (T : ℝ))),
      show 1083 * ((K : ℝ) / step) / (3 * (T : ℝ)) = 1083 * (((K : ℝ) / step) / (3 * (T : ℝ))) by ring,
      show 1080 * ((K : ℝ) / step) / (3 * (T : ℝ)) = 1080 * (((K : ℝ) / step) / (3 * (T : ℝ))) by ring]
  -- Bound the error term norm after multiplying by 1 / D0
  have herr_bd : ‖(1 / D0) * ((∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) -
      C0 * (M_int : ℂ))‖ ≤ 170 * ((K : ℝ) / step) / (3 * (T : ℝ)) := by
    rw [norm_mul, norm_div, norm_one]
    have hden_ge : 3 * (T : ℝ) ≤ ‖D0‖ := by
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
      rwa [abs_of_pos (by positivity)] at h
    have hinv_le : 1 / ‖D0‖ ≤ 1 / (3 * (T : ℝ)) := one_div_le_one_div_of_le (by positivity) hden_ge
    have hc_le : (128 / 2000 : ℝ) * 2048 + 48 * (1 / 2 : ℝ) + (1 / 100 : ℝ) * ‖C0‖ ≤ 170 := by
      linarith only [hC0_norm]
    have herr2 := herr_int.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
    have hm := mul_le_mul hinv_le herr2 (norm_nonneg _) (by positivity)
    linarith only [hm, show 1 / (3 * (T : ℝ)) * (170 * ((K : ℝ) / step)) =
      170 * ((K : ℝ) / step) / (3 * (T : ℝ)) by ring]
  rw [hm0_eq]
  have hsplit : (1 / D0) * (∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) =
      (1 / D0) * (C0 * (M_int : ℂ)) +
      (1 / D0) * ((∫ t in (-3 / 8 : ℝ)..(3 / 8),
        ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) -
        C0 * (M_int : ℂ)) := by ring
  rw [hsplit, Complex.add_re]
  have habs := Complex.abs_re_le_norm ((1 / D0) * ((∫ t in (-3 / 8 : ℝ)..(3 / 8),
      ((χ (1 / 2 + t) / Real.sqrt ((1 / 2 + t) * (1 / 2 - t)) : ℝ) : ℂ) * W t * S_K t * S_K (-t)) -
    C0 * (M_int : ℂ)))
  have hlow := (abs_le.mp (habs.trans herr_bd)).1
  linarith only [hlead_re, hlow,
    show 1080 * ((K : ℝ) / step) / (3 * (T : ℝ)) - 170 * ((K : ℝ) / step) / (3 * (T : ℝ)) =
      910 * ((K : ℝ) / step) / (3 * (T : ℝ)) by ring]

/-! ### Main theorem assembly for Mbr05 -/

lemma mbr05_main :
    let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
    let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
    let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
     E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
    let G := fun (T : ℕ) (n : ℕ) (X : Fin n → ℝ) =>
     2*(∑ i, ∑ j, K ((T:ℝ)^3) (X i) (X j)).re
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, ∃ T : ℕ, t ≤ T ∧ 100 ≤ T ∧
    let L := Real.log T
    ∃ n : ℕ, (T:ℝ)*L/100 ≤ n ∧
    let good := fun X : Fin n → ℝ => (∀ j, X j ∈ Set.Ico (T:ℝ) (2*T)) ∧
     ∀ i j, i ≠ j → 1/(10*L) ≤ |X i-X j|
    let D := fun (X : Fin n → ℝ) (v : ℝ) =>
     (Finset.univ.filter fun p : Fin n × Fin n => X p.1-X p.2 = v).card
    ∃ X Y, good X ∧ good Y ∧ (∑ j, X j) = (∑ j, Y j) ∧ (∀ v, D X v = D Y v) ∧
     (∃ a b : ℝ, a ∈ Set.range X ∧ a ∈ Set.range Y ∧ b ∈ Set.range X ∧ b ∈ Set.range Y ∧
      (∀ j, X j ∈ Set.Icc a b ∧ Y j ∈ Set.Icc a b) ∧ ∃ i, a+b-X i ∉ Set.range Y) ∧
     c*L^2 ≤ |G T n X-G T n Y| := by
  refine ⟨1 / 200, by norm_num, fun t => ?_⟩
  set T : ℕ := max t (2 ^ 60)
  have hT_ge : 2 ^ 60 ≤ T := le_max_right t (2 ^ 60)
  have hT100 : 100 ≤ T := by
    have : 100 ≤ 2 ^ 60 := by norm_num
    omega
  have hT_big : (10 : ℝ) ^ 18 ≤ (T : ℝ) := by
    have h1 : (10 : ℝ) ^ 18 ≤ ((2 ^ 60 : ℕ) : ℝ) := by norm_num
    exact h1.trans (by exact_mod_cast hT_ge)
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith only [hT_big, (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 18)]
  refine ⟨T, le_max_left t (2 ^ 60), hT100, ?_⟩
  set L : ℝ := Real.log (T : ℝ)
  have hL_ge : (40 : ℝ) ≤ L := by
    have hexp : Real.exp 40 ≤ (T : ℝ) := by
      have h1 : Real.exp 40 = (Real.exp 1) ^ 40 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : (Real.exp 1) ^ 40 ≤ (2.72 : ℝ) ^ 40 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 40
      have h3 : (2.72 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 18 := by norm_num
      linarith only [h1, h2, h3, hT_big]
    rw [← Real.exp_le_exp, Real.exp_log hTpos]; exact hexp
  have hLpos : 0 < L := by linarith only [hL_ge]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set ω : ℝ := 3 * L - Real.log 2
  have hω_lo : 29 / 10 * L ≤ ω := by dsimp only [ω]; linarith only [hL_ge, hlog2]
  have hω_hi : ω ≤ 3 * L := by dsimp only [ω]; linarith only [hlog2_nn]
  have hω_pos : 0 < ω := by linarith only [hω_lo, hL_ge]
  set Δ : ℝ := 2 * Real.pi / ω
  have hΔpos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_lo : 2 / L ≤ Δ := by
    dsimp only [Δ]
    rw [div_le_div_iff₀ hLpos hω_pos]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith only [hpi, hω_hi, hLpos]
  have hΔ_hi : Δ ≤ 11 / (5 * L) := by
    dsimp only [Δ]
    rw [div_le_div_iff₀ hω_pos (by positivity)]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith only [hpi, hω_lo, hLpos]
  set step : ℝ := 5 * Δ
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hstep_lo : 10 / L ≤ step := by dsimp only [step]; linarith only [hΔ_lo, show 5 * (2 / L) = 10 / L by ring]
  have hstep_hi : step ≤ 11 / L := by
    dsimp only [step]
    linarith only [hΔ_hi, show 5 * (11 / (5 * L)) = 11 / L by field_simp [hLpos.ne']]
  have hstep_le : step ≤ 1 / 2 := by
    refine hstep_hi.trans ?_
    rw [div_le_iff₀ hLpos]; linarith only [hL_ge]
  set K : ℕ := ⌈(T : ℝ) * L / 3200⌉₊
  have hK_lo : (T : ℝ) * L / 3200 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_hi : (K : ℝ) ≤ (T : ℝ) * L / 3200 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK_pos_r : (1 : ℝ) ≤ (K : ℝ) := by
    have hTL : (3200 : ℝ) ≤ (T : ℝ) * L := by
      have hm := mul_le_mul hT_big hL_ge (by norm_num) (by positivity)
      linarith only [hm, (by norm_num : (3200 : ℝ) ≤ (10 : ℝ) ^ 18 * 40)]
    linarith only [hK_lo, hTL]
  have hK1 : 1 ≤ K := by exact_mod_cast hK_pos_r
  have hKstep_lo : (1 / 1000 : ℝ) * (T : ℝ) ≤ (K : ℝ) * step := by
    have hm := mul_le_mul hK_lo hstep_lo (by positivity) (by positivity)
    have hcalc : (T : ℝ) * L / 3200 * (10 / L) = (1 / 320 : ℝ) * (T : ℝ) := by
      field_simp [hLpos.ne']; ring
    linarith only [hm, hcalc, hTpos]
  have hKstep_hi : (K : ℝ) * step ≤ (35 / 10000 : ℝ) * (T : ℝ) := by
    have hm := mul_le_mul hK_hi hstep_hi (by positivity) (by positivity)
    have hcalc : ((T : ℝ) * L / 3200 + 1) * (11 / L) = (11 / 3200 : ℝ) * (T : ℝ) + 11 / L := by
      field_simp [hLpos.ne']
    have h11L : 11 / L ≤ 1 := by rw [div_le_one hLpos]; linarith only [hL_ge]
    linarith only [hm, hcalc, h11L, hT_big, (by norm_num : (1 : ℝ) ≤ (625 / 10000000 : ℝ) * (10 : ℝ) ^ 18)]
  have hKstep_2R : (K : ℝ) * step ≤ 2 * (2 / 1000 : ℝ) * (T : ℝ) := by linarith only [hKstep_hi, hTpos]
  -- Phase alignment for x₀ so that E (2 * x₀ * ω) * SA ^ 2 = ‖SA‖ ^ 2
  set SA : ℂ := ∑ a : Fin 4, E ((A_val a : ℝ) / (10 * L) * ω)
  set x₀_base : ℝ := (3 / 2 : ℝ) * (T : ℝ) - (K : ℝ) * step / 2
  set w : ℂ := E (2 * x₀_base * ω) * SA ^ 2
  set θ : ℝ := 2 * Real.pi - Complex.arg w
  set x₀ : ℝ := x₀_base + θ / (2 * ω)
  have hθ_lo : 0 ≤ θ := by
    dsimp only [θ]; linarith only [Complex.arg_le_pi w, Real.pi_pos]
  have hθ_hi : θ ≤ 12 := by
    dsimp only [θ]; linarith only [Complex.neg_pi_lt_arg w, Real.pi_lt_four]
  have hshift_nn : 0 ≤ θ / (2 * ω) := by positivity
  have hshift_le : θ / (2 * ω) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hθ_hi, hω_lo, hL_ge]
  have hphase : E (2 * x₀ * ω) * SA ^ 2 = ((‖SA‖ ^ 2 : ℝ) : ℂ) := by
    have hw_norm : ‖w‖ = ‖SA‖ ^ 2 := by
      dsimp only [w]; rw [norm_mul, norm_E, one_mul, norm_pow]
    have harg := Complex.norm_mul_exp_arg_mul_I w
    have h2x : 2 * x₀ * ω = θ + 2 * x₀_base * ω := by
      dsimp only [x₀]; field_simp [hω_pos.ne']; ring
    rw [h2x, E_add, mul_assoc]
    change E θ * w = ((‖SA‖ ^ 2 : ℝ) : ℂ)
    rw [← harg, hw_norm]
    unfold E
    rw [show Complex.exp (Complex.I * (θ : ℂ)) * (((‖SA‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) =
      ((‖SA‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    have hexp : Complex.I * (θ : ℂ) + (Complex.arg w : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [hexp, Complex.exp_two_pi_mul_I, mul_one]
  -- Define n, X, Y and verify membership, radius, and combinatorial constraints
  refine ⟨32 * K, ?_, ?_⟩
  · push_cast; linarith only [hK_lo]
  set X : Fin (32 * K) → ℝ := patPoint x₀ L Δ B0_val
  set Y : Fin (32 * K) → ℝ := patPoint x₀ L Δ B0_rev
  have hrad_gen : ∀ (Bfn : Fin 8 → ℕ), (∀ b, Bfn b ≤ 16) →
      ∀ j : Fin (32 * K), |patPoint x₀ L Δ Bfn j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 1000 : ℝ) * (T : ℝ) := by
    intro Bfn hBle j
    unfold patPoint
    set p := (e3 K).symm j
    have hA_lo : (0 : ℝ) ≤ (A_val p.1.1 : ℝ) / (10 * L) := by positivity
    have hA_hi : (A_val p.1.1 : ℝ) / (10 * L) ≤ 1 := by
      have h4 : (A_val p.1.1 : ℝ) ≤ 4 := by exact_mod_cast A_val_le p.1.1
      rw [div_le_one (by positivity)]; linarith only [h4, hL_ge]
    have hB_lo : (0 : ℝ) ≤ (Bfn p.1.2 : ℝ) * (Δ / 4) := by positivity
    have hB_hi : (Bfn p.1.2 : ℝ) * (Δ / 4) ≤ 1 := by
      have h16 : (Bfn p.1.2 : ℝ) ≤ 16 := by exact_mod_cast hBle p.1.2
      have hΔ1 : Δ ≤ 1 / 4 := by linarith only [hstep_le, show step = 5 * Δ from rfl]
      nlinarith only [h16, hΔ1, hΔpos]
    have hk_lo : (0 : ℝ) ≤ (p.2.val : ℝ) * step := by positivity
    have hk_hi : (p.2.val : ℝ) * step ≤ (K : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast p.2.isLt.le) hstep_pos.le
    rw [abs_le]
    have h3 : (3 : ℝ) ≤ (1 / 10000 : ℝ) * (T : ℝ) := by
      linarith only [hT_big, (by norm_num : (3 : ℝ) ≤ (1 / 10000 : ℝ) * (10 : ℝ) ^ 18)]
    constructor <;> (dsimp only [x₀, x₀_base, step] at *; linarith only [hA_lo, hA_hi, hB_lo, hB_hi, hk_lo, hk_hi, hshift_nn, hshift_le, hKstep_hi, h3])
  have hX_rad := hrad_gen B0_val B0_val_le
  have hY_rad := hrad_gen B0_rev B0_rev_le
  have hmem_of_rad : ∀ {x : ℝ}, |x - (3 / 2 : ℝ) * (T : ℝ)| ≤ (2 / 1000 : ℝ) * (T : ℝ) →
      x ∈ Set.Ico (T : ℝ) (2 * (T : ℝ)) := by
    intro x hx
    have h := abs_le.mp hx
    exact ⟨by linarith only [h.1, hTpos], by linarith only [h.2, hTpos]⟩
  have hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * (T : ℝ)) := fun j => hmem_of_rad (hX_rad j)
  have hY_mem : ∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * (T : ℝ)) := fun j => hmem_of_rad (hY_rad j)
  have hΔ4 : 2 / (4 * L) ≤ Δ / 4 := by linarith only [hΔ_lo, show 2 / (4 * L) = (2 / L) / 4 by ring]
  have hgoodX : (∀ j, X j ∈ Set.Ico (T : ℝ) (2 * (T : ℝ))) ∧ ∀ i j, i ≠ j → 1 / (10 * L) ≤ |X i - X j| :=
    ⟨hX_mem, fun i j hij => patPoint_spacing hLpos hΔ4 B0_val_le B0_val_inj i j hij⟩
  have hgoodY : (∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * (T : ℝ))) ∧ ∀ i j, i ≠ j → 1 / (10 * L) ≤ |Y i - Y j| :=
    ⟨hY_mem, fun i j hij => patPoint_spacing hLpos hΔ4 B0_rev_le B0_rev_inj i j hij⟩
  -- Analytic separation: combine m = 0 main term, m >= 1 mid error, and tail error
  have hx₀_nn : 0 ≤ x₀ := by
    dsimp only [x₀, x₀_base]; linarith only [hKstep_hi, hshift_nn, hTpos]
  have hx₀_hi : x₀ ≤ 2 * (T : ℝ) := by
    dsimp only [x₀, x₀_base]
    have hKnn : 0 ≤ (K : ℝ) * step := by positivity
    linarith only [hKnn, hshift_le, hT_big, (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 18)]
  have hm0 := mbr05_m0_diff_lower hT_big hK1 hL_ge hω_lo hω_hi rfl rfl hKstep_lo hx₀_nn hx₀_hi hphase
  have hmge1_X := mbr05_mge1_bound hT100 hK1 (by linarith only [hL_ge]) hω_pos rfl hstep_le hKstep_2R rfl B0_val hX_mem hX_rad
  have hmge1_Y := mbr05_mge1_bound hT100 hK1 (by linarith only [hL_ge]) hω_pos rfl hstep_le hKstep_2R rfl B0_rev hY_mem hY_rad
  have htail_bd : ∀ (Z : Fin (32 * K) → ℝ), (∀ j, Z j ∈ Set.Ico (T : ℝ) (2 * (T : ℝ))) →
      ‖∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_tail T (Z i) (Z j)‖ ≤
        1 * ((K : ℝ) / step) / (3 * (T : ℝ)) := by
    intro Z hZ
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => K_tail_le hT100 (hZ i) (hZ j))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h32K : ((32 * K : ℕ) : ℝ) ≤ (T : ℝ) * L := by
      push_cast
      have hTL : (3200 : ℝ) ≤ (T : ℝ) * L := by
        have hm := mul_le_mul hT_big hL_ge (by norm_num) (by positivity)
        linarith only [hm, (by norm_num : (3200 : ℝ) ≤ (10 : ℝ) ^ 18 * 40)]
      linarith only [hK_hi, hTL]
    have hsq : ((32 * K : ℕ) : ℝ) * (((32 * K : ℕ) : ℝ) * (12000 / (T : ℝ) ^ 3)) ≤
        12000 * L ^ 2 / (T : ℝ) := by
      have hm := mul_le_mul h32K h32K (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 12000 / (T : ℝ) ^ 3)
      have heq : (T : ℝ) * L * ((T : ℝ) * L) * (12000 / (T : ℝ) ^ 3) = 12000 * L ^ 2 / (T : ℝ) := by
        field_simp [hTpos.ne']
      linarith only [hm2, heq,
        show ((32 * K : ℕ) : ℝ) * (((32 * K : ℕ) : ℝ) * (12000 / (T : ℝ) ^ 3)) =
          ((32 * K : ℕ) : ℝ) * ((32 * K : ℕ) : ℝ) * (12000 / (T : ℝ) ^ 3) by ring]
    have hKdiv : L ^ 2 / 110000 ≤ ((K : ℝ) / step) / (3 * (T : ℝ)) := by
      have h1 : ((T : ℝ) * L / 3200) / (11 / L) ≤ (K : ℝ) / step :=
        div_le_div₀ (by positivity) hK_lo hstep_pos hstep_hi
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 3 * (T : ℝ))
      have heq : ((T : ℝ) * L / 3200) / (11 / L) / (3 * (T : ℝ)) = L ^ 2 / 105600 := by
        field_simp [hTpos.ne', hLpos.ne']; ring
      have hcmp : L ^ 2 / 110000 ≤ L ^ 2 / 105600 :=
        div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) (by norm_num)
      linarith only [h2, heq, hcmp]
    have hTcmp : 12000 * L ^ 2 / (T : ℝ) ≤ L ^ 2 / 110000 := by
      rw [div_le_div_iff₀ hTpos (by norm_num)]
      have hnum : (12000 : ℝ) * 110000 ≤ (10 : ℝ) ^ 18 := by norm_num
      have hm := mul_le_mul_of_nonneg_left (hnum.trans hT_big) (sq_nonneg L)
      linarith only [hm]
    linarith only [hsq, hTcmp, hKdiv,
      show 1 * ((K : ℝ) / step) / (3 * (T : ℝ)) = ((K : ℝ) / step) / (3 * (T : ℝ)) by ring]
  have htail_X := htail_bd X hX_mem
  have htail_Y := htail_bd Y hY_mem
  have hG_diff :
      2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (X i) (X j)).re -
      2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (Y i) (Y j)).re =
      2 * (midTerm T 0 X - midTerm T 0 Y).re +
      2 * (((∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_mid T (X i) (X j)) - midTerm T 0 X)).re -
      2 * (((∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_mid T (Y i) (Y j)) - midTerm T 0 Y)).re +
      2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_tail T (X i) (X j)).re -
      2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_tail T (Y i) (Y j)).re := by
    have h1 : ∀ Z : Fin (32 * K) → ℝ,
        (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (Z i) (Z j)) =
        midTerm T 0 Z +
        ((∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_mid T (Z i) (Z j)) - midTerm T 0 Z) +
        (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), K_tail T (Z i) (Z j)) := by
      intro Z
      simp_rw [K_eq_tail_add_mid hT100, Finset.sum_add_distrib]
      ring
    have hXre := congrArg Complex.re (h1 X)
    have hYre := congrArg Complex.re (h1 Y)
    simp only [Complex.add_re, Complex.sub_re] at hXre hYre ⊢
    linarith only [hXre, hYre]
  have hlow_mX := (abs_le.mp ((Complex.abs_re_le_norm _).trans hmge1_X)).1
  have hhi_mY := (abs_le.mp ((Complex.abs_re_le_norm _).trans hmge1_Y)).2
  have hlow_tX := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_X)).1
  have hhi_tY := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_Y)).2
  have hKdiv : L ^ 2 / 110000 ≤ ((K : ℝ) / step) / (3 * (T : ℝ)) := by
    have h1 : ((T : ℝ) * L / 3200) / (11 / L) ≤ (K : ℝ) / step :=
      div_le_div₀ (by positivity) hK_lo hstep_pos hstep_hi
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 3 * (T : ℝ))
    have heq : ((T : ℝ) * L / 3200) / (11 / L) / (3 * (T : ℝ)) = L ^ 2 / 105600 := by
      field_simp [hTpos.ne', hLpos.ne']; ring
    have hcmp : L ^ 2 / 110000 ≤ L ^ 2 / 105600 :=
      div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) (by norm_num)
    linarith only [h2, heq, hcmp]
  have hG_ge : (1 / 200 : ℝ) * L ^ 2 ≤
      |2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (X i) (X j)).re -
       2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (Y i) (Y j)).re| := by
    have hpos_diff : 1096 * (((K : ℝ) / step) / (3 * (T : ℝ))) ≤
        2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (X i) (X j)).re -
        2 * (∑ i : Fin (32 * K), ∑ j : Fin (32 * K), Mbr05Proof.K ((T : ℝ) ^ 3) (Y i) (Y j)).re := by
      have hrew1 : 910 * ((K : ℝ) / step) / (3 * (T : ℝ)) = 910 * (((K : ℝ) / step) / (3 * (T : ℝ))) := by ring
      have hrew2 : 180 * ((K : ℝ) / step) / (3 * (T : ℝ)) = 180 * (((K : ℝ) / step) / (3 * (T : ℝ))) := by ring
      have hrew3 : 1 * ((K : ℝ) / step) / (3 * (T : ℝ)) = 1 * (((K : ℝ) / step) / (3 * (T : ℝ))) := by ring
      linarith only [hG_diff, hm0, hlow_mX, hhi_mY, hlow_tX, hhi_tY, hrew1, hrew2, hrew3]
    have h2 : (1 / 200 : ℝ) * L ^ 2 ≤ 1096 * (((K : ℝ) / step) / (3 * (T : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hKdiv (by norm_num : (0 : ℝ) ≤ 1096)
      have h3 : (1 / 200 : ℝ) * L ^ 2 ≤ 1096 * (L ^ 2 / 110000) := by
        have hnn : 0 ≤ L ^ 2 := sq_nonneg L
        linarith only [hnn, show 1096 * (L ^ 2 / 110000) = (1096 / 110000 : ℝ) * L ^ 2 by ring]
      linarith only [hm, h3]
    exact (h2.trans hpos_diff).trans (le_abs_self _)
  refine ⟨X, Y, hgoodX, hgoodY, patPoint_sum_eq x₀ L Δ K,
    fun v => patPoint_diff_card_eq x₀ L Δ K v,
    patPoint_non_reflection hLpos hΔ4 hK1, hG_ge⟩

end

end Conjectures.TriangleLogSaving.Mbr05Proof

theorem Conjectures.TriangleLogSaving.Mbr05 : (open scoped Classical in
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let K := fun (N y v : ℝ) => Complex.Gamma (ρ y) * Complex.Gamma (ρ v) *
 E ((y+v)*Real.log N) / Complex.Gamma (1+ρ y+ρ v)
let G := fun (T : ℕ) (n : ℕ) (X : Fin n → ℝ) =>
 2*(∑ i, ∑ j, K ((T:ℝ)^3) (X i) (X j)).re
∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, ∃ T : ℕ, t ≤ T ∧ 100 ≤ T ∧
let L := Real.log T
∃ n : ℕ, (T:ℝ)*L/100 ≤ n ∧
let good := fun X : Fin n → ℝ => (∀ j, X j ∈ Set.Ico (T:ℝ) (2*T)) ∧
 ∀ i j, i ≠ j → 1/(10*L) ≤ |X i-X j|
let D := fun (X : Fin n → ℝ) (v : ℝ) =>
 (Finset.univ.filter fun p : Fin n × Fin n => X p.1-X p.2 = v).card
∃ X Y, good X ∧ good Y ∧ (∑ j, X j) = (∑ j, Y j) ∧ (∀ v, D X v = D Y v) ∧
 (∃ a b : ℝ, a ∈ Set.range X ∧ a ∈ Set.range Y ∧ b ∈ Set.range X ∧ b ∈ Set.range Y ∧
  (∀ j, X j ∈ Set.Icc a b ∧ Y j ∈ Set.Icc a b) ∧ ∃ i, a+b-X i ∉ Set.range Y) ∧
 c*L^2 ≤ |G T n X-G T n Y|) :=
  Conjectures.TriangleLogSaving.Mbr05Proof.mbr05_main
