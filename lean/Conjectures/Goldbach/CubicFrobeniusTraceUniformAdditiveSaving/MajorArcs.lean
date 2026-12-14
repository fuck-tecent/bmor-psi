import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.PrimeTrace

/- PrimeTrace.MajorArc -/
section

open Finset NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace CubicTrace

namespace RationalArcs

theorem phase_congr {q : ℕ} [NeZero q] (b : ℤ) {m n : ℕ}
    (h : (m : ZMod q) = (n : ZMod q)) :
    tracePhase ((b : ℝ) / q) n = tracePhase ((b : ℝ) / q) m := by
  obtain ⟨k, hk⟩ := ((ZMod.natCast_eq_natCast_iff m n q).mp h).dvd
  have hcast : (n : ℂ) - (m : ℂ) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hn : (n : ℂ) = m + (q : ℂ) * (k : ℂ) := by rw [← hcast]; ring
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨b * k, ?_⟩
  push_cast
  rw [hn]
  field_simp

theorem residue_sum {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) (s : Finset ℕ) (f : ℕ → ℂ) :
    (q.totient : ℂ) * (∑ n ∈ s with r = ((n : ℕ) : ZMod q), f n) =
    ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * (∑ n ∈ s, f n * χ (n : ZMod q)) := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = f n * (∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * χ (n : ZMod q)) := by
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
      split_ifs <;> ring
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      ring

theorem residue_bound {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r)
    (s : Finset ℕ) (f : ℕ → ℂ) {M : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, f n * χ (n : ZMod q)‖ ≤ M) :
    ‖∑ n ∈ s with r = ((n : ℕ) : ZMod q), f n‖ ≤ M := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ = ‖(q.totient : ℂ) * (∑ n ∈ s with r = ((n : ℕ) : ZMod q), f n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, M := by
      rw [residue_sum hr]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]

theorem coprime_bound {q : ℕ} [NeZero q] (b : ℤ) (s : Finset ℕ) (f : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s, f n * χ (n : ZMod q)‖ ≤ M) :
    ‖∑ n ∈ s with n.Coprime q, f n * tracePhase ((b : ℝ) / q) n‖ ≤ q * M := by
  let E := (univ : Finset (ZMod q)).filter IsUnit
  let D := s.filter (fun n => n.Coprime q)
  have hm : ∀ n ∈ D, (n : ZMod q) ∈ E := by
    intro n hn
    exact mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime n q).mpr (mem_filter.mp hn).2⟩
  rw [← sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod q)) hm]
  calc
    _ ≤ ∑ _r ∈ E, M := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro r hr
      have hu : IsUnit r := (mem_filter.mp hr).2
      have hs : D.filter (fun n : ℕ => (n : ZMod q) = r) = s.filter (fun n : ℕ => r = (n : ZMod q)) := by
        ext n
        simp only [D, mem_filter]
        constructor
        · rintro ⟨⟨hn, _⟩, he⟩
          exact ⟨hn, he.symm⟩
        · rintro ⟨hn, he⟩
          exact ⟨⟨hn, (ZMod.isUnit_iff_coprime n q).mp (he ▸ hu)⟩, he.symm⟩
      have he : (∑ n ∈ D with ((n : ℕ) : ZMod q) = r, f n * tracePhase ((b : ℝ) / q) n) =
          (∑ n ∈ s with r = ((n : ℕ) : ZMod q), f n) * tracePhase ((b : ℝ) / q) r.val := by
        rw [hs, sum_mul]
        refine sum_congr rfl fun n hn => ?_
        rw [phase_congr b (m := r.val) (n := n)
          ((ZMod.natCast_zmod_val r).trans (mem_filter.mp hn).2)]
      rw [he, norm_mul, norm_tracePhase, mul_one]
      exact residue_bound hu s f h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast (card_le_univ E).trans_eq (ZMod.card q)

theorem phase_split (a b : ℝ) (n : ℕ) :
    tracePhase a n = tracePhase b n * tracePhase (a - b) n := by
  unfold tracePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_step (t : ℝ) (n : ℕ) :
    ‖tracePhase t (n + 1) - tracePhase t n‖ ≤ 2 * Real.pi * |t| := by
  have he : tracePhase t (n + 1) =
      tracePhase t n * Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold tracePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, ← mul_sub_one, norm_mul, norm_tracePhase, one_mul]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem shift_bound (f : ℕ → ℂ) (X : ℕ) (a b : ℝ) {M : ℝ}
    (h : ∀ u : ℕ, u ≤ X → ‖∑ n ∈ Icc 1 u, f n * tracePhase b n‖ ≤ M) :
    ‖∑ n ∈ Icc 1 X, f n * tracePhase a n‖ ≤ M * (1 + X * (2 * Real.pi * |a - b|)) := by
  let g := fun i : ℕ => f (i + 1) * tracePhase b (i + 1)
  let d := fun i : ℕ => tracePhase (a - b) (i + 1)
  have hs (u : ℕ) (k : ℕ → ℂ) : ∑ i ∈ range u, k (i + 1) = ∑ i ∈ Icc 1 u, k i := by
    induction u with
    | zero => simp
    | succ u ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
  have hg : ∀ u : ℕ, u ≤ X → ‖∑ i ∈ range u, g i‖ ≤ M := by
    intro u hu
    exact (congrArg norm (hs u (fun n => f n * tracePhase b n))).le.trans (h u hu)
  have hM := (norm_nonneg _).trans (hg X le_rfl)
  have he : ∑ n ∈ Icc 1 X, f n * tracePhase a n = ∑ i ∈ range X, g i • d i := by
    rw [← hs X]
    refine sum_congr rfl fun i _ => ?_
    rw [phase_split a b, ← mul_assoc]
    rfl
  rw [he, sum_range_by_parts']
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ M + ∑ _i ∈ range (X - 1), M * (2 * Real.pi * |a - b|) := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum ?_))
      · rw [smul_eq_mul, norm_mul, show ‖d (X - 1)‖ = 1 from norm_tracePhase _ _, mul_one]
        exact hg X le_rfl
      · intro i hi
        rw [smul_eq_mul, norm_mul]
        have hi' := mem_range.mp hi
        exact mul_le_mul (hg (i+1) (by omega)) (phase_step _ (i+1)) (norm_nonneg _) hM
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      calc
        _ ≤ M + (X : ℝ) * (M * (2 * Real.pi * |a - b|)) := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le X 1) (by positivity)
        _ = _ := by ring

theorem noncoprime_weight (q Y : ℕ) (hq : 1 ≤ q) :
    ∑ n ∈ Icc 1 Y with ¬ n.Coprime q, ArithmeticFunction.vonMangoldt n ≤
      (q : ℝ) + (Chebyshev.psi Y - Chebyshev.theta Y) := by
  let s := (Icc 1 Y).filter (fun n => ¬ n.Coprime q)
  have hp : s.filter Nat.Prime ⊆ q.divisors := by
    intro p hm
    obtain ⟨hs, hprime⟩ := mem_filter.mp hm
    have hd := (mem_filter.mp hs).2
    exact Nat.mem_divisors.mpr ⟨by_contra fun hn => hd (hprime.coprime_iff_not_dvd.mpr hn),
      by omega⟩
  have hn : s.filter (fun n => ¬ n.Prime) ⊆ (Icc 1 Y).filter (fun n => ¬ n.Prime) :=
    filter_subset_filter _ (filter_subset _ _)
  rw [← sum_filter_add_sum_filter_not s Nat.Prime ArithmeticFunction.vonMangoldt]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    rw [ArithmeticFunction.vonMangoldt_sum]
    exact Real.log_le_self (by positivity)
  · rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
      ← show Icc 1 Y = Ioc 0 Y from Icc_succ_left_eq_Ioc _ _]
    exact sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem rational_bound {q : ℕ} [NeZero q] (b : ℤ) (Y : ℕ) (f : ℕ → ℂ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ L * ArithmeticFunction.vonMangoldt n)
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Icc 1 Y, f n * χ (n : ZMod q)‖ ≤ M) :
    ‖∑ n ∈ Icc 1 Y, f n * tracePhase ((b : ℝ) / q) n‖ ≤
      q * M + L * (q + (Chebyshev.psi Y - Chebyshev.theta Y)) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 Y) (fun n => n.Coprime q)]
  refine (norm_add_le _ _).trans (add_le_add (coprime_bound b _ f hM h) ?_)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (noncoprime_weight q Y (NeZero.pos q)) hL)
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul, norm_tracePhase, mul_one]
  exact hf n

theorem rational_saving (f : ℕ → ℂ) {C A δ L W : ℝ}
    (hC : 1 ≤ C) (hA : 1 ≤ A) (hδ' : δ < 1) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hw : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ W * Real.sqrt x)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ L * ArithmeticFunction.vonMangoldt n)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ), 1 ≤ Y →
      ‖∑ n ∈ Icc 1 Y, f n * χ (n : ZMod q)‖ ≤ C * (q : ℝ) ^ A * (Y : ℝ) ^ (1 - δ))
    {X : ℕ} (hX : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (b : ℤ) {Y : ℕ} (hY : Y ≤ X) :
    ‖∑ n ∈ Icc 1 Y, f n * tracePhase ((b : ℝ) / q) n‖ ≤
      (C + L * (1 + W)) * (q : ℝ) ^ (A + 1) * (X : ℝ) ^ (1 - min δ (1 / 2)) := by
  have : NeZero q := ⟨by omega⟩
  have hC0 := zero_le_one.trans hC
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans_le hqr
  by_cases hy : 1 ≤ Y
  · have hM : 0 ≤ C * (q : ℝ) ^ A * (Y : ℝ) ^ (1 - δ) := by positivity
    refine (rational_bound b Y f hM hL hf (fun χ => h q χ Y hy)).trans ?_
    let P := (q : ℝ) ^ (A + 1)
    let T := (X : ℝ) ^ (1 - min δ (1/2))
    have hP : (q : ℝ) ≤ P := by
      refine le_trans (Real.rpow_one (q : ℝ)).symm.le ?_
      exact Real.rpow_le_rpow_of_exponent_le hqr (by linarith only [hA])
    have he : (1/2 : ℝ) ≤ 1 - min δ (1/2) := by
      linarith only [min_le_right δ (1/2 : ℝ)]
    have hT : 1 ≤ T := Real.one_le_rpow hx (by linarith only [he])
    have ht : (Y : ℝ) ^ (1 - δ) ≤ T := by
      refine (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY : (Y : ℝ) ≤ X)
        (by linarith only [hδ'])).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left δ (1/2)) _)
    have ht' : Real.sqrt Y ≤ T := by
      refine (Real.sqrt_le_sqrt (by exact_mod_cast hY : (Y : ℝ) ≤ X)).trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx he
    have hPT : (q : ℝ) ≤ P * T := hP.trans (le_mul_of_one_le_right (hq0.le.trans hP) hT)
    have htP : T ≤ P * T :=
      le_mul_of_one_le_left (zero_le_one.trans hT) (hqr.trans hP)
    calc
      _ ≤ C * P * T + L * ((P * T) + W * (P * T)) := by
        apply add_le_add
        · calc
            _ = C * P * (Y : ℝ) ^ (1 - δ) := by
              unfold P
              rw [Real.rpow_add hq0, Real.rpow_one]
              ring
            _ ≤ _ := mul_le_mul_of_nonneg_left ht
              (mul_nonneg hC0 (hq0.le.trans hP))
        · exact mul_le_mul_of_nonneg_left
            (add_le_add hPT ((hw _).trans (mul_le_mul_of_nonneg_left (ht'.trans htP) hW))) hL
      _ = (C + L * (1 + W)) * P * T := by ring
  · have hy0 : Y = 0 := by omega
    rw [hy0, Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)), sum_empty, norm_zero]
    positivity

theorem absorb {X D q A d η t : ℝ} (hX : 1 ≤ X) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hA : 1 ≤ A) (hη : 0 < η) (hs : η * (A + 4) = d)
    (hlarge : D * (1 + 4 * Real.pi) ≤ X ^ η) (hden : q ≤ X ^ η)
    (ht : |t| ≤ 2 * X ^ (η - 1)) :
    D * q ^ (A + 1) * X ^ (1 - d) * (1 + X * (2 * Real.pi * |t|)) ≤ X ^ (1 - η) := by
  have hx := zero_lt_one.trans_le hX
  have ht' : 1 + X * (2 * Real.pi * |t|) ≤ (1 + 4 * Real.pi) * X ^ η := by
    calc
      _ ≤ X ^ η + X * (2 * Real.pi * (2 * X ^ (η - 1))) :=
        (add_le_add) (Real.one_le_rpow hX hη.le) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht (by positivity)) hx.le)
      _ = X ^ η + 4 * Real.pi * (X ^ (η - 1) * X) := by ring
      _ = _ := by
        have h1 : X ^ (η - 1) * X = X ^ η := by
          rw [Real.rpow_sub hx, Real.rpow_one, div_mul_cancel₀ _ hx.ne']
        rw [h1]
        ring
  have hq' : q ^ (A + 1) ≤ X ^ (η * (A + 1)) := by
    rw [Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow hq hden (by linarith)
  calc
    _ ≤ D * X ^ (η * (A + 1)) * X ^ (1 - d) * ((1 + 4 * Real.pi) * X ^ η) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq' hD) (by positivity)) ht' (by positivity) (by positivity)
    _ = D * (1 + 4 * Real.pi) * (X ^ (η * (A + 1)) * X ^ (1 - d) * X ^ η) := by ring
    _ ≤ X ^ η * (X ^ (η * (A + 1)) * X ^ (1 - d) * X ^ η) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = X ^ (1 - η) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      linarith only [hs]

theorem from_twists (f : ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ L * ArithmeticFunction.vonMangoldt n)
    (h : ∃ C A δ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 1 ≤ X →
        ‖∑ n ∈ Icc 1 X, f n * χ (n : ZMod q)‖ ≤ C * (q : ℝ) ^ A * (X : ℝ) ^ (1 - δ)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (q : ℕ) (b : ℤ) (a : ℝ), 1 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ η →
        |a - (b : ℝ) / q| ≤ 2 * (X : ℝ) ^ (η - 1) →
        ‖∑ n ∈ Icc 1 X, f n * tracePhase a n‖ ≤ (X : ℝ) ^ (1 - η) := by
  obtain ⟨C, A, δ, hC, hA, hδ, hδ', hχ⟩ := h
  obtain ⟨W₀, hW₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let W := max W₀ 0
  have hW : 0 ≤ W := le_max_right _ _
  have hw : ∀ x : ℝ, Chebyshev.psi x - Chebyshev.theta x ≤ W * Real.sqrt x :=
    fun x => (hW₀ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  let D := C + L * (1 + W)
  have hD : 0 ≤ D := add_nonneg (zero_le_one.trans hC) (by positivity)
  let d := min δ (1 / 2)
  let η := d / (A + 4)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hden : 0 < A + 4 := by linarith
  have hη : 0 < η := div_pos hd hden
  have hη' : η < 1 / 4 := by
    apply (div_lt_iff₀ hden).mpr
    have hh : d ≤ 1 / 2 := min_le_right _ _
    linarith only [hA, hh]
  have hs : η * (A + 4) = d := div_mul_cancel₀ _ hden.ne'
  refine ⟨η, hη, hη', ?_⟩
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually
    (eventually_ge_atTop (D * (1 + 4 * Real.pi)))] with X hX hlarge
  intro q b a hq hqa hab
  have hh : ∀ Y : ℕ, Y ≤ X → ‖∑ n ∈ Icc 1 Y, f n * tracePhase ((b : ℝ) / q) n‖ ≤
      D * (q : ℝ) ^ (A + 1) * (X : ℝ) ^ (1 - d) :=
    fun _ hY => rational_saving f hC hA hδ' hL hW hw hf hχ hX hq b hY
  refine (shift_bound f X a ((b : ℝ) / q) hh).trans ?_
  exact absorb (by exact_mod_cast hX) hD (Nat.cast_nonneg _) hA hη hs hlarge hqa hab

end RationalArcs
theorem trace_major_arc (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    (h : ∃ C A δ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 1 ≤ X →
        ‖∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * χ (n : ZMod q)‖ ≤
          C * (q : ℝ) ^ A * (X : ℝ) ^ (1 - δ)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (q : ℕ) (b : ℤ) (a : ℝ), 1 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ η →
        |a - (b : ℝ) / q| ≤ 2 * (X : ℝ) ^ (η - 1) →
        ‖∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n‖ ≤ (X : ℝ) ^ (1 - η) :=
  RationalArcs.from_twists (qPrimeCoeff (ξ₃ K)) traceCharacterBound_pos.le
    (qPrimeCoeff_vonMangoldt K (ξ₃ K) (norm_ξ₃_le K)) h

end CubicTrace
end

end

/- PrimeTrace.Closure -/
section

open Finset NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace CubicTrace

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem trace_close (B σ : ℝ) (hB : 0 < B) (hσ : 0 < σ) (N : ℕ)
    (h : ∀ X : ℕ, N ≤ X → ∀ a : ℝ,
      ‖∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n‖ ≤
        B * (X : ℝ) ^ (1 - σ)) : (by
  classical
  exact
    let D : ℕ → ℝ := fun p =>
      if p.Prime ∧ 3 < p ∧ p % 3 = 1 then
        if ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 then
          -(2 / 3 : ℝ) * Real.log (p : ℝ)
        else (1 / 3 : ℝ) * Real.log (p : ℝ)
      else 0
    let T : ℕ → ℝ → ℂ := fun X a =>
      ∑ p ∈ Finset.range (X + 1),
        (D p : ℂ) * Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, ‖T X a‖ ≤ C * Real.rpow (X : ℝ) (1 - η)) := by
  classical
  let η : ℝ := min σ (1 / 2)
  have hη : 0 < η := lt_min hσ (by norm_num)
  have he : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C, hC, herr⟩ := trace_sum_error_sqrt K
  refine ⟨C + B, η, by linarith, hη, by linarith, max 4 N, le_max_left _ _, ?_⟩
  intro X hX a
  change ‖∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n‖ ≤
    (C + B) * (X : ℝ) ^ (1 - η)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let T : ℂ := ∑ n ∈ range (X + 1), (traceWeight n : ℂ) * tracePhase a n
  let U : ℂ := ∑ n ∈ Icc 1 X, qPrimeCoeff (ξ₃ K) n * tracePhase a n
  have hug : ‖(1 / 3 : ℂ) * U‖ ≤ ‖U‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  calc
    ‖T‖ = ‖T + (1 / 3 : ℂ) * U - (1 / 3 : ℂ) * U‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖T + (1 / 3 : ℂ) * U‖ + ‖(1 / 3 : ℂ) * U‖ := norm_sub_le _ _
    _ ≤ C * Real.sqrt X + B * (X : ℝ) ^ (1 - σ) :=
      (add_le_add) (herr X a) (hug.trans (h X (by omega) a))
    _ ≤ _ := by
      rw [add_mul, Real.sqrt_eq_rpow]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
        (mul_le_mul_of_nonneg_left ?_ hB.le)
      · exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [he])
      · exact Real.rpow_le_rpow_of_exponent_le hx
          (sub_le_sub_left (min_le_left σ (1 / 2)) _)

end CubicTrace
end

end

/- TypeII.Arcs -/
section

open Finset Filter

namespace CubicArcs

/-- The denominator controls both the rational error and the side of the arc split. -/
theorem approximation (x δ a : ℝ) (hx : 1 ≤ x) (hδ : δ < 1) :
    ∃ (b : ℤ) (q : ℕ), 1 ≤ q ∧ b.natAbs.Coprime q ∧ (q : ℝ) ≤ x ^ (1 - δ) ∧
      |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 ∧ |a - (b : ℝ) / q| ≤ x ^ (δ - 1) := by
  let Y := x ^ (1 - δ)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 1 ≤ Y := Real.one_le_rpow hx (sub_nonneg.mpr hδ.le)
  have hy0 : 0 < Y := zero_lt_one.trans_le hy
  have hQ : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le a (n := ⌊Y⌋₊) hQ
  have hq : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hq0 : (0 : ℝ) < r.den := zero_lt_one.trans_le hq
  have hqY : (r.den : ℝ) ≤ Y := (Nat.cast_le.mpr hd).trans (Nat.floor_le hy0.le)
  have he : |a - (r.num : ℝ) / r.den| ≤ 1 / (Y * (r.den : ℝ)) := by
    rw [← Rat.cast_def]
    exact hr.trans (one_div_le_one_div_of_le (mul_pos hy0 hq0)
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one Y).le hq0.le))
  refine ⟨r.num, r.den, r.pos, r.reduced, hqY, he.trans ?_, he.trans ?_⟩
  · rw [sq]
    exact one_div_le_one_div_of_le (mul_pos hq0 hq0)
      (mul_le_mul_of_nonneg_right hqY hq0.le)
  · rw [show δ - 1 = -(1 - δ) by ring, Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le hy0 (le_mul_of_one_le_right hy0.le hq)

/-- Combine a small denominator estimate and a complementary bilinear estimate.
The positive exponent and the threshold are fixed before the phase is chosen. -/
theorem combine (coeff : ℕ → ℂ)
    (major : ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) (b : ℤ) (a : ℝ),
        1 ≤ q → (q : ℝ) ≤ (X : ℝ) ^ η →
        |a - (b : ℝ) / q| ≤ 2 * (X : ℝ) ^ (η - 1) →
        ‖∑ n ∈ Icc 1 X, coeff n *
          Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          (X : ℝ) ^ (1 - η))
    (minor : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∀ (a : ℝ) (b : ℤ) (q : ℕ),
        1 ≤ q → Nat.Coprime b.natAbs q → |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        (X : ℝ) ^ δ ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
        ‖∑ n ∈ Icc 1 X, coeff n *
          Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          (X : ℝ) ^ (1 - ρ)) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a : ℝ,
      ‖∑ n ∈ Icc 1 X, coeff n *
        Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        1 * (X : ℝ) ^ (1 - σ) := by
  obtain ⟨η, hη, hη', hmajor⟩ := major
  obtain ⟨ρ, hρ, hminor⟩ := minor η hη hη'
  refine ⟨min η ρ, lt_min hη hρ, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop 1, hmajor, hminor] with X hX hM hm
  intro a
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨b, q, hq, hc, hqY, he, he'⟩ :=
    approximation X η a hx (by linarith only [hη'])
  rw [one_mul]
  rcases le_total (q : ℝ) ((X : ℝ) ^ η) with hl | hl
  · have hnear := he'.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2))
    exact (hM q b a hq hl hnear).trans
      (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left η ρ) 1))
  · exact (hm a b q hq hc he hl hqY).trans
      (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right η ρ) 1))

end CubicArcs

end
