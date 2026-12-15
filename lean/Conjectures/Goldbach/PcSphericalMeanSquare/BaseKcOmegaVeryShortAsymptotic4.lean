import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic3
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleNGeneral2sEnergyGrh2

namespace SphMS
/-!
# GRH Short-Interval Minor-Arc L² Bound (Selberg Mean-Square and Minor-Arc Integration)

Combines `SingleN2sSelberg.selberg_primitive_mean_square`, `discrete_gallagher`, `dirichlet_approx`,
and the dyadic tent and character machinery in `MinorArcsChar` to prove:
- `selberg_imprimitive_discrete_L2`
- `selberg_tent_char_L2`
- `tent_major_arc_error_L2`
- `minor_arc_short_interval_L2`
-/

namespace KcOmegaVeryShortAsymptotic.MinorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open scoped BigOperators Classical

noncomputable section

/-- Finite sum linearity of `intervalIntegral` for real-valued functions. -/
lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have haux : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert j u hju ihu =>
      intro hfu
      have h2 : (fun x => ∑ k ∈ insert j u, f k x) = fun x => f j x + ∑ k ∈ u, f k x := by
        ext x; exact Finset.sum_insert hju
      rw [h2]
      exact (hfu j (Finset.mem_insert_self j u)).add
        (ihu fun k hk => hfu k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hnot ih =>
    have h1 : ∀ x : ℝ, ∑ j ∈ insert i s, f j x = f i x + ∑ j ∈ s, f j x :=
      fun x => Finset.sum_insert hnot
    simp_rw [h1]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
          (haux s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        Finset.sum_insert hnot, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Integer-window conversion: for integer `k` and `L ≥ 1`, if `x ∈ [k, k + 1)` then
`x < n ∧ n ≤ x + L ↔ k < n ∧ n ≤ k + L`. -/
lemma int_window_iff (k : ℤ) (L n : ℕ) {x : ℝ} (hx0 : (k : ℝ) ≤ x) (hx1 : x < (k : ℝ) + 1) :
    (x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ)) ↔ (k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (k : ℝ) < (n : ℝ) := lt_of_le_of_lt hx0 h1
      exact_mod_cast this
    · have : (n : ℝ) < ((k + (L : ℤ) : ℤ) : ℝ) + 1 := by push_cast; linarith
      have hlt : (n : ℤ) < k + (L : ℤ) + 1 := by exact_mod_cast this
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · have hge : k + 1 ≤ (n : ℤ) := by omega
      have hgeR : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    · have hleR : (n : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast h2
      linarith

set_option maxHeartbeats 800000 in
/-- Discrete Selberg mean square on `[Y / 4, 2 * Y)` for ANY (possibly imprimitive) Dirichlet
character `χ (mod q)` using `SingleN2sSelberg.selberg_primitive_mean_square`. -/
lemma selberg_imprimitive_discrete_L2 (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Y L : ℕ), 1000 ≤ Y → q ≤ Y → 1 ≤ L → L ≤ Y / 100 →
      ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
        C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6 := by
  obtain ⟨C0, hC0, hSelb⟩ := SingleN2sSelberg.selberg_primitive_mean_square hGRH
  refine ⟨2 * C0 + 1000, by positivity, ?_⟩
  intro q _ χ Y L hY hqY hL1 hLY
  let d := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  let χs : DirichletCharacter ℂ d := χ.primitiveCharacter
  have hχs_prim : χs.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hd_le_Y : (d : ℝ) ≤ (Y : ℝ) := by exact_mod_cast le_trans (Nat.le_of_dvd hq_pos hd_dvd) hqY
  have hPrim := hSelb d χs hχs_prim (Y : ℝ) (L : ℝ)
    (by exact_mod_cast hY) hd_le_Y (by exact_mod_cast hL1)
    (by
      have h100 : 100 * L ≤ Y := by omega
      have h100R : (100 : ℝ) * (L : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h100
      linarith)
  have hd1_iff : d = 1 ↔ χ = 1 := by
    constructor
    · intro hd1
      have hχs1 : χs = 1 := by
        ext x
        have : Subsingleton (ZMod d) := by rw [hd1]; infer_instance
        have hx1 : x = 1 := Subsingleton.elim x 1
        rw [hx1]
        simp
      have hcl := DirichletCharacter.changeLevel_primitiveCharacter χ
      rw [← hcl]
      change DirichletCharacter.changeLevel hd_dvd χs = 1
      rw [hχs1, map_one]
    · intro h1
      subst h1
      exact DirichletCharacter.conductor_one
  let Fint : ℝ → ℝ := fun x =>
    ‖(∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
          χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) -
      (if d = 1 then (L : ℂ) else 0)‖ ^ 2
  have hstep : ∀ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
      ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
        2 * (∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
        2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2 := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    let W := (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ))
    have hW_card : W.card = L := by
      have hWeq : W = Finset.Ioc k.toNat (k.toNat + L) := by
        ext n; simp only [W, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hWeq, Nat.card_Ioc]; omega
    have hsum_const : ∑ _n ∈ W, (if χ = 1 then (1 : ℂ) else 0) = if d = 1 then (L : ℂ) else 0 := by
      rw [Finset.sum_const, hW_card, nsmul_eq_mul]
      by_cases hχ1 : χ = 1
      · rw [ite_eq_left_iff.mpr fun hc => (hc hχ1).elim,
            ite_eq_left_iff.mpr fun hc => (hc (hd1_iff.mpr hχ1)).elim, mul_one]
      · rw [ite_eq_right_iff.mpr fun h => (hχ1 h).elim,
            ite_eq_right_iff.mpr fun h => (hχ1 (hd1_iff.mp h)).elim, mul_zero]
    have hdiff_pt : ‖(∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))) -
        ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0))‖ ≤
        12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2 := by
      rw [Finset.sum_sub_distrib, hsum_const]
      have hsub_eq : (∑ n ∈ W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0) -
          ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)) =
          ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        have h1 : (∑ n ∈ W, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
              (∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
            ∑ n ∈ W, (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [sub_sub_sub_cancel_right, h1]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        have hcop : Nat.Coprime n q := by
          by_contra hnc; exact hnot (Finset.mem_filter.mpr ⟨hn, hnc⟩)
        have hsame : χs (n : ZMod d) = χ (n : ZMod q) := by
          have hcl := DirichletCharacter.changeLevel_primitiveCharacter χ
          have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
          rcases hu with ⟨u, hu_eq⟩
          rw [← hcl, ← hu_eq]
          change χs (n : ZMod d) = DirichletCharacter.changeLevel hd_dvd χs (u : ZMod q)
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χs hd_dvd u, hu_eq, ZMod.cast_natCast hd_dvd]
        rw [hsame, sub_self, zero_mul]
      rw [hsub_eq]
      have h2 := norm_sum_vonMangoldt_noncoprime_le (q := q) (N := 4 * Y) (by omega) (by omega)
        W (Finset.filter_subset _ _) (fun n => (χ (n : ZMod q) - χs (n : ZMod d)) / 2) (fun n => by
          rw [norm_div, Complex.norm_ofNat]
          have h1' : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have h2' : ‖χs (n : ZMod d)‖ ≤ 1 := χs.norm_le_one _
          have htri := norm_sub_le (χ (n : ZMod q)) (χs (n : ZMod d))
          linarith)
      push_cast at h2
      have hpull2 : ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            (χ (n : ZMod q) - χs (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) =
          (2 : ℂ) * ∑ n ∈ W.filter (fun n => ¬ Nat.Coprime n q),
            ((χ (n : ZMod q) - χs (n : ZMod d)) / 2) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hpull2, norm_mul, Complex.norm_ofNat]
      linarith
    have hconst_int : ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
        ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
      have hfloor : ⌊4 * (Y : ℝ)⌋₊ = 4 * Y := by
        rw [show 4 * (Y : ℝ) = ((4 * Y : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hcongr : ∀ x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1),
          Fint x =
          ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
        intro x hx
        dsimp [Fint]
        rw [hfloor]
        congr 3
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n; simp only [W, Finset.mem_filter]
        exact and_congr_right fun _ => int_window_iff k L n hx.1 hx.2
      have h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
          Fint x =
          ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if d = 1 then (L : ℂ) else 0)‖ ^ 2 := by
        have hlt_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))), x ≠ (k : ℝ) + 1 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          have hnull : volume ({(k : ℝ) + 1} : Set ℝ) = 0 := volume_singleton
          filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx _
          exact hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hlt_ae] with x hx hne
        exact hcongr x ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_congr_ae h_ae,
          ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const]
      simp
    rw [hconst_int]
    have htri : ‖∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))‖ ≤
        ‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0)‖ +
        12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2 := by
      have h1 := norm_le_norm_add_norm_sub'
        (∑ n ∈ W, (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0)))
        ((∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if d = 1 then (L : ℂ) else 0))
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖(∑ n ∈ W, χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (if d = 1 then (L : ℂ) else 0)‖ - 12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2)]
  have hsum_step : ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
      ‖∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤
      2 * (∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
      ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
        (2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) := by
    calc _ ≤ ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
            (2 * (∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x) +
              2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) :=
          Finset.sum_le_sum hstep
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hFint_ii : ∀ u v : ℝ, IntervalIntegrable Fint volume u v := by
    intro u v
    have hmeas : Measurable Fint := by
      dsimp [Fint]
      refine ((Measurable.sub ?_ measurable_const).norm.pow_const 2)
      refine Finset.measurable_sum _ fun n _ => ?_
      have hs : MeasurableSet {x : ℝ | x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ)} :=
        (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))
      exact Measurable.ite hs measurable_const measurable_const
    have hbd : ∃ B : ℝ, ∀ x : ℝ, ‖Fint x‖ ≤ B := by
      let B0 : ℝ := ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n + (L : ℝ)
      refine ⟨B0 ^ 2, fun x => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have h1 : ‖(∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
            χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖ ≤
          ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊,
              ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + (L : ℝ) then
                χs (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊4 * (Y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt n := by
              refine Finset.sum_le_sum fun n _ => ?_
              split_ifs
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χs.norm_le_one _)
              · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
      have h2 : ‖(if d = 1 then (L : ℂ) else 0)‖ ≤ (L : ℝ) := by
        split_ifs <;> simp
      exact (norm_sub_le _ _).trans (by dsimp [B0]; linarith)
    obtain ⟨B, hB⟩ := hbd
    have hIO : ∀ s t : ℝ, s ≤ t → IntegrableOn Fint (Set.Ioc s t) volume := fun s t _ =>
      Integrable.mono' (g := fun _ => max B 0) (integrableOn_const (by simp)) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (hB x).trans (le_max_left _ _))
    rw [intervalIntegrable_iff]
    rcases le_total u v with huv | hvu
    · rw [Set.uIoc_of_le huv]; exact hIO u v huv
    · rw [Set.uIoc_of_ge hvu]; exact hIO v u hvu
  have htele : ∑ k ∈ Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ),
        ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
      ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x := by
    have haux : ∀ (a n : ℕ),
        ∑ k ∈ Finset.Ico (a : ℤ) ((a + n : ℕ) : ℤ), ∫ x in (k : ℝ)..((k : ℝ) + 1), Fint x =
          ∫ x in (a : ℝ)..((a + n : ℕ) : ℝ), Fint x := by
      intro a n
      induction n with
      | zero => simp
      | succ m ih =>
        have hset : Finset.Ico (a : ℤ) ((a + (m + 1) : ℕ) : ℤ) =
            insert ((a + m : ℕ) : ℤ) (Finset.Ico (a : ℤ) ((a + m : ℕ) : ℤ)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico, not_and]; omega), ih]
        rw [add_comm]
        have hcast : (((a + m : ℕ) : ℤ) : ℝ) + 1 = ((a + (m + 1) : ℕ) : ℝ) := by push_cast; ring
        have hcast0 : (((a + m : ℕ) : ℤ) : ℝ) = ((a + m : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hcast0]
        exact intervalIntegral.integral_add_adjacent_intervals (hFint_ii _ _) (hFint_ii _ _)
    have hIcc_eq : Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ) =
        Finset.Ico ((Y / 4 : ℕ) : ℤ) ((Y / 4 + (2 * Y - Y / 4) : ℕ) : ℤ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc_eq, haux (Y / 4) (2 * Y - Y / 4)]
    have hsum_nat : Y / 4 + (2 * Y - Y / 4) = 2 * Y := by omega
    rw [hsum_nat]
  have hint_le : ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x ≤
      ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x := by
    have hle1 : (Y : ℝ) / 8 ≤ ((Y / 4 : ℕ) : ℝ) := by
      have hnat : Y ≤ 8 * (Y / 4) := by omega
      have hR : (Y : ℝ) ≤ 8 * ((Y / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hcast2Y : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
    rw [hcast2Y]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hFint_ii ((Y : ℝ) / 8) ((Y / 4 : ℕ) : ℝ))
      (hFint_ii ((Y / 4 : ℕ) : ℝ) (2 * (Y : ℝ)))).symm
    rw [hsplit]
    have hnn : 0 ≤ ∫ x in ((Y : ℝ) / 8)..((Y / 4 : ℕ) : ℝ), Fint x :=
      intervalIntegral.integral_nonneg hle1 (fun x _ => sq_nonneg _)
    linarith
  have hcard_le : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) ≤ 2 * (Y : ℝ) := by
    have hcard : (Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card ≤ 2 * Y := by
      rw [Int.card_Icc]; omega
    exact_mod_cast hcard
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (Y : ℝ) + 2) := by
    have h4Y : (4000 : ℝ) ≤ 4 * (Y : ℝ) + 2 := by
      have : (1000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have he : Real.exp 1 ≤ 4 * (Y : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogY_le : Real.log (Y : ℝ) ≤ Real.log (4 * (Y : ℝ) + 2) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by
      have : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y; linarith)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hlogq_le : Real.log ((q : ℝ) + 2) ≤ Real.log (4 * (Y : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by
      have : (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
      linarith)
  have hlogq_nn : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    exact this)
  have hpow26 : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h1 : (Real.log (Y : ℝ)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogY_nn hlogY_le 2
    have h2 : (Real.log (4 * (Y : ℝ) + 2)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 := by nlinarith
      have h4 : (1 : ℝ) ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by nlinarith
      have hpow6 : (Real.log (4 * (Y : ℝ) + 2)) ^ 6 =
          (Real.log (4 * (Y : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
      rw [hpow6]; nlinarith
    exact h1.trans h2
  have hpowq6 : (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 ≤
      (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h1 : (Real.log ((q : ℝ) + 2)) ^ 2 ≤ (Real.log (4 * (Y : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogq_nn hlogq_le 2
    have hrew : (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 =
        (Real.log ((q : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
    rw [hrew]
    have h4 : (Real.log (4 * (Y : ℝ) + 2)) ^ 6 =
        (Real.log (4 * (Y : ℝ) + 2)) ^ 2 * (Real.log (4 * (Y : ℝ) + 2)) ^ 4 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hY_nn : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hterm1 : 2 * ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x ≤
      2 * C0 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have hP : ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x ≤ C0 * (L : ℝ) * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 := hPrim
    have hmul : C0 * (L : ℝ) * (Y : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤
        C0 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 :=
      mul_le_mul_of_nonneg_left hpow26 (by positivity)
    linarith
  have hterm2 : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
        (2 * (12 * Real.log (q + 2 : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 2) ^ 2) ≤
      1000 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
    have h2 : 2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 =
        288 * (Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 := by ring
    have h3 : 2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2 ≤
        288 * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by rw [h2]; nlinarith
    have h4 : ((Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)).card : ℝ) *
          (2 * (12 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (Y : ℝ) + 2)) ^ 2) ^ 2) ≤
        (2 * (Y : ℝ)) * (288 * (Real.log (4 * (Y : ℝ) + 2)) ^ 6) :=
      mul_le_mul hcard_le h3 (by positivity) (by positivity)
    have h5 : 576 * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 ≤
        1000 * (L : ℝ) * (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by
      have hnn : 0 ≤ (Y : ℝ) * (Real.log (4 * (Y : ℝ) + 2)) ^ 6 := by positivity
      nlinarith
    linarith
  rw [htele] at hsum_step
  have hmid : 2 * ∫ x in ((Y / 4 : ℕ) : ℝ)..((2 * Y : ℕ) : ℝ), Fint x ≤
      2 * ∫ x in ((Y : ℝ) / 8)..(2 * (Y : ℝ)), Fint x := by linarith
  linarith

/-- Discrete summation by parts on `1..L`:
`∑_{j=1}^L w(j) (A(j) - A(j-1)) = w(L) A(L) + ∑_{h=1}^{L-1} (w(h) - w(h+1)) A(h)` when `A 0 = 0`. -/
lemma discrete_summation_by_parts (w A : ℕ → ℂ) (hA0 : A 0 = 0) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ j ∈ Finset.Icc 1 L, w j * (A j - A (j - 1)) =
        w L * A L + ∑ h ∈ Finset.Icc 1 (L - 1), (w h - w (h + 1)) * A h := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => simp [hA0]
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
    have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
    ring

set_option maxHeartbeats 800000 in
/-- Tent-weighted Dirichlet character L² bound over `[-1/(2L), 1/(2L)]` via `discrete_gallagher`,
Abel summation on `tent M`, and `selberg_imprimitive_discrete_L2`. -/
theorem selberg_tent_char_L2 (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M L : ℕ), 500 ≤ M → q ≤ 2 * M → 1 ≤ L → L ≤ M / 50 →
      ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))),
        ‖∑ n ∈ Finset.Icc 1 (4 * M),
          (tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            (if χ = 1 then (1 : ℂ) else 0)) * ee (η * (n : ℝ))‖ ^ 2 ≤
        C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ) := by
  obtain ⟨C_S, hCS, hSelb⟩ := selberg_imprimitive_discrete_L2 hGRH
  refine ⟨25 * C_S, by positivity, ?_⟩
  intro q _ χ M L hM hqM hL1 hLM
  let Y : ℕ := 2 * M
  have hY : 1000 ≤ Y := by dsimp [Y]; omega
  have hqY : q ≤ Y := by dsimp [Y]; omega
  have hLY : L ≤ Y / 100 := by dsimp [Y]; omega
  let a : ℕ → ℂ := fun n =>
    χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) - (if χ = 1 then (1 : ℂ) else 0)
  have hGall := discrete_gallagher (4 * M) L hL1 (fun n => (tent M n : ℂ) * a n)
  -- Restrict outer sum to k ∈ Icc (Y/4) (2*Y - 1)
  let Kset : Finset ℤ := Finset.Icc ((Y / 4 : ℕ) : ℤ) ((2 * Y - 1 : ℕ) : ℤ)
  have hKsub : Kset ⊆ Finset.Icc (-(L : ℤ)) ((4 * M : ℕ) : ℤ) := by
    intro k hk; simp only [Kset, Y, Finset.mem_Icc] at hk ⊢; omega
  have hsum_restrict :
      ∑ k ∈ Finset.Icc (-(L : ℤ)) ((4 * M : ℕ) : ℤ),
          ‖∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
            (tent M n : ℂ) * a n‖ ^ 2 =
      ∑ k ∈ Kset,
          ‖∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
            (tent M n : ℂ) * a n‖ ^ 2 := by
    symm
    refine Finset.sum_subset hKsub fun k _ hnot => ?_
    have hzero : ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
        (tent M n : ℂ) * a n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnt := Finset.mem_filter.mp hn
      have hlt_or_gt : k < ((Y / 4 : ℕ) : ℤ) ∨ ((2 * Y - 1 : ℕ) : ℤ) < k := by
        simp only [Kset, Finset.mem_Icc] at hnot; omega
      rcases hlt_or_gt with hlt | hgt
      · have hle : n ≤ M := by dsimp [Y] at hlt; omega
        rw [tent_eq_zero_of_le M n hle]; simp
      · have hge : 4 * M ≤ n := by dsimp [Y] at hgt; omega
        rw [tent_eq_zero_of_ge M n hge]; simp
    rw [hzero, norm_zero, zero_pow (by norm_num)]
  -- For each k ∈ Kset, apply summation by parts
  let A : ℤ → ℕ → ℂ := fun k h =>
    ∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (h : ℤ)), a n
  have hpt : ∀ k ∈ Kset,
      ‖∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (tent M n : ℂ) * a n‖ ^ 2 ≤
        2 * ‖A k L‖ ^ 2 + 2 * ((L : ℝ) / (M : ℝ) ^ 2) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2 := by
    intro k hk
    have hkI : ((Y / 4 : ℕ) : ℤ) ≤ k ∧ k ≤ ((2 * Y - 1 : ℕ) : ℤ) := Finset.mem_Icc.mp hk
    have hk0 : 0 ≤ k := by omega
    have hA0 : A k 0 = 0 := by
      dsimp [A]
      have hempty : (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + ((0 : ℕ) : ℤ)) = ∅ := by
        ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
      simpa using congrArg (fun s : Finset ℕ => ∑ n ∈ s, a n) hempty
    have hAdiff : ∀ j : ℕ, 1 ≤ j → j ≤ L → A k j - A k (j - 1) = a (k.toNat + j) := by
      intro j hj1 hjL
      dsimp [A]
      have hset : (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (j : ℤ)) =
          insert (k.toNat + j)
            ((Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + ((j - 1 : ℕ) : ℤ))) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; dsimp [Y] at hkI ⊢; omega
      have hnot : k.toNat + j ∉
          (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + ((j - 1 : ℕ) : ℤ)) := by
        simp only [Finset.mem_filter, not_and]; omega
      rw [hset, Finset.sum_insert hnot]; ring
    have hsum_eq : ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (tent M n : ℂ) * a n =
        ∑ j ∈ Finset.Icc 1 L, (tent M (k.toNat + j) : ℂ) * (A k j - A k (j - 1)) := by
      have h1 : ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
            (tent M n : ℂ) * a n =
          ∑ n ∈ (Finset.Icc 1 (4 * Y)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
            (tent M n : ℂ) * a n := by
        refine Finset.sum_subset ?_ fun n hn hnot => ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, Y] at hn ⊢; omega
        · simp only [Finset.mem_filter, Finset.mem_Icc] at hn hnot
          have hge : 4 * M ≤ n := by omega
          rw [tent_eq_zero_of_ge M n hge]; simp
      rw [h1]
      symm
      refine Finset.sum_bij (fun j _ => k.toNat + j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj
        simp only [Finset.mem_filter, Finset.mem_Icc, Y] at hkI ⊢; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨n - k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [hAdiff j hj.1 hj.2]
    rw [hsum_eq, discrete_summation_by_parts (fun j => (tent M (k.toNat + j) : ℂ)) (A k) hA0 L hL1]
    have hnorm1 : ‖(tent M (k.toNat + L) : ℂ) * A k L‖ ≤ ‖A k L‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tent_le_one _ _)
    have hnorm2 : ‖∑ h ∈ Finset.Icc 1 (L - 1),
          ((tent M (k.toNat + h) : ℂ) - (tent M (k.toNat + (h + 1)) : ℂ)) * A k h‖ ≤
        (1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖ := by
      calc _ ≤ ∑ h ∈ Finset.Icc 1 (L - 1),
            ‖((tent M (k.toNat + h) : ℂ) - (tent M (k.toNat + (h + 1)) : ℂ)) * A k h‖ := norm_sum_le _ _
        _ ≤ ∑ h ∈ Finset.Icc 1 (L - 1), (1 / (M : ℝ)) * ‖A k h‖ := by
            refine Finset.sum_le_sum fun h _ => ?_
            rw [norm_mul, show (tent M (k.toNat + h) : ℂ) - (tent M (k.toNat + (h + 1)) : ℂ) =
              ((tent M (k.toNat + h) - tent M (k.toNat + h + 1) : ℝ) : ℂ) by push_cast; ring_nf]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (tent_lipschitz (by omega) (k.toNat + h)) (norm_nonneg _)
        _ = (1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖ := (Finset.mul_sum _ _ _).symm
    have htri : ‖(tent M (k.toNat + L) : ℂ) * A k L +
          ∑ h ∈ Finset.Icc 1 (L - 1),
            ((tent M (k.toNat + h) : ℂ) - (tent M (k.toNat + (h + 1)) : ℂ)) * A k h‖ ≤
        ‖A k L‖ + (1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖ :=
      (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
    have hsq : ‖(tent M (k.toNat + L) : ℂ) * A k L +
          ∑ h ∈ Finset.Icc 1 (L - 1),
            ((tent M (k.toNat + h) : ℂ) - (tent M (k.toNat + (h + 1)) : ℂ)) * A k h‖ ^ 2 ≤
        2 * ‖A k L‖ ^ 2 + 2 * ((1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖A k L‖ - (1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖)]
    have hcs : (∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖) ^ 2 ≤
        (L : ℝ) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (L - 1)) (f := fun h => ‖A k h‖)
      have hcard : ((Finset.Icc 1 (L - 1)).card : ℝ) ≤ (L : ℝ) := by
        have : (Finset.Icc 1 (L - 1)).card ≤ L := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have hsub : ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖ ^ 2 ≤ ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          (fun _ _ _ => sq_nonneg _)
      calc (∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖) ^ 2
          ≤ ((Finset.Icc 1 (L - 1)).card : ℝ) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖ ^ 2 := h1
        _ ≤ (L : ℝ) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2 :=
            mul_le_mul hcard hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg L)
    have hmul_cs : ((1 / (M : ℝ)) * ∑ h ∈ Finset.Icc 1 (L - 1), ‖A k h‖) ^ 2 ≤
        ((L : ℝ) / (M : ℝ) ^ 2) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2 := by
      rw [mul_pow, one_div, inv_pow, div_eq_inv_mul, mul_assoc]
      rw [show ((M : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2) =
        ((M : ℝ) ^ 2)⁻¹ * ((L : ℝ) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2) from rfl]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  have hsumK : ∑ k ∈ Kset,
        ‖∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (L : ℤ)),
          (tent M n : ℂ) * a n‖ ^ 2 ≤
      8 * C_S * (L : ℝ) * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 := by
    calc _ ≤ ∑ k ∈ Kset, (2 * ‖A k L‖ ^ 2 +
            2 * ((L : ℝ) / (M : ℝ) ^ 2) * ∑ h ∈ Finset.Icc 1 L, ‖A k h‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ k ∈ Kset, ‖A k L‖ ^ 2) +
          2 * ((L : ℝ) / (M : ℝ) ^ 2) * ∑ h ∈ Finset.Icc 1 L, ∑ k ∈ Kset, ‖A k h‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) +
          2 * ((L : ℝ) / (M : ℝ) ^ 2) *
            ∑ h ∈ Finset.Icc 1 L, (C_S * (h : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
          have h1 := hSelb q χ Y L hY hqY hL1 hLY
          have h2 : ∑ h ∈ Finset.Icc 1 L, ∑ k ∈ Kset, ‖A k h‖ ^ 2 ≤
              ∑ h ∈ Finset.Icc 1 L, (C_S * (h : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [Finset.mem_Icc] at hh
            exact hSelb q χ Y h hY hqY hh.1 (le_trans hh.2 hLY)
          have hcoeff : 0 ≤ 2 * ((L : ℝ) / (M : ℝ) ^ 2) := by positivity
          linarith [mul_le_mul_of_nonneg_left h2 hcoeff]
      _ ≤ 8 * C_S * (L : ℝ) * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 := by
          have hsum_h : ∑ h ∈ Finset.Icc 1 L, (C_S * (h : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) ≤
              (L : ℝ) ^ 2 * (C_S * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
            calc _ ≤ ∑ _h ∈ Finset.Icc 1 L, (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
                  refine Finset.sum_le_sum fun h hh => ?_
                  have hle : (h : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
                  have hnn : 0 ≤ C_S * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6 := by positivity
                  nlinarith
              _ = ((Finset.Icc 1 L).card : ℝ) * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (L : ℝ) ^ 2 * (C_S * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
                  rw [Nat.card_Icc]; have : L + 1 - 1 = L := by omega
                  rw [this]; ring
          have hL_le_M : (L : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 1 := by
            have hLM' : (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show L ≤ M by omega)
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ (Nat.cast_nonneg L) hLM' 2
          have hY_cast : (Y : ℝ) = 2 * (M : ℝ) := by dsimp [Y]; push_cast; ring
          have h4Y_cast : (4 * (Y : ℝ) + 2) = 8 * (M : ℝ) + 2 := by rw [hY_cast]; ring
          have hterm2 : 2 * ((L : ℝ) / (M : ℝ) ^ 2) *
                ∑ h ∈ Finset.Icc 1 L, (C_S * (h : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) ≤
              2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by
            have h1 := mul_le_mul_of_nonneg_left hsum_h (by positivity : 0 ≤ 2 * ((L : ℝ) / (M : ℝ) ^ 2))
            have hrew : 2 * ((L : ℝ) / (M : ℝ) ^ 2) * ((L : ℝ) ^ 2 * (C_S * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6)) =
                ((L : ℝ) ^ 2 / (M : ℝ) ^ 2) * (2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6)) := by ring
            rw [hrew] at h1
            have hnn : 0 ≤ 2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) := by positivity
            exact h1.trans (mul_le_of_le_one_left hnn hL_le_M)
          have htot : 2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) +
                2 * (C_S * (L : ℝ) * (Y : ℝ) * (Real.log (4 * Y + 2 : ℝ)) ^ 6) =
              8 * C_S * (L : ℝ) * (M : ℝ) * (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by
            rw [h4Y_cast, hY_cast]; ring
          linarith
  -- Combine hGall, hsum_restrict, hsumK
  have hpi2 : (Real.pi / 2) ^ 2 * 8 ≤ 25 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  calc ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))),
        ‖∑ n ∈ Finset.Icc 1 (4 * M),
          (tent M n : ℂ) * a n * ee (η * (n : ℝ))‖ ^ 2
      ≤ (Real.pi / (2 * (L : ℝ))) ^ 2 *
          (8 * C_S * (L : ℝ) * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6) := by
        rw [hsum_restrict] at hGall
        exact hGall.trans (mul_le_mul_of_nonneg_left hsumK (by positivity))
    _ = ((Real.pi / 2) ^ 2 * 8) * (C_S * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ)) := by
        field_simp [hLpos.ne']
    _ ≤ 25 * C_S * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ) := by
        have hnn : 0 ≤ C_S * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ) := by positivity
        have h1 := mul_le_mul_of_nonneg_right hpi2 hnn
        rw [show 25 * C_S * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ) =
          25 * (C_S * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ)) by ring]
        exact h1

set_option maxHeartbeats 1000000 in
/-- Major-arc error L² bound for a single dyadic tent `S_tent M (a/q + η) - (μ(q)/φ(q)) V_tent M η`
over `[-μ, μ]` (`0 < μ ≤ 1/2`), using `ee_div_eq_char_sum`, `sum_norm_sq_tauA`, and `selberg_tent_char_L2`. -/
theorem tent_major_arc_error_L2 (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ (M q : ℕ) (a : ℤ) (μ : ℝ),
      500 ≤ M → 1 ≤ q → q ≤ 2 * M → Nat.Coprime a.natAbs q → 0 < μ → μ ≤ 1 / 2 →
      ∫ η in (-μ)..μ,
        ‖S_tent M ((a : ℝ) / (q : ℝ) + η) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * V_tent M η‖ ^ 2 ≤
        C_E * (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) * (Real.log (8 * M + 2 : ℝ)) ^ 6 := by
  obtain ⟨C_T, hCT, hTent⟩ := selberg_tent_char_L2 hGRH
  refine ⟨8 * C_T + 200, by positivity, ?_⟩
  intro M q a μ hM hq1 hqM hcop hμ0 hμhalf
  have : NeZero q := ⟨by omega⟩
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_posR : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
  have hphi_neC : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  -- Define T_tent χ η
  let T_tent : DirichletCharacter ℂ q → ℝ → ℂ := fun χ η =>
    ∑ n ∈ Finset.Icc 1 (4 * M),
      (tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        (if χ = 1 then (1 : ℂ) else 0)) * ee (η * (n : ℝ))
  let E_nc : ℝ → ℂ := fun η =>
    ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => ¬ Nat.Coprime n q),
      ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ))
  -- Pointwise decomposition of S_tent(a/q + η) - (μ(q)/φ(q)) V_tent(η)
  have hdecomp : ∀ η : ℝ,
      S_tent M ((a : ℝ) / (q : ℝ) + η) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * V_tent M η =
      E_nc η + (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η := by
    intro η
    unfold S_tent V_tent
    -- Split S_tent into coprime and non-coprime parts
    have hsplit : ∑ n ∈ Finset.Icc 1 (4 * M),
          ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)) =
        E_nc η + ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => Nat.Coprime n q),
          ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)) := by
      dsimp [E_nc]
      have hfilt := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (4 * M)) (fun n => ¬ Nat.Coprime n q)
        (fun n => ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)))
      simp only [not_not] at hfilt
      exact hfilt.symm
    rw [hsplit]
    -- Expand coprime sum via ee_div_eq_char_sum
    have hcop_eq : ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => Nat.Coprime n q),
          ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)) =
        (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          tauA a χ * (∑ n ∈ Finset.Icc 1 (4 * M),
            (tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ee (η * (n : ℝ))) := by
      have h1 : ∀ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => Nat.Coprime n q),
          ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)) =
          (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
            tauA a χ * ((tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ee (η * (n : ℝ))) := by
        intro n hn
        have hnc : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
        rw [show ((a : ℝ) / (q : ℝ) + η) * (n : ℝ) = (a : ℝ) * (n : ℝ) / (q : ℝ) + η * (n : ℝ) by ring,
            ee_add, ee_div_eq_char_sum a hnc]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by push_cast; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnot => ?_
      have hnc : ¬ Nat.Coprime n q := fun hc => hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
      have hnu : ¬ IsUnit (n : ZMod q) := by
        intro hu; exact hnc ((ZMod.isUnit_iff_coprime n q).mp hu)
      rw [MulChar.map_nonunit χ hnu]; simp
    rw [hcop_eq]
    -- Absorb -(μ(q)/φ(q)) * V_tent M η into the χ = 1 term
    have hsub_char : (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η =
        (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          tauA a χ * (∑ n ∈ Finset.Icc 1 (4 * M),
            (tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ee (η * (n : ℝ))) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) *
          ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) := by
      have hT : ∀ χ : DirichletCharacter ℂ q,
          T_tent χ η = (∑ n ∈ Finset.Icc 1 (4 * M),
              (tent M n : ℂ) * (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * ee (η * (n : ℝ))) -
            if χ = 1 then ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) else 0 := by
        intro χ
        dsimp [T_tent]
        by_cases h1 : χ = 1
        · subst h1
          simp only [↓reduceIte]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
        · simp only [h1, ↓reduceIte, sub_zero]
      simp_rw [hT, mul_sub]
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      have hsingle : ∑ χ : DirichletCharacter ℂ q,
            tauA a χ * (if χ = 1 then ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) else 0) =
          tauA a (1 : DirichletCharacter ℂ q) *
            ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
        · rw [ite_eq_left_iff.mpr fun hc => (hc rfl).elim]
        · intro χ _ hne; rw [ite_eq_right_iff.mpr fun h => (hne h).elim, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsingle, tauA_one hcop]
      ring
    rw [hsub_char]; ring
  -- Pointwise norm bound on E_nc η
  have hEnc_bd : ∀ η : ℝ, ‖E_nc η‖ ≤ 6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2 := by
    intro η
    dsimp [E_nc]
    have hrew : ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => ¬ Nat.Coprime n q),
          ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 (4 * M)).filter (fun n => ¬ Nat.Coprime n q),
          ((tent M n : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ))) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [hrew]
    have hbd := norm_sum_vonMangoldt_noncoprime_le hq1 (by omega : 2 ≤ 4 * M) (Finset.Icc 1 (4 * M)) Finset.Subset.rfl
      (fun n => (tent M n : ℂ) * ee (((a : ℝ) / (q : ℝ) + η) * (n : ℝ))) (fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _), norm_ee, mul_one]
        exact tent_le_one _ _)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hbd
  -- Pointwise bound on ‖S_tent - (μ/φ) V_tent‖^2
  have hpt_sq : ∀ η : ℝ,
      ‖S_tent M ((a : ℝ) / (q : ℝ) + η) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * V_tent M η‖ ^ 2 ≤
      2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2 +
      2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2 := by
    intro η
    rw [hdecomp η]
    have hcs : ‖(1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2 := by
      rw [norm_mul, mul_pow, one_div, norm_inv, Complex.norm_natCast]
      have h1 : ‖∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ≤
          ∑ χ : DirichletCharacter ℂ q, ‖tauA a χ‖ * ‖T_tent χ η‖ := by
        calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖tauA a χ * T_tent χ η‖ := norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun χ _ => norm_mul _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DirichletCharacter ℂ q))
        (fun χ => ‖tauA a χ‖) (fun χ => ‖T_tent χ η‖)
      rw [sum_norm_sq_tauA a] at h3
      have h4 : ‖∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ^ 2 ≤
          (Nat.totient q : ℝ) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2 := h2.trans h3
      calc ((Nat.totient q : ℝ)⁻¹) ^ 2 * ‖∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ^ 2
          ≤ ((Nat.totient q : ℝ)⁻¹) ^ 2 * ((Nat.totient q : ℝ) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2 := by field_simp [hphi_posR.ne']
    have htri : ‖E_nc η + (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ^ 2 ≤
        2 * ‖E_nc η‖ ^ 2 + 2 * ‖(1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η‖ ^ 2 := by
      let S_ch : ℂ := (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * T_tent χ η
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (E_nc η) S_ch) 2
      nlinarith [sq_nonneg (‖E_nc η‖ - ‖S_ch‖)]
    have hE2 : ‖E_nc η‖ ^ 2 ≤ (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hEnc_bd η) 2
    linarith
  -- Choose L = ⌊1 / (2 * max μ (25 / M))⌋₊
  let μ₀ : ℝ := max μ (25 / (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le hμ0 (le_max_left _ _)
  have hμ₀_half : μ₀ ≤ 1 / 2 := by
    refine max_le hμhalf ?_
    have hM500 : (500 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let L : ℕ := ⌊1 / (2 * μ₀)⌋₊
  have h1_le_inv : (1 : ℝ) ≤ 1 / (2 * μ₀) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hL1 : 1 ≤ L := Nat.le_floor h1_le_inv
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hL_le_real : (L : ℝ) ≤ 1 / (2 * μ₀) := Nat.floor_le (by positivity)
  have hLM : L ≤ M / 50 := by
    have h25 : 25 / (M : ℝ) ≤ μ₀ := le_max_right _ _
    have hinv : 1 / (2 * μ₀) ≤ (M : ℝ) / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 50)]
      have h1 : (25 : ℝ) ≤ μ₀ * (M : ℝ) := (div_le_iff₀ hMpos).mp h25
      linarith
    have h50L : (50 * L : ℝ) ≤ (M : ℝ) := by
      have : (L : ℝ) ≤ (M : ℝ) / 50 := hL_le_real.trans hinv
      linarith
    have h50nat : 50 * L ≤ M := by exact_mod_cast h50L
    omega
  have hμ_le_inv2L : μ ≤ 1 / (2 * (L : ℝ)) := by
    have h1 : μ ≤ μ₀ := le_max_left _ _
    have h2 : 2 * μ₀ * (L : ℝ) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * μ₀)).mp hL_le_real
      linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hinvL_le : 1 / (L : ℝ) ≤ 4 * μ₀ := by
    have hlt : 1 / (2 * μ₀) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2L : 1 / (2 * μ₀) ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    rw [div_le_iff₀ hLpos]
    have h3 : (1 : ℝ) ≤ 4 * μ₀ * (L : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * μ₀)).mp h2L
      linarith
    linarith
  -- Continuous integrability for intervalIntegral
  have hc_lhs : Continuous (fun η : ℝ =>
      ‖S_tent M ((a : ℝ) / (q : ℝ) + η) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * V_tent M η‖ ^ 2) := by
    have hc1 : Continuous (fun η : ℝ => S_tent M ((a : ℝ) / (q : ℝ) + η)) :=
      (continuous_S_tent M).comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun η : ℝ => V_tent M η) := by
      unfold V_tent
      refine continuous_sum_helper _ _ fun n _ => ?_
      exact ((continuous_ee_mul (n : ℝ)).const_mul _).congr (fun η => by rw [mul_comm η (n : ℝ)])
    exact ((hc1.sub (continuous_const.mul hc2)).norm.pow 2)
  have hc_T : ∀ χ : DirichletCharacter ℂ q, Continuous (fun η : ℝ => ‖T_tent χ η‖ ^ 2) := by
    intro χ
    have hc : Continuous (fun η : ℝ => T_tent χ η) := by
      dsimp [T_tent]
      refine continuous_sum_helper _ _ fun n _ => ?_
      exact ((continuous_ee_mul (n : ℝ)).const_mul _).congr (fun η => by rw [mul_comm η (n : ℝ)])
    exact hc.norm.pow 2
  have hc_sumT : Continuous (fun η : ℝ => ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2) := by
    have haux : ∀ s : Finset (DirichletCharacter ℂ q),
        Continuous (fun η : ℝ => ∑ χ ∈ s, ‖T_tent χ η‖ ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert χ s hnot ih =>
        have heq : (fun η : ℝ => ∑ ψ ∈ insert χ s, ‖T_tent ψ η‖ ^ 2) =
            fun η : ℝ => ‖T_tent χ η‖ ^ 2 + ∑ ψ ∈ s, ‖T_tent ψ η‖ ^ 2 := by
          ext η; exact Finset.sum_insert hnot
        rw [heq]; exact (hc_T χ).add ih
    exact haux Finset.univ
  -- Integrate hpt_sq over [-μ, μ]
  have hint_step : ∫ η in (-μ)..μ,
        ‖S_tent M ((a : ℝ) / (q : ℝ) + η) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) * V_tent M η‖ ^ 2 ≤
      (2 * μ) * (2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2) +
      2 * ∑ χ : DirichletCharacter ℂ q, ∫ η in (-μ)..μ, ‖T_tent χ η‖ ^ 2 := by
    have hsum_c : Continuous (fun η : ℝ =>
        2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2 +
        2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2) :=
      continuous_const.add (continuous_const.mul hc_sumT)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -μ ≤ μ)
      (hc_lhs.intervalIntegrable _ _) (hsum_c.intervalIntegrable _ _) (fun η _ => hpt_sq η)
    have hrhs : ∫ η in (-μ)..μ,
          (2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2 +
            2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2) =
        (2 * μ) * (2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2) +
        2 * ∑ χ : DirichletCharacter ℂ q, ∫ η in (-μ)..μ, ‖T_tent χ η‖ ^ 2 := by
      have hc1 : Continuous (fun _ : ℝ => 2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2) :=
        continuous_const
      have hc2 : Continuous (fun η : ℝ => 2 * ∑ χ : DirichletCharacter ℂ q, ‖T_tent χ η‖ ^ 2) :=
        continuous_const.mul hc_sumT
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_const, smul_eq_mul,
          show μ - (-μ) = 2 * μ by ring]
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral_finset_sum_real (Finset.univ : Finset (DirichletCharacter ℂ q))
            (fun χ η => ‖T_tent χ η‖ ^ 2) (fun χ _ => (hc_T χ).intervalIntegrable _ _)]
    linarith
  -- Extend each character integral from [-μ, μ] to [-1/(2L), 1/(2L)] and apply hTent
  have hchar_le : ∀ χ : DirichletCharacter ℂ q,
      ∫ η in (-μ)..μ, ‖T_tent χ η‖ ^ 2 ≤
        C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ) := by
    intro χ
    have ha : -(1 / (2 * (L : ℝ))) ≤ -μ := by linarith
    have hb : μ ≤ 1 / (2 * (L : ℝ)) := hμ_le_inv2L
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hc_T χ).intervalIntegrable (-(1 / (2 * (L : ℝ)))) (-μ))
      ((hc_T χ).intervalIntegrable (-μ) μ)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hc_T χ).intervalIntegrable (-(1 / (2 * (L : ℝ)))) μ)
      ((hc_T χ).intervalIntegrable μ (1 / (2 * (L : ℝ))))).symm
    have hnn1 : 0 ≤ ∫ η in (-(1 / (2 * (L : ℝ))))..(-μ), ‖T_tent χ η‖ ^ 2 :=
      intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ ∫ η in μ..(1 / (2 * (L : ℝ))), ‖T_tent χ η‖ ^ 2 :=
      intervalIntegral.integral_nonneg hb (fun _ _ => sq_nonneg _)
    have hle : ∫ η in (-μ)..μ, ‖T_tent χ η‖ ^ 2 ≤
        ∫ η in (-(1 / (2 * (L : ℝ))))..(1 / (2 * (L : ℝ))), ‖T_tent χ η‖ ^ 2 := by linarith
    exact hle.trans (hTent q χ M L hM hqM hL1 hLM)
  have hsum_char : ∑ χ : DirichletCharacter ℂ q, ∫ η in (-μ)..μ, ‖T_tent χ η‖ ^ 2 ≤
      (Nat.totient q : ℝ) * (4 * C_T * (μ * (M : ℝ) + 25) * (Real.log (8 * M + 2 : ℝ)) ^ 6) := by
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, (C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ)) :=
          Finset.sum_le_sum fun χ _ => hchar_le χ
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
            (C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 / (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Nat.totient q : ℝ) * (C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 * (1 / (L : ℝ))) := by
          rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
          ring
      _ ≤ (Nat.totient q : ℝ) * (C_T * (M : ℝ) * (Real.log (8 * M + 2 : ℝ)) ^ 6 * (4 * μ₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hinvL_le (by positivity)
      _ ≤ (Nat.totient q : ℝ) * (4 * C_T * (μ * (M : ℝ) + 25) * (Real.log (8 * M + 2 : ℝ)) ^ 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hμ₀M : μ₀ * (M : ℝ) ≤ μ * (M : ℝ) + 25 := by
            dsimp [μ₀]
            rcases max_cases μ (25 / (M : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; linarith
            · rw [h, div_mul_cancel₀ _ hMpos.ne']; linarith [mul_pos hμ0 hMpos]
          have hnn : 0 ≤ 4 * C_T * (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by positivity
          have hrew : C_T * (M : ℝ) * (Real.log (8 * (M : ℝ) + 2)) ^ 6 * (4 * μ₀) =
              (μ₀ * (M : ℝ)) * (4 * C_T * (Real.log (8 * (M : ℝ) + 2)) ^ 6) := by ring
          have hrew2 : 4 * C_T * (μ * (M : ℝ) + 25) * (Real.log (8 * (M : ℝ) + 2)) ^ 6 =
              (μ * (M : ℝ) + 25) * (4 * C_T * (Real.log (8 * (M : ℝ) + 2)) ^ 6) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_right hμ₀M hnn
  -- Bound the non-coprime error term
  have hnc_term : (2 * μ) * (2 * (6 * Real.log (q + 2 : ℝ) * (Real.log (4 * M + 2 : ℝ)) ^ 2) ^ 2) ≤
      200 * (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) * (Real.log (8 * M + 2 : ℝ)) ^ 6 := by
    have hlogq : Real.log ((q : ℝ) + 2) ≤ Real.log (8 * (M : ℝ) + 2) := by
      have hqR : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hqM
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog4M : Real.log (4 * (M : ℝ) + 2) ≤ Real.log (8 * (M : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogq_nn : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
      exact this)
    have hlog4M_nn : 0 ≤ Real.log (4 * (M : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hpow : (Real.log ((q : ℝ) + 2) * (Real.log (4 * (M : ℝ) + 2)) ^ 2) ^ 2 ≤
        (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by
      have h1 : Real.log ((q : ℝ) + 2) * (Real.log (4 * (M : ℝ) + 2)) ^ 2 ≤
          Real.log (8 * (M : ℝ) + 2) * (Real.log (8 * (M : ℝ) + 2)) ^ 2 :=
        mul_le_mul hlogq (pow_le_pow_left₀ hlog4M_nn hlog4M 2) (by positivity) (le_trans hlogq_nn hlogq)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (Real.log (8 * (M : ℝ) + 2) * (Real.log (8 * (M : ℝ) + 2)) ^ 2) ^ 2 =
          (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by ring
      linarith
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hphi_pos
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hμ_le : μ ≤ (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) := by
      have h1' : μ ≤ μ * (M : ℝ) + 25 := by nlinarith
      nlinarith
    have h1 : (2 * μ) * (2 * (6 * Real.log ((q : ℝ) + 2) * (Real.log (4 * (M : ℝ) + 2)) ^ 2) ^ 2) =
        144 * μ * (Real.log ((q : ℝ) + 2) * (Real.log (4 * (M : ℝ) + 2)) ^ 2) ^ 2 := by ring
    rw [h1]
    have h2 : 144 * μ * (Real.log ((q : ℝ) + 2) * (Real.log (4 * (M : ℝ) + 2)) ^ 2) ^ 2 ≤
        144 * μ * (Real.log (8 * (M : ℝ) + 2)) ^ 6 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 144 * μ * (Real.log (8 * (M : ℝ) + 2)) ^ 6 ≤
        200 * (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) * (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by
      have hnn : 0 ≤ (Real.log (8 * (M : ℝ) + 2)) ^ 6 := by positivity
      nlinarith
    exact h2.trans h3
  linarith

/-- Elementary tail integral of `1 / η^2` on `[t, 1/2]`: `∫ t..(1/2), 1 / η^2 ≤ 1 / t`. -/
lemma integral_inv_sq_tail {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∫ η in t..(1 / 2 : ℝ), (1 / η ^ 2) ≤ 1 / t := by
  have hderiv : ∀ x ∈ Set.uIcc t (1 / 2 : ℝ),
      HasDerivAt (fun y : ℝ => -(1 / y)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le ht1] at hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ht0 hx.1)
    have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
    have h2 : HasDerivAt (fun y : ℝ => -(y⁻¹)) (-(-(x ^ 2)⁻¹)) x := h1.neg
    convert h2 using 1
    · ext y; simp [one_div]
    · simp [one_div]
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.uIcc t (1 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le ht1]
    refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
    intro x hx; exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht0 hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  linarith

set_option maxHeartbeats 1200000 in
/-- Short-interval minor-arc L² bound for `S_total M₀ R β`:
for every `θ : ℝ`, the integral of `‖S_total M₀ R β‖^2` over `minorArcs X Q₀ Q₁ ∩ [θ - 1/(4H), θ + 1/(4H)]`
is bounded uniformly in `θ` by `C_M * (R + 1)^2 * (X L^4 / Q₀^2 + X / Q₁ + (Q_max / H + 1 / Q_max) X L^6 + Q_max L^6)`. -/
theorem minor_arc_short_interval_L2 (hGRH : SingleN2sSelberg.GRHProp) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ (X M₀ R H Q_max : ℕ) (Q₀ Q₁ : ℝ),
      1 ≤ X → 500 ≤ M₀ → 4 * (2 ^ R * M₀) ≤ 8 * X →
      4 ≤ H → 4 ≤ Q_max → Q_max ≤ 2 * M₀ →
      1 ≤ Q₀ → 1 ≤ Q₁ → Q₁ / (X : ℝ) ≤ 1 / 2 →
      ∀ θ : ℝ,
        ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))),
          (if β ∈ minorArcs X Q₀ Q₁ then ‖S_total M₀ R β‖ ^ 2 else 0) ≤
        C_M * ((R + 1 : ℕ) : ℝ) ^ 2 *
          ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 +
           (X : ℝ) / Q₁ +
           ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
           (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6) := by
  obtain ⟨C_E, hCE, hErr⟩ := tent_major_arc_error_L2 hGRH
  refine ⟨50 * C_E + 20000, by positivity, ?_⟩
  intro X M₀ R H Q_max Q₀ Q₁ hX hM₀ hRmax hH hQmax4 hQmaxM₀ hQ₀ hQ₁ hQ₁half θ
  -- Apply Dirichlet approximation at θ with parameter Q_max
  obtain ⟨q, a, hq1, hqQmax, hcop, hdir⟩ := dirichlet_approx θ Q_max (by omega)
  let δ : ℝ := 1 / (4 * (H : ℝ))
  let μ : ℝ := δ + 1 / ((q : ℝ) * (Q_max : ℝ))
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hQmaxpos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hμpos : 0 < μ := by dsimp [μ]; positivity
  have hμhalf : μ ≤ 1 / 2 := by
    dsimp [μ, δ]
    have h1 : 1 / (4 * (H : ℝ)) ≤ 1 / 16 := by
      have hH4 : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / ((q : ℝ) * (Q_max : ℝ)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have h1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have h2' : (4 : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQmax4
        nlinarith)
    linarith
  -- Measurability and integrability of the minor-arc integrand
  let f : ℝ → ℝ := fun β => if β ∈ minorArcs X Q₀ Q₁ then ‖S_total M₀ R β‖ ^ 2 else 0
  have hf_ii : ∀ u v : ℝ, IntervalIntegrable f volume u v := by
    intro u v
    have hmeas : Measurable f :=
      Measurable.ite (measurableSet_minorArcs X Q₀ Q₁)
        ((continuous_S_total M₀ R).measurable.norm.pow_const 2) measurable_const
    obtain ⟨B, _, hB⟩ := bounded_of_continuous_periodic (continuous_S_total M₀ R) (periodic_S_total M₀ R)
    have hbd : ∀ β : ℝ, ‖f β‖ ≤ B ^ 2 := by
      intro β; dsimp [f]; split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB β) 2
      · rw [abs_zero]; positivity
    have hIO : ∀ s t : ℝ, IntegrableOn f (Set.Ioc s t) volume := fun s t =>
      Integrable.mono' (g := fun _ => B ^ 2) (integrableOn_const (by simp))
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
    rw [intervalIntegrable_iff]
    rcases le_total u v with huv | hvu
    · rw [Set.uIoc_of_le huv]; exact hIO u v
    · rw [Set.uIoc_of_ge hvu]; exact hIO v u
  -- Enlarge [θ - δ, θ + δ] to [a/q - μ, a/q + μ] and shift by a/q
  have hlo : (a : ℝ) / (q : ℝ) - μ ≤ θ - δ := by
    have := (abs_le.mp hdir).1; dsimp [μ]; linarith
  have hhi : θ + δ ≤ (a : ℝ) / (q : ℝ) + μ := by
    have := (abs_le.mp hdir).2; dsimp [μ]; linarith
  have henlarge : ∫ β in (θ - δ)..(θ + δ), f β ≤ ∫ η in (-μ)..μ, f ((a : ℝ) / (q : ℝ) + η) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_ii ((a : ℝ) / (q : ℝ) - μ) (θ - δ)) (hf_ii (θ - δ) (θ + δ))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_ii ((a : ℝ) / (q : ℝ) - μ) (θ + δ)) (hf_ii (θ + δ) ((a : ℝ) / (q : ℝ) + μ))).symm
    have hnn1 : 0 ≤ ∫ β in ((a : ℝ) / (q : ℝ) - μ)..(θ - δ), f β :=
      intervalIntegral.integral_nonneg hlo (fun β _ => by dsimp [f]; split_ifs <;> positivity)
    have hnn2 : 0 ≤ ∫ β in (θ + δ)..((a : ℝ) / (q : ℝ) + μ), f β :=
      intervalIntegral.integral_nonneg hhi (fun β _ => by dsimp [f]; split_ifs <;> positivity)
    have hshift : ∫ β in ((a : ℝ) / (q : ℝ) - μ)..((a : ℝ) / (q : ℝ) + μ), f β =
        ∫ η in (-μ)..μ, f ((a : ℝ) / (q : ℝ) + η) := by
      have h := intervalIntegral.integral_comp_add_left f ((a : ℝ) / (q : ℝ)) (a := -μ) (b := μ)
      rw [show (a : ℝ) / (q : ℝ) + (-μ) = (a : ℝ) / (q : ℝ) - μ by ring] at h
      exact h.symm
    linarith
  -- Cauchy-Schwarz over r ∈ range (R + 1)
  have hCS_pt : ∀ η : ℝ,
      f ((a : ℝ) / (q : ℝ) + η) ≤
        ((R + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (R + 1),
          (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) := by
    intro η
    dsimp [f]
    split_ifs with hmem
    · unfold S_total
      have h1 : ‖∑ r ∈ Finset.range (R + 1), S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ≤
          ∑ r ∈ Finset.range (R + 1), ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ :=
        norm_sum_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range (R + 1))
        (f := fun r => ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖)
      rw [Finset.card_range] at h3
      exact h2.trans h3
    · simp
  -- Integrability of each r-term
  have hr_ii : ∀ r : ℕ, IntervalIntegrable
      (fun η : ℝ => if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
        ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) volume (-μ) μ := by
    intro r
    have hmeas : Measurable (fun η : ℝ =>
        if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
          ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) := by
      have hmS : MeasurableSet {η : ℝ | (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁} :=
        (measurableSet_minorArcs X Q₀ Q₁).preimage (measurable_const.add measurable_id)
      exact Measurable.ite hmS
        (((continuous_S_tent (2 ^ r * M₀)).comp (continuous_const.add continuous_id)).measurable.norm.pow_const 2)
        measurable_const
    obtain ⟨B, _, hB⟩ := bounded_of_continuous_periodic (continuous_S_tent (2 ^ r * M₀)) (periodic_S_tent (2 ^ r * M₀))
    rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith : -μ ≤ μ)]
    refine Integrable.mono' (g := fun _ => B ^ 2) (integrableOn_const (by simp))
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
    · rw [norm_zero]; positivity
  -- Bound each dyadic piece r ∈ range (R + 1)
  have hpiece : ∀ r ∈ Finset.range (R + 1),
      ∫ η in (-μ)..μ,
        (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
          ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) ≤
      (50 * C_E + 20000) *
        ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 +
         (X : ℝ) / Q₁ +
         ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
         (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6) := by
    intro r hr
    rw [Finset.mem_range] at hr
    let M : ℕ := 2 ^ r * M₀
    have hM500 : 500 ≤ M := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      dsimp [M]; nlinarith
    have hq2M : q ≤ 2 * M := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      dsimp [M]; nlinarith
    have hM_le_2X : M ≤ 2 * X := by
      have hpow : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 4 * M ≤ 4 * (2 ^ R * M₀) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M₀ hpow)
      omega
    let c_q : ℂ := ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)
    let g_main : ℝ → ℝ := fun η =>
      if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then ‖c_q * V_tent M η‖ ^ 2 else 0
    let g_err : ℝ → ℝ := fun η =>
      ‖S_tent M ((a : ℝ) / (q : ℝ) + η) - c_q * V_tent M η‖ ^ 2
    have hsplit_pt : ∀ η : ℝ,
        (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
          ‖S_tent M ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) ≤
        2 * g_main η + 2 * g_err η := by
      intro η; dsimp [g_main, g_err]
      split_ifs
      · let u : ℂ := c_q * V_tent M η
        let v : ℂ := S_tent M ((a : ℝ) / (q : ℝ) + η) - c_q * V_tent M η
        have h1 : S_tent M ((a : ℝ) / (q : ℝ) + η) = u + v := by dsimp [u, v]; ring
        change ‖S_tent M ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2
        rw [h1]
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
        nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
      · positivity
    -- Continuity / integrability of g_main and g_err
    have hc_V : Continuous (fun η : ℝ => V_tent M η) := by
      unfold V_tent
      refine continuous_sum_helper _ _ fun n _ => ?_
      exact ((continuous_ee_mul (n : ℝ)).const_mul _).congr (fun η => by rw [mul_comm η (n : ℝ)])
    have hper_V : Function.Periodic (V_tent M) 1 := by
      intro η; unfold V_tent
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1; rw [show (η + 1) * (n : ℝ) = η * (n : ℝ) + ((n : ℤ) : ℝ) by push_cast; ring, ee_add_int]
    have hgerr_ii : IntervalIntegrable g_err volume (-μ) μ := by
      have hc : Continuous g_err :=
        (((continuous_S_tent M).comp (continuous_const.add continuous_id)).sub
          (continuous_const.mul hc_V)).norm.pow 2
      exact hc.intervalIntegrable _ _
    have hgmain_ii : IntervalIntegrable g_main volume (-μ) μ := by
      have hmS : MeasurableSet {η : ℝ | (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁} :=
        (measurableSet_minorArcs X Q₀ Q₁).preimage (measurable_const.add measurable_id)
      have hmeas : Measurable g_main :=
        Measurable.ite hmS ((continuous_const.mul hc_V).measurable.norm.pow_const 2) measurable_const
      obtain ⟨BV, _, hBV⟩ := bounded_of_continuous_periodic hc_V hper_V
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith : -μ ≤ μ)]
      refine Integrable.mono' (g := fun _ => (‖c_q‖ * BV) ^ 2) (integrableOn_const (by simp))
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
      dsimp [g_main]; split_ifs
      · rw [abs_of_nonneg (sq_nonneg _), norm_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hBV η) (norm_nonneg _)) 2
      · rw [abs_zero]; positivity
    have hmono_piece : ∫ η in (-μ)..μ,
          (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent M ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) ≤
        2 * (∫ η in (-μ)..μ, g_main η) + 2 * (∫ η in (-μ)..μ, g_err η) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : -μ ≤ μ) (hr_ii r)
        ((hgmain_ii.const_mul 2).add (hgerr_ii.const_mul 2)) (fun η _ => hsplit_pt η)
      rw [intervalIntegral.integral_add (hgmain_ii.const_mul 2) (hgerr_ii.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      exact h1
    -- Bound 2 * ∫ g_err via hErr
    have hlogM_le : Real.log (8 * (M : ℝ) + 2) ≤ Real.log (16 * (X : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by
        have : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hM_le_2X
        linarith)
    have hlogM_nn : 0 ≤ Real.log (8 * (M : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have herr_bd : 2 * ∫ η in (-μ)..μ, g_err η ≤
        (50 * C_E) * (((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
          (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6) := by
      have h1 := hErr M q a μ hM500 hq1 hq2M hcop hμpos hμhalf
      have hphi_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have hq_le_Qmax : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hqQmax
      have hM_le_R : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hM_le_2X
      have hfactor : (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) ≤
          25 * (((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) + (Q_max : ℝ)) := by
        have hμ_exp : (Nat.totient q : ℝ) * μ ≤ (Q_max : ℝ) / (4 * (H : ℝ)) + 1 / (Q_max : ℝ) := by
          dsimp [μ, δ]
          rw [mul_add]
          have hA : (Nat.totient q : ℝ) * (1 / (4 * (H : ℝ))) ≤ (Q_max : ℝ) / (4 * (H : ℝ)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (hphi_le_q.trans hq_le_Qmax) (by positivity)
          have hB : (Nat.totient q : ℝ) * (1 / ((q : ℝ) * (Q_max : ℝ))) ≤ 1 / (Q_max : ℝ) := by
            have h1' : (Nat.totient q : ℝ) / ((q : ℝ) * (Q_max : ℝ)) ≤ (q : ℝ) / ((q : ℝ) * (Q_max : ℝ)) :=
              div_le_div_of_nonneg_right hphi_le_q (by positivity)
            rw [mul_one_div]
            refine h1'.trans (le_of_eq ?_)
            field_simp [hqpos.ne', hQmaxpos.ne']
          linarith
        have hA2 : (Nat.totient q : ℝ) * μ * (M : ℝ) ≤
            ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (2 * (X : ℝ)) := by
          have h1' : (Q_max : ℝ) / (4 * (H : ℝ)) ≤ (Q_max : ℝ) / (H : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hHpos]; nlinarith
          have h2' : (Nat.totient q : ℝ) * μ ≤ (Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ) := by linarith
          exact mul_le_mul h2' hM_le_R (Nat.cast_nonneg M) (by positivity)
        have hB2 : (Nat.totient q : ℝ) * 25 ≤ 25 * (Q_max : ℝ) := by linarith
        nlinarith [mul_nonneg (by positivity : 0 ≤ (Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) hXpos.le]
      have hlog6 : (Real.log (8 * (M : ℝ) + 2)) ^ 6 ≤ (Real.log (16 * (X : ℝ) + 2)) ^ 6 :=
        pow_le_pow_left₀ hlogM_nn hlogM_le 6
      have h2 : C_E * (Nat.totient q : ℝ) * (μ * (M : ℝ) + 25) * (Real.log (8 * (M : ℝ) + 2)) ^ 6 ≤
          C_E * (25 * (((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) + (Q_max : ℝ))) *
            (Real.log (16 * (X : ℝ) + 2)) ^ 6 := by
        rw [mul_assoc C_E (Nat.totient q : ℝ) (μ * (M : ℝ) + 25)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfactor hCE.le) hlog6 (by positivity) (by positivity)
      linarith
    -- Bound 2 * ∫ g_main by splitting on q > Q₀ vs q ≤ Q₀
    have hcq_norm : ‖c_q‖ ≤ 1 / (Nat.totient q : ℝ) := by
      dsimp [c_q]
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
      have hμ1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
        by_cases hs : Squarefree q
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
          simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
          simp
      exact div_le_div_of_nonneg_right hμ1 (Nat.cast_nonneg _)
    have hmain_bd : 2 * ∫ η in (-μ)..μ, g_main η ≤
        20000 * ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 + (X : ℝ) / Q₁) := by
      by_cases hq_gt : Q₀ < (q : ℝ)
      · -- Case q > Q₀: drop indicator, extend to [-1/2, 1/2], apply parseval_trig_poly_symm
        have hdrop : ∫ η in (-μ)..μ, g_main η ≤ ∫ η in (-μ)..μ, ‖c_q * V_tent M η‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by linarith : -μ ≤ μ) hgmain_ii
            (((continuous_const (y := c_q)).mul hc_V).norm.pow 2 |>.intervalIntegrable _ _) (fun η _ => by
              dsimp [g_main]; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        have hext : ∫ η in (-μ)..μ, ‖c_q * V_tent M η‖ ^ 2 ≤
            ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖c_q * V_tent M η‖ ^ 2 := by
          have hc : Continuous (fun η : ℝ => ‖c_q * V_tent M η‖ ^ 2) :=
            ((continuous_const (y := c_q)).mul hc_V).norm.pow 2
          have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hc.intervalIntegrable (-(1 / 2 : ℝ)) (-μ)) (hc.intervalIntegrable (-μ) μ)).symm
          have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hc.intervalIntegrable (-(1 / 2 : ℝ)) μ) (hc.intervalIntegrable μ (1 / 2 : ℝ))).symm
          have hnn1 : 0 ≤ ∫ η in (-(1 / 2 : ℝ))..(-μ), ‖c_q * V_tent M η‖ ^ 2 :=
            intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
          have hnn2 : 0 ≤ ∫ η in μ..(1 / 2 : ℝ), ‖c_q * V_tent M η‖ ^ 2 :=
            intervalIntegral.integral_nonneg hμhalf (fun _ _ => sq_nonneg _)
          linarith
        have hpull : ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖c_q * V_tent M η‖ ^ 2 =
            ‖c_q‖ ^ 2 * ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖V_tent M η‖ ^ 2 := by
          simp_rw [norm_mul, mul_pow]
          exact intervalIntegral.integral_const_mul _ _
        have hPars : ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖V_tent M η‖ ^ 2 ≤ 8 * (X : ℝ) := by
          let I : Finset ℤ := (Finset.Icc 1 (4 * M)).image Int.ofNat
          let c : ℤ → ℂ := fun k => (tent M k.toNat : ℂ)
          have hP := parseval_trig_poly_symm (I := I) c
          have hV_eq : ∀ η : ℝ, V_tent M η = ∑ k ∈ I, c k * ee ((k : ℝ) * η) := by
            intro η
            unfold V_tent
            dsimp [I, c]
            rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
            refine Finset.sum_congr rfl fun n _ => ?_
            simp [mul_comm]
          have hP' : ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖V_tent M η‖ ^ 2 =
              ∑ n ∈ Finset.Icc 1 (4 * M), ‖(tent M n : ℂ)‖ ^ 2 := by
            have hneg : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by ring
            rw [hneg]
            simp_rw [hV_eq]
            rw [hP]
            dsimp [I, c]
            rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
            simp
          rw [hP']
          calc ∑ n ∈ Finset.Icc 1 (4 * M), ‖(tent M n : ℂ)‖ ^ 2
              ≤ ∑ _n ∈ Finset.Icc 1 (4 * M), (1 : ℝ) := by
                refine Finset.sum_le_sum fun n _ => ?_
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
                have h1 := tent_le_one M n
                have h0 := tent_nonneg M n
                nlinarith
            _ = (4 * M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
            _ ≤ 8 * (X : ℝ) := by
                have : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hM_le_2X
                linarith
        have htot : ‖c_q‖ ≤ 30 * (Real.log (16 * (X : ℝ) + 2)) ^ 2 / Q₀ := by
          have h1 := div_totient_le hq1
          have h2 : 1 / (Nat.totient q : ℝ) ≤ 30 * (Real.log ((q : ℝ) + 2)) ^ 2 / (q : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (by omega)) hqpos]
            have h3 := (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (by omega) : (0 : ℝ) < (Nat.totient q : ℝ))).mp h1
            have hq2 : (1 : ℝ) * (q : ℝ) = (q : ℝ) := one_mul _
            linarith
          have hlogq : Real.log ((q : ℝ) + 2) ≤ Real.log (16 * (X : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by
              have : (q : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hq2M
              have : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hM_le_2X
              linarith)
          have hlogq_nn : 0 ≤ Real.log ((q : ℝ) + 2) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ (q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) q]
            exact this)
          have h3 : 30 * (Real.log ((q : ℝ) + 2)) ^ 2 / (q : ℝ) ≤
              30 * (Real.log (16 * (X : ℝ) + 2)) ^ 2 / Q₀ :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogq_nn hlogq 2) (by norm_num))
              (by linarith) hq_gt.le
          exact hcq_norm.trans (h2.trans h3)
        have hcq2 : ‖c_q‖ ^ 2 ≤ 900 * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htot 2
          have h2 : (30 * (Real.log (16 * (X : ℝ) + 2)) ^ 2 / Q₀) ^ 2 =
              900 * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 := by ring
          linarith
        have hbound : 2 * ∫ η in (-μ)..μ, g_main η ≤
            14400 * ((X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2) := by
          have h1 : ∫ η in (-μ)..μ, g_main η ≤
              (900 * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2) * (8 * (X : ℝ)) := by
            calc ∫ η in (-μ)..μ, g_main η
                ≤ ‖c_q‖ ^ 2 * ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖V_tent M η‖ ^ 2 := by
                  rw [← hpull]; exact hdrop.trans hext
              _ ≤ (900 * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2) * (8 * (X : ℝ)) :=
                  mul_le_mul hcq2 hPars (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))
                    (by positivity)
          have hrew_bd : 2 * ((900 * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2) * (8 * (X : ℝ))) =
              14400 * ((X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2) := by ring
          linarith
        have hnn : 0 ≤ (X : ℝ) / Q₁ := by positivity
        have hnn2 : 0 ≤ (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 := by positivity
        linarith
      · -- Case q ≤ Q₀: on minorArcs, |η| > Q₁ / X, use norm_V_tent_le ≤ 1 / |η|
        push Not at hq_gt
        let t : ℝ := Q₁ / (X : ℝ)
        have htpos : 0 < t := by dsimp [t]; positivity
        have hthalf : t ≤ 1 / 2 := hQ₁half
        have hcq1 : ‖c_q‖ ≤ 1 := by
          have h1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (by omega)
          exact hcq_norm.trans (div_le_one_of_le₀ h1 (by positivity))
        -- Pointwise bound on [-μ, μ] ⊆ [-1/2, 1/2]
        let h_dom : ℝ → ℝ := fun η => if t < |η| then 1 / η ^ 2 else 0
        have hpt_dom : ∀ η ∈ Set.Icc (-μ) μ, g_main η ≤ h_dom η := by
          intro η hη
          dsimp [g_main, h_dom]
          split_ifs with hmin htgt
          · have hη_half : |η| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
            have hV := norm_V_tent_le (by omega : 1 ≤ M) (lt_trans htpos htgt) hη_half
            rw [norm_mul, mul_pow]
            have h1 : ‖c_q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c_q]
            have h2 : ‖V_tent M η‖ ^ 2 ≤ (1 / |η|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
            have h3 : (1 / |η|) ^ 2 = 1 / η ^ 2 := by rw [div_pow, one_pow, sq_abs]
            nlinarith [sq_nonneg ‖V_tent M η‖]
          · -- Contradiction: |η| ≤ Q₁ / X and q ≤ Q₀ implies a/q + η ∈ majorArcs
            exfalso
            apply hmin
            refine ⟨q, a, hq1, hq_gt, hcop, ?_⟩
            have hsub : (a : ℝ) / (q : ℝ) + η - (a : ℝ) / (q : ℝ) = η := by ring
            rw [hsub]
            exact not_lt.mp htgt
          · positivity
          · exact le_rfl
        have hdom_ii : ∀ u v : ℝ, IntervalIntegrable h_dom volume u v := by
          intro u v
          have hmeas : Measurable h_dom :=
            Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
              (measurable_const.div (measurable_id.pow_const 2)) measurable_const
          have hbd : ∀ η : ℝ, ‖h_dom η‖ ≤ 1 / t ^ 2 := by
            intro η; dsimp [h_dom]; split_ifs with hgt
            · rw [abs_of_nonneg (by positivity)]
              have hsq : t ^ 2 ≤ η ^ 2 := by
                have := pow_le_pow_left₀ htpos.le hgt.le 2
                rwa [sq_abs] at this
              exact one_div_le_one_div_of_le (by positivity) hsq
            · rw [abs_zero]; positivity
          have hIO : ∀ s t' : ℝ, IntegrableOn h_dom (Set.Ioc s t') volume := fun s t' =>
            Integrable.mono' (g := fun _ => 1 / t ^ 2) (integrableOn_const (by simp))
              hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
          rw [intervalIntegrable_iff]
          rcases le_total u v with huv | hvu
          · rw [Set.uIoc_of_le huv]; exact hIO u v
          · rw [Set.uIoc_of_ge hvu]; exact hIO v u
        have h1 : ∫ η in (-μ)..μ, g_main η ≤ ∫ η in (-μ)..μ, h_dom η :=
          intervalIntegral.integral_mono_on (by linarith : -μ ≤ μ) hgmain_ii (hdom_ii _ _) hpt_dom
        have h2 : ∫ η in (-μ)..μ, h_dom η ≤ ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), h_dom η := by
          have ha := (intervalIntegral.integral_add_adjacent_intervals
            (hdom_ii (-(1 / 2 : ℝ)) (-μ)) (hdom_ii (-μ) μ)).symm
          have hb := (intervalIntegral.integral_add_adjacent_intervals
            (hdom_ii (-(1 / 2 : ℝ)) μ) (hdom_ii μ (1 / 2 : ℝ))).symm
          have hnn1 : 0 ≤ ∫ η in (-(1 / 2 : ℝ))..(-μ), h_dom η :=
            intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by dsimp [h_dom]; split_ifs <;> positivity)
          have hnn2 : 0 ≤ ∫ η in μ..(1 / 2 : ℝ), h_dom η :=
            intervalIntegral.integral_nonneg hμhalf (fun _ _ => by dsimp [h_dom]; split_ifs <;> positivity)
          linarith
        -- Evaluate ∫_{-1/2}^{1/2} h_dom = ∫_{-1/2}^{-t} + ∫_{-t}^t + ∫_t^{1/2} ≤ 2 / t
        have h3 : ∫ η in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), h_dom η ≤ 2 / t := by
          have hs1 := (intervalIntegral.integral_add_adjacent_intervals
            (hdom_ii (-(1 / 2 : ℝ)) (-t)) (hdom_ii (-t) t)).symm
          have hs2 := (intervalIntegral.integral_add_adjacent_intervals
            (hdom_ii (-(1 / 2 : ℝ)) t) (hdom_ii t (1 / 2 : ℝ))).symm
          have hmid : ∫ η in (-t)..t, h_dom η = 0 := by
            have h0 : ∫ η in (-t)..t, (0 : ℝ) = 0 := by simp
            rw [← h0]
            refine intervalIntegral.integral_congr fun η hη => ?_
            rw [Set.uIcc_of_le (by linarith : -t ≤ t)] at hη
            dsimp [h_dom]
            have habs : |η| ≤ t := abs_le.mpr hη
            exact ite_eq_right_iff.mpr fun h => by linarith
          have hright : ∫ η in t..(1 / 2 : ℝ), h_dom η ≤ 1 / t := by
            have heq : ∫ η in t..(1 / 2 : ℝ), h_dom η = ∫ η in t..(1 / 2 : ℝ), (1 / η ^ 2) := by
              have h_ae : ∀ᵐ η ∂(volume.restrict (Set.Ioc t (1 / 2 : ℝ))), h_dom η = 1 / η ^ 2 := by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
                dsimp [h_dom]
                have hgt : t < |η| := by rw [abs_of_pos (lt_trans htpos hη.1)]; exact hη.1
                exact ite_eq_left_iff.mpr fun hc => (hc hgt).elim
              rw [intervalIntegral.integral_of_le hthalf, MeasureTheory.integral_congr_ae h_ae,
                  ← intervalIntegral.integral_of_le hthalf]
            rw [heq]
            exact integral_inv_sq_tail htpos hthalf
          have hleft : ∫ η in (-(1 / 2 : ℝ))..(-t), h_dom η ≤ 1 / t := by
            have hneg := intervalIntegral.integral_comp_neg h_dom (a := t) (b := (1 / 2 : ℝ))
            have heven : ∀ η : ℝ, h_dom (-η) = h_dom η := by
              intro η; dsimp [h_dom]; rw [abs_neg, neg_sq]
            have heq : ∫ η in (-(1 / 2 : ℝ))..(-t), h_dom η = ∫ η in t..(1 / 2 : ℝ), h_dom η := by
              have h4 : ∫ η in (-(1 / 2 : ℝ))..(-t), h_dom η = ∫ η in t..(1 / 2 : ℝ), h_dom (-η) := hneg.symm
              rw [h4]
              exact intervalIntegral.integral_congr fun η _ => heven η
            rw [heq]; exact hright
          have h2t' : 1 / t + 1 / t = 2 / t := by ring
          linarith
        have h2t : 2 / t = 2 * ((X : ℝ) / Q₁) := by dsimp [t]; field_simp [hXpos.ne', (show Q₁ ≠ 0 by linarith)]
        have hnn1 : 0 ≤ (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 := by positivity
        have hnn2 : 0 ≤ (X : ℝ) / Q₁ := by positivity
        have hmain4 : 2 * ∫ η in (-μ)..μ, g_main η ≤ 4 * ((X : ℝ) / Q₁) := by
          have htot := h1.trans (h2.trans h3)
          rw [h2t] at htot; linarith
        linarith
    have hnnA : 0 ≤ (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 4 / Q₀ ^ 2 + (X : ℝ) / Q₁ := by positivity
    have hnnB : 0 ≤ ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 +
        (Q_max : ℝ) * (Real.log (16 * (X : ℝ) + 2)) ^ 6 := by positivity
    nlinarith [hCE]
  -- Assemble henlarge + hCS_pt + hpiece
  have hCS_int : ∫ η in (-μ)..μ, f ((a : ℝ) / (q : ℝ) + η) ≤
      ((R + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (R + 1),
        ∫ η in (-μ)..μ,
          (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) := by
    have h1 : IntervalIntegrable (fun η : ℝ => f ((a : ℝ) / (q : ℝ) + η)) volume (-μ) μ := by
      have h := (hf_ii ((a : ℝ) / (q : ℝ) - μ) ((a : ℝ) / (q : ℝ) + μ)).comp_add_left ((a : ℝ) / (q : ℝ))
      simpa [sub_eq_add_neg] using h
    have h2 : IntervalIntegrable (fun η : ℝ =>
        ((R + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (R + 1),
          (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0)) volume (-μ) μ := by
      have hsum_ii : ∀ s : Finset ℕ, IntervalIntegrable (fun η : ℝ =>
          ∑ r ∈ s, (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0)) volume (-μ) μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hnot ih =>
          have heq : (fun η : ℝ => ∑ k ∈ insert r s,
              (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
                ‖S_tent (2 ^ k * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0)) =
              fun η : ℝ => (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
                ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) +
                ∑ k ∈ s, (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
                  ‖S_tent (2 ^ k * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) := by
            ext η; exact Finset.sum_insert hnot
          rw [heq]; exact (hr_ii r).add ih
      exact (hsum_ii (Finset.range (R + 1))).const_mul _
    have h3 := intervalIntegral.integral_mono_on (by linarith : -μ ≤ μ) h1 h2 (fun η _ => hCS_pt η)
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_real (Finset.range (R + 1)) _ (fun r _ => hr_ii r)] at h3
    exact h3
  have hsum_pieces : ∑ r ∈ Finset.range (R + 1),
        ∫ η in (-μ)..μ,
          (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
            ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) ≤
      ((R + 1 : ℕ) : ℝ) * ((50 * C_E + 20000) *
        ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 +
         (X : ℝ) / Q₁ +
         ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
         (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6)) := by
    calc _ ≤ ∑ _r ∈ Finset.range (R + 1),
          ((50 * C_E + 20000) *
            ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 +
             (X : ℝ) / Q₁ +
             ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
             (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6)) := Finset.sum_le_sum hpiece
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫ β in (θ - 1 / (4 * (H : ℝ)))..(θ + 1 / (4 * (H : ℝ))), f β
      ≤ ((R + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (R + 1),
          ∫ η in (-μ)..μ,
            (if (a : ℝ) / (q : ℝ) + η ∈ minorArcs X Q₀ Q₁ then
              ‖S_tent (2 ^ r * M₀) ((a : ℝ) / (q : ℝ) + η)‖ ^ 2 else 0) := henlarge.trans hCS_int
    _ ≤ ((R + 1 : ℕ) : ℝ) * (((R + 1 : ℕ) : ℝ) * ((50 * C_E + 20000) *
          ((X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 4 / Q₀ ^ 2 +
           (X : ℝ) / Q₁ +
           ((Q_max : ℝ) / (H : ℝ) + 1 / (Q_max : ℝ)) * (X : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6 +
           (Q_max : ℝ) * (Real.log (16 * X + 2 : ℝ)) ^ 6))) :=
        mul_le_mul_of_nonneg_left hsum_pieces (Nat.cast_nonneg _)
    _ = _ := by ring

end
end KcOmegaVeryShortAsymptotic.MinorArcs
end SphMS
