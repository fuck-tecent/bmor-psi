import Main
import Conjectures.Erdos.EpsColemanVkPrimeSum
import Mathlib

theorem Conjectures.Goldbach.Ms03ShiftedLegendreSumAndPolylogColemanVk : (letI := Classical.propDecidable;
(∀ (r : ℕ) [NeZero r],
  r.Prime → 3 ≤ r →
  let leg : ZMod r → ℤ := fun x => if x = 0 then 0 else if IsSquare x then 1 else -1
  ((Finset.univ : Finset (ZMod r)).sum (fun n => leg n * leg (n + 1)) = -1) ∧
  (∀ X : ℕ, 1 ≤ X →
    |(1 / (X : ℝ)) *
      ((Finset.Icc (1 : ℕ) X).sum
        (fun n : ℕ => ((leg (n : ZMod r) * leg (((n + 1 : ℕ) : ZMod r)) : ℤ) : ℝ))) -
      (- 1 / (r : ℝ))| ≤ (r : ℝ) / (X : ℝ))) ∧
(∀ C0 : ℝ, 0 < C0 →
  ∃ B : ℝ, 0 < B ∧
    Filter.Eventually (fun X : ℝ =>
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ C0 →
      ∀ (chi : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
        chi ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
        ‖Finset.sum
            ((Nat.primesLE ⌊X / 2⌋₊).filter
              (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) < (p : ℝ)))
            (fun p : ℕ =>
              (chi (p : ZMod q) *
                Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B)
      Filter.atTop)) := by
  open CvkAux in
  (

  have leg_eq (r : ℕ) [Fact r.Prime] (x : ZMod r) (d2 : Decidable (IsSquare x))
      (d1 : Decidable (x = 0)) :
      (@ite ℤ (x = 0) d1 0 (@ite ℤ (IsSquare x) d2 1 (-1))) =
        quadraticChar (ZMod r) x := by
    rw [quadraticChar_apply, quadraticCharFun]
    split_ifs <;> simp_all

  have shift_sum (r : ℕ) [Fact r.Prime] (hr : 3 ≤ r) :
      ∑ n : ZMod r, quadraticChar (ZMod r) n * quadraticChar (ZMod r) (n + 1) = -1 := by
    set χ := quadraticChar (ZMod r)
    have hr2 : ringChar (ZMod r) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have key : ∀ n : ZMod r, χ n * χ (n + 1) = χ (1 + n⁻¹) - if n = 0 then 1 else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [χ]
      · have h1 : n + 1 = n * (1 + n⁻¹) := by field_simp
        rw [h1, map_mul, ← mul_assoc, ← sq, quadraticChar_sq_one hn]
        simp [hn]
    rw [Finset.sum_congr rfl (fun n _ => key n), Finset.sum_sub_distrib]
    have hA : ∑ n : ZMod r, χ (1 + n⁻¹) = 0 := by
      rw [← quadraticChar_sum_zero hr2]
      rw [Fintype.sum_equiv (Equiv.inv (ZMod r)) (fun n => χ (1 + n⁻¹)) (fun m => χ (1 + m))
        (fun n => by simp)]
      exact Fintype.sum_equiv (Equiv.addLeft 1) _ _ (fun m => rfl)
    rw [hA]
    simp


  have range_sum_zmod (r : ℕ) [NeZero r] (F : ZMod r → ℤ) (k : ℕ) :
      ∑ i ∈ Finset.range r, F ((k + i : ℕ) : ZMod r) = ∑ x, F x := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => F ((k + i : ℕ) : ZMod r))]
    have hbij : Function.Bijective (fun i : Fin r => ((k + (i : ℕ) : ℕ) : ZMod r)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp⟩
      intro a b hab
      simp only at hab
      rw [ZMod.natCast_eq_natCast_iff'] at hab
      have h2 : (a : ℕ) % r = (b : ℕ) % r := Nat.ModEq.add_left_cancel' k hab
      rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
      exact Fin.ext h2
    exact Fintype.sum_bijective _ hbij _ _ (fun i => rfl)

  have periods (g : ℕ → ℤ) (r : ℕ) (hper : ∀ k, ∑ i ∈ Finset.range r, g (k + i) = -1)
      (k m : ℕ) : ∑ i ∈ Finset.range (r * m), g (k + i) = -(m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have := hper (k + r * m)
      simp only [add_assoc] at this
      rw [this]; push_cast; ring

  have partial_le (g : ℕ → ℤ) (hb : ∀ n, |g n| ≤ 1) (k s : ℕ) :
      |∑ i ∈ Finset.range s, g (k + i)| ≤ s := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range s, |g (k + i)| ≤ ∑ _i ∈ Finset.range s, (1 : ℤ) :=
          Finset.sum_le_sum (fun i _ => hb _)
      _ = s := by simp

  have avg_bound (g : ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r)
      (hper : ∀ k, ∑ i ∈ Finset.range r, g (k + i) = -1) (hb : ∀ n, |g n| ≤ 1)
      (X : ℕ) (hX : 1 ≤ X) :
      |(1 / (X : ℝ)) * ((Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => ((g n : ℤ) : ℝ))) -
        (- 1 / (r : ℝ))| ≤ (r : ℝ) / (X : ℝ) := by
    set m := X / r
    set s := X % r
    have hXd : X = r * m + s := (Nat.div_add_mod X r).symm
    have hs : s < r := Nat.mod_lt _ (by omega)
    have hsum : (Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => g n) =
        -(m : ℤ) + ∑ i ∈ Finset.range s, g ((1 + r * m) + i) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have : X + 1 - 1 = r * m + s := by omega
      rw [this, Finset.sum_range_add, periods g r hper 1 m]
      simp only [add_assoc]
    set R := ∑ i ∈ Finset.range s, g ((1 + r * m) + i)
    have hR := partial_le g hb (1 + r * m) s
    have hint : |(r : ℤ) * (-(m : ℤ) + R) + X| ≤ (r : ℤ) * r - 1 := by
      have e : (r : ℤ) * (-(m : ℤ) + R) + X = r * R + s := by
        rw [hXd]; push_cast; ring
      rw [e]
      rw [abs_le] at hR ⊢
      have hs' : (s : ℤ) ≤ r - 1 := by omega
      have hr0 : (0 : ℤ) ≤ r := by omega
      have hs0 : (0 : ℤ) ≤ s := by omega
      constructor <;> nlinarith
    have hsumR : (Finset.Icc (1 : ℕ) X).sum (fun n : ℕ => ((g n : ℤ) : ℝ)) =
        (((-(m : ℤ) + R : ℤ)) : ℝ) := by
      rw [← hsum]; push_cast; rfl
    rw [hsumR]
    have hXr : (0 : ℝ) < X := by exact_mod_cast hX
    have hrr : (0 : ℝ) < r := by exact_mod_cast hr
    have e2 : (1 / (X : ℝ)) * (((-(m : ℤ) + R : ℤ)) : ℝ) - (-1 / (r : ℝ)) =
        ((((r : ℤ) * (-(m : ℤ) + R) + X : ℤ)) : ℝ) / ((r : ℝ) * X) := by
      field_simp; push_cast; ring
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) * X), div_le_div_iff₀
      (by positivity) hXr]
    have hint' : |((((r : ℤ) * (-(m : ℤ) + R) + X : ℤ)) : ℝ)| ≤ (r : ℝ) * r - 1 := by
      rw [← Int.cast_abs]; exact_mod_cast hint
    nlinarith


  have abs_prod_le (r : ℕ) [Fact r.Prime] (x y : ZMod r) :
      |quadraticChar (ZMod r) x * quadraticChar (ZMod r) y| ≤ 1 := by
    have h : ∀ z : ZMod r, |quadraticChar (ZMod r) z| ≤ 1 := by
      intro z
      rw [quadraticChar_apply, quadraticCharFun]
      split_ifs <;> simp
    rw [abs_mul]
    nlinarith [h x, h y, abs_nonneg (quadraticChar (ZMod r) x), abs_nonneg (quadraticChar (ZMod r) y)]


  have ms_floor {a : ℝ} (ha4 : 4 ≤ a) :
      3 ≤ ((⌊a⌋₊ : ℕ) : ℝ) ∧ a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) ∧ ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := by
    have h1 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    have h2 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
    refine ⟨by linarith, by linarith, h2⟩

  have cvk_main2 (hGRH : GRH) : Filter.Eventually (fun X : ℝ =>
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 2 * X ^ 2 →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
      χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
      ‖primePoly (fun n => χ (n : ZMod q))
        ((⌊Real.exp ((Real.log X) ^ (3 / 4 : ℝ))⌋₊ : ℕ) : ℝ) (X / 2) (-t)‖ ≤ 6)
      Filter.atTop := by
    obtain ⟨E1, hE1, hθ1⟩ := blk4_theta_bound hGRH
    obtain ⟨E2, hE2, hθ2⟩ := cvk_theta_bound_np hGRH
    obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = E1 + E2 := ⟨_, rfl⟩
    have hEt0 : 0 < Et := by rw [hEt]; linarith
    have hE1t : E1 ≤ Et := by rw [hEt]; linarith
    have hE2t : E2 ≤ Et := by rw [hEt]; linarith
    obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 725760 * 46656 * Et ^ 2 + 3 := ⟨_, rfl⟩
    have hK03 : 3 ≤ K0 := by have := sq_nonneg Et; rw [hK0]; linarith
    filter_upwards [Filter.eventually_ge_atTop (Real.exp (16 + K0 ^ 2))] with X hX
    intro q hq hqX χ t htX hcase
    have : NeZero q := ⟨hq.ne'⟩
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
    have hXL : Real.exp L = X := by rw [hL, Real.exp_log hX0]
    have hL16 : 16 + K0 ^ 2 ≤ L := by
      rw [hL, ← Real.log_exp (16 + K0 ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hX
    have hL0 : 0 < L := by have := sq_nonneg K0; linarith
    have hL16' : 16 ≤ L := by have := sq_nonneg K0; linarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
    obtain ⟨hx0, hxL, hLx, hxK, hlogx⟩ := cvk_xfacts hL16 hx
    have hx3 : 3 ≤ x := by linarith
    have hk : 725760 * 46656 * Et ^ 2 ≤ x := by linarith
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp x := ⟨_, rfl⟩
    have ha4 : 4 ≤ a := by have := Real.add_one_le_exp x; rw [ha]; linarith
    have haX : 2 * a ≤ X := by rw [ha]; exact cvk_aX hXL hxL hx3
    obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, y0 = ((⌊a⌋₊ : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨hy03, hy0a2, hy0a⟩ := ms_floor ha4
    rw [← hy0] at hy03 hy0a2 hy0a
    have hy0X : y0 ≤ X / 2 := by linarith
    have hX4 : 4 ≤ X := by linarith
    have hy0' : ((⌊Real.exp (Real.log X ^ (3 / 4 : ℝ))⌋₊ : ℕ) : ℝ) = y0 := by
      rw [hy0, ha, hx, hL]
    rw [hy0']
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqX2 : (q : ℝ) ≤ 2 * X ^ 2 := hqX
    have htX' : |-t| ≤ X ^ 2 := by rw [abs_neg]; exact htX
    have hNt : 6 * (36 * Et * L ^ 2) / Real.sqrt y0 ≤ 1 :=
      cvk_sqrt hEt0 hL0 hx0 hLx hk ha hy0a2
    have hN0 : 0 ≤ 36 * Et * L ^ 2 := by positivity
    by_cases hχ : χ = 1
    · have hcase' : 2 * Real.log L ≤ |t| := by
        rcases hcase with h | h
        · exact absurd hχ h
        · rw [hL]
          exact h
      have hlogL : 1 ≤ Real.log L := blk4_one_le_log (by linarith)
      have ht2 : 2 ≤ |t| := by linarith
      have ht1 : 1 ≤ |-t| := by rw [abs_neg]; linarith
      have hM0 : 0 ≤ 2 / |t| := by positivity
      have hab := cvk_abel_long χ (-t) y0 (X / 2) (2 / |t|) (36 * Et * L ^ 2) hy03 hy0X hM0 hN0
        (fun u hu1 hu2 => by
          have h0 := hθ1 q χ (-t) u (by linarith) ht1
          have hl := cvk_logsq hL hX4 hq1 hqX2 htX' (by linarith) hu2
          rw [abs_neg] at h0 hl
          have he : 2 * u / |t| = 2 / |t| * u := by ring
          rw [he] at h0
          exact cvk_comb hE1t (sq_nonneg _) hl hEt0.le h0)
      refine hab.trans ?_
      exact cvk_princ_num ht2 hcase' (cvk_delta hL hy03 hy0X hx3 ha hy0a2 hlogx) hNt
    · have hab := cvk_abel_long χ (-t) y0 (X / 2) 0 (36 * Et * L ^ 2) hy03 hy0X le_rfl hN0
        (fun u hu1 hu2 => by
          have h0 := hθ2 q χ (-t) u (by linarith) hχ
          have hl := cvk_logsq hL hX4 hq1 hqX2 htX' (by linarith) hu2
          have h0' : ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ (-t) k‖ ≤ 0 * u +
              E2 * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |-t|)) * u) ^ 2 := by
            rw [zero_mul, zero_add]
            exact h0
          exact cvk_comb hE2t (sq_nonneg _) hl hEt0.le h0')
      refine hab.trans ?_
      have e : 2 * (0 : ℝ) + 2 * 0 * (Real.log (Real.log (X / 2)) - Real.log (Real.log y0)) +
          6 * (36 * Et * L ^ 2) / Real.sqrt y0 = 6 * (36 * Et * L ^ 2) / Real.sqrt y0 := by ring
      rw [e]
      linarith





  refine ⟨?_, ?_⟩
  · intro r _ hp hr3
    have := Fact.mk hp
    intro leg
    have hleg : ∀ x : ZMod r, leg x = quadraticChar (ZMod r) x := fun x => leg_eq r x _ _
    simp only [hleg]
    refine ⟨shift_sum r hr3, ?_⟩
    intro X hX
    refine avg_bound (fun n => quadraticChar (ZMod r) (n : ZMod r) *
      quadraticChar (ZMod r) (((n + 1 : ℕ) : ZMod r))) r (by omega) ?_ ?_ X hX
    · intro k
      have := range_sum_zmod r
        (fun x => quadraticChar (ZMod r) x * quadraticChar (ZMod r) (x + 1)) k
      rw [shift_sum r hr3] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [add_assoc]
      push_cast
      ring_nf
    · intro n
      exact abs_prod_le r _ _
  · intro C0 hC0
    refine ⟨6, by norm_num, ?_⟩
    have hlo := (isLittleO_log_rpow_rpow_atTop C0 (zero_lt_one : (0 : ℝ) < 1)).bound
      (zero_lt_one : (0 : ℝ) < 1)
    filter_upwards [cvk_main2 LFunction_eq_zero_re, hlo,
      Filter.eventually_ge_atTop (1 : ℝ)] with X hX hXlo hX1
    intro q hq hqX χ t htX hcase
    have hqX2 : (q : ℝ) ≤ 2 * X ^ 2 := by
      have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
      have h1 : Real.log X ^ C0 ≤ X := by
        have := hXlo
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0 _),
          Real.norm_of_nonneg (by positivity), Real.rpow_one, one_mul] at this
        exact this
      nlinarith
    refine le_trans (le_of_eq ?_) (hX q hq hqX2 χ t htX hcase)
    congr 1
    unfold CvkAux.primePoly
    refine Finset.sum_congr ?_ ?_
    · ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc, Nat.floor_natCast]
      have hfl := Nat.floor_lt (n := p) (Real.exp_pos ((Real.log X) ^ (3 / 4 : ℝ))).le
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hp3⟩
        exact ⟨⟨hfl.mpr hp3, hp1⟩, hp2⟩
      · rintro ⟨⟨hp1, hp2⟩, hp3⟩
        exact ⟨⟨hp2, hp3⟩, hfl.mp hp1⟩
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
      have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_log hpR.le, Complex.ofReal_natCast]
      have hexp : Complex.exp ((Real.log (p : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hpR, Complex.ofReal_natCast]
      show _ = χ (p : ZMod q) * (p : ℂ) ^ (-(1 + ((-t : ℝ) : ℂ) * Complex.I))
      rw [Complex.cpow_def_of_ne_zero hp0, hlog, mul_div_assoc]
      congr 1
      rw [eq_comm, eq_div_iff hp0]
      conv_lhs => rw [← hexp]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring)
