import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.WheelAndSingular
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.GrhShortIntervalL2

/-!
# Final Assembly for `L-goldbach-kc-deviation-small-prime-grh`

Combines:
1. `WheelAndSingular` (small-`h` trivial bound, wheel parameter choice `z`, and singular-series
   truncation L2 bound `∑_{n ∈ NS} (S n - SV z n)^2 ≪ N * E`),
2. `GrhShortIntervalL2` (GRH short-interval wheel L2 bound `≪ V^3 * N * h * L^2`), and
3. The upstream small-prime comparison theorem (passed as hypothesis `hComp` to avoid importing
   `Main` in helper modules),

to prove Part (i) of `KcDeviationSmallPrimeGrh`, and then deduces Part (ii) from Part (i) via
uniform grid chaining and Markov's inequality.
-/

namespace KcDeviationSmallPrimeGrh

open KcDev.SingularWheel

noncomputable section

private lemma sq_add_add_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private def intSet (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
    (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))

private def Rval (h : ℝ) (sgn : Bool) (n : ℕ) (lo hi : ℝ) (lc rc : Bool) : ℝ :=
  ∑ t ∈ intSet h lo hi lc rc, w t * w (if sgn then n - t else n + t)

private lemma Rval_nonneg (h : ℝ) (sgn : Bool) (n : ℕ) (lo hi : ℝ) (lc rc : Bool) :
    0 ≤ Rval h sgn n lo hi lc rc :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (w_nonneg _)

private lemma S_ge_two_C2 (n : ℕ) : 2 * C2 ≤ S n := by
  rw [S_eq_two_C2_singular]
  have h1 := CentralSelberg.singular_one_le n
  have hC := C2_pos
  nlinarith

private lemma S_nonneg (n : ℕ) : 0 ≤ S n := by
  have h1 := S_ge_two_C2 n
  have hC := C2_pos
  linarith

/-- Part (i) of `KcDeviationSmallPrimeGrh`, assuming GRH and the small-prime comparison bound. -/
theorem part_i_under_grh
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2)
    (hComp :
      let w0 := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
        let Vz := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p);
        (Vz : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let NS0 := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)));
        let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
           (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
        let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
          (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t Vz)));
        (∑ n ∈ NS0, ((∑ t ∈ TS, w0 t * w0 (n - t)) -
          (((Vz : ℝ) / (Nat.totient Vz : ℝ)) * (∑ t ∈ TS', w0 (n - t)))) ^ 2) ≤
          C * N * h ^ 2 * ((Nat.totient Vz : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧
        (∑ n ∈ NS0, ((∑ t ∈ TS, w0 t * w0 (n + t)) -
          (((Vz : ℝ) / (Nat.totient Vz : ℝ)) * (∑ t ∈ TS', w0 (n + t)))) ^ 2) ≤
          C * N * h ^ 2 * ((Nat.totient Vz : ℝ) * Real.log N * Real.log h / h + 1 / z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h → h ≤ Real.sqrt N →
      let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let TS := intSet h lo hi lc rc
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E ∧
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E := by
  rcases hComp with ⟨Ccomp, hCcomp_pos, hComp_main⟩
  rcases grh_short_interval_wheel_l2 hGRH with ⟨Cgrh, hCgrh_pos, hGrh_main⟩
  let Csmall : ℝ := 50000 * Real.exp 18 + 500000
  let Clarge : ℝ := 300 * Ccomp + 3000 * Cgrh + 3 * (40000 * Real.exp 18 + 2000)
  refine ⟨max Csmall Clarge, by positivity, ?_⟩
  intro N h hN hh_lo hh_hi E NS lo hi lc rc hlo hlohi hhi TS
  have hN0 : 0 < N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by nlinarith
  have hM_ge1 : 1 ≤ min (h / (Real.log (3 * N)) ^ 2) (Real.log h) := by
    refine le_min ((one_le_div (by positivity)).mpr hh_lo) ?_
    have hL2 : 2 ≤ Real.log (3 * N) := by
      have h1 : Real.exp 2 ≤ 3 * N := by
        have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      have := Real.log_le_log (Real.exp_pos 2) h1
      rwa [Real.log_exp] at this
    have hh4 : 4 ≤ h := by nlinarith
    have h1 : Real.exp 1 ≤ h := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hE_pos : 0 < E := div_pos one_pos (Real.log_pos (by linarith))
  by_cases hh16 : h < 16
  · have hsm := small_h_part_i hN hh_lo hh_hi hh16 lo hi lc rc hlo hlohi hhi
    have hle : Csmall ≤ max Csmall Clarge := le_max_left _ _
    have hnn : 0 ≤ N * h ^ 2 * E := by positivity
    constructor
    · exact hsm.1.trans (by
        calc Csmall * N * h ^ 2 * E = Csmall * (N * h ^ 2 * E) := by ring
          _ ≤ max Csmall Clarge * (N * h ^ 2 * E) := mul_le_mul_of_nonneg_right hle hnn
          _ = max Csmall Clarge * N * h ^ 2 * E := by ring)
    · exact hsm.2.trans (by
        calc Csmall * N * h ^ 2 * E = Csmall * (N * h ^ 2 * E) := by ring
          _ ≤ max Csmall Clarge * (N * h ^ 2 * E) := mul_le_mul_of_nonneg_right hle hnn
          _ = max Csmall Clarge * N * h ^ 2 * E := by ring)
  · push_neg at hh16
    have hh_half : h ≤ N / 2 := by
      have hN16 : 16 ≤ Real.sqrt N := hh16.trans hh_hi
      have hN256 : 256 ≤ N := by
        have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 16) hN16
        rw [Real.mul_self_sqrt hN0.le] at this
        linarith
      have hsq : Real.sqrt N ≤ N / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      exact hh_hi.trans hsq
    rcases choose_wheel_param hN hh_lo hh_hi hh16 with
      ⟨z, hz2, hVz_logh, _hVz_N, hcomp_err, hgrh_err, hsing_err⟩
    have hz_floor : Nat.floor (z : ℝ) = z := Nat.floor_natCast z
    have hV_eq : (∏ p ∈ (Finset.range (Nat.floor (z : ℝ) + 1)).filter (fun p : ℕ => Nat.Prime p), p) =
        V z := by
      rw [hz_floor]; rfl
    have hComp_app := hComp_main N h (z : ℝ) hh16 hh_half (by exact_mod_cast hz2)
      (by simpa only [hV_eq] using hVz_logh) lo hi lc rc hlo hlohi hhi
    simp only [hV_eq] at hComp_app
    have hGrh_app := hGrh_main N h hN hh16 hh_hi z hz2 hVz_logh lo hi lc rc hlo hlohi hhi
    have hNS_sub : NS ⊆ Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)) :=
      Finset.filter_subset _ _
    let TS' := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
      ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
       (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t (V z))
    have hsing_scaled :
        ∑ n ∈ NS, ((hi - lo) * SV z n - (hi - lo) * S n) ^ 2 ≤
        (40000 * Real.exp 18 + 2000) * N * h ^ 2 * E := by
      have heq : ∑ n ∈ NS, ((hi - lo) * SV z n - (hi - lo) * S n) ^ 2 =
          (hi - lo) ^ 2 * ∑ n ∈ NS, (S n - SV z n) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [heq]
      have hlen_sq : (hi - lo) ^ 2 ≤ h ^ 2 := by nlinarith
      calc
        (hi - lo) ^ 2 * ∑ n ∈ NS, (S n - SV z n) ^ 2
          ≤ h ^ 2 * ((40000 * Real.exp 18 + 2000) * N * E) :=
            mul_le_mul hlen_sq hsing_err (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg h)
        _ = (40000 * Real.exp 18 + 2000) * N * h ^ 2 * E := by ring
    have hcombine : ∀ (sgn : Bool),
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
          (((V z : ℝ) / ((V z).totient : ℝ)) *
            (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2) ≤ 100 * Ccomp * N * h ^ 2 * E →
        (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) *
          (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2) ≤
          1000 * Cgrh * N * h ^ 2 * E →
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2) ≤
          max Csmall Clarge * N * h ^ 2 * E := by
      intro sgn h1 h2
      have hpt : ∀ n ∈ NS,
          ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2 ≤
          3 * ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
            (((V z : ℝ) / ((V z).totient : ℝ)) *
              (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2 +
          3 * (((V z : ℝ) / ((V z).totient : ℝ)) *
            (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2 +
          3 * ((hi - lo) * SV z n - (hi - lo) * S n) ^ 2 := by
        intro n _
        have hdecomp :
            (∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n =
            ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
              (((V z : ℝ) / ((V z).totient : ℝ)) *
                (∑ t ∈ TS', w (if sgn then n - t else n + t)))) +
            (((V z : ℝ) / ((V z).totient : ℝ)) *
              (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) +
            ((hi - lo) * SV z n - (hi - lo) * S n) := by ring
        rw [hdecomp]
        exact sq_add_add_le_three _ _ _
      have hle : Clarge ≤ max Csmall Clarge := le_max_right _ _
      have hnn : 0 ≤ N * h ^ 2 * E := by positivity
      calc
        ∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2
          ≤ ∑ n ∈ NS, (3 * ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
              (((V z : ℝ) / ((V z).totient : ℝ)) *
                (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2 +
            3 * (((V z : ℝ) / ((V z).totient : ℝ)) *
              (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2 +
            3 * ((hi - lo) * SV z n - (hi - lo) * S n) ^ 2) := Finset.sum_le_sum hpt
        _ = 3 * (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) -
              (((V z : ℝ) / ((V z).totient : ℝ)) *
                (∑ t ∈ TS', w (if sgn then n - t else n + t)))) ^ 2) +
            3 * (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) *
              (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2) +
            3 * (∑ n ∈ NS, ((hi - lo) * SV z n - (hi - lo) * S n) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 3 * (100 * Ccomp * N * h ^ 2 * E) +
            3 * (1000 * Cgrh * N * h ^ 2 * E) +
            3 * ((40000 * Real.exp 18 + 2000) * N * h ^ 2 * E) :=
            (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num)))
              (mul_le_mul_of_nonneg_left hsing_scaled (by norm_num)))
        _ = Clarge * (N * h ^ 2 * E) := by dsimp only [Clarge]; ring
        _ ≤ max Csmall Clarge * (N * h ^ 2 * E) := mul_le_mul_of_nonneg_right hle hnn
        _ = max Csmall Clarge * N * h ^ 2 * E := by ring
    have hcomp_m :
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) -
          (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2) ≤
        100 * Ccomp * N * h ^ 2 * E := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)),
              ((∑ t ∈ TS, w t * w (n - t)) -
                (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n - t)))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hNS_sub (fun _ _ _ => sq_nonneg _)
        _ ≤ Ccomp * N * h ^ 2 *
              (((V z).totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ)) := hComp_app.1
        _ ≤ Ccomp * N * h ^ 2 * (100 * E) :=
            mul_le_mul_of_nonneg_left hcomp_err (by positivity)
        _ = 100 * Ccomp * N * h ^ 2 * E := by ring
    have hcomp_p :
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) -
          (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2) ≤
        100 * Ccomp * N * h ^ 2 * E := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)),
              ((∑ t ∈ TS, w t * w (n + t)) -
                (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n + t)))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hNS_sub (fun _ _ _ => sq_nonneg _)
        _ ≤ Ccomp * N * h ^ 2 *
              (((V z).totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ)) := hComp_app.2
        _ ≤ Ccomp * N * h ^ 2 * (100 * E) :=
            mul_le_mul_of_nonneg_left hcomp_err (by positivity)
        _ = 100 * Ccomp * N * h ^ 2 * E := by ring
    have hgrh_m :
        (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n - t)) -
          (hi - lo) * SV z n) ^ 2) ≤ 1000 * Cgrh * N * h ^ 2 * E := by
      calc
        _ ≤ Cgrh * (V z : ℝ) ^ 3 * N * h * (Real.log (3 * N)) ^ 2 := hGrh_app.1
        _ = Cgrh * N * h ^ 2 * ((V z : ℝ) ^ 3 * (Real.log (3 * N)) ^ 2 / h) := by
            field_simp [hh_pos.ne']
        _ ≤ Cgrh * N * h ^ 2 * (1000 * E) :=
            mul_le_mul_of_nonneg_left hgrh_err (by positivity)
        _ = 1000 * Cgrh * N * h ^ 2 * E := by ring
    have hgrh_p :
        (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n + t)) -
          (hi - lo) * SV z n) ^ 2) ≤ 1000 * Cgrh * N * h ^ 2 * E := by
      calc
        _ ≤ Cgrh * (V z : ℝ) ^ 3 * N * h * (Real.log (3 * N)) ^ 2 := hGrh_app.2
        _ = Cgrh * N * h ^ 2 * ((V z : ℝ) ^ 3 * (Real.log (3 * N)) ^ 2 / h) := by
            field_simp [hh_pos.ne']
        _ ≤ Cgrh * N * h ^ 2 * (1000 * E) :=
            mul_le_mul_of_nonneg_left hgrh_err (by positivity)
        _ = 1000 * Cgrh * N * h ^ 2 * E := by ring
    exact ⟨by simpa using hcombine true (by simpa using hcomp_m) (by simpa using hgrh_m),
      by simpa using hcombine false (by simpa using hcomp_p) (by simpa using hgrh_p)⟩

open Classical in
/-- Deduction of Part (ii) (uniform exceptional-set bound) from Part (i) via grid chaining. -/
theorem part_ii_from_part_i
    {C1 N h : ℝ} (hC1 : 0 < C1) (hN : 3 ≤ N)
    (hh_lo : (Real.log (3 * N)) ^ 2 ≤ h) (hh_hi : h ≤ Real.sqrt N)
    (hPart1 :
      let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let TS := intSet h lo hi lc rc
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C1 * N * h ^ 2 * E ∧
        (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C1 * N * h ^ 2 * E) :
    let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
    ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
      ((NS.filter (fun n : ℕ =>
        ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
          (let TS := intSet h lo hi lc rc
           |(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
           |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n))).card : ℝ) ≤
        (160 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * N * E := by
  intro E NS ϑ hϑ0 hϑ1
  have hN0 : 0 < N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by nlinarith
  have hC2_pos : 0 < C2 := C2_pos
  set K : ℕ := Nat.ceil (8 / ϑ)
  have hK_ge : (8 / ϑ : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by
    have : (0 : ℝ) < 8 / ϑ := by positivity
    linarith
  have hK_lt : (K : ℝ) < 8 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 10 / ϑ := by
    push_cast
    have h2 : (2 : ℝ) ≤ 2 / ϑ := by
      rw [le_div_iff₀ hϑ0]; nlinarith
    have h10 : 8 / ϑ + 2 / ϑ = 10 / ϑ := by ring
    linarith
  let x : ℕ → ℝ := fun j => (j : ℝ) * h / (K : ℝ)
  let δ : ℝ := h / (K : ℝ)
  have hδ_pos : 0 < δ := div_pos hh_pos hK_pos_real
  have hδ_le : δ ≤ ϑ * h / 8 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hK_pos_real (by norm_num : (0 : ℝ) < 8)]
    have h1 : 8 ≤ (K : ℝ) * ϑ := (div_le_iff₀ hϑ0).mp hK_ge
    nlinarith
  let BadGrid : ℕ → Bool → Bool → Finset ℕ := fun j rc sgn =>
    NS.filter (fun n => |Rval h sgn n 0 (x j) true rc - x j * S n| > (ϑ / 4) * h * S n)
  let Exc : Finset ℕ := NS.filter (fun n : ℕ =>
    ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      (|Rval h true n lo hi lc rc - (hi - lo) * S n| > ϑ * h * S n ∨
       |Rval h false n lo hi lc rc - (hi - lo) * S n| > ϑ * h * S n))
  -- Step 1: Every exceptional n belongs to BadGrid j rc sgn for some j ≤ K, rc, sgn
  let BigUnion : Finset ℕ :=
    (Finset.range (K + 1)).biUnion fun j =>
      ((BadGrid j true true ∪ BadGrid j true false) ∪
       (BadGrid j false true ∪ BadGrid j false false))
  have hExc_sub : Exc ⊆ BigUnion := by
    intro n hn
    by_contra hnot
    have hnNS : n ∈ NS := (Finset.mem_filter.mp hn).1
    have hgood : ∀ j ≤ K, ∀ rc sgn : Bool,
        |Rval h sgn n 0 (x j) true rc - x j * S n| ≤ (ϑ / 4) * h * S n := by
      intro j hj rc sgn
      by_contra hbad
      push_neg at hbad
      have hmem_bg : n ∈ BadGrid j rc sgn := Finset.mem_filter.mpr ⟨hnNS, hbad⟩
      have hmem_u : n ∈ BigUnion := by
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        cases rc <;> cases sgn <;> simp [hmem_bg]
      exact hnot hmem_u
    rcases (Finset.mem_filter.mp hn).2 with ⟨lo, hi, lc, rc, hlo, hlohi, hhi, hfail⟩
    have hSn_nn : 0 ≤ S n := S_nonneg n
    have hhi_nn : 0 ≤ hi := hlo.trans hlohi
    have hθhS_nn : 0 ≤ ϑ * h * S n := by positivity
    have hgood_any : ∀ sgn : Bool,
        |Rval h sgn n lo hi lc rc - (hi - lo) * S n| ≤ ϑ * h * S n := by
      intro sgn
      rw [abs_le]
      constructor
      · -- Lower bound: -(ϑ * h * S n) ≤ Rval - (hi - lo) * S n
        by_cases hshort : hi - lo ≤ ϑ * h
        · have hRnn := Rval_nonneg h sgn n lo hi lc rc
          have h1 : (hi - lo) * S n ≤ ϑ * h * S n :=
            mul_le_mul_of_nonneg_right hshort hSn_nn
          linarith
        · push_neg at hshort
          set a' : ℕ := Nat.ceil (lo * (K : ℝ) / h)
          set b' : ℕ := Nat.floor (hi * (K : ℝ) / h)
          have hlo_a' : lo ≤ x a' := by
            dsimp only [x]
            rw [le_div_iff₀ hK_pos_real]
            have h1 : lo * (K : ℝ) / h ≤ (a' : ℝ) := Nat.le_ceil _
            have h2 := (div_le_iff₀ hh_pos).mp h1
            linarith
          have ha'_le : x a' ≤ lo + δ := by
            dsimp only [x, δ]
            have h1 : (a' : ℝ) ≤ lo * (K : ℝ) / h + 1 :=
              (Nat.ceil_lt_add_one (by positivity)).le
            have h2 : (a' : ℝ) * h ≤ lo * (K : ℝ) + h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [div_le_iff₀ hK_pos_real]
            calc (a' : ℝ) * h ≤ lo * (K : ℝ) + h := h2
              _ = (lo + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
          have hb'_le_hi : x b' ≤ hi := by
            dsimp only [x]
            rw [div_le_iff₀ hK_pos_real]
            have h1 : (b' : ℝ) ≤ hi * (K : ℝ) / h := Nat.floor_le (by positivity)
            have h2 := (le_div_iff₀ hh_pos).mp h1
            linarith
          have hhi_b' : hi - δ ≤ x b' := by
            dsimp only [x, δ]
            have h1 : hi * (K : ℝ) / h - 1 ≤ (b' : ℝ) := by
              linarith [Nat.lt_floor_add_one (hi * (K : ℝ) / h)]
            have h2 : hi * (K : ℝ) - h ≤ (b' : ℝ) * h := by
              have := mul_le_mul_of_nonneg_right h1 hh_pos.le
              rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
            rw [le_div_iff₀ hK_pos_real]
            calc (hi - h / (K : ℝ)) * (K : ℝ) = hi * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
              _ ≤ (b' : ℝ) * h := h2
          have ha'_le_K : a' ≤ K := by
            refine Nat.ceil_le.mpr ?_
            rw [div_le_iff₀ hh_pos]
            have : lo ≤ h := hlohi.trans hhi
            nlinarith
          have hb'_le_K : b' ≤ K := by
            refine Nat.floor_le_of_le ?_
            rw [div_le_iff₀ hh_pos]
            nlinarith
          have hxa'_lt_xb' : x a' < x b' := by linarith
          have hsub1 : intSet h 0 (x a') true true ⊆ intSet h 0 (x b') true false := by
            intro t ht
            simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
            exact ⟨ht.1, ht.2.1, lt_of_le_of_lt ht.2.2 hxa'_lt_xb'⟩
          have hsub2 : intSet h 0 (x b') true false \ intSet h 0 (x a') true true ⊆
              intSet h lo hi lc rc := by
            intro t ht
            rw [Finset.mem_sdiff] at ht
            simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
            have ht_gt : x a' < (t : ℝ) := by
              by_contra hle
              push_neg at hle
              exact ht.2 ⟨ht.1.1, ht.1.2.1, hle⟩
            refine ⟨ht.1.1, ?_, ?_⟩
            · cases lc <;> simp <;> linarith
            · cases rc <;> simp <;> linarith
          have hR_ge : Rval h sgn n 0 (x b') true false - Rval h sgn n 0 (x a') true true ≤
              Rval h sgn n lo hi lc rc := by
            dsimp only [Rval]
            rw [← Finset.sum_sdiff hsub1]
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => w t * w (if sgn then n - t else n + t)) hsub2
              (fun t _ _ => mul_nonneg (w_nonneg t) (w_nonneg (if sgn then n - t else n + t)))
            linarith
          have hgb := (abs_le.mp (hgood b' hb'_le_K false sgn)).1
          have hga := (abs_le.mp (hgood a' ha'_le_K true sgn)).2
          have hdiff : (hi - lo) - (x b' - x a') ≤ 2 * δ := by linarith
          have hdiff_S : ((hi - lo) - (x b' - x a')) * S n ≤ (2 * δ) * S n :=
            mul_le_mul_of_nonneg_right hdiff hSn_nn
          have h2δ_S : (2 * δ) * S n ≤ (ϑ / 4) * h * S n :=
            mul_le_mul_of_nonneg_right (by linarith) hSn_nn
          have hexp : ((hi - lo) - (x b' - x a')) * S n =
              (hi - lo) * S n - x b' * S n + x a' * S n := by ring
          linarith
      · -- Upper bound: Rval - (hi - lo) * S n ≤ ϑ * h * S n
        set a : ℕ := Nat.floor (lo * (K : ℝ) / h)
        set b : ℕ := Nat.ceil (hi * (K : ℝ) / h)
        have hxa_le_lo : x a ≤ lo := by
          dsimp only [x]
          rw [div_le_iff₀ hK_pos_real]
          have h1 : (a : ℝ) ≤ lo * (K : ℝ) / h := Nat.floor_le (by positivity)
          have h2 := (le_div_iff₀ hh_pos).mp h1
          linarith
        have hlo_xa : lo - δ ≤ x a := by
          dsimp only [x, δ]
          have h1 : lo * (K : ℝ) / h - 1 ≤ (a : ℝ) := by
            linarith [Nat.lt_floor_add_one (lo * (K : ℝ) / h)]
          have h2 : lo * (K : ℝ) - h ≤ (a : ℝ) * h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [sub_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [le_div_iff₀ hK_pos_real]
          calc (lo - h / (K : ℝ)) * (K : ℝ) = lo * (K : ℝ) - h := by field_simp [hK_pos_real.ne']
            _ ≤ (a : ℝ) * h := h2
        have hhi_le_xb : hi ≤ x b := by
          dsimp only [x]
          rw [le_div_iff₀ hK_pos_real]
          have h1 : hi * (K : ℝ) / h ≤ (b : ℝ) := Nat.le_ceil _
          have h2 := (div_le_iff₀ hh_pos).mp h1
          linarith
        have hxb_le : x b ≤ hi + δ := by
          dsimp only [x, δ]
          have h1 : (b : ℝ) ≤ hi * (K : ℝ) / h + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have h2 : (b : ℝ) * h ≤ hi * (K : ℝ) + h := by
            have := mul_le_mul_of_nonneg_right h1 hh_pos.le
            rwa [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this
          rw [div_le_iff₀ hK_pos_real]
          calc (b : ℝ) * h ≤ hi * (K : ℝ) + h := h2
            _ = (hi + h / (K : ℝ)) * (K : ℝ) := by field_simp [hK_pos_real.ne']
        have ha_le_K : a ≤ K := by
          refine Nat.floor_le_of_le ?_
          rw [div_le_iff₀ hh_pos]
          have : lo ≤ h := hlohi.trans hhi
          nlinarith
        have hb_le_K : b ≤ K := by
          refine Nat.ceil_le.mpr ?_
          rw [div_le_iff₀ hh_pos]
          nlinarith
        have hxa_le_xb : x a ≤ x b := by linarith
        have hsub1 : intSet h 0 (x a) true false ⊆ intSet h 0 (x b) true true := by
          intro t ht
          simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
          exact ⟨ht.1, ht.2.1, le_trans (le_of_lt ht.2.2) hxa_le_xb⟩
        have hsub2 : intSet h lo hi lc rc ⊆
            intSet h 0 (x b) true true \ intSet h 0 (x a) true false := by
          intro t ht
          rw [Finset.mem_sdiff]
          simp only [intSet, Finset.mem_filter, ↓reduceIte, Bool.false_eq_true] at ht ⊢
          have ht_ge_lo : lo ≤ (t : ℝ) := by
            cases lc <;> simp at ht <;> linarith
          have ht_le_hi : (t : ℝ) ≤ hi := by
            cases rc <;> simp at ht <;> linarith
          refine ⟨⟨ht.1, by linarith, by linarith⟩, ?_⟩
          intro hbad
          linarith [hbad.2.2]
        have hR_le : Rval h sgn n lo hi lc rc ≤
            Rval h sgn n 0 (x b) true true - Rval h sgn n 0 (x a) true false := by
          dsimp only [Rval]
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => w t * w (if sgn then n - t else n + t)) hsub2
            (fun t _ _ => mul_nonneg (w_nonneg t) (w_nonneg (if sgn then n - t else n + t)))
          rw [← Finset.sum_sdiff hsub1]
          linarith
        have hgb := (abs_le.mp (hgood b hb_le_K true sgn)).2
        have hga := (abs_le.mp (hgood a ha_le_K false sgn)).1
        have hdiff : (x b - x a) - (hi - lo) ≤ 2 * δ := by linarith
        have hdiff_S : ((x b - x a) - (hi - lo)) * S n ≤ (2 * δ) * S n :=
          mul_le_mul_of_nonneg_right hdiff hSn_nn
        have h2δ_S : (2 * δ) * S n ≤ (ϑ / 4) * h * S n :=
          mul_le_mul_of_nonneg_right (by linarith) hSn_nn
        have hexp : ((x b - x a) - (hi - lo)) * S n =
            x b * S n - x a * S n - (hi - lo) * S n := by ring
        linarith
    rcases hfail with hfail_m | hfail_p
    · linarith [hgood_any true]
    · linarith [hgood_any false]
  -- Step 2: Markov bound on each BadGrid j rc sgn
  have hBad_card : ∀ j ∈ Finset.range (K + 1), ∀ rc sgn : Bool,
      ((BadGrid j rc sgn).card : ℝ) ≤ (4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * N * E := by
    intro j hj rc sgn
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hxj0 : 0 ≤ x j := by dsimp only [x]; positivity
    have hxj_le : x j ≤ h := by
      dsimp only [x]
      rw [div_le_iff₀ hK_pos_real]
      have hjr : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
      nlinarith
    have hL2_pair := hPart1 0 (x j) true rc le_rfl hxj0 hxj_le
    have hL2 : ∑ n ∈ NS, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 ≤ C1 * N * h ^ 2 * E := by
      cases sgn
      · simpa only [Rval, Bool.false_eq_true, ↓reduceIte, sub_zero] using hL2_pair.2
      · simpa only [Rval, ↓reduceIte, sub_zero] using hL2_pair.1
    have hthr_pos : 0 < (C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2 := by positivity
    have hmarkov : ((BadGrid j rc sgn).card : ℝ) * ((C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2) ≤
        C1 * N * h ^ 2 * E := by
      calc
        ((BadGrid j rc sgn).card : ℝ) * ((C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2)
          = ∑ _n ∈ BadGrid j rc sgn, ((C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ BadGrid j rc sgn, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hgt : (ϑ / 4) * h * S n < |Rval h sgn n 0 (x j) true rc - x j * S n| :=
              (Finset.mem_filter.mp hn).2
            have hS2 := S_ge_two_C2 n
            have h1 : (C2 / 2) * ϑ * h ≤ (ϑ / 4) * h * S n := by nlinarith
            have h2 : (C2 / 2) * ϑ * h ≤ |Rval h sgn n 0 (x j) true rc - x j * S n| := by linarith
            have h3 := pow_le_pow_left₀ (by positivity) h2 2
            rw [sq_abs] at h3
            linarith [show ((C2 / 2) * ϑ * h) ^ 2 = (C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2 by ring]
        _ ≤ ∑ n ∈ NS, (Rval h sgn n 0 (x j) true rc - x j * S n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ C1 * N * h ^ 2 * E := hL2
    rw [← le_div_iff₀ hthr_pos] at hmarkov
    calc
      ((BadGrid j rc sgn).card : ℝ)
        ≤ C1 * N * h ^ 2 * E / ((C2 ^ 2 / 4) * ϑ ^ 2 * h ^ 2) := hmarkov
      _ = (4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * N * E := by
          field_simp [hC2_pos.ne', hϑ0.ne', hh_pos.ne']
  -- Step 3: Union bound over 4 * (K + 1) sets
  have hcard_union : (BigUnion.card : ℝ) ≤
      ∑ j ∈ Finset.range (K + 1),
        (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
         ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := by
    have hnat : BigUnion.card ≤ ∑ j ∈ Finset.range (K + 1),
        ((BadGrid j true true).card + (BadGrid j true false).card +
         (BadGrid j false true).card + (BadGrid j false false).card) := by
      calc
        BigUnion.card
          ≤ ∑ j ∈ Finset.range (K + 1),
              (((BadGrid j true true ∪ BadGrid j true false) ∪
                (BadGrid j false true ∪ BadGrid j false false)).card) :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range (K + 1),
              ((BadGrid j true true).card + (BadGrid j true false).card +
               (BadGrid j false true).card + (BadGrid j false false).card) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := Finset.card_union_le (BadGrid j true true ∪ BadGrid j true false)
              (BadGrid j false true ∪ BadGrid j false false)
            have h2 := Finset.card_union_le (BadGrid j true true) (BadGrid j true false)
            have h3 := Finset.card_union_le (BadGrid j false true) (BadGrid j false false)
            omega
    exact_mod_cast hnat
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    have hM_ge1 : 1 ≤ min (h / (Real.log (3 * N)) ^ 2) (Real.log h) := by
      refine le_min ((one_le_div (by positivity)).mpr hh_lo) ?_
      have hL2 : 2 ≤ Real.log (3 * N) := by
        have h1 : Real.exp 2 ≤ 3 * N := by
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith
        have := Real.log_le_log (Real.exp_pos 2) h1
        rwa [Real.log_exp] at this
      have hh4 : 4 ≤ h := by nlinarith
      have h1 : Real.exp 1 ≤ h := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    exact (div_pos one_pos (Real.log_pos (by linarith))).le
  have hExc_card : (Exc.card : ℝ) ≤ (BigUnion.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hExc_sub
  calc
    (Exc.card : ℝ) ≤ (BigUnion.card : ℝ) := hExc_card
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          (((BadGrid j true true).card : ℝ) + ((BadGrid j true false).card : ℝ) +
           ((BadGrid j false true).card : ℝ) + ((BadGrid j false false).card : ℝ)) := hcard_union
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * N * E)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        linarith [hBad_card j hj true true, hBad_card j hj true false,
          hBad_card j hj false true, hBad_card j hj false false]
    _ = ((K + 1 : ℕ) : ℝ) * (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * N * E)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (10 / ϑ) * (4 * ((4 * C1 / C2 ^ 2) * (1 / ϑ ^ 2) * N * E)) :=
        mul_le_mul_of_nonneg_right hK1_le (by positivity)
    _ = (160 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * N * E := by
        field_simp [hC2_pos.ne', hϑ0.ne']; ring

/-- Full theorem `KcDeviationSmallPrimeGrh`, parameterized by GRH and small-prime comparison. -/
theorem kc_deviation_small_prime_grh_main
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2)
    (hComp :
      let w0 := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
        let Vz := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p);
        (Vz : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let NS0 := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N)));
        let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
           (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
        let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
          (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
            (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t Vz)));
        (∑ n ∈ NS0, ((∑ t ∈ TS, w0 t * w0 (n - t)) -
          (((Vz : ℝ) / (Nat.totient Vz : ℝ)) * (∑ t ∈ TS', w0 (n - t)))) ^ 2) ≤
          C * N * h ^ 2 * ((Nat.totient Vz : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧
        (∑ n ∈ NS0, ((∑ t ∈ TS, w0 t * w0 (n + t)) -
          (((Vz : ℝ) / (Nat.totient Vz : ℝ)) * (∑ t ∈ TS', w0 (n + t)))) ^ 2) ≤
          C * N * h ^ 2 * ((Nat.totient Vz : ℝ) * Real.log N * Real.log h / h + 1 / z)) :
    (by
      classical
      exact
        let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
        let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1;
        let C2 := ∏' p : ℕ, twin p;
        let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2);
        ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 3 ≤ N → (Real.log (3 * N)) ^ 2 ≤ h → h ≤ Real.sqrt N →
          let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h));
          let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n));
          (∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
            let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
              ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
               (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
            (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E ∧
            (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤ C * N * h ^ 2 * E) ∧
          (∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 →
            ((NS.filter (fun n : ℕ =>
              ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
                (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
                  ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
                   (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
                 (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨
                  |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤
            C * (1 / ϑ ^ 3) * N * E)) := by
  classical
  rcases part_i_under_grh hGRH hComp with ⟨C1, hC1_pos, hP1⟩
  let C : ℝ := max C1 (160 * C1 / C2 ^ 2)
  have hC2_pos : 0 < C2 := C2_pos
  refine ⟨C, lt_of_lt_of_le hC1_pos (le_max_left _ _), ?_⟩
  intro N h hN hh_lo hh_hi
  have hN0 : 0 < N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by nlinarith
  have hE_nn : 0 ≤ 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h)) := by
    have hM_ge1 : 1 ≤ min (h / (Real.log (3 * N)) ^ 2) (Real.log h) := by
      refine le_min ((one_le_div (by positivity)).mpr hh_lo) ?_
      have hL2 : 2 ≤ Real.log (3 * N) := by
        have h1 : Real.exp 2 ≤ 3 * N := by
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith
        have := Real.log_le_log (Real.exp_pos 2) h1
        rwa [Real.log_exp] at this
      have hh4 : 4 ≤ h := by nlinarith
      have h1 : Real.exp 1 ≤ h := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    exact (div_pos one_pos (Real.log_pos (by linarith))).le
  constructor
  · intro lo hi lc rc hlo hlohi hhi
    have h1 := hP1 N h hN hh_lo hh_hi lo hi lc rc hlo hlohi hhi
    have hle : C1 ≤ C := le_max_left _ _
    have hnn : 0 ≤ N * h ^ 2 *
        (1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))) := by positivity
    constructor
    · exact h1.1.trans (by
        calc C1 * N * h ^ 2 * _ = C1 * (N * h ^ 2 * _) := by ring
          _ ≤ C * (N * h ^ 2 * _) := mul_le_mul_of_nonneg_right hle hnn
          _ = C * N * h ^ 2 * _ := by ring)
    · exact h1.2.trans (by
        calc C1 * N * h ^ 2 * _ = C1 * (N * h ^ 2 * _) := by ring
          _ ≤ C * (N * h ^ 2 * _) := mul_le_mul_of_nonneg_right hle hnn
          _ = C * N * h ^ 2 * _ := by ring)
  · intro ϑ hϑ0 hϑ1
    let E0 : ℝ := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))
    have h2 := part_ii_from_part_i hC1_pos hN hh_lo hh_hi (hP1 N h hN hh_lo hh_hi) ϑ hϑ0 hϑ1
    have hle : 160 * C1 / C2 ^ 2 ≤ C := le_max_right _ _
    have hnn : 0 ≤ (1 / ϑ ^ 3) * N * E0 := by positivity
    exact h2.trans (by
      calc (160 * C1 / C2 ^ 2) * (1 / ϑ ^ 3) * N * E0
          = (160 * C1 / C2 ^ 2) * ((1 / ϑ ^ 3) * N * E0) := by ring
        _ ≤ C * ((1 / ϑ ^ 3) * N * E0) := mul_le_mul_of_nonneg_right hle hnn
        _ = C * (1 / ϑ ^ 3) * N * E0 := by ring)

end

end KcDeviationSmallPrimeGrh
