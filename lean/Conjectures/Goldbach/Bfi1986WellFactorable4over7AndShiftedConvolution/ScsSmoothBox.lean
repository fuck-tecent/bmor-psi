import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSmoothHypAvg

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Smooth-`q'` Dyadic Hyperbola Reduction (`ScsSmoothHyperbola`).

Reduces `|∑_{n ≤ x} τ₃(n) d(n + h) - Main_Q|` to `O_ε(x^(8/9 + ε))` plus
smooth symmetric dyadic boxes `scsSmoothBoxErr h p` (`p : ScsSmoothBoxParams x h`) with:
- `g ∣ h`, `1 ≤ g`, `1 ≤ j ≤ g^2`, `g * j < x^(1/9)`,
- `1 ≤ A ≤ B ≤ C`, `1 ≤ Q₀ ≤ 8 √x / g`,
- `x^(8/9) < A * B * C ≤ 16 * (x / (g * j))`, `x^(8/9) < A * B * Q₀`,
- `W_q(t) = scsDyadW0 t * scsHypW (α_q * t)` with `0 ≤ α_q ≤ 1` (`O(1)` derivatives — ZERO `scsTopW`!).
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology ContDiff

/-! ### 1. Smooth Box Parameters & Box Error Definition -/

/-- Parameters of a surviving smooth symmetric dyadic box after `(g, j)`, `q'`, and `(a, b, c)` splitting. -/
structure ScsSmoothBoxParams (x : ℝ) (h : ℕ) where
  g : ℕ
  j : ℕ
  isSum2 : Bool
  A : ℝ
  B : ℝ
  C : ℝ
  Q₀ : ℝ
  α_q : ℝ
  hg_dvd : g ∣ h
  hg_pos : 1 ≤ g
  hj_pos : 1 ≤ j
  hj_le : j ≤ g ^ 2
  hgj_lt : ((g * j : ℕ) : ℝ) < x ^ ((1 : ℝ) / 9)
  hA_ge : 1 ≤ A
  hAB : A ≤ B
  hBC : B ≤ C
  hQ₀_ge : 1 ≤ Q₀
  hQ₀_le : (g : ℝ) * Q₀ ≤ 8 * Real.sqrt x
  hα_nn : 0 ≤ α_q
  hα_le : α_q ≤ 1
  hABC_hi : A * B * C ≤ 16 * (x / ((g * j : ℕ) : ℝ))
  hABC_lo : x ^ ((8 : ℝ) / 9) < A * B * C
  hABQ_lo : x ^ ((8 : ℝ) / 9) < A * B * Q₀

def ScsSmoothBoxParams.h₁ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) : ℕ := h / p.g
def ScsSmoothBoxParams.Z₀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) : ℝ := x / ((p.g * p.j : ℕ) : ℝ)
def ScsSmoothBoxParams.P {x : ℝ} {h : ℕ} (_p : ScsSmoothBoxParams x h) : ℝ := x ^ ((1 : ℝ) / 9)
def ScsSmoothBoxParams.Wq {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) : ℝ → ℝ :=
  fun t => scsDyadW0 t * scsHypW (p.α_q * t)

/-- Raw smooth symmetric dyadic box error (for arbitrary `(A, B, C, Q₀, W_q)`). -/
def scsSmoothBoxErrRaw (h₁ j : ℕ) (isSum2 : Bool) (x Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ) : ℝ :=
  ∑ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
    W_q ((q' : ℝ) / Q₀) *
      ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / A) *
          ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
              scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))

/-- Smooth dyadic box error for a structured parameter package `p : ScsSmoothBoxParams x h`. -/
def scsSmoothBoxErr (h : ℕ) {x : ℝ} (p : ScsSmoothBoxParams x h) : ℝ :=
  scsSmoothBoxErrRaw p.h₁ p.j p.isSum2 x p.Z₀ p.P p.A p.B p.C p.Q₀ p.Wq

/-! ### 2. Permutation Symmetry, Vanishing, Trivial `A*B*C` Bound, and 1D TV Bound -/

theorem scsSmoothBoxErrRaw_perm_sort (h₁ j : ℕ) (isSum2 : Bool) (x Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ) :
    ∃ A' B' C' : ℝ, A' ≤ B' ∧ B' ≤ C' ∧
      ({A', B', C'} : Multiset ℝ) = {A, B, C} ∧
      scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P A B C Q₀ W_q =
        scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P A' B' C' Q₀ W_q := by
  have hsym_BC : ∀ X Y Z : ℝ,
      scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P X Y Z Q₀ W_q =
        scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P X Z Y Q₀ W_q := by
    intro X Y Z; unfold scsSmoothBoxErrRaw
    refine Finset.sum_congr rfl fun q' _ => congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    have hmul : a * b * c = a * c * b := by ring
    have hbc : b * c = c * b := mul_comm b c
    rw [hmul, hbc]; ring
  have hsym_AB : ∀ X Y Z : ℝ,
      scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P X Y Z Q₀ W_q =
        scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P Y X Z Q₀ W_q := by
    intro X Y Z; unfold scsSmoothBoxErrRaw
    refine Finset.sum_congr rfl fun q' hq' => congrArg _ ?_
    have hcop_hq : q'.Coprime h₁ := (Finset.mem_filter.mp hq').2.1
    have hrew : ∀ (U V : ℝ),
        (∑ a ∈ (Finset.Icc 1 ⌊2 * U⌋₊).filter (fun a => a.Coprime q'),
          scsDyadW0 ((a : ℝ) / U) *
            ∑ b ∈ Finset.Icc 1 ⌊2 * V⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * Z⌋₊,
              scsDyadW0 ((b : ℝ) / V) * scsDyadW0 ((c : ℝ) / Z) *
                scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
        ∑ a ∈ Finset.Icc 1 ⌊2 * U⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * V⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * Z⌋₊,
          scsDyadW0 ((a : ℝ) / U) * scsDyadW0 ((b : ℝ) / V) * scsDyadW0 ((c : ℝ) / Z) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (a * b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := fun U V => by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.Coprime q'
      · rw [ite_eq_left_iff.mpr (fun h => (h ha).elim)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        have hcop_iff : (a * b * c).Coprime q' ↔ (b * c).Coprime q' := by
          rw [mul_assoc]; exact ⟨fun h => h.coprime_dvd_left (dvd_mul_left (b * c) a), fun h => ha.mul_left h⟩
        simp only [hcop_iff]; ring
      · rw [ite_eq_right_iff.mpr (fun h => (ha h).elim)]; symm
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        have hndvd : ¬ q' ∣ j * (a * b * c) + h₁ := by
          intro hdvd; apply ha; rw [Nat.coprime_iff_gcd_eq_one]
          have hd1 : Nat.gcd a q' ∣ h₁ := (Nat.dvd_add_right
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q') b) c) j)).mp
            ((Nat.gcd_dvd_right a q').trans hdvd)
          have hd2 : Nat.gcd a q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right a q') hd1
          rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
        have hncop : ¬ (a * b * c).Coprime q' := fun h => ha (h.coprime_dvd_left ⟨b * c, by ring⟩)
        simp [hndvd, hncop]
    rw [hrew X Y, hrew Y X, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hmul : a * b * c = b * a * c := by ring
    rw [hmul]; ring
  by_cases hAB : A ≤ B
  · by_cases hBC : B ≤ C
    · exact ⟨A, B, C, hAB, hBC, rfl, rfl⟩
    · have hCB : C ≤ B := le_of_not_ge hBC
      by_cases hAC : A ≤ C
      · refine ⟨A, C, B, hAC, hCB, ?_, hsym_BC A B C⟩
        ext t; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      · have hCA : C ≤ A := le_of_not_ge hAC
        refine ⟨C, A, B, hCA, hAB, ?_, (hsym_BC A B C).trans (hsym_AB A C B)⟩
        ext t; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
  · have hBA : B ≤ A := le_of_not_ge hAB
    by_cases hAC : A ≤ C
    · refine ⟨B, A, C, hBA, hAC, ?_, hsym_AB A B C⟩
      ext t; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    · have hCA : C ≤ A := le_of_not_ge hAC
      by_cases hBC : B ≤ C
      · refine ⟨B, C, A, hBC, hCA, ?_, (hsym_AB A B C).trans (hsym_BC B A C)⟩
        ext t; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
      · have hCB : C ≤ B := le_of_not_ge hBC
        refine ⟨C, B, A, hCB, hBA, ?_, ((hsym_AB A B C).trans (hsym_BC B A C)).trans (hsym_AB B C A)⟩
        ext t; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring

theorem scsSmoothBoxErrRaw_eq_zero_of_large {h₁ j : ℕ} {isSum2 : Bool} {x Z₀ P A B C Q₀ : ℝ} {W_q : ℝ → ℝ}
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hlarge : 8 * Z₀ < A * B * C) :
    scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P A B C Q₀ W_q = 0 := by
  unfold scsSmoothBoxErrRaw
  refine Finset.sum_eq_zero fun q' _ => ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  by_cases ha : (a : ℝ) / A ≤ 1 / 2
  · rw [scsDyadW0_zero_of_le_half ha, zero_mul]
  · push Not at ha
    rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    by_cases hb : (b : ℝ) / B ≤ 1 / 2
    · refine Finset.sum_eq_zero fun c _ => by rw [scsDyadW0_zero_of_le_half hb, zero_mul, zero_mul, zero_mul, zero_mul]
    · push Not at hb
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : (c : ℝ) / C ≤ 1 / 2
      · rw [scsDyadW0_zero_of_le_half hc, mul_zero, zero_mul, zero_mul, zero_mul]
      · push Not at hc
        have ha' : A / 2 < (a : ℝ) := by have := (lt_div_iff₀ hA).mp ha; linarith
        have hb' : B / 2 < (b : ℝ) := by have := (lt_div_iff₀ hB).mp hb; linarith
        have hc' : C / 2 < (c : ℝ) := by have := (lt_div_iff₀ hC).mp hc; linarith
        have hprod : Z₀ < ((a * b * c : ℕ) : ℝ) := by
          have h1 : (A / 2) * (B / 2) * (C / 2) < (a : ℝ) * (b : ℝ) * (c : ℝ) :=
            mul_lt_mul (mul_lt_mul ha' hb'.le (by positivity) (by positivity)) hc'.le (by positivity) (by positivity)
          push_cast; linarith
        have h1 : 1 ≤ ((a * b * c : ℕ) : ℝ) / Z₀ := (one_le_div hZ₀).mpr hprod.le
        rw [scsCutP_zero_of_one_le hP h1, mul_zero, zero_mul, zero_mul]

/-- Trivial divisor bound killing any box with `A * B * C ≤ x^(8/9)` (when `A * B * C ≤ 16 * Z₀`, `j * Z₀ ≤ x`, `h₁ ≤ x`). -/
theorem scsSmoothBoxErrRaw_le_triv_ABC {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 100) :
    ∃ C_abc : ℝ, 0 < C_abc ∧
      ∀ (h₁ j : ℕ) (isSum2 : Bool) (x Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ),
        2 ^ 18 ≤ x → 1 ≤ h₁ → (h₁ : ℝ) ≤ x → 1 ≤ j → 0 < Z₀ → (j : ℝ) * Z₀ ≤ x →
        1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ Q₀ → Q₀ ≤ 8 * Real.sqrt x →
        A * B * C ≤ 16 * Z₀ → A * B * C ≤ x ^ ((8 : ℝ) / 9) →
        (∀ t, 0 ≤ W_q t ∧ W_q t ≤ 1) →
        |scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P A B C Q₀ W_q| ≤ C_abc * x ^ ((8 : ℝ) / 9 + 3 * δ) := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  have hlog : ∃ C_l : ℝ, 0 < C_l ∧ ∀ x : ℝ, 2 ≤ x → 1 + Real.log (16 * Real.sqrt x) ≤ C_l * x ^ δ := by
    refine ⟨10 + 2 / δ, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have h1 : Real.log (16 * Real.sqrt x) ≤ Real.log 16 + Real.log x := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx_pos).ne', Real.log_sqrt hx_pos.le]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
    have h16 : Real.log 16 ≤ 9 := by
      calc Real.log 16 = Real.log (2 ^ 4) := by norm_num
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 4 * (2 - 1) := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        _ = 4 := by norm_num
        _ ≤ 9 := by norm_num
    have hlg : Real.log x ≤ (1 / δ) * x ^ δ := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < x ^ δ by positivity)
      rw [Real.log_rpow hx_pos] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
      have hcan : (1 / δ) * (δ * Real.log x) = Real.log x := by field_simp [hδ.ne']
      have hpos : 0 < 1 / δ := by positivity
      linarith
    have hge1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have hpos : 0 < 1 / δ := by positivity
    have h2d : 2 / δ = 2 * (1 / δ) := by ring
    calc 1 + Real.log (16 * Real.sqrt x) ≤ 10 + (1 / δ) * x ^ δ := by linarith
      _ ≤ (10 + 2 / δ) * x ^ δ := by rw [h2d]; nlinarith
  obtain ⟨C_l, hCl_pos, hCl⟩ := hlog
  refine ⟨2048 * C_d * C_l + 2048 * C_d, by positivity,
    fun h₁ j isSum2 x Z₀ P A B C Q₀ W_q hx18 hh₁ hh₁x hj hZ₀ hjZ hA hB hC hQ₀ hQ₀_le hABC_Z hABC_lo hWq => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_ge : (512 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 512)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  -- Bound each `(q', a, b, c)` term by `(if q' ∣ j*a*b*c + h₁ then 1 else 0) + 1 / φ(q')`!
  unfold scsSmoothBoxErrRaw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_q_le :
      (∑ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
        |W_q ((q' : ℝ) / Q₀) * ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
          scsDyadW0 ((a : ℝ) / A) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
            scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
              scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
              (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))|) ≤
      ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, ∑ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) + (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine Finset.sum_le_sum fun q' hq' => ?_
    rw [abs_mul, abs_of_nonneg (hWq _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hWq _).2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    have hw_nn : 0 ≤ scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
        scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
        (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) := by
      have h1 := scsDyadW0_nonneg ((b : ℝ) / B)
      have h2 := scsDyadW0_nonneg ((c : ℝ) / C)
      have h3 := scsCutP_nonneg P (((a * b * c : ℕ) : ℝ) / Z₀)
      have h4 : 0 ≤ if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1 := by
        split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
      positivity
    have hw_le : scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
        scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
        (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
      have h1 : scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) ≤ 1 :=
        (mul_le_mul (scsDyadW0_le_one _) (scsDyadW0_le_one _) (scsDyadW0_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h2 : scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) ≤ 1 :=
        (mul_le_mul h1 (scsCutP_le_one _ _) (scsCutP_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
      have h3 : (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) ≤ 1 := by
        split_ifs; exact scsDyadStep_le_one _; exact le_rfl
      have h3_nn : 0 ≤ if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1 := by
        split_ifs; exact scsDyadStep_nonneg _; exact zero_le_one
      exact (mul_le_mul h2 h3 h3_nn zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul, abs_of_nonneg hw_nn]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw_le).trans ?_
    have hd1 : 0 ≤ if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hd2 : 0 ≤ if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0 := by split_ifs <;> positivity
    have hd2_le : (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0) ≤ 1 / ((Nat.totient q' : ℕ) : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    rw [abs_le]; constructor <;> linarith
  refine hsum_q_le.trans ?_
  -- Split into AP sum (`≤ 8 * A * B * C * C_d * (130 * x)^δ`) and MT sum (`≤ 8 * A * B * C * C_d * C_l * x^(2δ)`):
  have hsplit :
      (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, ∑ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) + (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ))) =
      (∑ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) +
      (((⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ)) *
        ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    · simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
      ring
  rw [hsplit]
  have hbox_vol : (⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ) ≤ 8 * x ^ ((8 : ℝ) / 9) := by
    have h1 : (⌊2 * A⌋₊ : ℝ) ≤ 2 * A := Nat.floor_le (by positivity)
    have h2 : (⌊2 * B⌋₊ : ℝ) ≤ 2 * B := Nat.floor_le (by positivity)
    have h3 : (⌊2 * C⌋₊ : ℝ) ≤ 2 * C := Nat.floor_le (by positivity)
    calc (⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ)
        ≤ (2 * A) * (2 * B) * (2 * C) := mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) h3 (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (A * B * C) := by ring
      _ ≤ 8 * x ^ ((8 : ℝ) / 9) := by linarith
  have hAP_bd : (∑ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
      ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) ≤
      1040 * C_d * x ^ ((8 : ℝ) / 9 + δ) := by
    have hpt : ∀ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∀ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
        (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) ≤ 130 * C_d * x ^ δ := by
      intro a ha b hb c hc
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q' ∣ j * (a * b * c) + h₁)).card ≤
          (j * (a * b * c) + h₁).divisors.card :=
        Finset.card_le_card fun q' hq' => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq').2, by omega⟩
      have hval_le : ((j * (a * b * c) + h₁ : ℕ) : ℝ) ≤ 130 * x := by
        have ha' : (a : ℝ) ≤ 2 * A := (by exact_mod_cast (Finset.mem_Icc.mp ha).2 : (a : ℝ) ≤ (⌊2 * A⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hb' : (b : ℝ) ≤ 2 * B := (by exact_mod_cast (Finset.mem_Icc.mp hb).2 : (b : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hc' : (c : ℝ) ≤ 2 * C := (by exact_mod_cast (Finset.mem_Icc.mp hc).2 : (c : ℝ) ≤ (⌊2 * C⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have habc : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ 8 * (A * B * C) := by
          calc (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (2 * A) * (2 * B) * (2 * C) :=
                mul_le_mul (mul_le_mul ha' hb' (Nat.cast_nonneg _) (by positivity)) hc' (Nat.cast_nonneg _) (by positivity)
            _ = 8 * (A * B * C) := by ring
        have hjabc : (j : ℝ) * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ≤ 128 * x := by
          calc (j : ℝ) * ((a : ℝ) * (b : ℝ) * (c : ℝ)) ≤ (j : ℝ) * (8 * (16 * Z₀)) :=
                mul_le_mul_of_nonneg_left (habc.trans (by linarith)) (Nat.cast_nonneg _)
            _ = 128 * ((j : ℝ) * Z₀) := by ring
            _ ≤ 128 * x := by linarith
        push_cast; linarith
      have h130δ : (130 : ℝ) ^ δ ≤ 130 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 130)
      calc (((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q' ∣ j * (a * b * c) + h₁)).card : ℝ)
          ≤ ((j * (a * b * c) + h₁).divisors.card : ℝ) := by exact_mod_cast hcard
        _ ≤ C_d * ((j * (a * b * c) + h₁ : ℕ) : ℝ) ^ δ := hCd _ (by omega)
        _ ≤ C_d * (130 * x) ^ δ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hval_le hδ.le) hCd_pos.le
        _ = C_d * (130 : ℝ) ^ δ * x ^ δ := by rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
        _ ≤ C_d * 130 * x ^ δ := by gcongr
        _ = 130 * C_d * x ^ δ := by ring
    have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => hpt a ha b hb c hc
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    calc _ ≤ (⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ) * (130 * C_d * x ^ δ) := by linarith
      _ ≤ (8 * x ^ ((8 : ℝ) / 9)) * (130 * C_d * x ^ δ) := mul_le_mul_of_nonneg_right hbox_vol (by positivity)
      _ = 1040 * C_d * (x ^ ((8 : ℝ) / 9) * x ^ δ) := by ring
      _ = 1040 * C_d * x ^ ((8 : ℝ) / 9 + δ) := by rw [← Real.rpow_add hx_pos]
  have hMT_bd : (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤ C_d * C_l * x ^ (2 * δ) := by
    have h2Q_le : (⌊2 * Q₀⌋₊ : ℝ) ≤ 16 * Real.sqrt x := (Nat.floor_le (by positivity)).trans (by linarith)
    have h2Q_x : (⌊2 * Q₀⌋₊ : ℝ) ≤ x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      nlinarith
    have hpt : ∀ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) ≤ (C_d * x ^ δ) * (1 / (q' : ℝ)) := fun q' hq' => by
      have hq'1 := (Finset.mem_Icc.mp hq').1
      have hq'_le : (q' : ℝ) ≤ x := (by exact_mod_cast (Finset.mem_Icc.mp hq').2 : (q' : ℝ) ≤ (⌊2 * Q₀⌋₊ : ℝ)).trans h2Q_x
      have hphi : (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) ≤ (q'.divisors.card : ℝ) / (q' : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq'1) (by exact_mod_cast hq'1), one_mul, mul_comm]
        exact_mod_cast le_totient_mul_card_divisors hq'1
      have hdiv : (q'.divisors.card : ℝ) ≤ C_d * x ^ δ :=
        (hCd q' hq'1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le hδ.le) hCd_pos.le)
      calc (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) ≤ (q'.divisors.card : ℝ) / (q' : ℝ) := hphi
        _ ≤ (C_d * x ^ δ) / (q' : ℝ) := div_le_div_of_nonneg_right hdiv (Nat.cast_nonneg q')
        _ = (C_d * x ^ δ) * (1 / (q' : ℝ)) := by ring
    have hharm : (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / (q' : ℝ)) ≤ C_l * x ^ δ := by
      have h1 : 1 ≤ ⌊2 * Q₀⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hdiff := (harmonic_sub_log_diff_bounds le_rfl h1).1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, sub_zero] at hdiff
      have hlg := Real.log_le_log (by exact_mod_cast h1 : (0 : ℝ) < (⌊2 * Q₀⌋₊ : ℝ)) h2Q_le
      linarith [hCl x hx2]
    calc _ ≤ (C_d * x ^ δ) * ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / (q' : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ (C_d * x ^ δ) * (C_l * x ^ δ) := mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = C_d * C_l * (x ^ δ * x ^ δ) := by ring
      _ = C_d * C_l * x ^ (2 * δ) := by rw [← Real.rpow_add hx_pos, show δ + δ = 2 * δ by ring]
  have hMT_tot : ((⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ)) *
      (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤ 8 * C_d * C_l * x ^ ((8 : ℝ) / 9 + 2 * δ) := by
    calc _ ≤ (8 * x ^ ((8 : ℝ) / 9)) * (C_d * C_l * x ^ (2 * δ)) :=
          mul_le_mul hbox_vol hMT_bd (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 8 * C_d * C_l * (x ^ ((8 : ℝ) / 9) * x ^ (2 * δ)) := by ring
      _ = 8 * C_d * C_l * x ^ ((8 : ℝ) / 9 + 2 * δ) := by rw [← Real.rpow_add hx_pos]
  have hx1_le : x ^ ((8 : ℝ) / 9 + δ) ≤ x ^ ((8 : ℝ) / 9 + 3 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx2_le : x ^ ((8 : ℝ) / 9 + 2 * δ) ≤ x ^ ((8 : ℝ) / 9 + 3 * δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hAP_bd' : (∑ a ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
      ∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) ≤
      1040 * C_d * x ^ ((8 : ℝ) / 9 + 3 * δ) :=
    hAP_bd.trans (mul_le_mul_of_nonneg_left hx1_le (by positivity))
  have hMT_tot' : ((⌊2 * A⌋₊ : ℝ) * (⌊2 * B⌋₊ : ℝ) * (⌊2 * C⌋₊ : ℝ)) *
      (∑ q' ∈ Finset.Icc 1 ⌊2 * Q₀⌋₊, (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ)) ≤
      8 * C_d * C_l * x ^ ((8 : ℝ) / 9 + 3 * δ) :=
    hMT_tot.trans (mul_le_mul_of_nonneg_left hx2_le (by positivity))
  have hpos_x : 0 ≤ x ^ ((8 : ℝ) / 9 + 3 * δ) := by positivity
  have hpos_cd : 0 ≤ C_d * x ^ ((8 : ℝ) / 9 + 3 * δ) := by positivity
  have hpos_cdl : 0 ≤ C_d * C_l * x ^ ((8 : ℝ) / 9 + 3 * δ) := by positivity
  linarith only [hAP_bd', hMT_tot', hpos_cd, hpos_cdl]

set_option maxHeartbeats 800000 in
/-- 1D smooth counting bound on `scsSmoothBoxErrRaw`:
for ANY `1 ≤ A, B, C, Q₀`, `0 < Z₀`, `1 ≤ P`, `0 < x`, `|scsSmoothBoxErrRaw| ≤ C_1d * A * B * Q₀ * (2 * Q₀)^δ`. -/
theorem scsSmoothBoxErrRaw_le_1d_trivial {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_1d : ℝ, 0 < C_1d ∧
      ∀ (h₁ j : ℕ) (isSum2 : Bool) (x Z₀ P A B C Q₀ : ℝ) (W_q : ℝ → ℝ),
        1 ≤ h₁ → 1 ≤ j → 0 < x → 0 < Z₀ → 1 ≤ P → 1 ≤ A → 1 ≤ B → 1 ≤ C → 1 ≤ Q₀ →
        (∀ t, 0 ≤ W_q t ∧ W_q t ≤ 1) →
        |scsSmoothBoxErrRaw h₁ j isSum2 x Z₀ P A B C Q₀ W_q| ≤ C_1d * A * B * Q₀ * (2 * Q₀) ^ δ := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  -- Core 1D TV residue-class bound: if `f 0 = f (N + 1) = 0`, `0 ≤ f ≤ 1`, `TV(f) ≤ 4`, then
  -- `|∑_{k ≤ N, k ≡ r (q)} f k - (1/q) * ∑_{k ≤ N} f k| ≤ 6`!
  have h1d_prog : ∀ (N q r : ℕ) (f : ℕ → ℝ), 1 ≤ q → f 0 = 0 → f (N + 1) = 0 →
      (∀ k, 0 ≤ f k ∧ f k ≤ 1) →
      (∑ k ∈ Finset.Icc 1 (N + 1), |f k - f (k - 1)|) ≤ 4 →
      |(∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
        (1 / (q : ℝ)) * ∑ k ∈ Finset.Icc 1 N, f k| ≤ 6 := fun N q r f hq hf0 hfN hfb hTV => by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpair : ∀ a b : ℕ, a ≤ b → b < q →
        |(∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = a), f k) -
         (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = b), f k)| ≤ 6 := fun a b hab hbq => by
      set d := b - a
      let g : ℕ → ℝ := fun k => if 1 ≤ k ∧ k ≤ N then f k else 0
      have haq : a < q := lt_of_le_of_lt hab hbq
      have hg_eq : ∀ s' : ℕ, s' < q → (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s'), f k) =
          ∑ m ∈ Finset.range (N / q + 2), g (m * q + s') := fun s' hs'q => by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun m => 1 ≤ m * q + s' ∧ m * q + s' ≤ N) (Finset.range (N / q + 2)))
          (fun m hm hnot => by
            have h1 : ¬ (1 ≤ m * q + s' ∧ m * q + s' ≤ N) := fun h => hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
            dsimp only [g]; simp [h1])]
        refine Finset.sum_bij (fun m _ => m * q + s') (fun m hm => ?_) (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right hq (by omega))
          (fun k hk => ?_) (fun m hm => by dsimp only [g]; simp [(Finset.mem_filter.mp hm).2])
        · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs'q]⟩
        · obtain ⟨hkI, hkmod⟩ := Finset.mem_filter.mp hk
          have heq' : k / q * q + s' = k := by rw [← hkmod, mul_comm]; exact Nat.div_add_mod k q
          exact ⟨k / q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.div_le_div_right (c := q) (Finset.mem_Icc.mp hkI).2; omega),
            by rw [heq']; exact Finset.mem_Icc.mp hkI⟩, heq'⟩
      rw [hg_eq a haq, hg_eq b hbq, ← Finset.sum_sub_distrib]
      have hstep_m : ∀ m ∈ Finset.range (N / q + 2),
          |g (m * q + a) - g (m * q + b)| ≤ ∑ k ∈ Finset.Icc (m * q + a + 1) (m * q + b), |g k - g (k - 1)| := fun m _ => by
        have htel : g (m * q + b) - g (m * q + a) = ∑ t ∈ Finset.range d, (g (m * q + a + t + 1) - g (m * q + a + t)) := by
          have := Finset.sum_range_sub (fun t => g (m * q + a + t)) d
          rw [Nat.add_zero, show m * q + a + d = m * q + b by omega] at this
          rw [← this]; refine Finset.sum_congr rfl fun t _ => by congr 1 <;> omega
        rw [abs_sub_comm, htel]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_bij (fun t _ => m * q + a + t + 1)
          (fun t ht => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun k hk => ⟨k - (m * q + a + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun t _ => by simp only [Nat.add_sub_cancel])
      have hdisj : Set.PairwiseDisjoint (Finset.range (N / q + 2) : Set ℕ) (fun m => Finset.Icc (m * q + a + 1) (m * q + b)) := by
        intro m₁ _ m₂ _ hne
        change Disjoint (Finset.Icc (m₁ * q + a + 1) (m₁ * q + b)) (Finset.Icc (m₂ * q + a + 1) (m₂ * q + b))
        rw [Finset.disjoint_left]; intro k hk₁ hk₂
        have h1 := Finset.mem_Icc.mp hk₁; have h2 := Finset.mem_Icc.mp hk₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ + 1) * q ≤ m₂ * q := Nat.mul_le_mul_right q hlt
          nlinarith
        · have : (m₂ + 1) * q ≤ m₁ * q := Nat.mul_le_mul_right q hgt
          nlinarith
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep_m).trans ?_)
      rw [← Finset.sum_biUnion hdisj]
      have hg_diff : ∀ k : ℕ, |g k - g (k - 1)| = if k ∈ Finset.Icc 1 (N + 1) then |f k - f (k - 1)| else 0 := fun k => by
        by_cases hk : k ∈ Finset.Icc 1 (N + 1)
        · simp only [hk, ↓reduceIte]; obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
          have h1 : g k = f k := by
            dsimp only [g]; by_cases hle : k ≤ N
            · simp [hk1, hle]
            · have heq : k = N + 1 := by omega
              subst heq; simp [hfN]
          have h2 : g (k - 1) = f (k - 1) := by
            dsimp only [g]; by_cases h1' : k = 1
            · subst h1'; simp [hf0]
            · have : 1 ≤ k - 1 ∧ k - 1 ≤ N := by omega
              simp [this]
          rw [h1, h2]
        · simp only [hk, ↓reduceIte]
          have h1 : g k = 0 := by
            dsimp only [g]; simp only [Finset.mem_Icc, not_and_or, not_le] at hk
            have hnot : ¬ (1 ≤ k ∧ k ≤ N) := by omega
            exact ite_eq_right_iff.mpr fun h => (hnot h).elim
          have h2 : g (k - 1) = 0 := by
            dsimp only [g]; simp only [Finset.mem_Icc, not_and_or, not_le] at hk
            have hnot : ¬ (1 ≤ k - 1 ∧ k - 1 ≤ N) := by omega
            exact ite_eq_right_iff.mpr fun h => (hnot h).elim
          rw [h1, h2, sub_self, abs_zero]
      simp_rw [hg_diff]
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2) fun _ _ _ => abs_nonneg _).trans (hTV.trans (by norm_num))
    have hpart : (∑ k ∈ Finset.Icc 1 N, f k) = ∑ s ∈ Finset.range q, ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k :=
      (Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hq)) f).symm
    rw [hpart]
    have hrew : (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
        (1 / (q : ℝ)) * ∑ s ∈ Finset.range q, ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k =
        (1 / (q : ℝ)) * ∑ s ∈ Finset.range q,
          ((∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
           (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      field_simp [hq_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 1 / (q : ℝ))]
    have hsum_s : |∑ s ∈ Finset.range q,
        ((∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
         (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k))| ≤ (q : ℝ) * 6 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun s hs => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hs_lt := Finset.mem_range.mp hs; have hr_lt := Nat.mod_lt r hq
      rcases le_total (r % q) s with hle | hle
      · exact hpair (r % q) s hle hs_lt
      · rw [abs_sub_comm]; exact hpair s (r % q) hle hr_lt
    calc (1 / (q : ℝ)) * |∑ s ∈ Finset.range q,
            ((∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = r % q), f k) -
             (∑ k ∈ (Finset.Icc 1 N).filter (fun k => k % q = s), f k))|
        ≤ (1 / (q : ℝ)) * ((q : ℝ) * 6) := mul_le_mul_of_nonneg_left hsum_s (by positivity)
      _ = 6 := by field_simp [hq_pos.ne']
  -- TV ≤ 4 for `f(c) = scsDyadW0(c/C) * scsCutP P(α c) * (if isSum2 then scsDyadStep(β c) else 1)`!
  have hTV_prod : ∀ (C α β P : ℝ) (isSum2 : Bool), 1 ≤ C → 0 < α → 0 ≤ β → 1 ≤ P →
      let N := ⌊2 * C⌋₊
      let f : ℕ → ℝ := fun c => scsDyadW0 ((c : ℝ) / C) * scsCutP P (α * (c : ℝ)) * (if isSum2 then scsDyadStep (β * (c : ℝ)) else 1)
      f 0 = 0 ∧ f (N + 1) = 0 ∧ (∀ c, 0 ≤ f c ∧ f c ≤ 1) ∧ (∑ c ∈ Finset.Icc 1 (N + 1), |f c - f (c - 1)|) ≤ 4 := by
    intro C α β P isSum2 hC hα hβ hP N f
    have hC_pos : 0 < C := by linarith
    have htv_mul : ∀ (u v : ℕ → ℝ), (∀ c, 0 ≤ u c ∧ u c ≤ 1) → (∀ c, 0 ≤ v c ∧ v c ≤ 1) →
        ∀ c : ℕ, |u c * v c - u (c - 1) * v (c - 1)| ≤ |u c - u (c - 1)| + |v c - v (c - 1)| := fun u v hu hv c => by
      have h1 : u c * v c - u (c - 1) * v (c - 1) = u c * (v c - v (c - 1)) + (u c - u (c - 1)) * v (c - 1) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hu c).1, abs_of_nonneg (hv (c - 1)).1]
      have ha := mul_le_of_le_one_left (abs_nonneg (v c - v (c - 1))) (hu c).2
      have hb := mul_le_of_le_one_right (abs_nonneg (u c - u (c - 1))) (hv (c - 1)).2
      linarith
    have htv_mono : ∀ (u : ℕ → ℝ), Monotone u → (∀ c, 0 ≤ u c ∧ u c ≤ 1) →
        (∑ c ∈ Finset.Icc 1 (N + 1), |u c - u (c - 1)|) ≤ 1 := fun u hm hub => by
      have hpt : ∀ c ∈ Finset.Icc 1 (N + 1), |u c - u (c - 1)| = u c - u (c - 1) := fun c _ =>
        abs_of_nonneg (sub_nonneg.mpr (hm (Nat.sub_le c 1)))
      rw [Finset.sum_congr rfl hpt]
      have htel : (∑ c ∈ Finset.Icc 1 (N + 1), (u c - u (c - 1))) = u (N + 1) - u 0 := by
        have h1 : (∑ c ∈ Finset.Icc 1 (N + 1), (u c - u (c - 1))) = ∑ k ∈ Finset.range (N + 1), (u (k + 1) - u k) :=
          Finset.sum_bij (fun c _ => c - 1)
            (fun c hc => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hc; omega))
            (fun c₁ hc₁ c₂ hc₂ heq => by have := Finset.mem_Icc.mp hc₁; have := Finset.mem_Icc.mp hc₂; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun c hc => by have := (Finset.mem_Icc.mp hc).1; simp only [show c - 1 + 1 = c by omega])
        rw [h1, Finset.sum_range_sub u (N + 1)]
      rw [htel]; linarith [(hub (N + 1)).2, (hub 0).1]
    have htv_anti : ∀ (u : ℕ → ℝ), Antitone u → (∀ c, 0 ≤ u c ∧ u c ≤ 1) →
        (∑ c ∈ Finset.Icc 1 (N + 1), |u c - u (c - 1)|) ≤ 1 := fun u ha hub => by
      have hpt : ∀ c ∈ Finset.Icc 1 (N + 1), |u c - u (c - 1)| = (1 - u c) - (1 - u (c - 1)) := fun c _ => by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha (Nat.sub_le c 1)))]; ring
      have h1 := htv_mono (fun c => 1 - u c) (fun _ _ h => by linarith [ha h]) (fun c => ⟨by linarith [(hub c).2], by linarith [(hub c).1]⟩)
      refine (Finset.sum_congr rfl fun c hc => ?_).trans_le h1
      rw [hpt c hc, abs_of_nonneg (by linarith [ha (Nat.sub_le c 1)])]
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [Nat.cast_zero, zero_div, scsDyadW0_zero_of_le_half (by norm_num), zero_mul, zero_mul]
    have hfN : f (N + 1) = 0 := by
      dsimp only [f]
      have h2 : 2 ≤ ((N + 1 : ℕ) : ℝ) / C := (le_div_iff₀ hC_pos).mpr (by
        have := Nat.lt_floor_add_one (2 * C); push_cast; linarith)
      rw [scsDyadW0_zero_of_two_le h2, zero_mul, zero_mul]
    have hfb : ∀ c, 0 ≤ f c ∧ f c ≤ 1 := fun c => by
      dsimp only [f]
      have h1 := scsDyadW0_nonneg ((c : ℝ) / C); have h1' := scsDyadW0_le_one ((c : ℝ) / C)
      have h2 := scsCutP_nonneg P (α * (c : ℝ)); have h2' := scsCutP_le_one P (α * (c : ℝ))
      have h3 : 0 ≤ (if isSum2 then scsDyadStep (β * (c : ℝ)) else 1) ∧ (if isSum2 then scsDyadStep (β * (c : ℝ)) else 1) ≤ 1 := by
        split_ifs; exact ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩; exact ⟨zero_le_one, le_rfl⟩
      refine ⟨mul_nonneg (mul_nonneg h1 h2) h3.1, ?_⟩
      have h12 : scsDyadW0 ((c : ℝ) / C) * scsCutP P (α * (c : ℝ)) ≤ 1 := (mul_le_mul h1' h2' h2 zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h12 h3.2 h3.1 zero_le_one).trans_eq (one_mul 1)
    refine ⟨hf0, hfN, hfb, ?_⟩
    let u₁ : ℕ → ℝ := fun c => scsDyadW0 ((c : ℝ) / C)
    let u₂ : ℕ → ℝ := fun c => scsCutP P (α * (c : ℝ))
    let u₃ : ℕ → ℝ := fun c => if isSum2 then scsDyadStep (β * (c : ℝ)) else 1
    have hu₁ : ∀ c, 0 ≤ u₁ c ∧ u₁ c ≤ 1 := fun c => ⟨scsDyadW0_nonneg _, scsDyadW0_le_one _⟩
    have hu₂ : ∀ c, 0 ≤ u₂ c ∧ u₂ c ≤ 1 := fun c => ⟨scsCutP_nonneg _ _, scsCutP_le_one _ _⟩
    have hu₃ : ∀ c, 0 ≤ u₃ c ∧ u₃ c ≤ 1 := fun c => by dsimp only [u₃]; split_ifs; exact ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩; exact ⟨zero_le_one, le_rfl⟩
    have htv1 : (∑ c ∈ Finset.Icc 1 (N + 1), |u₁ c - u₁ (c - 1)|) ≤ 2 := by
      have hpt : ∀ c ∈ Finset.Icc 1 (N + 1), |u₁ c - u₁ (c - 1)| ≤
          |scsDyadStep ((c : ℝ) / C) - scsDyadStep (((c - 1 : ℕ) : ℝ) / C)| +
          |scsDyadStep ((c : ℝ) / C / 2) - scsDyadStep (((c - 1 : ℕ) : ℝ) / C / 2)| := fun c _ => by
        dsimp only [u₁, scsDyadW0]
        rw [show (scsDyadStep ((c : ℝ) / C) - scsDyadStep ((c : ℝ) / C / 2)) -
              (scsDyadStep (((c - 1 : ℕ) : ℝ) / C) - scsDyadStep (((c - 1 : ℕ) : ℝ) / C / 2)) =
            (scsDyadStep ((c : ℝ) / C) - scsDyadStep (((c - 1 : ℕ) : ℝ) / C)) -
            (scsDyadStep ((c : ℝ) / C / 2) - scsDyadStep (((c - 1 : ℕ) : ℝ) / C / 2)) by ring]
        exact abs_sub _ _
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib]
      have hm1 := htv_mono (fun c => scsDyadStep ((c : ℝ) / C))
        (fun a b h => scsDyadStep_monotone (div_le_div_of_nonneg_right (by exact_mod_cast h) hC_pos.le))
        (fun c => ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩)
      have hm2 := htv_mono (fun c => scsDyadStep ((c : ℝ) / C / 2))
        (fun a b h => scsDyadStep_monotone (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hC_pos.le) (by norm_num)))
        (fun c => ⟨scsDyadStep_nonneg _, scsDyadStep_le_one _⟩)
      linarith
    have htv2 : (∑ c ∈ Finset.Icc 1 (N + 1), |u₂ c - u₂ (c - 1)|) ≤ 1 :=
      htv_anti u₂ (fun a b h => by
        dsimp only [u₂, scsCutP]
        have h1 : P * (α * (a : ℝ) - 1) + 1 ≤ P * (α * (b : ℝ) - 1) + 1 := by
          have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
          have hαab : α * (a : ℝ) ≤ α * (b : ℝ) := mul_le_mul_of_nonneg_left hab' hα.le
          nlinarith only [hP, hαab]
        linarith [Real.smoothTransition.monotone h1]) hu₂
    have htv3 : (∑ c ∈ Finset.Icc 1 (N + 1), |u₃ c - u₃ (c - 1)|) ≤ 1 :=
      htv_mono u₃ (fun a b h => by
        dsimp only [u₃]; split_ifs
        · exact scsDyadStep_monotone (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ)
        · exact le_rfl) hu₃
    have hstep : ∀ c ∈ Finset.Icc 1 (N + 1), |f c - f (c - 1)| ≤ |u₁ c - u₁ (c - 1)| + |u₂ c - u₂ (c - 1)| + |u₃ c - u₃ (c - 1)| := fun c _ => by
      have h12 : ∀ k, 0 ≤ u₁ k * u₂ k ∧ u₁ k * u₂ k ≤ 1 := fun k =>
        ⟨mul_nonneg (hu₁ k).1 (hu₂ k).1, (mul_le_mul (hu₁ k).2 (hu₂ k).2 (hu₂ k).1 zero_le_one).trans_eq (one_mul 1)⟩
      have ha := htv_mul (fun k => u₁ k * u₂ k) u₃ h12 hu₃ c
      have hb := htv_mul u₁ u₂ hu₁ hu₂ c
      linarith
    calc _ ≤ ∑ c ∈ Finset.Icc 1 (N + 1), (|u₁ c - u₁ (c - 1)| + |u₂ c - u₂ (c - 1)| + |u₃ c - u₃ (c - 1)|) := Finset.sum_le_sum hstep
      _ = (∑ c ∈ Finset.Icc 1 (N + 1), |u₁ c - u₁ (c - 1)|) +
          (∑ c ∈ Finset.Icc 1 (N + 1), |u₂ c - u₂ (c - 1)|) +
          (∑ c ∈ Finset.Icc 1 (N + 1), |u₃ c - u₃ (c - 1)|) := by simp only [Finset.sum_add_distrib]
      _ ≤ 4 := by linarith
  -- Apply `h1d_prog` + Möbius inversion to EVERY `(q', a, b)`!
  refine ⟨1000 * (C_d + 1), by positivity, fun h₁ j isSum2 x Z₀ P A B C Q₀ W_q hh₁ hj hx hZ₀ hP hA hB hC hQ₀ hWq => ?_⟩
  unfold scsSmoothBoxErrRaw
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_q : ∀ q' ∈ (Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j),
      |W_q ((q' : ℝ) / Q₀) * ∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
        scsDyadW0 ((a : ℝ) / A) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) *
            scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
      50 * (C_d + 1) * A * B * (2 * Q₀) ^ δ := fun q' hq' => by
    obtain ⟨hq'I, hcop_hq, hcop_qj⟩ := Finset.mem_filter.mp hq'
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'I).1
    have hq'_le : (q' : ℝ) ≤ 2 * Q₀ :=
      (by exact_mod_cast (Finset.mem_Icc.mp hq'I).2 : (q' : ℝ) ≤ (⌊2 * Q₀⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hphi1 : (1 : ℝ) ≤ ((Nat.totient q' : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'1
    have hphi_pos : (0 : ℝ) < ((Nat.totient q' : ℕ) : ℝ) := by linarith
    rw [abs_mul, abs_of_nonneg (hWq _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hWq _).2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- Möbius identity on `c.Coprime q'` & `∑_{d ∣ q'} μ(d)/d = φ(q')/q'`!
    have hmob_cop : ∀ c : ℕ, (if c.Coprime q' then (1 : ℝ) else 0) =
        ∑ d ∈ q'.divisors, if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := fun c => by
      have h1 : (∑ d ∈ (Nat.gcd c q').divisors, (ArithmeticFunction.moebius d : ℤ)) = if Nat.gcd c q' = 1 then 1 else 0 := by
        have h := congr_arg (fun F : ArithmeticFunction ℤ => F (Nat.gcd c q')) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h; rw [← h]
        have hda : (∑ t ∈ (Nat.gcd c q').divisorsAntidiagonal,
            ArithmeticFunction.moebius t.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) t.2) =
            ∑ t ∈ (Nat.gcd c q').divisorsAntidiagonal, ArithmeticFunction.moebius t.1 :=
          Finset.sum_congr rfl fun t ht => by
            have ht2 : t.2 ≠ 0 := fun h0 => by
              have := (Nat.mem_divisorsAntidiagonal.mp ht).1; rw [h0, mul_zero] at this
              have := Nat.gcd_pos_of_pos_right c hq'1; omega
            simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ht2]
        rw [hda, Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
      have h1R : (∑ d ∈ (Nat.gcd c q').divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if c.Coprime q' then 1 else 0 := by
        have : ((∑ d ∈ (Nat.gcd c q').divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
            ((if Nat.gcd c q' = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at this
        by_cases hc : c.Coprime q'
        · rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]
          have hgcd : Nat.gcd c q' = 1 := Nat.coprime_iff_gcd_eq_one.mp hc
          rw [ite_eq_left_iff.mpr (fun h => (h hgcd).elim)] at this
          exact this
        · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]
          have hgcd : Nat.gcd c q' ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hc
          rw [ite_eq_right_iff.mpr (fun h => (hgcd h).elim)] at this
          exact this
      rw [← h1R, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨hd.trans (Nat.gcd_dvd_right c q'), by omega⟩, hd.trans (Nat.gcd_dvd_left c q')⟩,
        fun ⟨⟨hdq, _⟩, hdc⟩ => ⟨Nat.dvd_gcd hdc hdq, (Nat.gcd_pos_of_pos_right c hq'1).ne'⟩⟩
    have htot_mob : (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (1 / (d : ℝ))) =
        ((Nat.totient q' : ℕ) : ℝ) / (q' : ℝ) := by
      have hsum_phi : (∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((q' / d : ℕ) : ℝ)) =
          ((Nat.totient q' : ℕ) : ℝ) := by
        have hmob_cnt : (∑ c ∈ Finset.Icc 1 q', if c.Coprime q' then (1 : ℝ) else 0) =
            ∑ c ∈ Finset.Icc 1 q', ∑ d ∈ q'.divisors, if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 :=
          Finset.sum_congr rfl fun c _ => hmob_cop c
        rw [Finset.sum_comm] at hmob_cnt
        have hL : (∑ c ∈ Finset.Icc 1 q', if c.Coprime q' then (1 : ℝ) else 0) = ((Nat.totient q' : ℕ) : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1; unfold Nat.totient
          refine Finset.card_bij (fun c _ => c % q') (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun r hr => ?_)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hq'1), ?_⟩
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
            exact (Finset.mem_filter.mp hc).2.gcd_eq_one
          · have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hc₁).1
            have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hc₂).1
            by_cases hq1 : c₁ = q' <;> by_cases hq2 : c₂ = q'
            · omega
            · subst hq1; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · subst hq2; rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; exact heq
          · obtain ⟨hrI, hrcop⟩ := Finset.mem_filter.mp hr
            have hrlt := Finset.mem_range.mp hrI
            by_cases hr0 : r = 0
            · subst hr0; exact ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq'1, le_rfl⟩, by simpa using hrcop.symm⟩, Nat.mod_self q'⟩
            · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrcop.symm⟩, Nat.mod_eq_of_lt hrlt⟩
        have hR : (∑ d ∈ q'.divisors, ∑ c ∈ Finset.Icc 1 q', if d ∣ c then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) =
            ∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((q' / d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd; have hd_dvd : d ∣ q' := Nat.dvd_of_mem_divisors hd
          have hbij : ((Finset.Icc 1 q').filter (fun c => d ∣ c)).card = (Finset.Icc 1 (q' / d)).card :=
            Finset.card_bij (fun c _ => c / d)
              (fun c hc => Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1 (Finset.mem_filter.mp hc).2) hd1,
                Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2⟩)
              (fun c₁ h₁ c₂ h₂ heq => by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2, heq])
              (fun k hk => ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 (Finset.mem_Icc.mp hk).1,
                by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp (Finset.mem_Icc.mp hk).2⟩, dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd1⟩)
          rw [hbij, Nat.card_Icc]; simp
        rw [← hL, hmob_cnt, hR]
      rw [eq_div_iff hq'_pos.ne', mul_comm, Finset.mul_sum, ← hsum_phi]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ q' := Nat.dvd_of_mem_divisors hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hmul : (q' : ℝ) = (d : ℝ) * ((q' / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
      rw [hmul]; field_simp [hd_pos.ne']
    have hper_ab : ∀ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'), ∀ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        |∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
          scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
            ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
             (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
        6 + 6 * ((q'.divisors.card : ℕ) : ℝ) := by
      intro a ha b hb
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hcop_aq : a.Coprime q' := (Finset.mem_filter.mp ha).2
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      let α : ℝ := ((a * b : ℕ) : ℝ) / Z₀
      let β : ℝ := 2 * ((j * (a * b) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)
      let f : ℕ → ℝ := fun c => scsDyadW0 ((c : ℝ) / C) * scsCutP P (α * (c : ℝ)) * (if isSum2 then scsDyadStep (β * (c : ℝ)) else 1)
      obtain ⟨hf0, hfN, hfb, hTV⟩ := hTV_prod C α β P isSum2 hC (by dsimp only [α]; positivity) (by dsimp only [β]; positivity) hP
      have hf_eq : ∀ c : ℕ,
          scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
            (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) = f c := fun c => by
        dsimp only [f, α, β]
        have h1 : (((a * b * c : ℕ) : ℝ) / Z₀) = (((a * b : ℕ) : ℝ) / Z₀) * (c : ℝ) := by push_cast; ring
        have h2 : (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) =
            (2 * ((j * (a * b) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) * (c : ℝ) := by push_cast; ring
        rw [h1, h2]
      have hrew_sum :
          (∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
            scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
              (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
          (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c) -
          (1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c := by
        have h1 : ∀ c : ℕ,
            scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
              (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) =
            (if q' ∣ j * (a * b * c) + h₁ then f c else 0) -
            (1 / ((Nat.totient q' : ℕ) : ℝ)) * (if (b * c).Coprime q' then f c else 0) := fun c => by
          rw [hf_eq c]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
      rw [hrew_sum]
      by_cases hcop_bq : b.Coprime q'
      · have hcop_jab : (j * (a * b)).Coprime q' := hcop_qj.symm.mul_left (hcop_aq.mul_left hcop_bq)
        have : NeZero q' := ⟨by omega⟩
        let r : ℕ := ZMod.val ((j * (a * b) : ZMod q')⁻¹ * (-(h₁ : ZMod q')))
        have hAP_iff : ∀ c : ℕ, q' ∣ j * (a * b * c) + h₁ ↔ c % q' = r % q' := fun c => by
          rw [← ZMod.natCast_eq_zero_iff]
          have hu : IsUnit ((j * (a * b) : ℕ) : ZMod q') := (ZMod.isUnit_iff_coprime _ _).mpr hcop_jab
          have h2 : ((j * (a * b * c) + h₁ : ℕ) : ZMod q') = 0 ↔ (c : ZMod q') = (r : ZMod q') := by
            have hcast : ((j * (a * b * c) + h₁ : ℕ) : ZMod q') = ((j * (a * b) : ℕ) : ZMod q') * (c : ZMod q') + (h₁ : ZMod q') := by push_cast; ring
            rw [hcast]
            have hr_cast : (r : ZMod q') = ((j * (a * b) : ℕ) : ZMod q')⁻¹ * (-(h₁ : ZMod q')) := by
              dsimp only [r]; rw [ZMod.natCast_zmod_val]; push_cast; rfl
            rw [hr_cast]
            constructor
            · intro h0
              have hinv := congrArg (fun z : ZMod q' => ((j * (a * b) : ℕ) : ZMod q')⁻¹ * z) (eq_neg_of_add_eq_zero_left h0)
              rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul] at hinv
            · intro hc; rw [hc, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, neg_add_cancel]
          rw [h2, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
        have hAP_bd : |(∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c) -
            (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c| ≤ 6 := by
          have hfilt : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁) =
              (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % q' = r % q') := by ext c; simp only [Finset.mem_filter, hAP_iff]
          rw [hfilt]; exact h1d_prog ⌊2 * C⌋₊ q' r f hq'1 hf0 hfN hfb hTV
        have hMT_eq : (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c) =
            ∑ d ∈ q'.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c := by
          have hbc : ∀ c : ℕ, (b * c).Coprime q' ↔ c.Coprime q' := fun c =>
            ⟨fun h => h.coprime_dvd_left (dvd_mul_left c b), fun h => hcop_bq.mul_left h⟩
          have hmob : ∀ c : ℕ, (if (b * c).Coprime q' then (1 : ℝ) else 0) =
              ∑ d ∈ q'.divisors, if c % d = 0 % d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := fun c => by
            simp only [hbc c]; rw [hmob_cop c]
            refine Finset.sum_congr rfl fun d _ => by simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
          calc _ = ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, (if (b * c).Coprime q' then (1 : ℝ) else 0) * f c := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
            _ = ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, ∑ d ∈ q'.divisors, (if c % d = 0 % d then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) * f c :=
                Finset.sum_congr rfl fun c _ => by rw [hmob c, Finset.sum_mul]
            _ = _ := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        have hMT_bd : |(1 / ((Nat.totient q' : ℕ) : ℝ)) * (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c) -
            (1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c| ≤ 6 * ((q'.divisors.card : ℕ) : ℝ) := by
          have hmain_id : (1 / (q' : ℝ)) * (∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c) =
              (1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ d ∈ q'.divisors,
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c) := by
            simp_rw [← mul_assoc, ← Finset.sum_mul, htot_mob]; field_simp [hphi_pos.ne', hq'_pos.ne']
          rw [hMT_eq, hmain_id, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((Nat.totient q' : ℕ) : ℝ))]
          have h1 : (1 / ((Nat.totient q' : ℕ) : ℝ)) ≤ 1 := (div_le_one hphi_pos).mpr hphi1
          refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          have hpt_d : ∀ d ∈ q'.divisors,
              |((ArithmeticFunction.moebius d : ℤ) : ℝ) * (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => c % d = 0 % d), f c) -
               ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((1 / (d : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)| ≤ 6 := fun d hd => by
            rw [← mul_sub, abs_mul]
            have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
              have hsq : (ArithmeticFunction.moebius d : ℤ) = 0 ∨ (ArithmeticFunction.moebius d : ℤ) = 1 ∨ (ArithmeticFunction.moebius d : ℤ) = -1 := by
                rcases eq_or_ne (ArithmeticFunction.moebius d) 0 with h | h
                · exact Or.inl h
                · have habs := Int.natAbs_eq (ArithmeticFunction.moebius d)
                  have h1 : (ArithmeticFunction.moebius d).natAbs = 1 := by
                    have hle : (ArithmeticFunction.moebius d).natAbs ≤ 1 := by
                      by_cases hsf : Squarefree d
                      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
                      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
                    omega
                  rw [h1] at habs; omega
              rcases hsq with h | h | h <;> simp [h]
            exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans (h1d_prog ⌊2 * C⌋₊ d 0 f (Nat.pos_of_mem_divisors hd) hf0 hfN hfb hTV)
          exact (Finset.sum_le_sum hpt_d).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
        have htri := abs_sub_le (∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁), f c)
          ((1 / (q' : ℝ)) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊, f c)
          ((1 / ((Nat.totient q' : ℕ) : ℝ)) * ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q'), f c)
        rw [abs_sub_comm ((1 / (q' : ℝ)) * _) _] at htri
        linarith
      · -- `¬ b.Coprime q'`: BOTH sums are empty (`= 0`)!
        have h1 : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => q' ∣ j * (a * b * c) + h₁) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro c _ hdvd; apply hcop_bq; rw [Nat.coprime_iff_gcd_eq_one]
          have hd1 : Nat.gcd b q' ∣ h₁ := (Nat.dvd_add_right
            (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b q') a) c) j)).mp
            ((Nat.gcd_dvd_right b q').trans hdvd)
          have hd2 : Nat.gcd b q' ∣ Nat.gcd q' h₁ := Nat.dvd_gcd (Nat.gcd_dvd_right b q') hd1
          rw [hcop_hq.gcd_eq_one] at hd2; exact Nat.dvd_one.mp hd2
        have h2 : (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => (b * c).Coprime q') = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro c _ hc; exact hcop_bq (hc.coprime_dvd_left (dvd_mul_right b c))
        rw [h1, h2, Finset.sum_empty, mul_zero, sub_self, abs_zero]
        have hnn : (0 : ℝ) ≤ ((q'.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hsum_ab : (∑ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
          |scsDyadW0 ((a : ℝ) / A) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
            scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
              (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))|) ≤
        4 * A * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ)) := by
      have hpt_a : ∀ a ∈ (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q'),
          |scsDyadW0 ((a : ℝ) / A) * ∑ b ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
            scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
              (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
              ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
               (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
          2 * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ)) := fun a ha => by
        rw [abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        have hpt_b : ∀ b ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            |∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
              scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                 (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))| ≤
            6 + 6 * ((q'.divisors.card : ℕ) : ℝ) := fun b hb => by
          have hpull : (∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
                scsDyadW0 ((b : ℝ) / B) * scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                  (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                  ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                   (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0))) =
              scsDyadW0 ((b : ℝ) / B) * ∑ c ∈ Finset.Icc 1 ⌊2 * C⌋₊,
                scsDyadW0 ((c : ℝ) / C) * scsCutP P (((a * b * c : ℕ) : ℝ) / Z₀) *
                  (if isSum2 then scsDyadStep (2 * ((j * (a * b * c) : ℕ) : ℝ) / ((q' : ℝ) * Real.sqrt x)) else 1) *
                  ((if q' ∣ j * (a * b * c) + h₁ then (1 : ℝ) else 0) -
                   (if (b * c).Coprime q' then (1 : ℝ) / ((Nat.totient q' : ℕ) : ℝ) else 0)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [hpull, abs_mul, abs_of_nonneg (scsDyadW0_nonneg _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (scsDyadW0_le_one _)).trans (hper_ab a ha b hb)
        calc _ ≤ (⌊2 * B⌋₊ : ℝ) * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ)) :=
              (Finset.sum_le_sum hpt_b).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
          _ ≤ (2 * B) * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      calc _ ≤ (((Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q')).card : ℝ) * (2 * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ))) :=
            (Finset.sum_le_sum hpt_a).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (⌊2 * A⌋₊ : ℝ) * (2 * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ))) := by
            have hc : ((Finset.Icc 1 ⌊2 * A⌋₊).filter (fun a => a.Coprime q')).card ≤ ⌊2 * A⌋₊ :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by rw [Nat.card_Icc]; simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ ≤ (2 * A) * (2 * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = 4 * A * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ)) := by ring
    refine hsum_ab.trans ?_
    have hdiv : ((q'.divisors.card : ℕ) : ℝ) ≤ C_d * (2 * Q₀) ^ δ :=
      (hCd q' hq'1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq'_le hδ.le) hCd_pos.le)
    have hge1 : (1 : ℝ) ≤ (2 * Q₀) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have h6 : 6 + 6 * ((q'.divisors.card : ℕ) : ℝ) ≤ 6 * (C_d + 1) * (2 * Q₀) ^ δ := by nlinarith
    calc 4 * A * B * (6 + 6 * ((q'.divisors.card : ℕ) : ℝ))
        ≤ 4 * A * B * (6 * (C_d + 1) * (2 * Q₀) ^ δ) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ 50 * (C_d + 1) * A * B * (2 * Q₀) ^ δ := by
          have : 0 ≤ (C_d + 1) * A * B * (2 * Q₀) ^ δ := by positivity
          linarith
  calc _ ≤ (((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)).card : ℝ) * (50 * (C_d + 1) * A * B * (2 * Q₀) ^ δ) :=
        (Finset.sum_le_sum hper_q).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (⌊2 * Q₀⌋₊ : ℝ) * (50 * (C_d + 1) * A * B * (2 * Q₀) ^ δ) := by
        have hc : ((Finset.Icc 1 ⌊2 * Q₀⌋₊).filter (fun q' => q'.Coprime h₁ ∧ q'.Coprime j)).card ≤ ⌊2 * Q₀⌋₊ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by rw [Nat.card_Icc]; simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ (2 * Q₀) * (50 * (C_d + 1) * A * B * (2 * Q₀) ^ δ) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ ≤ 1000 * (C_d + 1) * A * B * Q₀ * (2 * Q₀) ^ δ := by
        have : 0 ≤ (C_d + 1) * A * B * Q₀ * (2 * Q₀) ^ δ := by positivity
        linarith


end Bfi47Scs
