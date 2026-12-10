import Conjectures.Goldbach.MutualQuadraticSignSecondMoment.QuadChar
import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartB

/-!
Type I energy bound for the half rows. A short-support factor `α` is pulled
out by Cauchy-Schwarz, and each column is controlled by the engine's
progression exceptional-set count with a monotone Abel-summation weight.
-/

namespace QuadSign

open Finset ArithmeticFunction CubicDiagonal CubicExceptional CubicDiagonalReduction
open scoped ComplexConjugate

noncomputable section

/-- Entry of the column attached to the small divisor `a`. -/
def colEntry (N a q : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (β : ArithmeticFunction ℝ) : ℂ :=
  if q < N ∧ N < 2 * q ∧ a ∣ N - q then
    (β ((N - q) / a) : ℂ) * χ q ((N - q : ℕ) : ZMod q) else 0

theorem conv_expand (α β : ArithmeticFunction ℝ) (W n : ℕ) (hn : 0 < n)
    (hα : ∀ a, W < a → α a = 0) :
    (α * β) n = ∑ a ∈ Icc 1 W, if a ∣ n then α a * β (n / a) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => α a * β b),
    ← sum_filter]
  symm
  apply sum_subset
  · intro a ha
    obtain ⟨_, hdvd⟩ := mem_filter.mp ha
    exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
  · intro a ha hnot
    have hdvd := (Nat.mem_divisors.mp ha).1
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have haW : W < a := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0, by omega⟩, hdvd⟩)
    rw [hα a haW, zero_mul]

theorem halfRow_conv (P : Finset ℕ) (N W : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (α β : ArithmeticFunction ℝ) (hα : ∀ a, W < a → α a = 0) :
    halfRow P N χ (α * β) = ∑ a ∈ Icc 1 W, (α a : ℂ) * ∑ q ∈ P, colEntry N a q χ β := by
  unfold halfRow
  rw [sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  unfold colEntry
  by_cases h1 : q < N
  · by_cases h2 : N < 2 * q
    · rw [ite_eq_left ⟨h1, h2⟩, conv_expand α β W (N - q) (by omega) hα]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∣ N - q
      · rw [ite_eq_left ha, ite_eq_left ⟨h1, h2, ha⟩]
        push_cast
        ring
      · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2.2)]
        simp
    · rw [ite_eq_right (fun h => h2 h.2)]
      refine (sum_eq_zero fun a _ => ?_).symm
      rw [ite_eq_right (fun h => h2 h.2.1), mul_zero]
  · rw [ite_eq_right (fun h => h1 h.1)]
    refine (sum_eq_zero fun a _ => ?_).symm
    rw [ite_eq_right (fun h => h1 h.1), mul_zero]

theorem norm_sum_sq_le_card (W : ℕ) (c : ℕ → ℝ) (S : ℕ → ℂ) (A : ℝ)
    (hc : ∀ a, |c a| ≤ A) :
    ‖∑ a ∈ Icc 1 W, (c a : ℂ) * S a‖ ^ 2 ≤ ((W : ℝ) * A ^ 2) * ∑ a ∈ Icc 1 W, ‖S a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ Icc 1 W, (c a : ℂ) * S a‖ ≤ ∑ a ∈ Icc 1 W, |c a| * ‖S a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 W) (fun a => |c a|) (fun a => ‖S a‖)
  have h3 : ∑ a ∈ Icc 1 W, |c a| ^ 2 ≤ (W : ℝ) * A ^ 2 := by
    calc ∑ a ∈ Icc 1 W, |c a| ^ 2 ≤ ∑ _a ∈ Icc 1 W, A ^ 2 :=
          sum_le_sum fun a _ => pow_le_pow_left₀ (abs_nonneg _) (hc a) 2
      _ = (W : ℝ) * A ^ 2 := by simp
  calc ‖∑ a ∈ Icc 1 W, (c a : ℂ) * S a‖ ^ 2 ≤ (∑ a ∈ Icc 1 W, |c a| * ‖S a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ a ∈ Icc 1 W, |c a| ^ 2) * ∑ a ∈ Icc 1 W, ‖S a‖ ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_le_pairs (I P : Finset ℕ) (x : ℕ → ℕ → ℂ) :
    ∑ N ∈ I, ‖∑ q ∈ P, x q N‖ ^ 2 ≤
      ∑ q ∈ P, ∑ r ∈ P, ‖∑ N ∈ I, x q N * conj (x r N)‖ := by
  have hc : ((∑ N ∈ I, ‖∑ q ∈ P, x q N‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ P, ∑ r ∈ P, ∑ N ∈ I, x q N * conj (x r N) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
  calc ∑ N ∈ I, ‖∑ q ∈ P, x q N‖ ^ 2
        = ‖((∑ N ∈ I, ‖∑ q ∈ P, x q N‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ = ‖∑ q ∈ P, ∑ r ∈ P, ∑ N ∈ I, x q N * conj (x r N)‖ := by rw [hc]
    _ ≤ ∑ q ∈ P, ‖∑ r ∈ P, ∑ N ∈ I, x q N * conj (x r N)‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun q _ => norm_sum_le _ _

/-- Partial summation against a monotone weight bounded by `D`. -/
theorem abel_scaled (f : ℕ → ℂ) (w : ℕ → ℝ) (l t : ℕ) (M D : ℝ)
    (hlt : l ≤ t) (hM0 : 0 ≤ M) (hD : 0 < D)
    (hM : ∀ s, l ≤ s → s ≤ t → ‖∑ i ∈ Ico l s, f i‖ ≤ M)
    (hw : ∀ s, l ≤ s → s ≤ t → 0 ≤ w s ∧ w s ≤ D)
    (hmono : ∀ s, l ≤ s → s < t → w s ≤ w (s + 1)) :
    ‖∑ i ∈ Ico l t, f i * (w i : ℂ)‖ ≤ 2 * M * D := by
  have h := abel_Ico_unit_monotone f (fun i => w i / D) l t M hlt hM0 hM
    (fun s h1 h2 => ⟨div_nonneg (hw s h1 h2).1 hD.le, (div_le_one hD).mpr (hw s h1 h2).2⟩)
    (Or.inr fun s h1 h2 => div_le_div_of_nonneg_right (hmono s h1 h2) hD.le)
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : ∑ i ∈ Ico l t, f i * (w i : ℂ) =
      (D : ℂ) * ∑ i ∈ Ico l t, f i * ((w i / D : ℝ) : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
  calc D * ‖∑ i ∈ Ico l t, f i * ((w i / D : ℝ) : ℂ)‖ ≤ D * (2 * M) :=
        mul_le_mul_of_nonneg_left h hD.le
    _ = 2 * M * D := by ring

theorem colEntry_norm_le (N a q : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (β : ArithmeticFunction ℝ) (B : ℝ) (hB : 0 ≤ B) (R : ℕ) (hq : q ≤ 2 * R)
    (hβ0 : ∀ n, 0 ≤ β n) (hβB : ∀ n, n ≤ 4 * R + 1 → β n ≤ B) :
    ‖colEntry N a q χ β‖ ≤ B := by
  unfold colEntry
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 _)]
    have hb : β ((N - q) / a) ≤ B :=
      hβB _ ((Nat.div_le_self _ _).trans (by omega))
    calc β ((N - q) / a) * ‖χ q ((N - q : ℕ) : ZMod q)‖ ≤ B * 1 :=
          mul_le_mul hb (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) hB
      _ = B := mul_one B
  · simpa using hB

theorem pair_trivial (X a q r R : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (β : ArithmeticFunction ℝ) (B : ℝ) (hB : 0 ≤ B) (hq : q ≤ 2 * R) (hr : r ≤ 2 * R)
    (hβ0 : ∀ n, 0 ≤ β n) (hβB : ∀ n, n ≤ 4 * R + 1 → β n ≤ B) :
    ‖∑ N ∈ Ioc X (2 * X), colEntry N a q χ β * conj (colEntry N a r χ β)‖ ≤
      (X : ℝ) * B ^ 2 := by
  calc _ ≤ ∑ N ∈ Ioc X (2 * X), ‖colEntry N a q χ β * conj (colEntry N a r χ β)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _N ∈ Ioc X (2 * X), B ^ 2 := by
        refine sum_le_sum fun N _ => ?_
        rw [norm_mul, Complex.norm_conj, pow_two]
        exact mul_le_mul (colEntry_norm_le N a q χ β B hB R hq hβ0 hβB)
          (colEntry_norm_le N a r χ β B hB R hr hβ0 hβB) (norm_nonneg _) hB
    _ = (X : ℝ) * B ^ 2 := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        congr 1
        rw [show 2 * X - X = X by omega]

theorem dvd_sub_iff_modEq {a q N : ℕ} (h : q ≤ N) : a ∣ N - q ↔ N ≡ q [MOD a] :=
  (Nat.modEq_iff_dvd' h).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

theorem pair_good (X R R' a q r : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (β : ArithmeticFunction ℝ) (B T : ℝ)
    (hP : P ⊆ Ioc R (2 * R)) (hq : q ∈ P) (hr : r ∈ P) (hXR : X ≤ 4 * R)
    (hB : 0 < B) (hT : 0 ≤ T) (hR' : 4 * R < 2 ^ R')
    (hβ0 : ∀ n, 0 ≤ β n) (hβmono : ∀ m n, m ≤ n → β m ≤ β n)
    (hβB : ∀ n, n ≤ 4 * R + 1 → β n ≤ B)
    (hgood : q ∉ exceptional P R' χ (progressionRow R a r r (χ r)) T) :
    ‖∑ N ∈ Ioc X (2 * X), colEntry N a q χ β * conj (colEntry N a r χ β)‖ ≤
      2 * T * B ^ 2 := by
  have hq2 := (mem_Ioc.mp (hP hq)).2
  have hr2 := (mem_Ioc.mp (hP hr)).2
  by_cases hqr : q ≡ r [MOD a]
  swap
  · have hz : ∀ N, colEntry N a q χ β * conj (colEntry N a r χ β) = 0 := by
      intro N
      unfold colEntry
      split_ifs with h1 h2
      · exfalso
        have e1 := (dvd_sub_iff_modEq h1.1.le).mp h1.2.2
        have e2 := (dvd_sub_iff_modEq h2.1.le).mp h2.2.2
        exact hqr (e1.symm.trans e2)
      all_goals simp
    rw [sum_eq_zero (fun N _ => hz N), norm_zero]
    positivity
  set l := max X (max q r) + 1 with hl
  set t := max l (min (2 * X + 1) (min (2 * q) (2 * r))) with ht
  have hlt : l ≤ t := le_max_left _ _
  have ht2 : t ≤ 2 ^ R' := by omega
  have ht4 : t ≤ 4 * R + 1 := by omega
  have hrew : ∑ N ∈ Ioc X (2 * X), colEntry N a q χ β * conj (colEntry N a r χ β) =
      ∑ N ∈ Ico l t, (progressionRow R a r r (χ r) N * χ q (N : ZMod q)) *
        ((β ((N - q) / a) * β ((N - r) / a) : ℝ) : ℂ) := by
    symm
    rw [← sum_subset (s₁ := Ico l t) (s₂ := Ioc X (2 * X))]
    · refine sum_congr rfl fun N hN => ?_
      obtain ⟨hlN, hNt⟩ := mem_Ico.mp hN
      have hqN : q < N := by omega
      have hrN : r < N := by omega
      have hN2q : N < 2 * q := by omega
      have hN2r : N < 2 * r := by omega
      have hcq : ((N - q : ℕ) : ZMod q) = (N : ZMod q) := by
        rw [Nat.cast_sub hqN.le, ZMod.natCast_self, sub_zero]
      have hcr : ((N - r : ℕ) : ZMod r) = (N : ZMod r) := by
        rw [Nat.cast_sub hrN.le, ZMod.natCast_self, sub_zero]
      unfold colEntry progressionRow
      by_cases hNr : N ≡ r [MOD a]
      · have dq : a ∣ N - q := (dvd_sub_iff_modEq hqN.le).mpr (hNr.trans hqr.symm)
        have dr : a ∣ N - r := (dvd_sub_iff_modEq hrN.le).mpr hNr
        rw [ite_eq_left (show q < N ∧ N < 2 * q ∧ a ∣ N - q from ⟨hqN, hN2q, dq⟩),
          ite_eq_left (show r < N ∧ N < 2 * r ∧ a ∣ N - r from ⟨hrN, hN2r, dr⟩),
          ite_eq_left (show 1 ≤ N ∧ N ≤ 4 * R ∧ N ≡ r [MOD a] from ⟨by omega, by omega, hNr⟩),
          hcq, hcr, map_mul, Complex.conj_ofReal, Complex.star_def]
        push_cast
        ring
      · have dr : ¬ a ∣ N - r := fun h => hNr ((dvd_sub_iff_modEq hrN.le).mp h)
        rw [ite_eq_right (show ¬(1 ≤ N ∧ N ≤ 4 * R ∧ N ≡ r [MOD a]) from fun h => hNr h.2.2),
          ite_eq_right (show ¬(r < N ∧ N < 2 * r ∧ a ∣ N - r) from fun h => dr h.2.2)]
        simp
    · intro N hN
      obtain ⟨hlN, hNt⟩ := mem_Ico.mp hN
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro N hN hnot
      have hX := mem_Ioc.mp hN
      rw [mem_Ico] at hnot
      unfold colEntry
      split_ifs with h1 h2
      · exfalso
        omega
      all_goals simp
  rw [hrew]
  apply abel_scaled _ _ l t T (B ^ 2) hlt hT (by positivity)
  · intro s h1 h2
    exact good_interval hq hgood l s h1 (h2.trans ht2)
  · intro s h1 h2
    have hb1 : β ((s - q) / a) ≤ B := hβB _ ((Nat.div_le_self _ _).trans (by omega))
    have hb2 : β ((s - r) / a) ≤ B := hβB _ ((Nat.div_le_self _ _).trans (by omega))
    refine ⟨mul_nonneg (hβ0 _) (hβ0 _), ?_⟩
    rw [pow_two]
    exact mul_le_mul hb1 hb2 (hβ0 _) hB.le
  · intro s _ _
    have m1 : (s - q) / a ≤ (s + 1 - q) / a := Nat.div_le_div_right (by omega)
    have m2 : (s - r) / a ≤ (s + 1 - r) / a := Nat.div_le_div_right (by omega)
    exact mul_le_mul (hβmono _ _ m1) (hβmono _ _ m2) (hβ0 _) (hβ0 _)

/-- Energy of one column, uniformly in the conductor set and the coefficients. -/
theorem column_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X R a : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
      (β : ArithmeticFunction ℝ) (B δ : ℝ),
      P ⊆ Ioc R (2 * R) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
      X ≤ 4 * R → 0 < a → a ≤ R → 0 < δ → 0 < B →
      (∀ n, 0 ≤ β n) → (∀ m n, m ≤ n → β m ≤ β n) → (∀ n, n ≤ 4 * R + 1 → β n ≤ B) →
      ∑ N ∈ Ioc X (2 * X), ‖∑ q ∈ P, colEntry N a q χ β‖ ^ 2 ≤
        (R : ℝ) * ((R : ℝ) * (2 * (5 * (R : ℝ) / (a : ℝ) * δ) * B ^ 2) +
          C * (2 * (a : ℝ)) ^ 3 * (8 * (R : ℝ)) ^ ε * (δ⁻¹) ^ 6 * ((X : ℝ) * B ^ 2)) := by
  obtain ⟨C, hC, hex⟩ := progression_exceptions ε hε
  refine ⟨C, hC, ?_⟩
  intro X R a P χ β B δ hP hprime hn hXR ha haR hδ hB hβ0 hβmono hβB
  have hR0 : 0 < R := lt_of_lt_of_le ha haR
  have hcard : (P.card : ℝ) ≤ R := by
    have h := card_le_card hP
    rw [Nat.card_Ioc] at h
    exact_mod_cast (show P.card ≤ R by omega)
  refine (energy_le_pairs _ _ _).trans ?_
  rw [sum_comm]
  set T : ℝ := 5 * (R : ℝ) / (a : ℝ) * δ with hT
  have hT0 : 0 ≤ T := by positivity
  set K : ℝ := C * (2 * (a : ℝ)) ^ 3 * (8 * (R : ℝ)) ^ ε * (δ⁻¹) ^ 6 with hK
  have hrow : ∀ r ∈ P, ∑ q ∈ P, ‖∑ N ∈ Ioc X (2 * X),
      colEntry N a q χ β * conj (colEntry N a r χ β)‖ ≤
      (R : ℝ) * (2 * T * B ^ 2) + K * ((X : ℝ) * B ^ 2) := by
    intro r hr
    obtain ⟨R', hR', _, hcount⟩ := hex P R a r r χ δ hP hprime hn hR0 ha haR hδ
    set E := exceptional P R' χ (progressionRow R a r r (χ r)) (5 * (R : ℝ) / (a : ℝ) * δ)
    have hq2 : ∀ q ∈ P, q ≤ 2 * R := fun q hq => (mem_Ioc.mp (hP hq)).2
    calc ∑ q ∈ P, ‖∑ N ∈ Ioc X (2 * X), colEntry N a q χ β * conj (colEntry N a r χ β)‖
        ≤ ∑ q ∈ P, (2 * T * B ^ 2 + if q ∈ E then (X : ℝ) * B ^ 2 else 0) := by
          refine sum_le_sum fun q hq => ?_
          by_cases hqE : q ∈ E
          · rw [ite_eq_left hqE]
            have := pair_trivial X a q r R χ β B hB.le (hq2 q hq) (hq2 r hr) hβ0 hβB
            have h2 : 0 ≤ 2 * T * B ^ 2 := by positivity
            linarith
          · rw [ite_eq_right hqE, add_zero]
            exact pair_good X R R' a q r P χ β B T hP hq hr hXR hB hT0 hR' hβ0 hβmono hβB hqE
      _ = (P.card : ℝ) * (2 * T * B ^ 2) + ((P.filter (· ∈ E)).card : ℝ) * ((X : ℝ) * B ^ 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (R : ℝ) * (2 * T * B ^ 2) + K * ((X : ℝ) * B ^ 2) := by
          have hEP : ((P.filter (· ∈ E)).card : ℝ) ≤ K := by
            refine le_trans ?_ hcount
            exact_mod_cast card_le_card (fun q hq => (mem_filter.mp hq).2)
          gcongr
  calc ∑ r ∈ P, ∑ q ∈ P, ‖∑ N ∈ Ioc X (2 * X),
        colEntry N a q χ β * conj (colEntry N a r χ β)‖
      ≤ ∑ _r ∈ P, ((R : ℝ) * (2 * T * B ^ 2) + K * ((X : ℝ) * B ^ 2)) := sum_le_sum hrow
    _ = (P.card : ℝ) * ((R : ℝ) * (2 * T * B ^ 2) + K * ((X : ℝ) * B ^ 2)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) * ((R : ℝ) * (2 * T * B ^ 2) + K * ((X : ℝ) * B ^ 2)) := by
        gcongr

/-- General Type I bound for `α * β` with `α` supported on `[1, W]`. -/
theorem typeI_general (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X R W : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
      (α β : ArithmeticFunction ℝ) (A B δ : ℝ),
      P ⊆ Ioc R (2 * R) → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, χ p ≠ 1) →
      X ≤ 4 * R → 1 ≤ W → W ≤ R → 0 < δ → 0 < B →
      (∀ a, W < a → α a = 0) → (∀ a, |α a| ≤ A) →
      (∀ n, 0 ≤ β n) → (∀ m n, m ≤ n → β m ≤ β n) → (∀ n, n ≤ 4 * R + 1 → β n ≤ B) →
      quadEnergy X (fun N => halfRow P N χ (α * β)) ≤
        (W : ℝ) ^ 2 * A ^ 2 * B ^ 2 * (10 * (R : ℝ) ^ 3 * δ +
          C * (W : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ε * (δ⁻¹) ^ 6 * R * X) := by
  obtain ⟨C, hC, hcol⟩ := column_energy ε hε
  refine ⟨8 * C, by positivity, ?_⟩
  intro X R W P χ α β A B δ hP hprime hn hXR hW1 hWR hδ hB hα hαA hβ0 hβmono hβB
  have hA : 0 ≤ A := (abs_nonneg _).trans (hαA 0)
  unfold quadEnergy
  simp_rw [halfRow_conv P _ W χ α β hα]
  set S : ℕ → ℕ → ℂ := fun a N => ∑ q ∈ P, colEntry N a q χ β with hS
  set Bd : ℝ := (R : ℝ) * ((R : ℝ) * (2 * (5 * (R : ℝ) * δ) * B ^ 2) +
      C * (2 * (W : ℝ)) ^ 3 * (8 * (R : ℝ)) ^ ε * (δ⁻¹) ^ 6 * ((X : ℝ) * B ^ 2)) with hBd
  have hcolW : ∀ a ∈ Icc 1 W, ∑ N ∈ Ioc X (2 * X), ‖S a N‖ ^ 2 ≤ Bd := by
    intro a ha
    obtain ⟨ha1, haW⟩ := mem_Icc.mp ha
    refine (hcol X R a P χ β B δ hP hprime hn hXR ha1 (haW.trans hWR) hδ hB
      hβ0 hβmono hβB).trans ?_
    have h1 : 5 * (R : ℝ) / (a : ℝ) * δ ≤ 5 * (R : ℝ) * δ := by
      gcongr
      exact div_le_self (by positivity) (by exact_mod_cast ha1)
    have h2 : (2 * (a : ℝ)) ^ 3 ≤ (2 * (W : ℝ)) ^ 3 := by
      gcongr
    rw [hBd]
    gcongr
  calc ∑ N ∈ Ioc X (2 * X), ‖∑ a ∈ Icc 1 W, (α a : ℂ) * S a N‖ ^ 2
      ≤ ∑ N ∈ Ioc X (2 * X), ((W : ℝ) * A ^ 2) * ∑ a ∈ Icc 1 W, ‖S a N‖ ^ 2 :=
        sum_le_sum fun N _ => norm_sum_sq_le_card W α (fun a => S a N) A hαA
    _ = ((W : ℝ) * A ^ 2) * ∑ a ∈ Icc 1 W, ∑ N ∈ Ioc X (2 * X), ‖S a N‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ ≤ ((W : ℝ) * A ^ 2) * ∑ _a ∈ Icc 1 W, Bd :=
        mul_le_mul_of_nonneg_left (sum_le_sum hcolW) (by positivity)
    _ = _ := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, hBd]
        push_cast
        ring

/-! ### The three Type I pieces of the Vaughan identity -/

theorem vaughan_typeI_eq (U : ℕ) :
    vonMangoldt - quadBilinearTail U U =
      afCut U vonMangoldt + afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log -
      (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  have hv : vonMangoldt =
      afCut U vonMangoldt + afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log -
      (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) + quadBilinearTail U U :=
    cubic_vaughan U U
  nth_rw 1 [hv]
  abel

theorem energy_three (X : ℕ) (x y z : ℕ → ℂ) :
    quadEnergy X (fun N => x N + y N - z N) ≤
      3 * (quadEnergy X x + quadEnergy X y + quadEnergy X z) := by
  unfold quadEnergy
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun N _ => ?_
  have hs : ‖x N + y N - z N‖ ≤ ‖x N‖ + ‖y N‖ + ‖z N‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le (x N) (y N)])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  nlinarith [sq_nonneg (‖x N‖ - ‖y N‖), sq_nonneg (‖y N‖ - ‖z N‖), sq_nonneg (‖x N‖ - ‖z N‖)]

/-- Short support: a coefficient vanishing above `U` and bounded by `F`. -/
theorem short_support_energy (X U : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) (F : ℝ) (hF0 : 0 ≤ F) (hF : ∀ n, |f n| ≤ F)
    (hsupp : ∀ n, U < n → f n = 0) :
    quadEnergy X (fun N => halfRow P N χ f) ≤ (X : ℝ) * ((U : ℝ) * F) ^ 2 := by
  unfold quadEnergy
  have hrow : ∀ N, ‖halfRow P N χ f‖ ≤ (U : ℝ) * F := by
    intro N
    unfold halfRow
    set S := P.filter (fun q => q < N ∧ N < 2 * q)
    calc ‖∑ q ∈ S, (f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)‖
        ≤ ∑ q ∈ S, ‖(f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ S, if N - q ≤ U then F else 0 := by
          refine sum_le_sum fun q _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          split_ifs with h
          · calc |f (N - q)| * ‖χ q ((N - q : ℕ) : ZMod q)‖ ≤ F * 1 :=
                  mul_le_mul (hF _) (DirichletCharacter.norm_le_one _ _) (norm_nonneg _) hF0
              _ = F := mul_one F
          · rw [hsupp _ (by omega)]
            simp
      _ = ((S.filter (fun q => N - q ≤ U)).card : ℝ) * F := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * F := by
          gcongr
          have hsub : S.filter (fun q => N - q ≤ U) ⊆ Ico (N - U) N := by
            intro q hq
            obtain ⟨hqS, hqU⟩ := mem_filter.mp hq
            have := (mem_filter.mp hqS).2
            exact mem_Ico.mpr ⟨by omega, this.1⟩
          have h := card_le_card hsub
          rw [Nat.card_Ico] at h
          exact_mod_cast h.trans (by omega)
  calc ∑ N ∈ Ioc X (2 * X), ‖halfRow P N χ f‖ ^ 2
      ≤ ∑ _N ∈ Ioc X (2 * X), ((U : ℝ) * F) ^ 2 :=
        sum_le_sum fun N _ => pow_le_pow_left₀ (norm_nonneg _) (hrow N) 2
    _ = (X : ℝ) * ((U : ℝ) * F) ^ 2 := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * X - X = X by omega]

theorem moebius_vonMangoldt_abs_le_log (U a : ℕ) :
    |(afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt) a| ≤
      Real.log a := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ a.divisorsAntidiagonal,
        afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.1 * afCut U vonMangoldt x.2|
      ≤ ∑ x ∈ a.divisorsAntidiagonal, |afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
          x.1 * afCut U vonMangoldt x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ a.divisorsAntidiagonal, vonMangoldt x.2 := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        have h2 : |afCut U vonMangoldt x.2| ≤ vonMangoldt x.2 := by
          rw [afCut_apply]
          split_ifs
          · exact (abs_of_nonneg vonMangoldt_nonneg).le
          · simp
        exact (mul_le_of_le_one_left (abs_nonneg _) (afCut_moebius_unit U x.1)).trans h2
    _ = Real.log a := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ b => vonMangoldt b), Nat.sum_div_divisors,
          vonMangoldt_sum]


/-! ### Numerical bookkeeping with `y = X ^ (1/100)` -/

theorem hundredth_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ ((1 : ℝ) / 100)) ^ n = x ^ ((n : ℝ) / 100) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

theorem log_le_hundred (z : ℝ) (hz : 0 ≤ z) : Real.log z ≤ 100 * z ^ ((1 : ℝ) / 100) := by
  have h := Real.log_le_rpow_div hz (by norm_num : (0 : ℝ) < 1 / 100)
  rw [div_eq_mul_inv] at h
  norm_num at h
  linarith

/-- The common bracket of `typeI_general` at `δ = y⁻¹³`, `ε = 1/100`. -/
theorem bracket_bound (C0 y : ℝ) (hC0 : 0 < C0) (hy : 1 ≤ y) (R X W : ℕ)
    (hR : (R : ℝ) ≤ 2 * y ^ 100) (hX : (X : ℝ) = y ^ 100) (hW : (W : ℝ) ≤ y ^ 2)
    (hE : (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) ≤ 16 * y) :
    10 * (R : ℝ) ^ 3 * (y ^ 13)⁻¹ +
        C0 * (W : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) * ((y ^ 13)⁻¹)⁻¹ ^ 6 * R * X ≤
      (80 + 32 * C0) * y ^ 287 := by
  have hy0 : 0 < y := by linarith
  have h1 : 10 * (R : ℝ) ^ 3 * (y ^ 13)⁻¹ ≤ 80 * y ^ 287 := by
    have hR3 : (R : ℝ) ^ 3 ≤ (2 * y ^ 100) ^ 3 := by gcongr
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc 10 * (R : ℝ) ^ 3 ≤ 10 * (2 * y ^ 100) ^ 3 := by gcongr
      _ = 80 * y ^ 287 * y ^ 13 := by ring
  have h2 : C0 * (W : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) * ((y ^ 13)⁻¹)⁻¹ ^ 6 * R * X ≤
      32 * C0 * y ^ 287 := by
    rw [inv_inv, hX]
    calc C0 * (W : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) * (y ^ 13) ^ 6 * R * y ^ 100
        ≤ C0 * (y ^ 2) ^ 3 * (16 * y) * (y ^ 13) ^ 6 * (2 * y ^ 100) * y ^ 100 := by gcongr
      _ = 32 * C0 * y ^ 285 := by ring
      _ ≤ 32 * C0 * y ^ 287 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by norm_num)) (by positivity)
  linarith

theorem zeta_real_apply (n : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n = if n = 0 then 0 else 1 := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  split_ifs <;> simp

theorem zeta_real_nonneg (n : ℕ) : 0 ≤ (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n := by
  rw [zeta_real_apply]
  split_ifs <;> norm_num

theorem zeta_real_le_one (n : ℕ) : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n ≤ 1 := by
  rw [zeta_real_apply]
  split_ifs <;> norm_num

theorem zeta_real_mono (m n : ℕ) (h : m ≤ n) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m ≤
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zeta_real_apply 0, ite_eq_left rfl]
    exact zeta_real_nonneg n
  · rw [zeta_real_apply, zeta_real_apply, ite_eq_right (Nat.pos_iff_ne_zero.mp hm),
      ite_eq_right (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hm h))]

theorem log_real_mono (m n : ℕ) (h : m ≤ n) :
    (ArithmeticFunction.log : ArithmeticFunction ℝ) m ≤ ArithmeticFunction.log n := by
  rw [ArithmeticFunction.log_apply, ArithmeticFunction.log_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

/-- Type I energy bound for the half rows (shared contract form). -/
theorem typeI_energy_bound :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
        ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
          (∀ p ∈ P, p.Prime) →
          ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
            (∀ p ∈ P, χ p ≠ 1) →
            (∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1) →
            quadEnergy X (fun N => halfRow P N χ
              (vonMangoldt - quadBilinearTail (quadCutoff X) (quadCutoff X))) ≤
              C * (X : ℝ) ^ (3 - δ) := by
  obtain ⟨C0, hC0, hgen⟩ := typeI_general ((1 : ℝ) / 100) (by norm_num)
  set K : ℝ := 3 * (10 ^ 4 + 820000 * (80 + 32 * C0)) with hK
  refine ⟨K, 1 / 20, by positivity, by norm_num, by norm_num, 2 ^ 100, by norm_num, ?_⟩
  intro X R hX hXR hRX P hP hprime χ hn _
  -- the scale `y = X ^ (1/100)`
  have hx0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  set y : ℝ := (X : ℝ) ^ ((1 : ℝ) / 100) with hydef
  have hxy : (X : ℝ) = y ^ 100 := by
    rw [hydef, hundredth_pow _ hx0 100]
    norm_num
  have hy2 : 2 ≤ y := by
    have h1 : ((2 : ℝ) ^ 100) ^ ((1 : ℝ) / 100) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (2 : ℝ) ^ 100 ≤ (X : ℝ) := by exact_mod_cast hX
    rw [← h1, hydef]
    exact Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  clear hX
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy100 : 1 ≤ y ^ 100 := one_le_pow₀ hy1
  set U := quadCutoff X with hUdef
  have hUy : (U : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith)
  have hRx : (R : ℝ) ≤ 2 * y ^ 100 := by
    rw [← hxy]
    exact_mod_cast hRX
  have hxR : y ^ 100 ≤ 4 * (R : ℝ) := by
    rw [← hxy]
    exact_mod_cast hXR
  have hy98 : 4 * y ^ 2 ≤ y ^ 100 := by
    have h4 : (4 : ℝ) ≤ y ^ 98 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 98 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ y ^ 98 := pow_le_pow_left₀ (by norm_num) hy2 98
    calc 4 * y ^ 2 ≤ y ^ 98 * y ^ 2 := by gcongr
      _ = y ^ 100 := by ring
  have hyy2 : y ≤ y ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hy0.le hy1
  have hUUy : ((U * U : ℕ) : ℝ) ≤ y ^ 2 := by
    push_cast
    rw [pow_two]
    exact mul_le_mul hUy hUy (Nat.cast_nonneg U) hy0.le
  have hUR : U ≤ R := by
    have : (U : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hUUR : U * U ≤ R := by
    have : ((U * U : ℕ) : ℝ) ≤ R := by linarith
    exact_mod_cast this
  have hR1 : 1 ≤ R := hU1.trans hUR
  have hUX : U * U ≤ X := by
    have : ((U * U : ℕ) : ℝ) ≤ X := by
      rw [hxy]
      linarith [sq_nonneg y]
    exact_mod_cast this
  have hE : (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) ≤ 16 * y := by
    have h1 : 8 * (R : ℝ) ≤ 16 * X := by rw [hxy]; linarith
    calc (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) ≤ (16 * (X : ℝ)) ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (16 : ℝ) ^ ((1 : ℝ) / 100) * y := Real.mul_rpow (by norm_num) hx0
      _ ≤ 16 * y := by
          gcongr
          calc (16 : ℝ) ^ ((1 : ℝ) / 100) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 16 := Real.rpow_one 16
  have hlogx : Real.log X ≤ 100 * y := log_le_hundred _ hx0
  have hlogx0 : 0 ≤ Real.log X := Real.log_nonneg (by rw [hxy]; exact hy100)
  -- piece 1: short support
  have hE1 : quadEnergy X (fun N => halfRow P N χ (afCut U vonMangoldt)) ≤ 10 ^ 4 * y ^ 293 := by
    have hUX' : U ≤ X := le_trans (Nat.le_mul_of_pos_left U hU1) hUX
    have h := short_support_energy X U P χ (afCut U vonMangoldt) (Real.log X) hlogx0
      (by
        intro n
        rw [afCut_apply]
        split_ifs with hn'
        · exact (vonMangoldt_bounded hn' hU1).trans
            (Real.log_le_log (by exact_mod_cast hU1) (by exact_mod_cast hUX'))
        · simpa using hlogx0)
      (fun n hn' => by rw [afCut_apply, ite_eq_right (Nat.not_le.mpr hn')])
    refine h.trans ?_
    have hXle : (X : ℝ) ≤ y ^ 100 := hxy.le
    calc (X : ℝ) * ((U : ℝ) * Real.log X) ^ 2 ≤ y ^ 100 * (y * (100 * y)) ^ 2 := by gcongr
      _ = 10 ^ 4 * y ^ 104 := by ring
      _ ≤ 10 ^ 4 * y ^ 293 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num)) (by norm_num)
  -- piece 2: `μ_U * log`
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hB2pos : 0 < Real.log ((4 * R + 1 : ℕ) : ℝ) :=
    Real.log_pos (by push_cast; linarith)
  have hB2 : Real.log ((4 * R + 1 : ℕ) : ℝ) ≤ 900 * y := by
    have h1 : ((4 * R + 1 : ℕ) : ℝ) ≤ 9 * X := by
      push_cast
      have hRX' : (R : ℝ) ≤ 2 * X := by exact_mod_cast hRX
      have hX1 : (1 : ℝ) ≤ X := by rw [hxy]; exact hy100
      linarith
    calc Real.log ((4 * R + 1 : ℕ) : ℝ) ≤ Real.log (9 * X) :=
          Real.log_le_log (by positivity) h1
      _ ≤ 100 * (9 * (X : ℝ)) ^ ((1 : ℝ) / 100) := log_le_hundred _ (by positivity)
      _ = 100 * ((9 : ℝ) ^ ((1 : ℝ) / 100) * y) := by rw [Real.mul_rpow (by norm_num) hx0]
      _ ≤ 100 * (9 * y) := by
          gcongr
          calc (9 : ℝ) ^ ((1 : ℝ) / 100) ≤ (9 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 9 := Real.rpow_one 9
      _ = 900 * y := by ring
  have hE2 : quadEnergy X (fun N => halfRow P N χ
      (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log)) ≤
      810000 * (80 + 32 * C0) * y ^ 293 := by
    have h := hgen X R U P χ (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ))
      ArithmeticFunction.log 1 (Real.log ((4 * R + 1 : ℕ) : ℝ)) (y ^ 13)⁻¹
      hP hprime hn hXR hU1 hUR (by positivity) hB2pos
      (fun a ha => afCut_moebius_zero U a ha) (fun a => afCut_moebius_unit U a)
      (fun n => by rw [ArithmeticFunction.log_apply]; exact Real.log_natCast_nonneg n)
      log_real_mono
      (fun n hn' => by
        have := log_real_mono n (4 * R + 1) hn'
        rwa [ArithmeticFunction.log_apply] at this)
    refine h.trans ?_
    have hbr := bracket_bound C0 y hC0 hy1 R X U hRx hxy (hUy.trans hyy2) hE
    calc (U : ℝ) ^ 2 * 1 ^ 2 * Real.log ((4 * R + 1 : ℕ) : ℝ) ^ 2 *
          (10 * (R : ℝ) ^ 3 * (y ^ 13)⁻¹ +
            C0 * (U : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) * ((y ^ 13)⁻¹)⁻¹ ^ 6 * R * X)
        ≤ y ^ 2 * 1 ^ 2 * (900 * y) ^ 2 * ((80 + 32 * C0) * y ^ 287) := by gcongr
      _ = 810000 * (80 + 32 * C0) * y ^ 291 := by ring
      _ ≤ 810000 * (80 + 32 * C0) * y ^ 293 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by norm_num)) (by positivity)
  -- piece 3: `(μ_U * Λ_U) * ζ`
  have hE3 : quadEnergy X (fun N => halfRow P N χ
      ((afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) ≤
      10 ^ 4 * (80 + 32 * C0) * y ^ 293 := by
    have h := hgen X R (U * U) P χ
      (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt)
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (Real.log X) 1 (y ^ 13)⁻¹
      hP hprime hn hXR (Nat.mul_le_mul hU1 hU1) hUUR (by positivity) one_pos
      (fun a ha => first_convolution_supported U U a ha _ _)
      (fun a => by
        by_cases haX : a ≤ X
        · refine (moebius_vonMangoldt_abs_le_log U a).trans ?_
          rcases Nat.eq_zero_or_pos a with rfl | ha0
          · simpa using hlogx0
          · exact Real.log_le_log (by exact_mod_cast ha0) (by exact_mod_cast haX)
        · rw [first_convolution_supported U U a
            (lt_of_le_of_lt hUX (Nat.lt_of_not_le haX)), abs_zero]
          exact hlogx0)
      zeta_real_nonneg zeta_real_mono (fun n _ => zeta_real_le_one n)
    refine h.trans ?_
    have hbr := bracket_bound C0 y hC0 hy1 R X (U * U) hRx hxy hUUy hE
    calc ((U * U : ℕ) : ℝ) ^ 2 * Real.log X ^ 2 * 1 ^ 2 *
          (10 * (R : ℝ) ^ 3 * (y ^ 13)⁻¹ +
            C0 * ((U * U : ℕ) : ℝ) ^ 3 * (8 * (R : ℝ)) ^ ((1 : ℝ) / 100) *
              ((y ^ 13)⁻¹)⁻¹ ^ 6 * R * X)
        ≤ (y ^ 2) ^ 2 * (100 * y) ^ 2 * 1 ^ 2 * ((80 + 32 * C0) * y ^ 287) := by gcongr
      _ = 10 ^ 4 * (80 + 32 * C0) * y ^ 293 := by ring
  -- combine
  have hsplit : (fun N => halfRow P N χ (vonMangoldt - quadBilinearTail U U)) =
      fun N => halfRow P N χ (afCut U vonMangoldt) +
        halfRow P N χ (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          ArithmeticFunction.log) -
        halfRow P N χ ((afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          afCut U vonMangoldt) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    funext N
    rw [vaughan_typeI_eq, halfRow_sub, halfRow_add]
  rw [hsplit]
  refine (energy_three X _ _ _).trans ?_
  have hfin : y ^ 295 = (X : ℝ) ^ ((3 : ℝ) - 1 / 20) := by
    rw [hydef, hundredth_pow _ hx0 295]
    norm_num
  rw [← hfin]
  have hy293 : y ^ 293 ≤ y ^ 295 := pow_le_pow_right₀ hy1 (by norm_num)
  have hpos : 0 ≤ y ^ 293 := by positivity
  have hsum : 3 * (quadEnergy X (fun N => halfRow P N χ (afCut U vonMangoldt)) +
      quadEnergy X (fun N => halfRow P N χ
        (afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log)) +
      quadEnergy X (fun N => halfRow P N χ
        ((afCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * afCut U vonMangoldt) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)))) ≤ K * y ^ 293 := by
    rw [hK]
    linarith
  refine hsum.trans ?_
  exact mul_le_mul_of_nonneg_left hy293 (by rw [hK]; positivity)

end

end QuadSign
