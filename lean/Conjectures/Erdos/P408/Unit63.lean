import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58
import Conjectures.Erdos.P408.Unit59
import Conjectures.Erdos.P408.Unit60
import Conjectures.Erdos.P408.Unit61
import Conjectures.Erdos.P408.Unit62
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.CardIntervalMod

section
namespace Erdos408.TwoSided
open Filter
namespace ConstHigh
open scoped Classical in
theorem integral_constCoeff_side_le {q q₀ c₀ C₀ vlo vhi alo ahi: ℝ} {K₀: ℕ} {CN c: ℝ}
    {d : ℕ} (halo : 1 / 10 < alo) {Cm A₀ C₈ CW CNN KJ B' D As G : ℝ} {N : ℕ}
    {M₁ : ℕ → ℝ} (hD : 1 ≤ D) (hB'1 : 1 ≤ B') (hB'Cm : Cm + 1 ≤ B')
    (eA : -(2 * As) + 3 - D + 2 * CW ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eB : -(2 * D) + 2 * C₈ - B' ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eC : -(2 * D) + 2 * C₈ - G ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eE : -(2 * D) + 1 - N ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm))
    (eF : -(5 * D) + 2 * ((d : ℝ) + 3) + 2 * (CW + 1) + 1 ≤ -(A₀ + 4 + 4 * D)) {x : ℝ}
    (hsc : 2 ≤ x ∧ 4 ≤ Real.log x ∧ x ^ (-(1 / 100 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.exp (KJ * (Real.log x ^ (0.36 : ℝ) + Real.log x ^ (0.73 : ℝ) *
        Real.log (Real.log x))) * x ^ (-(1 / 150 : ℝ)) ≤ Real.log x ^ (-G) ∧
      Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
        Real.exp (Real.log x ^ (0.38 : ℝ)) ∧
      16 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x ∧
      2 * Real.log x ^ D ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) ∧
      4 * Real.log x ^ D ≤ x ∧ Real.log x ^ B' ≤ x * Real.log x ^ (Cm + 2))
    (hE10 : ∀ (A : ℕ → ℂ) (R : ℝ) (k β lo hi : ℕ) (t : ℝ),
      (∀ d, A d ≠ 0 →
        1 ≤ d ∧ (d : ℝ) ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧ Nat.Coprime d k) →
      ∑ d ∈ Finset.Icc 1 ⌊Real.exp (2 * Real.log x ^ (0.47 : ℝ))⌋₊, ‖A d‖ / d ≤
        Real.log x ^ C₈ →
      x ^ (99 / 100 : ℝ) ≤ R → R ≤ lo + 1 → (hi : ℝ) ≤ 2 * R → 1 ≤ k →
      (k : ℝ) ≤ Real.log x ^ Cm → 1 ≤ |t| → |t| ≤ x ^ 3 →
      ‖(R : ℂ)⁻¹ * ∑ n ∈ (Finset.Ioc lo hi).filter (· ≡ β [MOD k]),
          (∑ d ∈ n.divisors, A d) * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        Real.log x ^ C₈ * (12 / |t| + x ^ (-(1 / 150 : ℝ))))
    (h𝒲 : ∀ (r : ℕ) (a : Fin r → ℝ), InertAdmissible K₀ CN alo ahi x a →
      ∀ n, 0 ≤ markedWeight Finset.univ q (fun i => band x (a i)) n ∧
        markedWeight Finset.univ q (fun i => band x (a i)) n ≤ Real.log x)
    (hκ : ∀ (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
      AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) → ∀ V : ℝ, vlo ≤ V →
        |slotMean x u v Bc / V| ≤ Real.log x ^ ((d + 3 : ℕ) : ℝ))
    (hcop : ∀ d k : ℕ, d ≠ 0 → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
      (∀ p ∈ d.primeFactors, Real.exp (Real.log x ^ (1 / 10 : ℝ)) ≤ p) → Nat.Coprime d k)
    (hS16 : ∀ (Y P Tmax : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
        x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ 2 → 0 ≤ Tmax → Tmax ≤ Y →
        Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
        (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
        (((Finset.Icc (-⌈Tmax⌉ - 1) ⌈Tmax⌉).filter fun j : ℤ =>
            ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ Tmax ∧
              Real.log x ^ (-As) <
                ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
          Real.exp (KJ * (Real.log x ^ (0.36 : ℝ) +
            Real.log x ^ (0.73 : ℝ) * Real.log (Real.log x))))
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ} {big : Finset ι}
    (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big) {gs : ι} (hgs : gs ∉ big) {r : ℕ}
    {a : Fin r → ℝ} {u v : Fin (d + 1) → ℝ} {Bc : (Fin d → ℕ) → ℝ}
    (hin : InertAdmissible K₀ CN alo ahi x a) (hsl : AdmissibleSlots c x u v)
    (hBc : ∀ Q, |Bc Q| ≤ 1) {J : ℕ} {C : ι → Finset (Fin J)} {b : (ι → Fin (J + 1) → ℕ) → ℂ}
    (hW : ∀ n, ‖markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n‖ ≤
      Real.log x ^ CW)
    {ψ₁ : ℝ → ℂ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁)
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (hψd : ∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j)
    {Y σ : ℝ} {k : ℕ} {h : ℤ} (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ))) (hσ : |σ| ≤ Real.log x ^ Cm)
    (hk₁ : 1 ≤ k) (hk₂ : (k : ℝ) ≤ Real.log x ^ Cm) {A : ℕ → ℂ}
    (hA : DivisorModel x q q₀ a P (Function.update (unsharedSlots C) gs ∅) b C₈ CNN N A)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (hint : ∀ t ∈ Set.Icc t₁ t₂, Real.log x ^ B' ≤ |t| ∧ |t| ≤ x * Real.log x ^ (Cm + 2))
    (hlen : t₂ - t₁ ≤ x * Real.log x ^ (Cm + 2)) :
    ∫ t in t₁..t₂, ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
      256 * (8 * M₁ 0 ^ 2 * (195 + 18 * (2304 + 629 + 65 * CNN)) +
        2 * (3888 * 258 * M₁ 1 ^ 2)) * Real.log x ^ (-A₀) := by
  obtain ⟨hx2, hL4, hxC, hxD, h38, h47, h27, h4D, -⟩ := hsc
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hcc : constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ = fun w : ℕ =>
      ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) *
        ((slotMean x u v Bc / harmonicMass (P gs) : ℝ) : ℂ) * ∑ p ∈ (P gs).filter (· ∣ w),
          (fun n => (markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) *
            markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n) (w / p) := rfl
  rw [hcc]
  obtain ⟨hYx, hYx3, hxh, hYsq, hT₀E, hT₀0, hT₀Y, h2Y⟩ :=
    ConstHigh.time_scales (Cm := Cm) hx2 hL1 h38 h47 hY₁ hY₂
  obtain ⟨hδ0, hδ, hδx, hδx'⟩ := ConstHigh.grid_scales hL4 hD h27 h4D
  have hκ' : ‖((slotMean x u v Bc / harmonicMass (P gs) : ℝ) : ℂ)‖ ≤
      Real.log x ^ ((d : ℝ) + 3) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have := hκ u v Bc hsl hBc _ (hadm.2.2.2.2.2.1 gs).1
    push_cast at this
    exact this
  have hH : ∀ n, ‖(markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) *
      markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n‖ ≤
        Real.log x ^ (CW + 1) := by
    intro n
    obtain ⟨h0, h1⟩ := h𝒲 r a hin n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Real.rpow_add hL0, Real.rpow_one,
      mul_comm (Real.log x ^ CW)]
    exact mul_le_mul h1 (hW n) (norm_nonneg _) hL0.le
  have hsupp : ∀ d, A d ≠ 0 →
      1 ≤ d ∧ (d : ℝ) ≤ Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ∧ Nat.Coprime d k := by
    intro d hd
    obtain ⟨hsq, hdE, hpr⟩ := hA.1 d hd
    exact ⟨Nat.pos_of_ne_zero hsq.ne_zero, hdE, hcop d k hsq.ne_zero hk₁ hk₂ fun p hp =>
      ConstHigh.exp_le_of_mem_active_or_band hadm hin halo.le hL1 (hpr p hp)⟩
  have hCNN : 0 ≤ CNN := by
    have h1 := hA.2.2 1 le_rfl
    have h2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h1
    rw [mul_one] at h2
    exact nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos hL0 _)
  have hcB : 4 ≤ Real.log x ^ B' := by
    calc (4 : ℝ) ≤ Real.log x := hL4
      _ = Real.log x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log x ^ B' := Real.rpow_le_rpow_of_exponent_le hL1 hB'1
  have hσB : |σ| ≤ Real.log x ^ B' / 2 := by
    have h1 : Real.log x ^ (Cm + 1) ≤ Real.log x ^ B' :=
      Real.rpow_le_rpow_of_exponent_le hL1 hB'Cm
    rw [Real.rpow_add hL0, Real.rpow_one] at h1
    have h2 : 0 ≤ Real.log x ^ Cm := Real.rpow_nonneg hL0.le _
    have h3 := mul_le_mul_of_nonneg_left hL4 h2
    linarith
  exact ConstHigh.integral_twistedPoly_const_le_rpow (x := x) (Y := Y) (σ := σ)
    (T₀ := x * Real.log x ^ (Cm + 2)) (C₈ := C₈) (CNN := CNN) (Nexp := (N : ℝ)) (D := D)
    (As := As) (B' := B') (G := G) (CW := CW) (d' := (d : ℝ) + 3) (Cm := Cm) (A₀ := A₀)
    (M₀ := M₁ 0) (M₁ := M₁ 1) (h := h) (k := k) (Ps := P gs) (A₀' := A) (ψ := ψ₁)
    (κ := ((slotMean x u v Bc / harmonicMass (P gs) : ℝ) : ℂ))
    (H := fun n => (markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) *
      markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n) h12 (by linarith)
    hint hlen hσB hx2 hL1 hδ0
    hδ (by linarith) hψs hψ (fun y => by simpa using hψd 0 y) (hψd 1) hκ'
    (ConstHigh.mem_smallGroup_bounds hadm hgs) hk₁ hk₂ hH hYx hYx3 hT₀E hδx hδx'
    (fun R β lo hi t h1 h2 h3 h4 h5 => hE10 A R k β lo hi t hsupp hA.2.1 h1 h2 h3 hk₁ hk₂ h4 h5)
    hA.2.2 (fun s cs N cq _ _ _ hab => TupleHigh.setIntegral_ordinary_le s cs N cq hab)
    (Real.exp_pos _).le
    (fun Pr s coeff h1 h2 h3 h4 => hS16 Y Pr _ s coeff hxh hYsq hT₀0 hT₀Y h1 h2 h3 h4)
    h2Y hCNN hxC hxD eA eB eC eE eF
end ConstHigh
theorem exists_integral_const_high_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (m₀ : ℕ)
    (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) :
    ∃ Bcon : ℝ, ∀ B' : ℝ, Bcon ≤ B' → ∃ CK : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ gs ∉ big,
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
          (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          (∫ t in (Real.log x ^ B')..(x * Real.log x ^ (Cm + 2)),
              ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
            CK * Real.log x ^ (-A₀)) ∧
          ∫ t in -(x * Real.log x ^ (Cm + 2))..-(Real.log x ^ B'),
              ‖twistedPoly Y (constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
            CK * Real.log x ^ (-A₀) := by
  obtain ⟨C₈, hE1⟩ := exists_divisorModel q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN hq hq₁ hq₀ hq₀₁ hvlo
    halo hahi m₀
  obtain ⟨CW, hU9⟩ := exists_norm_markedListWeight_le_rpow q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hvlo
    m₀
  set D : ℝ := |A₀| + 2 * ((d : ℝ) + 3) + 2 * |CW| + 10 with hD
  set Z : ℝ := A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm with hZ
  set As : ℝ := |Z| + 2 * |CW| + 4 with hAs
  set G : ℝ := |Z| + 2 * |C₈| with hG
  set N : ℕ := ⌈|Z| + 1⌉₊ with hN
  obtain ⟨CNN, hE1N⟩ := hE1 N
  obtain ⟨KJ, hKJ, hS16⟩ := TupleHigh.exists_card_exceptional_le As (by positivity)
  refine ⟨|Z| + 2 * |C₈| + |Cm| + 2, fun B' hB' => ⟨256 * (8 * M₁ 0 ^ 2 *
    (195 + 18 * (2304 + 629 + 65 * CNN)) + 2 * (3888 * 258 * M₁ 1 ^ 2)), ?_⟩⟩
  have hZa := le_abs_self Z
  have hZb := neg_abs_le Z
  have hCW := le_abs_self CW
  have hC8 := le_abs_self C₈
  have hCm := le_abs_self Cm
  have hA0 := le_abs_self A₀
  have hD0 : 0 ≤ D := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hD1 : 1 ≤ D := by linarith [abs_nonneg A₀, abs_nonneg CW]
  have hNZ : |Z| + 1 ≤ N := Nat.le_ceil _
  have eA : -(2 * As) + 3 - D + 2 * CW ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm) := by
    rw [← hZ]
    linarith [abs_nonneg CW]
  have eB : -(2 * D) + 2 * C₈ - B' ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm) := by
    rw [← hZ]
    linarith [abs_nonneg Cm]
  have eC : -(2 * D) + 2 * C₈ - G ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm) := by
    rw [← hZ]
    linarith
  have eE : -(2 * D) + 1 - N ≤ -(A₀ + 4 + 4 * D + 2 * ((d : ℝ) + 3) + 2 * Cm) := by
    rw [← hZ]
    linarith
  have eF : -(5 * D) + 2 * ((d : ℝ) + 3) + 2 * (CW + 1) + 1 ≤ -(A₀ + 4 + 4 * D) := by
    rw [hD]
    linarith [abs_nonneg A₀, abs_nonneg CW]
  have hB'1 : 1 ≤ B' := by linarith [abs_nonneg Z, abs_nonneg C₈, abs_nonneg Cm]
  have hB'Cm : Cm + 1 ≤ B' := by linarith [abs_nonneg Z, abs_nonneg C₈]
  filter_upwards [hE1N, hU9, hS16, ConstHigh.eventually_norm_modelProgression_Ioc_le Cm C₈,
    eventually_markedWeight_band_le q alo ahi K₀ CN hq hq₁ halo,
    ConstHigh.eventually_abs_slotMean_div_le c vlo d hc hvlo, ConstHigh.eventually_coprime Cm,
    ConstHigh.eventually_constScales Cm D G KJ B' hKJ.le]
    with x hE1x hU9x hS16x hE10x h𝒲x hκx hcopx hsc
  intro ι _ _ P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC _ hb _ ψ₁ hψ hψs hψd Y σ k h
    hY₁ hY₂ hσ hk₁ hk₂
  have hS' : ∀ g, (Function.update (unsharedSlots C) gs ∅ g).card ≤ m₀ + 1 := by
    intro g
    by_cases hg : g = gs
    · subst hg
      simp
    · rw [Function.update_of_ne hg]
      rw [card_unsharedSlots]
      exact Nat.add_le_add_right (hC g) 1
  obtain ⟨A, hA⟩ := hE1x P big hadm r a hin (J + 1) _ b hS' hb
  have hW := hU9x P big hadm (J + 1) _ b hS' hb
  have hBT : Real.log x ^ B' ≤ x * Real.log x ^ (Cm + 2) := hsc.2.2.2.2.2.2.2.2
  have hLB : 0 ≤ Real.log x ^ B' := Real.rpow_nonneg (by linarith [hsc.2.1]) _
  constructor
  · refine ConstHigh.integral_constCoeff_side_le halo hD1 hB'1 hB'Cm eA eB eC eE eF hsc hE10x
      h𝒲x hκx hcopx hS16x hadm hgs hin hsl hBc hW hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ hA hBT
      (fun t ht => ?_) (by linarith)
    have h0 : 0 ≤ t := hLB.trans ht.1
    rw [abs_of_nonneg h0]
    exact ⟨ht.1, ht.2⟩
  · refine ConstHigh.integral_constCoeff_side_le halo hD1 hB'1 hB'Cm eA eB eC eE eF hsc hE10x
      h𝒲x hκx hcopx hS16x hadm hgs hin hsl hBc hW hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ hA
      (by linarith) (fun t ht => ?_) (by linarith)
    have h0 : t ≤ 0 := ht.2.trans (by linarith)
    rw [abs_of_nonpos h0]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
theorem exists_endpoint_meanSquare
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ)
    (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (m₀ : ℕ) (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) :
    ∃ A' : ℝ, ∀ E κ' : ℝ, ∃ CE : ℝ, ∀ᶠ x : ℝ in atTop,
      PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
          (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) → (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          ∫ t in -(x * Real.log x ^ (Cm + 2))..(x * Real.log x ^ (Cm + 2)),
              ‖(Y : ℂ)⁻¹ * ∑ w ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊,
                  endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
                    Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
                    (w : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
            CE * Real.log x ^ (-A₀) := by
  obtain ⟨A', Bmin, htup⟩ := exists_integral_tuple_high_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    hq hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁
  obtain ⟨Bcon, hcon⟩ := exists_integral_const_high_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    hq hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁
  obtain ⟨CR, herr⟩ := exists_integral_removal_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq hq₁
    hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm M₁
  refine ⟨A', fun E κ' => ?_⟩
  set B' : ℝ := max Bmin Bcon + |E| with hB'
  have hB₁ : Bmin ≤ B' := by linarith [le_max_left Bmin Bcon, abs_nonneg E]
  have hB₂ : E + Bmin ≤ B' := by linarith [le_max_left Bmin Bcon, le_abs_self E]
  have hB₃ : Bcon ≤ B' := by linarith [le_max_right Bmin Bcon, abs_nonneg E]
  obtain ⟨CT, htupx⟩ := htup E κ' B' hB₁ hB₂
  obtain ⟨CK, hconx⟩ := hcon B' hB₃
  obtain ⟨CL, hlowx⟩ := exists_integral_lowFrequency_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq
    hq₁ hq₀ hq₀₁ hvlo halo hal hahi hc m₀ Cm A₀ M₁ B'
  refine ⟨CL + 6 * (|CT| + |CK| + 2), ?_⟩
  filter_upwards [htupx, hconx, hlowx, herr,
    OneSided.eventually_mul_rpow_mul_exp_le (by norm_num : (0 : ℝ) < 0.27) 1 CR A₀,
    eventually_exp_neg_margin_le hc (A₀ + CR), eventually_log_rpow_le_self B',
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop 0]
    with x htupx hconx hlowx herr he₁ he₂ hxB hT hL hx0
  intro hAP1 hAP2 ι _ _ P big hadm r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ hψs hψd Y σ
    k h hY₁ hY₂ hσ hk₁ hk₂
  simp only [Function.comp_apply] at hT
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  obtain ⟨gs, hgs⟩ : ∃ gs, gs ∉ big := by
    have hcard : 0 < (Finset.univ \ big).card := by
      have := hadm.2.1
      exact_mod_cast lt_of_lt_of_le (mul_pos hc₀ hT) this
    obtain ⟨gs, hgs⟩ := Finset.card_pos.1 hcard
    exact ⟨gs, (Finset.mem_sdiff.1 hgs).2⟩
  set U := endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ
  set Ut := tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ
  set Uc := constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ
  set Ue : ℕ → ℂ := fun w => U w - Ut w + Uc w
  set T₀ := x * L ^ (Cm + 2)
  have hT₀ : L ^ B' ≤ T₀ := by
    have : 1 ≤ L ^ (Cm + 2) := by
      have hCm : 0 ≤ Cm := by
        by_contra hneg
        have : L ^ Cm < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
        linarith
      exact Real.one_le_rpow hL.le (by linarith)
    calc L ^ B' ≤ x := hxB
      _ = x * 1 := (mul_one x).symm
      _ ≤ T₀ := mul_le_mul_of_nonneg_left this hx0.le
  have hLB : 0 ≤ L ^ B' := by positivity
  have hdec : U = fun w => Ut w - Uc w + Ue w := by
    funext w
    simp only [Ue]
    ring
  obtain ⟨ht₁, ht₂⟩ := htupx hAP1 hAP2 P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb
    hbb ψ₁ hψ hψs hψd Y σ k h hY₁ hY₂ hσ hk₁ hk₂
  obtain ⟨hc₁, hc₂⟩ := hconx P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ
    hψs hψd Y σ k h hY₁ hY₂ hσ hk₁ hk₂
  have hlo := hlowx P big hadm r a u v Bc hin hsl hBc J C b hC hb ψ₁ hψ hψs hψd Y σ k h hY₁
    hY₂ hσ hk₁ hk₂
  have he := herr P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ hψs hψd Y
    σ k h hY₁ hY₂ hσ hk₁ hk₂
  rw [one_mul] at he₁
  have hemar : Real.exp (-(c * L / Real.log L ^ 20)) ≤ L ^ (-(A₀ + CR)) := he₂
  have hR : ∫ t in -T₀..T₀, ‖twistedPoly Y Ue h k t‖ ^ 2 ≤ 2 * L ^ (-A₀) := by
    refine he.trans ?_
    rw [mul_add]
    have : L ^ CR * Real.exp (-(c * L / Real.log L ^ 20)) ≤ L ^ (-A₀) := by
      calc L ^ CR * Real.exp (-(c * L / Real.log L ^ 20)) ≤ L ^ CR * L ^ (-(A₀ + CR)) := by
            gcongr
        _ = L ^ (-A₀) := by rw [← Real.rpow_add hL0]; ring_nf
    linarith
  have hhigh : ∀ t₁ t₂ : ℝ, -T₀ ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T₀ →
      (∫ t in t₁..t₂, ‖twistedPoly Y Ut h k t‖ ^ 2) ≤ CT * L ^ (-A₀) →
      (∫ t in t₁..t₂, ‖twistedPoly Y Uc h k t‖ ^ 2) ≤ CK * L ^ (-A₀) →
      ∫ t in t₁..t₂, ‖twistedPoly Y U h k t‖ ^ 2 ≤ 3 * (|CT| + |CK| + 2) * L ^ (-A₀) := by
    intro t₁ t₂ h₁ h₁₂ h₂ hTt hCt
    rw [hdec]
    refine (integral_norm_twistedPoly_sub_add_le hY0 Ut Uc Ue h k h₁₂).trans ?_
    have hEt := (integral_norm_twistedPoly_sq_mono hY0 Ue h k h₁ h₁₂ h₂).trans hR
    have hp : 0 < L ^ (-A₀) := by positivity
    nlinarith [le_abs_self CT, le_abs_self CK]
  have hi : ∀ t₁ t₂ : ℝ,
      IntervalIntegrable (fun t => ‖twistedPoly Y U h k t‖ ^ 2) MeasureTheory.volume t₁ t₂ :=
    fun t₁ t₂ => (continuous_norm_twistedPoly_sq hY0 U h k).intervalIntegrable t₁ t₂
  show ∫ t in -T₀..T₀, ‖twistedPoly Y U h k t‖ ^ 2 ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T₀) (-(L ^ B')))
    (hi (-(L ^ B')) T₀), ← intervalIntegral.integral_add_adjacent_intervals
    (hi (-(L ^ B')) (L ^ B')) (hi (L ^ B') T₀)]
  have h₁ := hhigh (-T₀) (-(L ^ B')) le_rfl (by linarith) (by linarith) ht₂ hc₂
  have h₂ := hhigh (L ^ B') T₀ (by linarith) hT₀ le_rfl ht₁ hc₁
  linarith
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace GraphBounds
open Filter Finset
private theorem card_filter_dvd_Ico_le {a b d: ℕ} (hd: 0 < d) (hab: a ≤ b) :
    (#{n ∈ Ico a b | d ∣ n} : ℝ) ≤ ((b : ℝ) - a) / d + 1 := by
  have hfilt : {n ∈ Ico a b | d ∣ n} = {n ∈ Ico a b | n ≡ 0 [MOD d]} :=
    filter_congr fun n _ => Nat.modEq_zero_iff_dvd.symm
  have h := Nat.Ico_filter_modEq_card a b hd 0
  rw [← hfilt] at h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have key : ((#{n ∈ Ico a b | d ∣ n} : ℤ) : ℚ) ≤ ((b : ℚ) - a) / d + 1 := by
    rw [h]
    push_cast
    refine max_le ?_ ?_
    · have h₁ := Int.ceil_lt_add_one ((b : ℚ) / d)
      have h₂ := Int.le_ceil ((a : ℚ) / d)
      simp only [sub_zero]
      rw [sub_div]
      linarith
    · have : (0 : ℚ) ≤ ((b : ℚ) - a) / d :=
        div_nonneg (sub_nonneg.2 (by exact_mod_cast hab)) hd'.le
      linarith
  have key' : ((#{n ∈ Ico a b | d ∣ n} : ℕ) : ℚ) ≤ ((b : ℚ) - a) / d + 1 := by
    exact_mod_cast key
  have := (Rat.cast_le (K := ℝ)).2 key'
  push_cast at this
  exact this
variable {ι: Type} [Fintype ι] [DecidableEq ι]
theorem card_physicalLists_le (P: ι → Finset ℕ) (M n: ℕ) :
    #(physicalLists P M n) ≤ ∏ g, primeCount (P g) n ^ M := by
  calc #(physicalLists P M n)
      ≤ #(Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => (P g).filter (· ∣ n)) := by
        refine card_le_card fun p hp => ?_
        obtain ⟨hp, hdvd⟩ := mem_filter.1 hp
        rw [Fintype.mem_piFinset] at hp ⊢
        intro g
        have hg := hp g
        rw [Fintype.mem_piFinset] at hg ⊢
        exact fun i => mem_filter.2 ⟨hg i, (hdvd g).2 i⟩
    _ = ∏ g, primeCount (P g) n ^ M := by
        simp [Fintype.card_piFinset, primeCount]
def listProduct {M: ℕ} (p: ι → Fin M → ℕ): ℕ :=
  ∏ g, ∏ i, p g i
theorem listProduct_dvd {P: ι → Finset ℕ} (hdisj: ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) {M n : ℕ} {p : ι → Fin M → ℕ}
    (hp : p ∈ physicalLists P M n) : listProduct p ∣ n := by
  obtain ⟨hmem, hlist⟩ := mem_filter.1 hp
  have hmem' : ∀ g i, p g i ∈ P g := fun g i =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hmem g) i
  set e : ι × Fin M → ℕ := fun gi => p gi.1 gi.2
  have hinj : Set.InjOn e (univ : Finset (ι × Fin M)) := by
    rintro ⟨g, i⟩ - ⟨h, j⟩ - hgh
    simp only [e] at hgh
    by_cases hg : g = h
    · subst hg
      rw [(hlist g).1 hgh]
    · exact absurd (hmem' h j) (Finset.disjoint_left.1 (hdisj g h hg) (hgh ▸ hmem' g i))
  have heq : listProduct p = ∏ y ∈ univ.image e, y := by
    rw [prod_image hinj, listProduct, ← Fintype.prod_prod_type']
  rw [heq]
  refine Finset.prod_primes_dvd n (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hy
    exact (hprime g _ (hmem' g i)).prime
  · obtain ⟨⟨g, i⟩, -, rfl⟩ := mem_image.1 hy
    exact (hlist g).2 i
theorem sum_card_physicalLists_le {P: ι → Finset ℕ}
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hV : ∀ g, 0 < harmonicMass (P g)) (M : ℕ) {a b : ℕ} (hab : a ≤ b) {Y : ℝ}
    (hba : (b : ℝ) - a ≤ Y + 1) :
    ∑ n ∈ Ico a b, (#(physicalLists P M n) : ℝ) * ∏ g, (harmonicMass (P g))⁻¹ ^ M ≤
      Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M := by
  set U := Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g
  set W := ∏ g, (harmonicMass (P g))⁻¹ ^ M
  have hW : 0 ≤ W := prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
  have hmemU : ∀ p ∈ U, ∀ g i, p g i ∈ P g := fun p hp g i =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hp g) i
  have hpos : ∀ p ∈ U, 0 < listProduct p := fun p hp =>
    prod_pos fun g _ => prod_pos fun i _ => (hprime g _ (hmemU p hp g i)).pos
  have hA : ∀ n, #(physicalLists P M n) ≤ #{p ∈ U | listProduct p ∣ n} := fun n =>
    card_le_card fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).1, listProduct_dvd hdisj hprime hp⟩
  have hB : ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) =
      ∑ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact sum_comm
  have hC : ∀ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ) ≤
      Y * ∏ g, ∏ i, ((p g i : ℝ))⁻¹ + 2 := by
    intro p hp
    have hprod : (1 : ℝ) ≤ listProduct p := by exact_mod_cast hpos p hp
    have h := card_filter_dvd_Ico_le (hpos p hp) hab
    have heq : ∏ g, ∏ i, ((p g i : ℝ))⁻¹ = ((listProduct p : ℕ) : ℝ)⁻¹ := by
      simp only [listProduct, Nat.cast_prod, prod_inv_distrib]
    rw [heq]
    have h₁ : ((b : ℝ) - a) / listProduct p ≤ (Y + 1) / listProduct p :=
      div_le_div_of_nonneg_right hba (by linarith)
    have h₂ : (1 : ℝ) / listProduct p ≤ 1 := by rw [div_le_one (by linarith)]; exact hprod
    rw [add_div] at h₁
    rw [← div_eq_mul_inv]
    linarith
  have hD : ∑ p ∈ U, ∏ g, ∏ i, ((p g i : ℝ))⁻¹ = ∏ g, harmonicMass (P g) ^ M := by
    refine (prod_univ_sum (fun g => Fintype.piFinset fun _ : Fin M => P g)
      (fun g (pg : Fin M → ℕ) => ∏ i, ((pg i : ℝ))⁻¹)).symm.trans
      (prod_congr rfl fun g _ => ?_)
    rw [← prod_univ_sum (fun _ : Fin M => P g) (fun _ (p : ℕ) => ((p : ℝ))⁻¹), prod_const,
      card_univ, Fintype.card_fin, harmonicMass]
    simp only [one_div]
  have hE : (#U : ℝ) = ∏ g, (#(P g) : ℝ) ^ M := by
    simp [U, Fintype.card_piFinset]
  calc ∑ n ∈ Ico a b, (#(physicalLists P M n) : ℝ) * W
      ≤ ∑ n ∈ Ico a b, (#{p ∈ U | listProduct p ∣ n} : ℝ) * W :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hA n) hW
    _ = (∑ p ∈ U, (#{n ∈ Ico a b | listProduct p ∣ n} : ℝ)) * W := by rw [← sum_mul, hB]
    _ ≤ (∑ p ∈ U, (Y * ∏ g, ∏ i, ((p g i : ℝ))⁻¹ + 2)) * W :=
        mul_le_mul_of_nonneg_right (sum_le_sum hC) hW
    _ = Y * ((∏ g, harmonicMass (P g) ^ M) * W) + 2 * ((#U : ℝ) * W) := by
        rw [sum_add_distrib, ← mul_sum, hD, sum_const, nsmul_eq_mul]
        ring
    _ = Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M := by
        rw [hE, ← prod_mul_distrib, ← prod_mul_distrib]
        simp only [← mul_pow, mul_inv_cancel₀ (hV _).ne', one_pow, prod_const_one, mul_one]
theorem physicalNormSq_Ico_le {P: ι → Finset ℕ} (hdisj: ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hV : ∀ g, 0 < harmonicMass (P g)) (M : ℕ) {a b : ℕ}
    (hab : a ≤ b) {Y : ℝ} (hba : (b : ℝ) - a ≤ Y + 1) {f : ℕ → ℂ} {B : ℝ}
    (hf : ∀ n ∈ Ico a b, ‖f n‖ ≤ B) :
    physicalNormSq P M (Ico a b) f ≤
      B ^ 2 * (Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M) := by
  have hW : 0 ≤ ∏ g, (harmonicMass (P g))⁻¹ ^ M :=
    prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
  calc physicalNormSq P M (Ico a b) f
      ≤ ∑ n ∈ Ico a b, B ^ 2 * ((#(physicalLists P M n) : ℝ) *
          ∏ g, (harmonicMass (P g))⁻¹ ^ M) := by
        refine sum_le_sum fun n hn => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hW
        exact pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
    _ ≤ B ^ 2 * (Y + 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_card_physicalLists_le hdisj hprime hV M hab hba)
          (sq_nonneg _)
private theorem card_le_of_subset_primesIcc {S: Finset ℕ} {lo hi: ℝ} (hhi: 0 ≤ hi)
    (hS : S ⊆ primesIcc lo hi) : (#S : ℝ) ≤ hi := by
  have hsub : S ⊆ Icc 1 ⌊hi⌋₊ := fun p hp => by
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 (hS hp)
    exact mem_Icc.2 ⟨hp₂.one_lt.le, (mem_Icc.1 hp₁).2⟩
  have := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact (Nat.cast_le.2 this).trans (Nat.floor_le hhi)
theorem eventually_two_mul_prod_card_le_sqrt (c₀ C₀ vlo vhi: ℝ) (hvlo: 0 < vlo) (M: ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M ≤ √x := by
  set β := max 1 vlo⁻¹
  set C := max C₀ 0
  set K := M * (2 * C) * (1 + Real.log β)
  have hβ : 1 ≤ β := le_max_left _ _
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hK : 0 ≤ K := by positivity
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 0.04 by norm_num)).bound one_pos
  have hL := Real.tendsto_log_atTop
  filter_upwards [hL.eventually hlog, hL.eventually_ge_atTop 1,
    hL.eventually ((tendsto_rpow_atTop (show (0 : ℝ) < 0.5 by norm_num)).eventually_ge_atTop
      (2 * (K + 1))), eventually_gt_atTop 0]
    with x hlogL hL1 hL5 hx0 ι _ _ P big hP
  set L := Real.log x
  set T := Real.log L
  have hT0 : 0 ≤ T := Real.log_nonneg hL1
  have hL0 : 0 < L := by linarith
  have hT : T ≤ L ^ (0.04 : ℝ) := by
    rw [one_mul, Real.norm_of_nonneg hT0, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)]
      at hlogL
    exact hlogL
  have hs : (Fintype.card ι : ℝ) ≤ 2 * C * T := by
    have h := card_sdiff_add_card_eq_card (subset_univ big)
    rw [card_univ] at h
    have h₁ := hP.2.2.1
    have h₂ := hP.2.2.2.2.1
    have h₃ : C₀ * T ≤ C * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
    rw [← h]
    push_cast
    linarith
  set E := Real.exp (L ^ (0.46 : ℝ)) * β
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (Real.rpow_nonneg hL0.le _)) hβ
  have hfac : ∀ g, (#(P g) : ℝ) * (harmonicMass (P g))⁻¹ ≤ E := by
    intro g
    have hV := (hP.2.2.2.2.2.1 g).1
    have hcard : (#(P g) : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
      by_cases hg : g ∈ big
      · exact card_le_of_subset_primesIcc (Real.exp_pos _).le (hP.2.2.2.2.2.2.2.1 g hg)
      · refine (card_le_of_subset_primesIcc (Real.exp_pos _).le
          (hP.2.2.2.2.2.2.1 g hg)).trans (Real.exp_le_exp.2 ?_)
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hinv : (harmonicMass (P g))⁻¹ ≤ β :=
      (inv_anti₀ hvlo hV).trans (le_max_right _ _)
    exact mul_le_mul hcard hinv (inv_nonneg.2 (hvlo.trans_le hV).le) (Real.exp_pos _).le
  have hprod : ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M ≤
      E ^ ((M : ℝ) * (2 * C * T)) := by
    calc ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M ≤ ∏ _g : ι, E ^ M :=
          prod_le_prod₀ (fun g _ => pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) _)
            fun g _ => pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
              (inv_nonneg.2 (hvlo.trans_le (hP.2.2.2.2.2.1 g).1).le)) (hfac g) _
      _ = E ^ (((M * Fintype.card ι : ℕ) : ℝ)) := by
          rw [prod_const, card_univ, ← pow_mul, Real.rpow_natCast]
      _ ≤ E ^ ((M : ℝ) * (2 * C * T)) := by
          refine Real.rpow_le_rpow_of_exponent_le hE1 ?_
          push_cast
          exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
  have hlogE : Real.log E = L ^ (0.46 : ℝ) + Real.log β := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  have h46 : 1 ≤ L ^ (0.46 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have h50 : L ^ (0.46 : ℝ) * L ^ (0.04 : ℝ) = L ^ (0.5 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hhalf : L ^ (0.5 : ℝ) * L ^ (0.5 : ℝ) = L := by
    rw [← Real.rpow_add hL0]
    norm_num
  have h5 : 1 ≤ L ^ (0.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hkey : Real.log 2 + Real.log E * ((M : ℝ) * (2 * C * T)) ≤ L / 2 := by
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hC : 0 ≤ C := le_max_right _ _
    have h₁ : Real.log E ≤ (1 + Real.log β) * L ^ (0.46 : ℝ) := by
      rw [hlogE]
      nlinarith
    have h₂ : Real.log E * ((M : ℝ) * (2 * C * T)) ≤ K * L ^ (0.5 : ℝ) := by
      have hMC : 0 ≤ (M : ℝ) * (2 * C) := by positivity
      calc Real.log E * ((M : ℝ) * (2 * C * T))
          ≤ (1 + Real.log β) * L ^ (0.46 : ℝ) * ((M : ℝ) * (2 * C) * L ^ (0.04 : ℝ)) := by
            rw [show (M : ℝ) * (2 * C * T) = (M : ℝ) * (2 * C) * T by ring]
            refine mul_le_mul h₁ (mul_le_mul_of_nonneg_left hT hMC) (by positivity)
              (by positivity)
        _ = K * (L ^ (0.46 : ℝ) * L ^ (0.04 : ℝ)) := by ring
        _ = K * L ^ (0.5 : ℝ) := by rw [h50]
    have h₃ : 2 * (K + 1) * L ^ (0.5 : ℝ) ≤ L := by
      calc 2 * (K + 1) * L ^ (0.5 : ℝ) ≤ L ^ (0.5 : ℝ) * L ^ (0.5 : ℝ) :=
            mul_le_mul_of_nonneg_right hL5 (by linarith)
        _ = L := hhalf
    nlinarith
  calc 2 * ∏ g, ((#(P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ M
      ≤ Real.exp (Real.log 2) * Real.exp (Real.log E * ((M : ℝ) * (2 * C * T))) := by
        rw [Real.exp_log (by norm_num), ← Real.rpow_def_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ ≤ Real.exp (L / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hkey
    _ = √x := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
        congr 1
        ring
end GraphBounds
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace GraphBounds
open Finset
theorem exists_pow_mul_sqrt_pow_le {q₀: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ < 1) (M: ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ z : ℕ, (z : ℝ) ^ M * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ M := by
  have hs0 : 0 < Real.sqrt q₀ := Real.sqrt_pos.2 hq₀
  have hs1 : Real.sqrt q₀ < 1 := (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hq₀₁)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one M
    (show |Real.sqrt q₀| < 1 by rw [abs_of_pos hs0]; exact hs1)
  obtain ⟨K, hK⟩ := ht.bddAbove_range
  have hpos : 0 < Real.sqrt q₀ ^ M := pow_pos hs0 M
  refine ⟨max 1 (K / Real.sqrt q₀ ^ M), le_max_left _ _, fun z => ?_⟩
  calc (z : ℝ) ^ M * Real.sqrt q₀ ^ z ≤ K := hK ⟨z, rfl⟩
    _ = K / Real.sqrt q₀ ^ M * Real.sqrt q₀ ^ M := by field_simp
    _ ≤ max 1 (K / Real.sqrt q₀ ^ M) * Real.sqrt q₀ ^ M :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
variable {ι: Type} [Fintype ι] [DecidableEq ι]
theorem card_physicalLists_mul_damping_le (P: ι → Finset ℕ) {q₀: ℝ} (hq₀: 0 < q₀)
    (hq₀₁ : q₀ < 1) {M : ℕ} {c : ℝ}
    (hc : ∀ z : ℕ, (z : ℝ) ^ M * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ M) (n : ℕ) :
    (#(physicalLists P M n) : ℝ) *
        Real.sqrt q₀ ^ (groupPrimeCount P n - M * Fintype.card ι) ≤
      c ^ Fintype.card ι := by
  set r := Real.sqrt q₀
  have hr0 : 0 < r := Real.sqrt_pos.2 hq₀
  have hr1 : r ≤ 1 := ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hq₀₁)).le
  have hpos : 0 < ∏ _g : ι, r ^ M := prod_pos fun _ _ => pow_pos hr0 M
  have hdamp : r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M ≤
      ∏ g, r ^ primeCount (P g) n := by
    rw [prod_const, card_univ, ← pow_mul, ← pow_add, prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hr0.le hr1 (by unfold groupPrimeCount; omega)
  have hcard : (#(physicalLists P M n) : ℝ) ≤ ∏ g, (primeCount (P g) n : ℝ) ^ M := by
    exact_mod_cast card_physicalLists_le P M n
  have h₁ : (#(physicalLists P M n) : ℝ) *
      r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M ≤
      c ^ Fintype.card ι * ∏ _g : ι, r ^ M := by
    calc (#(physicalLists P M n) : ℝ) *
          r ^ (groupPrimeCount P n - M * Fintype.card ι) * ∏ _g : ι, r ^ M
        ≤ (∏ g, (primeCount (P g) n : ℝ) ^ M) * ∏ g, r ^ primeCount (P g) n := by
          rw [mul_assoc]
          exact mul_le_mul hcard hdamp (by positivity)
            (prod_nonneg fun _ _ => by positivity)
      _ = ∏ g, (primeCount (P g) n : ℝ) ^ M * r ^ primeCount (P g) n :=
          prod_mul_distrib.symm
      _ ≤ ∏ _g : ι, c * r ^ M :=
          prod_le_prod₀ (fun _ _ => by positivity) fun g _ => hc _
      _ = c ^ Fintype.card ι * ∏ _g : ι, r ^ M := by
          rw [prod_mul_distrib, prod_const, card_univ]
  exact le_of_mul_le_mul_right h₁ hpos
theorem norm_natCast_cpow_mul_I_le (D: ℕ) (ζ: ℝ) :
    ‖(D : ℂ) ^ ((ζ : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    by_cases hζ : (ζ : ℂ) * Complex.I = 0
    · rw [hζ, Complex.cpow_zero, norm_one]
    · rw [Nat.cast_zero, Complex.zero_cpow hζ, norm_zero]
      exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos hD]
    simp
theorem norm_patternPairing_le (P: ι → Finset ℕ) {vlo: ℝ} (hvlo: 0 < vlo)
    (hV : ∀ g, vlo ≤ harmonicMass (P g)) {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) {J : ℕ}
    {c : ℝ} (hc : ∀ z : ℕ, (z : ℝ) ^ (J + 1) * Real.sqrt q₀ ^ z ≤ c * Real.sqrt q₀ ^ (J + 1))
    (hc1 : 1 ≤ c) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) (ζ : ℝ) (S : Finset ℕ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) {g : ℕ → ℂ} {Lg : ℝ} (hg : ∀ n, ‖g n‖ ≤ Lg) :
    ‖patternPairing P q₀ C K ζ S f g‖ ≤
      #S * κK * Lg * ((max 1 vlo⁻¹) ^ (2 * (J + 1)) * c ^ 2) ^ Fintype.card ι := by
  set β := max 1 vlo⁻¹
  set s := Fintype.card ι
  set Λ : ℕ → ℝ := fun n => Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * s)
  set aux : (ι → Fin J → ℕ) → ℝ := fun a => ∏ h, ∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹
  set B := (β ^ (2 * (J + 1))) ^ s with hB
  have hVpos : ∀ h, 0 < harmonicMass (P h) := fun h => hvlo.trans_le (hV h)
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK 0 0 0)
  have hLg : 0 ≤ Lg := (norm_nonneg _).trans (hg 0)
  have hc0 : 0 ≤ c := by linarith
  have hβ : 1 ≤ β := le_max_left _ _
  have hBnn : 0 ≤ B := pow_nonneg (pow_nonneg (by linarith) _) _
  have hΛ : ∀ n, 0 ≤ Λ n := fun n => pow_nonneg (Real.sqrt_nonneg _) _
  have haux : ∀ a, 0 ≤ aux a := fun a => prod_nonneg fun h _ => prod_nonneg fun i _ =>
    inv_nonneg.2 (mul_nonneg (hVpos h).le (Nat.cast_nonneg _))
  have hlist : ∀ n, (#(physicalLists P (J + 1) n) : ℝ) * Λ n ≤ c ^ s := fun n =>
    card_physicalLists_mul_damping_le P hq₀ hq₀₁ hc n
  have hmass : ∀ a, 0 ≤ ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) ∧
      ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) ≤
      B * aux a := by
    intro a
    have hinv : ∀ h, 0 ≤ (harmonicMass (P h))⁻¹ := fun h => inv_nonneg.2 (hVpos h).le
    have hβh : ∀ h, (harmonicMass (P h))⁻¹ ≤ β := fun h =>
      (inv_anti₀ hvlo (hV h)).trans (le_max_right _ _)
    have heq : ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
        (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) =
        (∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1)) *
          aux a := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun h _ => by ring
    rw [heq]
    have hβ0 : 0 ≤ β := by linarith
    refine ⟨mul_nonneg (prod_nonneg fun h _ =>
        mul_nonneg (pow_nonneg (hinv h) _) (pow_nonneg (hinv h) _)) (haux a),
      mul_le_mul_of_nonneg_right ?_ (haux a)⟩
    rw [hB, show (β ^ (2 * (J + 1))) ^ s = ∏ _h : ι, β ^ (2 * (J + 1)) by
      rw [prod_const, card_univ]]
    refine prod_le_prod₀ (fun h _ => mul_nonneg (pow_nonneg (hinv h) _)
      (pow_nonneg (hinv h) _)) fun h _ => ?_
    have hCh : (C h).card + 1 ≤ J + 1 := by
      have := card_le_univ (C h)
      rw [Fintype.card_fin] at this
      omega
    calc (harmonicMass (P h))⁻¹ ^ (J + 1) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1)
        ≤ β ^ (J + 1) * β ^ (J + 1) := mul_le_mul (pow_le_pow_left₀ (hinv h) (hβh h) _)
          ((pow_le_pow_left₀ (hinv h) (hβh h) _).trans (pow_le_pow_right₀ hβ hCh))
          (pow_nonneg (hinv h) _) (pow_nonneg hβ0 _)
      _ = β ^ (2 * (J + 1)) := by ring
  have hterm : ∀ n p a p', ‖((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) *
        starRingEnd ℂ (f n) * K p p' a *
        ((edgeProduct C p a : ℂ) ^ ((ζ : ℂ) * Complex.I)) *
        ((Λ n * Λ (n + edgeProduct C p a) : ℝ) : ℂ) * g (n + edgeProduct C p a)‖ ≤
      B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) := by
    intro n p a p'
    obtain ⟨hm0, hm⟩ := hmass a
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_conj, Real.norm_of_nonneg hm0, Real.norm_of_nonneg (mul_nonneg (hΛ n) (hΛ _))]
    have h₁ := norm_natCast_cpow_mul_I_le (edgeProduct C p a) ζ
    have hBw : 0 ≤ B * aux a := mul_nonneg hBnn (haux a)
    have hΛ2 := mul_nonneg (hΛ n) (hΛ (n + edgeProduct C p a))
    calc _ ≤ B * aux a * 1 * κK * 1 * (Λ n * Λ (n + edgeProduct C p a)) * Lg :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
            (mul_le_mul hm (hf n) (norm_nonneg _) hBw) (hK p p' a) (norm_nonneg _)
            (by rw [mul_one]; exact hBw)) h₁ (norm_nonneg _)
            (by rw [mul_one]; exact mul_nonneg hBw hκ)) hΛ2) (hg _) (norm_nonneg _)
            (by rw [mul_one, mul_one]; exact mul_nonneg (mul_nonneg hBw hκ) hΛ2)
      _ = B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) := by ring
  have hinner : ∀ n p a (T : Finset (ι → Fin (J + 1) → ℕ)),
      T ⊆ physicalLists P (J + 1) (n + edgeProduct C p a) →
      ∑ _p' ∈ T, B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)) ≤
        κK * Lg * B * c ^ s * Λ n * aux a := by
    intro n p a T hT
    rw [sum_const, nsmul_eq_mul]
    have hcard : (#T : ℝ) ≤ #(physicalLists P (J + 1) (n + edgeProduct C p a)) := by
      exact_mod_cast card_le_card hT
    have hl := hlist (n + edgeProduct C p a)
    have h0 : 0 ≤ B * aux a * κK * Lg * Λ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBnn (haux a)) hκ) hLg) (hΛ n)
    have hΛ' := hΛ (n + edgeProduct C p a)
    calc (#T : ℝ) * (B * aux a * κK * Lg * (Λ n * Λ (n + edgeProduct C p a)))
        = (#T : ℝ) * Λ (n + edgeProduct C p a) * (B * aux a * κK * Lg * Λ n) := by ring
      _ ≤ (#(physicalLists P (J + 1) (n + edgeProduct C p a)) : ℝ) * Λ (n + edgeProduct C p a) *
          (B * aux a * κK * Lg * Λ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hΛ') h0
      _ ≤ c ^ s * (B * aux a * κK * Lg * Λ n) :=
          mul_le_mul_of_nonneg_right hl h0
      _ = κK * Lg * B * c ^ s * Λ n * aux a := by ring
  have hB0 : 0 ≤ κK * Lg * B * c ^ s :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ hLg) hBnn) (pow_nonneg hc0 _)
  unfold patternPairing
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun n _ => (norm_sum_le _ _).trans (sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans
      (sum_le_sum fun p' _ => hterm n p a p')))).trans ?_
  refine (sum_le_sum fun n _ => sum_le_sum fun p _ => sum_le_sum fun a _ =>
    hinner n p a _ (filter_subset _ _)).trans ?_
  have haux1 : ∑ a ∈ auxLabels P C, aux a = 1 := sum_labelMass (fun h => (hVpos h).ne') C
  simp_rw [← mul_sum, haux1]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  calc _
      ≤ ∑ _n ∈ S, c ^ s * (κK * Lg * B * c ^ s) := by
        refine sum_le_sum fun n _ => ?_
        calc _
            = (#(physicalLists P (J + 1) n) : ℝ) * Λ n * (κK * Lg * B * c ^ s) := by ring
          _ ≤ c ^ s * (κK * Lg * B * c ^ s) :=
              mul_le_mul_of_nonneg_right (hlist n) hB0
    _ = #S * κK * Lg * (β ^ (2 * (J + 1)) * c ^ 2) ^ s := by
        rw [sum_const, nsmul_eq_mul, hB, mul_pow, ← pow_mul, ← pow_mul]
        ring
end GraphBounds
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
noncomputable def dyads (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊2 * Real.logb 2 x⌋₊ + 1)).filter fun m => √x ≤ 2 ^ m ∧ (2 : ℝ) ^ m ≤ x ^ 2
noncomputable def dyadSource (X : ℝ) : Finset ℕ :=
  Finset.Ico ⌈X⌉₊ ⌈2 * X⌉₊
noncomputable def dyadTarget (X : ℝ) : Finset ℕ :=
  Finset.Ico ⌈X⌉₊ ⌈3 * X⌉₊
noncomputable def physicalDamping (q₀ : ℝ) {ι : Type} [Fintype ι] (P : ι → Finset ℕ)
    (M n : ℕ) : ℝ :=
  Real.sqrt q₀ ^ (groupPrimeCount P n - M * Fintype.card ι)
noncomputable def sourceEndpoint (x q₀ : ℝ) {ι : Type} [Fintype ι] (P : ι → Finset ℕ)
    (J : ℕ) (F : ℕ → ℝ) (X ξ : ℝ) (n : ℕ) : ℂ :=
  if n ∈ dyadSource X then
    starRingEnd ℂ (((Real.log x)⁻¹ * F n * (X / n) * physicalDamping q₀ P (J + 1) n : ℝ) *
      ((n / x : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
  else 0
noncomputable def targetEndpoint (q₀ : ℝ) {ι : Type} [Fintype ι] (P : ι → Finset ℕ)
    (J : ℕ) (G : ℕ → ℝ) (X : ℝ) (n : ℕ) : ℂ :=
  if n ∈ dyadTarget X then ((G n * physicalDamping q₀ P (J + 1) n : ℝ) : ℂ) else 0
theorem mem_dyadSource {X: ℝ} {n: ℕ} (hn: n ∈ dyadSource X): X ≤ n ∧ (n: ℝ) < 2 * X := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hn
  exact ⟨Nat.ceil_le.1 h₁, Nat.lt_ceil.1 h₂⟩
theorem targetEndpoint_eq_zero (q₀: ℝ) {ι: Type} [Fintype ι] (P: ι → Finset ℕ) (J: ℕ)
    (G : ℕ → ℝ) (X : ℝ) {n : ℕ} (hn : n ∉ dyadTarget X) : targetEndpoint q₀ P J G X n = 0 := by
  simp [targetEndpoint, hn]
theorem norm_targetEndpoint_le {B₀ x q₀: ℝ} (hx: 1 < x) (hq₀₁: q₀ < 1) {ι: Type}
    [Fintype ι] {P : ι → Finset ℕ} {G : ℕ → ℝ} (hG : CoreAdmissible B₀ x P G) (J : ℕ)
    (X : ℝ) (n : ℕ) : ‖targetEndpoint q₀ P J G X n‖ ≤ Real.log x ^ B₀ := by
  have hL0 : 0 < Real.log x := Real.log_pos hx
  have hh0 : 0 ≤ physicalDamping q₀ P (J + 1) n := pow_nonneg (Real.sqrt_nonneg _) _
  have hh1 : physicalDamping q₀ P (J + 1) n ≤ 1 :=
    pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hq₀₁.le)
  unfold targetEndpoint
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG.2 n).1 hh0)]
    calc G n * physicalDamping q₀ P (J + 1) n ≤ Real.log x ^ B₀ * 1 :=
          mul_le_mul (hG.2 n).2 hh1 hh0 (Real.rpow_nonneg hL0.le _)
      _ = Real.log x ^ B₀ := mul_one _
  · rw [norm_zero]
    exact Real.rpow_nonneg hL0.le _
theorem mem_dyads {x: ℝ} {m: ℕ} (hm: m ∈ dyads x): √x ≤ 2 ^ m ∧ (2: ℝ) ^ m ≤ x ^ 2 :=
  (Finset.mem_filter.1 hm).2
theorem eventually_card_dyads_le: ∀ᶠ x: ℝ in atTop, ((dyads x).card: ℝ) ≤ 4 * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hL
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hb : Real.logb 2 x ≤ 3 / 2 * Real.log x := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ Real.logb 2 x := div_nonneg (by linarith) (by linarith)
  calc ((dyads x).card : ℝ) ≤ ((Finset.range (⌊2 * Real.logb 2 x⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
    _ = ⌊2 * Real.logb 2 x⌋₊ + 1 := by rw [Finset.card_range]; push_cast; ring
    _ ≤ 2 * Real.logb 2 x + 1 := by
        gcongr
        exact Nat.floor_le (by positivity)
    _ ≤ 4 * Real.log x := by linarith
theorem eventually_endpoint_bounds (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (B₀ : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hc : 0 < c) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G →
          ∀ m ∈ dyads x, ∀ ξ : ℝ,
            (∀ n, ‖sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) (2 ^ m) ξ n‖ ≤ 1) ∧
            physicalNormSq P (J + 1) (dyadSource (2 ^ m))
                (sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) (2 ^ m) ξ) ≤
              2 * 2 ^ m ∧
            physicalNormSq P (J + 1) (dyadTarget (2 ^ m)) (targetEndpoint q₀ P J G (2 ^ m)) ≤
              2 ^ m * Real.log x ^ (2 * (max B₀ 0 + 1)) := by
  filter_upwards [eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁
      halo hc, GraphBounds.eventually_two_mul_prod_card_le_sqrt c₀ C₀ vlo vhi hvlo (J + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop 2]
    with x hF hcount hL2 hx2 ι _ _ P big hP r a u v Bc G ha hslot hB hG m hm ξ
  obtain ⟨hX₁, hX₂⟩ := mem_dyads hm
  set X : ℝ := 2 ^ m with hXdef
  set L := Real.log x
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by linarith
  have hdisj := hP.1
  have hprime : ∀ g, ∀ p ∈ P g, p.Prime := by
    intro g p hp
    by_cases hg : g ∈ big
    · exact (Finset.mem_filter.1 (hP.2.2.2.2.2.2.2.1 g hg hp)).2
    · exact (Finset.mem_filter.1 (hP.2.2.2.2.2.2.1 g hg hp)).2
  have hV : ∀ g, 0 < harmonicMass (P g) := fun g => hvlo.trans_le (hP.2.2.2.2.2.1 g).1
  have hcount' : 2 * ∏ g, ((Finset.card (P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ (J + 1) ≤ X :=
    (hcount P big hP).trans hX₁
  have hh : ∀ n, 0 ≤ physicalDamping q₀ P (J + 1) n ∧ physicalDamping q₀ P (J + 1) n ≤ 1 :=
    fun n => ⟨pow_nonneg (Real.sqrt_nonneg _) _,
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hq₀₁.le)⟩
  have hf : ∀ n, ‖sourceEndpoint x q₀ P J (centeredCore x q a u v Bc) X ξ n‖ ≤ 1 := by
    intro n
    unfold sourceEndpoint
    split_ifs with hn
    · obtain ⟨hXn, hn2⟩ := mem_dyadSource hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hn1 : 1 ≤ n := by exact_mod_cast hX1.trans hXn
      have hnx : (n : ℝ) ≤ x ^ 3 := by
        have : x ^ 3 = x * x ^ 2 := by ring
        nlinarith
      have hFn := hF r a u v Bc ha hslot hB n hn1 hnx
      rw [Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Real.rpow_zero]
      rw [show Real.log x = L from rfl, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hh n).1,
        abs_of_pos (inv_pos.2 hL0), abs_of_nonneg (div_nonneg (by linarith) hn0.le)]
      have hXn' : X / n ≤ 1 := (div_le_one hn0).2 hXn
      calc L⁻¹ * |centeredCore x q a u v Bc n| * (X / n) * physicalDamping q₀ P (J + 1) n
          ≤ L⁻¹ * L * 1 * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hFn (by positivity)) hXn'
              (div_nonneg (by linarith) hn0.le) (by positivity)) (hh n).2 (hh n).1
              (by positivity)
        _ = 1 := by field_simp
    · simp
  refine ⟨hf, ?_, ?_⟩
  ·
    have hab : ⌈X⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono (by linarith)
    have hba : ((⌈2 * X⌉₊ : ℕ) : ℝ) - ⌈X⌉₊ ≤ X + 1 := by
      have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * X by linarith)
      have h₂ := Nat.le_ceil X
      linarith
    have h := GraphBounds.physicalNormSq_Ico_le hdisj hprime hV (J + 1) hab hba
      (fun n _ => hf n)
    unfold dyadSource
    rw [one_pow, one_mul] at h
    linarith
  ·
    have hab : ⌈X⌉₊ ≤ ⌈3 * X⌉₊ := Nat.ceil_mono (by linarith)
    have hba : ((⌈3 * X⌉₊ : ℕ) : ℝ) - ⌈X⌉₊ ≤ 2 * X + 1 := by
      have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * X by linarith)
      have h₂ := Nat.le_ceil X
      linarith
    have h := GraphBounds.physicalNormSq_Ico_le hdisj hprime hV (J + 1) hab hba
      fun n _ => norm_targetEndpoint_le (by linarith) hq₀₁ hG J X n
    unfold dyadTarget
    have hL1 : 1 ≤ L := by linarith
    have hpow : (L ^ B₀) ^ 2 ≤ L ^ (2 * max B₀ 0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      rw [Nat.cast_ofNat]
      linarith [le_max_left B₀ 0]
    have hsplit : L ^ (2 * (max B₀ 0 + 1)) = L ^ (2 * max B₀ 0) * L ^ 2 := by
      rw [show 2 * (max B₀ 0 + 1) = 2 * max B₀ 0 + (2 : ℕ) by push_cast; ring,
        Real.rpow_add hL0, Real.rpow_natCast]
    have hL4 : 4 ≤ L ^ 2 := by nlinarith
    have hP0 : 0 ≤ L ^ (2 * max B₀ 0) := Real.rpow_nonneg hL0.le _
    have hprod0 : 0 ≤ ∏ g, ((Finset.card (P g) : ℝ) * (harmonicMass (P g))⁻¹) ^ (J + 1) :=
      Finset.prod_nonneg fun g _ =>
        pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (hV g).le)) _
    refine h.trans ?_
    rw [hsplit]
    calc (L ^ B₀) ^ 2 * (2 * X + 2 * ∏ g, ((Finset.card (P g) : ℝ) *
          (harmonicMass (P g))⁻¹) ^ (J + 1))
        ≤ L ^ (2 * max B₀ 0) * (3 * X) :=
          mul_le_mul hpow (by linarith) (by linarith [hprod0]) hP0
      _ ≤ L ^ (2 * max B₀ 0) * (L ^ 2 * X) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hP0
      _ = X * (L ^ (2 * max B₀ 0) * L ^ 2) := by ring
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
theorem exists_norm_patternPairing_le (q₀ c₀ C₀ vlo vhi B₀: ℝ) (hq₀: 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (J : ℕ) :
    ∃ Cabs : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (C : ι → Finset (Fin J))
          (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (κK : ℝ), (∀ p p' a, ‖K p p' a‖ ≤ κK) →
        ∀ (G : ℕ → ℝ), CoreAdmissible B₀ x P G →
        ∀ m ∈ dyads x, ∀ (ζ : ℝ) (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
          ‖patternPairing P q₀ C K ζ (dyadSource (2 ^ m)) f
              (targetEndpoint q₀ P J G (2 ^ m))‖ ≤
            κK * 2 ^ m * Real.log x ^ Cabs := by
  obtain ⟨c, hc1, hc⟩ := GraphBounds.exists_pow_mul_sqrt_pow_le hq₀ hq₀₁ (J + 1)
  set K₁ := (max 1 vlo⁻¹) ^ (2 * (J + 1)) * c ^ 2
  have hK₁ : 1 ≤ K₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (one_le_pow₀ hc1)
  refine ⟨B₀ + 1 + 2 * C₀ * Real.log K₁, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 1]
    with x hL2 hx1 ι _ _ P big hP C K κK hK G hG m _ ζ f hf
  set X : ℝ := 2 ^ m
  set L := Real.log x
  set T := Real.log L
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hL0 : 0 < L := by linarith
  have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK 0 0 0)
  have h := GraphBounds.norm_patternPairing_le P hvlo (fun g => (hP.2.2.2.2.2.1 g).1) hq₀ hq₀₁
    hc hc1 C K hK ζ (dyadSource X) hf (norm_targetEndpoint_le hx1 hq₀₁ hG J X)
  have hS : (Finset.card (dyadSource X) : ℝ) ≤ L * X := by
    unfold dyadSource
    rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (by linarith))]
    have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * X by linarith)
    have h₂ := Nat.le_ceil X
    nlinarith
  have hs : (Fintype.card ι : ℝ) ≤ 2 * C₀ * T := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ big)
    rw [Finset.card_univ] at h
    have h₁ := hP.2.2.1
    have h₂ := hP.2.2.2.2.1
    rw [← h]
    push_cast
    linarith
  have hKs : K₁ ^ Fintype.card ι ≤ L ^ (2 * C₀ * Real.log K₁) := by
    rw [← Real.rpow_natCast]
    calc K₁ ^ (Fintype.card ι : ℝ) ≤ K₁ ^ (2 * C₀ * T) :=
          Real.rpow_le_rpow_of_exponent_le hK₁ hs
      _ = L ^ (2 * C₀ * Real.log K₁) := by
          rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hL0]
          congr 1
          ring
  refine h.trans ?_
  have hLB : 0 ≤ L ^ B₀ := Real.rpow_nonneg hL0.le _
  calc (Finset.card (dyadSource X) : ℝ) * κK * L ^ B₀ * K₁ ^ Fintype.card ι
      ≤ (L * X) * κK * L ^ B₀ * L ^ (2 * C₀ * Real.log K₁) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS hκ) hLB)
          hKs (pow_nonneg (by linarith) _) ?_
        have : 0 ≤ L * X := by positivity
        positivity
    _ = κK * X * L ^ (B₀ + 1 + 2 * C₀ * Real.log K₁) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
        ring
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.InsertionIdentity
open Filter MeasureTheory
noncomputable def cutoffTerm (x q₀ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ (physicalLists P (J + 1) (n + edgeProduct C p a)).filter (fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j),
      ((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) * K p p' a *
        ((Ψ (n / (x * edgeProduct C p a)) / n * F n * G (n + edgeProduct C p a) *
          q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) - (J + 1) * Fintype.card ι) : ℝ) :
          ℂ)
private theorem integrable_and_integral_mul_sum {α: Type*} {a: ℝ → ℂ} (s: Finset α)
    {φ : α → ℝ → ℂ} {v : α → ℂ}
    (h : ∀ i ∈ s, Integrable (fun ξ => a ξ * φ i ξ) ∧ ∫ ξ, a ξ * φ i ξ = v i) :
    Integrable (fun ξ => a ξ * ∑ i ∈ s, φ i ξ) ∧ ∫ ξ, a ξ * ∑ i ∈ s, φ i ξ = ∑ i ∈ s, v i := by
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).1, ?_⟩
  rw [integral_finsetSum _ fun i hi => (h i hi).1]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2
private theorem integrable_and_integral_mul_add {a φ₁ φ₂: ℝ → ℂ} {v₁ v₂: ℂ}
    (h₁ : Integrable (fun ξ => a ξ * φ₁ ξ) ∧ ∫ ξ, a ξ * φ₁ ξ = v₁)
    (h₂ : Integrable (fun ξ => a ξ * φ₂ ξ) ∧ ∫ ξ, a ξ * φ₂ ξ = v₂) :
    Integrable (fun ξ => a ξ * (φ₁ ξ + φ₂ ξ)) ∧ ∫ ξ, a ξ * (φ₁ ξ + φ₂ ξ) = v₁ + v₂ := by
  simp_rw [mul_add]
  exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]⟩
private theorem cpow_mul_natCast_cpow {u: ℝ} (hu: 0 < u) {D: ℕ} (hD: 0 < D) (t: ℝ) :
    (u : ℂ) ^ ((t : ℂ) * Complex.I) * (D : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) =
      ((u / D : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hD.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos hu hD').ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hu.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hD'.le,
    ← Complex.ofReal_log (div_pos hu hD').le, Real.log_div hu.ne' hD'.ne']
  push_cast
  ring_nf
theorem integrable_and_integral_mul_term {x q₀: ℝ} (hx: 0 < x) (hq₀: 0 ≤ q₀) {ι: Type}
    [Fintype ι] (P : ι → Finset ℕ) (J : ℕ) (F G : ℕ → ℝ) {Ψ : ℝ → ℝ} {a : ℝ → ℂ}
    (ha : Integrable a)
    (hrep : ∀ y : ℝ, 0 < y →
      (Ψ y : ℂ) = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    {X : ℝ} {n D : ℕ} (hn : n ∈ dyadSource X) (hX : 0 < X) (hD : 0 < D)
    (htgt : Ψ (n / (x * D)) ≠ 0 → n + D ∈ dyadTarget X) (w k : ℂ) :
    Integrable (fun ξ => a ξ * (w * starRingEnd ℂ (sourceEndpoint x q₀ P J F X ξ n) * k *
        ((D : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)) *
        ((Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          Real.sqrt q₀ ^ (groupPrimeCount P (n + D) - (J + 1) * Fintype.card ι) : ℝ) : ℂ) *
        targetEndpoint q₀ P J G X (n + D))) ∧
    ∫ ξ, a ξ * (w * starRingEnd ℂ (sourceEndpoint x q₀ P J F X ξ n) * k *
        ((D : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)) *
        ((Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          Real.sqrt q₀ ^ (groupPrimeCount P (n + D) - (J + 1) * Fintype.card ι) : ℝ) : ℂ) *
        targetEndpoint q₀ P J G X (n + D)) =
      (((Real.log x)⁻¹ * X : ℝ) : ℂ) * (w * k *
        ((Ψ (n / (x * D)) / n * F n * G (n + D) *
          q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          q₀ ^ (groupPrimeCount P (n + D) - (J + 1) * Fintype.card ι) : ℝ) : ℂ)) := by
  obtain ⟨hn₁, -⟩ := mem_dyadSource hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set y : ℝ := n / (x * D) with hy
  have hy0 : 0 < y := by positivity
  set e₁ := groupPrimeCount P n - (J + 1) * Fintype.card ι
  set e₂ := groupPrimeCount P (n + D) - (J + 1) * Fintype.card ι
  set r : ℝ := (Real.log x)⁻¹ * F n * (X / n) * physicalDamping q₀ P (J + 1) n
  set s : ℝ := Real.sqrt q₀ ^ e₁ * Real.sqrt q₀ ^ e₂
  set g := targetEndpoint q₀ P J G X (n + D)
  have hfun : (fun ξ => a ξ * (w * starRingEnd ℂ (sourceEndpoint x q₀ P J F X ξ n) * k *
        ((D : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)) * (s : ℂ) * g)) =
      fun ξ => (w * r * k * s * g) *
        (a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    funext ξ
    rw [sourceEndpoint, ite_eq_left hn, Complex.conj_conj, hy, ← div_div,
      ← cpow_mul_natCast_cpow (div_pos hn0 hx) hD]
    ring
  rw [hfun]
  refine ⟨(integrable_mul_cpow ha hy0).const_mul _, ?_⟩
  rw [integral_const_mul, ← hrep y hy0]
  by_cases hΨ : Ψ y = 0
  · simp [hΨ]
  have hg : g = ((G (n + D) * physicalDamping q₀ P (J + 1) (n + D) : ℝ) : ℂ) := by
    simp only [g, targetEndpoint, ite_eq_left (htgt hΨ)]
  have hs₁ : Real.sqrt q₀ ^ e₁ * Real.sqrt q₀ ^ e₁ = q₀ ^ e₁ := by
    rw [← mul_pow, Real.mul_self_sqrt hq₀]
  have hs₂ : Real.sqrt q₀ ^ e₂ * Real.sqrt q₀ ^ e₂ = q₀ ^ e₂ := by
    rw [← mul_pow, Real.mul_self_sqrt hq₀]
  have key : r * s * (G (n + D) * physicalDamping q₀ P (J + 1) (n + D)) * Ψ y =
      (Real.log x)⁻¹ * X * (Ψ y / n * F n * G (n + D) * q₀ ^ e₁ * q₀ ^ e₂) := by
    have hd₁ : physicalDamping q₀ P (J + 1) n = Real.sqrt q₀ ^ e₁ := rfl
    have hd₂ : physicalDamping q₀ P (J + 1) (n + D) = Real.sqrt q₀ ^ e₂ := rfl
    simp only [r, s]
    rw [hd₁, hd₂, ← hs₁, ← hs₂]
    field_simp
  rw [hg]
  have key' := congrArg (fun z : ℝ => (z : ℂ)) key
  push_cast at key' ⊢
  linear_combination (w * k) * key'
theorem mem_of_mem_physicalLists {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ}
    {M n : ℕ} {p : ι → Fin M → ℕ} (hp : p ∈ physicalLists P M n) (g : ι) (i : Fin M) :
    p g i ∈ P g :=
  Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hp).1 g) i
theorem mem_of_mem_auxLabels {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ}
    {J : ℕ} {C : ι → Finset (Fin J)} {a : ι → Fin J → ℕ} (ha : a ∈ auxLabels P C) (g : ι)
    {i : Fin J} (hi : i ∈ C g) : a g i ∈ P g := by
  have h := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 ha g) i
  rwa [ite_eq_left hi] at h
theorem edgeProduct_pos_and_le {ι: Type} [Fintype ι] [DecidableEq ι] {P: ι → Finset ℕ}
    {B : ℝ} (hP : ∀ g, ∀ p ∈ P g, 0 < p ∧ (p : ℝ) ≤ B) {J : ℕ} {C : ι → Finset (Fin J)}
    {n : ℕ} {p : ι → Fin (J + 1) → ℕ} (hp : p ∈ physicalLists P (J + 1) n)
    {a : ι → Fin J → ℕ} (ha : a ∈ auxLabels P C) :
    0 < edgeProduct C p a ∧ (edgeProduct C p a : ℝ) ≤ B ^ (Fintype.card ι * J) := by
  have hmem : ∀ g i, (if i ∈ C g then a g i else p g i.castSucc) ∈ P g := by
    intro g i
    split_ifs with hi
    · exact mem_of_mem_auxLabels ha g hi
    · exact mem_of_mem_physicalLists hp g i.castSucc
  refine ⟨Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => (hP g _ (hmem g i)).1, ?_⟩
  calc (edgeProduct C p a : ℝ) =
        ∏ g, ∏ i, ((if i ∈ C g then a g i else p g i.castSucc : ℕ) : ℝ) := by
        simp only [edgeProduct, Nat.cast_prod]
    _ ≤ ∏ _g : ι, ∏ _i : Fin J, B :=
        Finset.prod_le_prod₀ (fun g _ => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
          fun g _ => Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            fun i _ => (hP g _ (hmem g i)).2
    _ = B ^ (Fintype.card ι * J) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, ← pow_mul, mul_comm]
theorem mem_dyadSource_two_pow {m n: ℕ} :
    n ∈ dyadSource ((2 : ℝ) ^ m) ↔ 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) := by
  have h₁ : ⌈(2 : ℝ) ^ m⌉₊ = 2 ^ m := by exact_mod_cast Nat.ceil_natCast (2 ^ m)
  have h₂ : ⌈2 * (2 : ℝ) ^ m⌉₊ = 2 ^ (m + 1) := by
    rw [pow_succ, mul_comm]
    exact_mod_cast Nat.ceil_natCast (2 ^ m * 2)
  rw [dyadSource, Finset.mem_Ico, h₁, h₂]
theorem pairwiseDisjoint_dyadSource (s: Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint fun m => dyadSource ((2 : ℝ) ^ m) := by
  intro m _ m' _ hmm'
  refine Finset.disjoint_left.2 fun n hn hn' => hmm' ?_
  obtain ⟨h₁, h₂⟩ := mem_dyadSource_two_pow.1 hn
  obtain ⟨h₁', h₂'⟩ := mem_dyadSource_two_pow.1 hn'
  rw [← Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂, ← Nat.log_eq_of_pow_le_of_lt_pow h₁' h₂']
theorem exists_mem_dyads {x: ℝ} (hx: 0 < x) {n: ℕ} (hn₁: 2 * √x ≤ n) (hn₂: (n: ℝ) ≤ x ^ 2)
    (hn₀ : 0 < n) : ∃ m ∈ dyads x, n ∈ dyadSource ((2 : ℝ) ^ m) := by
  set m := Nat.log 2 n
  have h₁ : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn₀.ne'
  have h₂ : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h₁' : (2 : ℝ) ^ m ≤ n := by exact_mod_cast h₁
  have h₂' : (n : ℝ) < 2 * 2 ^ m := by
    rw [← pow_succ']
    exact_mod_cast h₂
  refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)),
    by linarith, h₁'.trans hn₂⟩, mem_dyadSource_two_pow.2 ⟨h₁, h₂⟩⟩
  have hm : (m : ℝ) ≤ Real.logb 2 (x ^ 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact h₁'.trans hn₂
  rwa [Real.logb_pow, Nat.cast_ofNat] at hm
theorem cutoffTerm_eq_zero {x q₀ κ: ℝ} (hx: 0 < x) (hκ: 0 < κ) {ι: Type} [Fintype ι]
    [DecidableEq ι] {P : ι → Finset ℕ} {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) {Ψ : ℝ → ℝ} (hΨ : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) {n : ℕ}
    (hD : ∀ p ∈ physicalLists P (J + 1) n, ∀ a ∈ auxLabels P C,
      0 < edgeProduct C p a ∧ (edgeProduct C p a : ℝ) ≤ x / κ)
    (hn : ¬ (x / κ ≤ n ∧ (n : ℝ) ≤ x ^ 2)) : cutoffTerm x q₀ P C K F G Ψ n = 0 := by
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun b hb =>
    Finset.sum_eq_zero fun p' _ => ?_
  obtain ⟨hD₀, hD₁⟩ := hD p hp b hb
  have hD₀' : (1 : ℝ) ≤ edgeProduct C p b := by exact_mod_cast hD₀
  suffices h : Ψ (n / (x * edgeProduct C p b)) = 0 by simp [h]
  by_contra hne
  obtain ⟨h₁, h₂⟩ := hΨ _ hne
  have hxD : 0 < x * edgeProduct C p b := by positivity
  rw [le_div_iff₀ hxD] at h₁
  rw [div_le_iff₀ hxD] at h₂
  refine hn ⟨?_, ?_⟩
  · rw [div_le_iff₀ hκ]
    have := mul_le_mul_of_nonneg_left h₁ hκ.le
    rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at this
    nlinarith
  · calc (n : ℝ) ≤ κ * (x * edgeProduct C p b) := h₂
      _ ≤ κ * (x * (x / κ)) := by gcongr
      _ = x ^ 2 := by field_simp
theorem sum_Icc_cutoffTerm_eq_sum_dyads {x q₀ κ: ℝ} (hx: 0 < x) (hκ: 0 < κ)
    (hxκ : 2 * √x ≤ x / κ) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ} {J : ℕ}
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) {Ψ : ℝ → ℝ} (hΨ : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ)
    (hD : ∀ n, ∀ p ∈ physicalLists P (J + 1) n, ∀ a ∈ auxLabels P C,
      0 < edgeProduct C p a ∧ (edgeProduct C p a : ℝ) ≤ x / κ) :
    ∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, cutoffTerm x q₀ P C K F G Ψ n =
      ∑ m ∈ dyads x, ∑ n ∈ dyadSource ((2 : ℝ) ^ m), cutoffTerm x q₀ P C K F G Ψ n := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_dyadSource _)]
  have hpos : 0 < x / κ := by positivity
  have hsupp : ∀ n, cutoffTerm x q₀ P C K F G Ψ n ≠ 0 → x / κ ≤ n ∧ (n : ℝ) ≤ x ^ 2 :=
    fun n hn => by_contra fun h => hn (cutoffTerm_eq_zero hx hκ C K F G hΨ (hD n) h)
  have h₁ := Finset.sum_subset (f := cutoffTerm x q₀ P C K F G Ψ)
    (Finset.inter_subset_left (s₁ := Finset.Icc 1 ⌊x ^ 2⌋₊)
      (s₂ := (dyads x).biUnion fun m => dyadSource ((2 : ℝ) ^ m))) ?_
  · have h₂ := Finset.sum_subset (f := cutoffTerm x q₀ P C K F G Ψ)
      (Finset.inter_subset_right (s₁ := Finset.Icc 1 ⌊x ^ 2⌋₊)
        (s₂ := (dyads x).biUnion fun m => dyadSource ((2 : ℝ) ^ m))) ?_
    · rw [← h₁, h₂]
    intro n hn hn'
    by_contra hne
    obtain ⟨h₁, h₂⟩ := hsupp n hne
    have hn0 : (0 : ℝ) < n := hpos.trans_le h₁
    refine hn' (Finset.mem_inter.2 ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast hn0, ?_⟩, hn⟩)
    exact Nat.le_floor h₂
  · intro n hn hn'
    by_contra hne
    obtain ⟨h₁, h₂⟩ := hsupp n hne
    have hn0 : (0 : ℝ) < n := hpos.trans_le h₁
    obtain ⟨m, hm, hnm⟩ := exists_mem_dyads hx (hxκ.trans h₁) h₂ (by exact_mod_cast hn0)
    exact hn' (Finset.mem_inter.2 ⟨hn, Finset.mem_biUnion.2 ⟨m, hm, hnm⟩⟩)
theorem integrable_and_integral_mul_patternPairing {x q₀ κ: ℝ} (hx: 0 < x) (hxκ: 2 * κ ≤ x)
    (hκ : 0 < κ) (hq₀ : 0 ≤ q₀) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Finset ℕ}
    {B : ℝ} (hP : ∀ g, ∀ p ∈ P g, 0 < p ∧ (p : ℝ) ≤ B) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) {Ψ : ℝ → ℝ} (hΨ : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) {a : ℝ → ℂ}
    (ha : Integrable a)
    (hrep : ∀ y : ℝ, 0 < y →
      (Ψ y : ℂ) = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    {X : ℝ} (hX : 0 < X) :
    Integrable (fun ξ => a ξ * patternPairing P q₀ C K (-(2 * Real.pi * ξ)) (dyadSource X)
        (sourceEndpoint x q₀ P J F X ξ) (targetEndpoint q₀ P J G X)) ∧
      ∫ ξ, a ξ * patternPairing P q₀ C K (-(2 * Real.pi * ξ)) (dyadSource X)
          (sourceEndpoint x q₀ P J F X ξ) (targetEndpoint q₀ P J G X) =
        (((Real.log x)⁻¹ * X : ℝ) : ℂ) * ∑ n ∈ dyadSource X, cutoffTerm x q₀ P C K F G Ψ n := by
  conv_rhs => simp only [cutoffTerm, Finset.mul_sum]
  unfold patternPairing
  refine integrable_and_integral_mul_sum _ fun n hn => integrable_and_integral_mul_sum _
    fun p hp => integrable_and_integral_mul_sum _ fun b hb =>
      integrable_and_integral_mul_sum _ fun p' _ => ?_
  have hD := (edgeProduct_pos_and_le hP hp hb).1
  refine integrable_and_integral_mul_term hx hq₀ P J F G ha hrep hn hX hD (fun hne => ?_) _ _
  obtain ⟨h₁, -⟩ := hΨ _ hne
  obtain ⟨-, hn₂⟩ := mem_dyadSource hn
  have hD' : (0 : ℝ) < edgeProduct C p b := by exact_mod_cast hD
  have hxD : 0 < x * edgeProduct C p b := by positivity
  rw [le_div_iff₀ hxD] at h₁
  have h₃ : x * edgeProduct C p b ≤ κ * n := by
    have := mul_le_mul_of_nonneg_left h₁ hκ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at this
  have h₄ : (edgeProduct C p b : ℝ) < X := by
    by_contra h
    have h' := not_lt.1 h
    nlinarith
  rw [dyadTarget, Finset.mem_Ico]
  refine ⟨(Finset.mem_Ico.1 hn).1.trans (Nat.le_add_right _ _), Nat.lt_ceil.2 ?_⟩
  push_cast
  linarith
theorem eventually_insertion_conditions (C₀ κ: ℝ) (hκ: 1 < κ) (J: ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ 2 * κ ≤ x ∧ 2 * √x ≤ x / κ ∧ 1 ≤ Real.log x ∧
      0 ≤ Real.log (Real.log x) ∧
      2 * J * |C₀| * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) + Real.log κ ≤
        Real.log x := by
  have hκ0 : 0 < κ := by linarith
  set c : ℝ := 2 * J * |C₀|
  have hc0 : 0 ≤ c := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 0.54)).bound
    (by positivity : (0 : ℝ) < 1 / (2 * (c + 1)))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * κ),
    eventually_ge_atTop (4 * κ ^ 2), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * |Real.log κ|),
    Real.tendsto_log_atTop.eventually ho] with x hx h2κ h4κ hL1 hLκ hlo
  set L := Real.log x
  have hT0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  refine ⟨hx, h2κ, ?_, hL1, hT0, ?_⟩
  · have hs : 2 * κ ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [le_div_iff₀ hκ0]
    nlinarith [Real.mul_self_sqrt hx.le, Real.sqrt_nonneg x]
  · rw [Real.rpow_one, Real.norm_of_nonneg hT0,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hlo
    have hL : L ^ (0.54 : ℝ) * L ^ (0.46 : ℝ) = L := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have hp : 0 ≤ L ^ (0.46 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h₁ : c * Real.log L * L ^ (0.46 : ℝ) ≤ c * (1 / (2 * (c + 1)) * L) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      calc Real.log L * L ^ (0.46 : ℝ) ≤ 1 / (2 * (c + 1)) * L ^ (0.54 : ℝ) * L ^ (0.46 : ℝ) :=
            mul_le_mul_of_nonneg_right hlo hp
        _ = 1 / (2 * (c + 1)) * L := by rw [mul_assoc, hL]
    have h₂ : c * (1 / (2 * (c + 1)) * L) ≤ L / 2 := by
      rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
        (by norm_num)]
      nlinarith
    linarith [le_abs_self (Real.log κ)]
theorem eventually_sum_cutoffTerm_eq (q₀ c₀ C₀ vlo vhi κ: ℝ) (hq₀: 0 < q₀) (hκ: 1 < κ)
    (J : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (N : ℕ) (C : Fin N → ι → Finset (Fin J))
          (K : Fin N → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (a : ℝ → ℂ),
          (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) → Integrable a →
          (∀ y : ℝ, 0 < y →
            (Ψ y : ℂ) = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) →
          ∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊,
              cutoffTerm x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ n +
              ∑ ν, ∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, cutoffTerm x q₀ P (C ν) (K ν) F G Ψ n =
            (Real.log x : ℂ) * ∑ m ∈ dyads x, (((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ *
              ∫ ξ, a ξ *
                (patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                    (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
                  ∑ ν, patternPairing P q₀ (C ν) (K ν) (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))) := by
  have hκ0 : 0 < κ := by linarith
  filter_upwards [eventually_insertion_conditions C₀ κ hκ J] with x hcond
  obtain ⟨hx, h2κ, hsq, hL1, hT0, hedge⟩ := hcond
  intro ι _ _ P big hadm N C K F G Ψ a hΨ ha hrep
  obtain ⟨-, -, hs₂, -, hb₂, -, hSm, hBg, -⟩ := hadm
  set L := Real.log x with hLdef
  set T := Real.log L
  set B : ℝ := Real.exp (L ^ (0.46 : ℝ))
  have hP : ∀ g, ∀ p ∈ P g, 0 < p ∧ (p : ℝ) ≤ B := by
    intro g p hp
    have hmem : ∀ y z : ℝ, z ≤ B → p ∈ primesIcc y z → 0 < p ∧ (p : ℝ) ≤ B := by
      intro y z hz hpz
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hpz
      refine ⟨hpp.pos, le_trans ?_ hz⟩
      exact (Nat.le_floor_iff' hpp.ne_zero).1 (Finset.mem_Icc.1 hpI).2
    by_cases hg : g ∈ big
    · exact hmem _ _ le_rfl (hBg g hg hp)
    · refine hmem _ _ (Real.exp_le_exp.2 ?_) (hSm g hg hp)
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hcard : (Fintype.card ι : ℝ) ≤ 2 * C₀ * T := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ big)
    rw [Finset.card_univ] at h
    rw [← h]
    push_cast
    linarith
  have hB : B ^ (Fintype.card ι * J) ≤ x / κ := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hx, ← Real.exp_log hκ0, ← Real.exp_sub]
    refine Real.exp_le_exp.2 ?_
    have hp : 0 ≤ L ^ (0.46 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h₁ : (Fintype.card ι : ℝ) * J * L ^ (0.46 : ℝ) ≤
        2 * C₀ * T * J * L ^ (0.46 : ℝ) := by gcongr
    have h₂ : 2 * C₀ * T * J * L ^ (0.46 : ℝ) ≤ 2 * J * |C₀| * T * L ^ (0.46 : ℝ) := by
      have : C₀ * (T * J * L ^ (0.46 : ℝ)) ≤ |C₀| * (T * J * L ^ (0.46 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
      linarith
    push_cast
    linarith
  have hD : ∀ (C : ι → Finset (Fin J)) n, ∀ p ∈ physicalLists P (J + 1) n,
      ∀ b ∈ auxLabels P C, 0 < edgeProduct C p b ∧ (edgeProduct C p b : ℝ) ≤ x / κ :=
    fun C n p hp b hb => ⟨(edgeProduct_pos_and_le hP hp hb).1,
      (edgeProduct_pos_and_le hP hp hb).2.trans hB⟩
  have hdec := fun C K => sum_Icc_cutoffTerm_eq_sum_dyads (q₀ := q₀) hx hκ0 hsq C K F G hΨ (hD C)
  rw [hdec, Finset.sum_congr rfl fun ν _ => hdec (C ν) (K ν)]
  have hm : ∀ m : ℕ, ∫ ξ, a ξ *
      (patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
          (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
          (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
        ∑ ν, patternPairing P q₀ (C ν) (K ν) (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
          (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))) =
      ((L⁻¹ * 2 ^ m : ℝ) : ℂ) *
        (∑ n ∈ dyadSource ((2 : ℝ) ^ m),
            cutoffTerm x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ n +
          ∑ ν, ∑ n ∈ dyadSource ((2 : ℝ) ^ m), cutoffTerm x q₀ P (C ν) (K ν) F G Ψ n) := by
    intro m
    have hX : (0 : ℝ) < 2 ^ m := by positivity
    have h := integrable_and_integral_mul_add
      (integrable_and_integral_mul_patternPairing hx h2κ hκ0 hq₀.le hP
        (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G hΨ ha hrep hX)
      (integrable_and_integral_mul_sum Finset.univ fun ν _ =>
        integrable_and_integral_mul_patternPairing hx h2κ hκ0 hq₀.le hP (C ν) (K ν) F G hΨ ha
          hrep hX)
    rw [h.2, mul_add, ← Finset.mul_sum]
  simp only [hm]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by linarith)
  have hcancel : ∀ (m : ℕ) (z : ℂ),
      (L : ℂ) * ((((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ * (((L⁻¹ * 2 ^ m : ℝ) : ℂ) * z)) = z := by
    intro m z
    have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    field_simp
  rw [Finset.mul_sum]
  simp only [hcancel]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
end Erdos408.TwoSided.InsertionIdentity
end

section
namespace Erdos408.TwoSided.InsertionMellin
open Filter MeasureTheory
theorem eventually_iteratedDeriv_bound (CΨ: ℝ) (M: ℕ → ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Ψ : ℝ → ℝ) (k : ℕ) (y : ℝ),
      |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k) →
        |iteratedDeriv k Ψ y| ≤ max (M k) 0 * Real.log x ^ ((1 : ℝ) * ((k : ℝ) + 1)) := by
  set c : ℝ := max CΨ 0
  have hc0 : 0 ≤ c := le_max_right _ _
  have hT : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog := (Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (c + 1)))
  filter_upwards [hT.eventually hlog, hT.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hlx hT1 hL0
  intro Ψ k y hk
  set T := Real.log (Real.log x)
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_of_nonneg hlT, id, Real.norm_of_nonneg (by linarith)] at hlx
  have hcT : c * Real.log T ≤ T := by
    have h := mul_le_mul_of_nonneg_left hlx hc0
    calc c * Real.log T ≤ c * (1 / (c + 1) * T) := h
      _ = c / (c + 1) * T := by ring
      _ ≤ 1 * T := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = T := one_mul T
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpow : T ^ (CΨ * k) ≤ Real.log x ^ ((1 : ℝ) * ((k : ℝ) + 1)) := by
    calc T ^ (CΨ * k) ≤ T ^ (c * k) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hk0)
      _ = Real.exp (Real.log T * (c * k)) := Real.rpow_def_of_pos (by linarith) _
      _ ≤ Real.exp (T * ((1 : ℝ) * ((k : ℝ) + 1))) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.log x ^ ((1 : ℝ) * ((k : ℝ) + 1)) := (Real.rpow_def_of_pos hL0 _).symm
  calc |iteratedDeriv k Ψ y| ≤ M k * T ^ (CΨ * k) := hk
    _ ≤ max (M k) 0 * T ^ (CΨ * k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max (M k) 0 * Real.log x ^ ((1 : ℝ) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
theorem norm_iteratedDeriv_ofReal {Ψ: ℝ → ℝ} (hΨ: ContDiff ℝ ((⊤ : ℕ∞): WithTop ℕ∞) Ψ)
    (k : ℕ) (y : ℝ) :
    ‖iteratedDeriv k (fun y => (Ψ y : ℂ)) y‖ = |iteratedDeriv k Ψ y| := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hΨ.contDiffAt
    (by exact_mod_cast le_top)
end Erdos408.TwoSided.InsertionMellin
end

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
theorem exists_mellinCutoff (κ CΨ: ℝ) (M: ℕ → ℝ) (hκ: 1 < κ) :
    ∃ Cf KΨ : ℝ, 0 < Cf ∧ ∀ At : ℝ, 0 < At → ∃ KA : ℝ, 0 < KA ∧ ∀ᶠ x : ℝ in atTop,
      ∀ Ψ : ℝ → ℝ, CutoffAdmissible κ CΨ M x Ψ →
        ∃ a : ℝ → ℂ, Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ Real.log x ^ KΨ ∧
          (∀ y : ℝ, 0 < y →
            (Ψ y : ℂ) = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) ∧
          (∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖) ≤ KA * Real.log x ^ (-At) := by
  have hκ0 : 0 < κ := by linarith
  obtain ⟨Cf, KΨ, hCf, -, hmel⟩ := Erdos821.P5Mellin.mellinCutoffTask_proof
    Erdos821.Classical.blueprint_lem_fourier_separation 1 κ⁻¹ κ (fun j => max (M j) 0)
    one_pos (inv_pos.2 hκ0) ((inv_lt_one_of_one_lt₀ hκ).trans hκ) (fun j => le_max_right _ _)
  refine ⟨Cf, KΨ, hCf, fun At hAt => ?_⟩
  obtain ⟨KA, hKA, hx⟩ := hmel At hAt
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hx, InsertionMellin.eventually_iteratedDeriv_bound CΨ M] with x hx hder
  intro Ψ hΨ
  obtain ⟨hsm, hsupp, hbd⟩ := hΨ
  obtain ⟨a, hai, ha₁, harep, hat⟩ := hx (fun y => (Ψ y : ℂ)) ⟨
    Complex.ofRealCLM.contDiff.comp hsm,
    fun y hy => by
      obtain ⟨h₁, h₂⟩ := hsupp y (by simpa using Function.mem_support.1 hy)
      exact ⟨h₁, h₂⟩,
    fun k y => by
      rw [InsertionMellin.norm_iteratedDeriv_ofReal hsm]
      exact hder Ψ k y (hbd k y)⟩
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he₀ : ∀ t, e t 0 = t := fun t => rfl
  refine ⟨fun t => a (e t), (hmp.integrable_comp_emb e.measurableEmbedding).2 hai, ?_, ?_, ?_⟩
  · rw [hmp.integral_comp' (fun ξ => ‖a ξ‖)]
    exact ha₁
  · intro y hy
    rw [harep y hy, ← hmp.integral_comp' (fun ξ => a ξ * Erdos821.Blueprint.Analytic.mellin y
      (2 * Real.pi * ξ 0))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [he₀, TupleHigh.mellin_eq_cpow hy]
  · have hpre : e ⁻¹' {ξ : Fin 1 → ℝ | Erdos821.Blueprint.Analytic.L x ^ Cf < ‖ξ‖} =
        {ξ : ℝ | Real.log x ^ Cf < |ξ|} := by
      ext t
      have : ‖e t‖ = |t| := by
        change ‖fun _ : Fin 1 => t‖ = |t|
        rw [pi_norm_const, Real.norm_eq_abs]
      change Real.log x ^ Cf < ‖e t‖ ↔ Real.log x ^ Cf < |t|
      rw [this]
    rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding (fun ξ => ‖a ξ‖)]
    exact hat
def comparisonKernel {ι: Type} [Fintype ι] {J: ℕ} (A B: ι → Finset (Fin J)) (β: ℂ)
    (φ φ' ψ ψ' : ℕ → ℂ) :
    (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ :=
  fun p p' a => β * φ (slotProduct A a) * φ' (slotProduct B a) *
    ψ (slotProduct A fun h i => p' h i.castSucc) * ψ' (slotProduct B fun h i => p h i.castSucc)
theorem norm_comparisonKernel_le {ι: Type} [Fintype ι] {J: ℕ} {A B: ι → Finset (Fin J)}
    {β : ℂ} {φ φ' ψ ψ' : ℕ → ℂ} (h : ∀ n, ‖φ n‖ ≤ 1 ∧ ‖φ' n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖ψ' n‖ ≤ 1)
    (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    ‖comparisonKernel A B β φ φ' ψ ψ' p p' a‖ ≤ ‖β‖ := by
  unfold comparisonKernel
  simp only [norm_mul]
  have h₁ := (h (slotProduct A a)).1
  have h₂ := (h (slotProduct B a)).2.1
  have h₃ := (h (slotProduct A fun h i => p' h i.castSucc)).2.2.1
  have h₄ := (h (slotProduct B fun h i => p h i.castSucc)).2.2.2
  calc ‖β‖ * ‖φ (slotProduct A a)‖ * ‖φ' (slotProduct B a)‖ *
        ‖ψ (slotProduct A fun h i => p' h i.castSucc)‖ *
        ‖ψ' (slotProduct B fun h i => p h i.castSucc)‖ ≤ ‖β‖ * 1 * 1 * 1 * 1 := by gcongr
    _ = ‖β‖ := by ring
noncomputable def cutoffPairing (x q₀ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ (physicalLists P (J + 1) (n + edgeProduct C p a)).filter (fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j),
      ((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) * K p p' a *
        ((Ψ (n / (x * edgeProduct C p a)) / n * F n * G (n + edgeProduct C p a) *
          q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) - (J + 1) * Fintype.card ι) : ℝ) :
          ℂ)
theorem eventually_cutoffPairing_eq (q₀ c₀ C₀ vlo vhi κ: ℝ) (hq₀: 0 < q₀) (hκ: 1 < κ)
    (J : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (N : ℕ) (C : Fin N → ι → Finset (Fin J))
          (K : Fin N → (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (a : ℝ → ℂ),
          (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) → Integrable a →
          (∀ y : ℝ, 0 < y →
            (Ψ y : ℂ) = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) →
          cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ +
              ∑ ν, cutoffPairing x q₀ P (C ν) (K ν) F G Ψ =
            (Real.log x : ℂ) * ∑ m ∈ dyads x, (((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ *
              ∫ ξ, a ξ *
                (patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                    (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
                  ∑ ν, patternPairing P q₀ (C ν) (K ν) (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
                    (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))) :=
  InsertionIdentity.eventually_sum_cutoffTerm_eq q₀ c₀ C₀ vlo vhi κ hq₀ hκ J
theorem eventually_norm_cutoffPairing_family_le (hG: GraphTransference)
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ)
    (M : ℕ → ℝ) (A : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hc₀ : 0 < c₀) (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ (m₀ J : ℕ) (C₁ Cres : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∃ (N : ℕ) (Aν Bν : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
          (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
          (∀ ν, ComparisonPattern m₀ big (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) (U ν)
            (U' ν)) ∧
          ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
          ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
            (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
            InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
            (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
            ‖cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                  (centeredCore x q a u v Bc) G Ψ +
                ∑ ν, cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
                  (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
                  (centeredCore x q a u v Bc) G Ψ‖ ≤
              Cres * Real.log x ^ (-A) := by
  obtain ⟨Cf, KΨ, -, hmel⟩ := exists_mellinCutoff κ CΨ M hκ
  set C₃ : ℝ := max B₀ 0 + 1 with hC₃
  obtain ⟨m₀, J, C₁, Cgr, hGx⟩ :=
    hG q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hc₀ hvlo (A + 2 * C₃ + KΨ + 2) C₃ (Cf + 3)
  obtain ⟨Cabs, habs⟩ := exists_norm_patternPairing_le q₀ c₀ C₀ vlo vhi B₀ hq₀ hq₀₁ hvlo J
  obtain ⟨KA, hKA, hmelx⟩ := hmel (|A| + |C₁| + |Cabs| + 4) (by positivity)
  refine ⟨m₀, J, C₁, 4 * |Cgr| + 8 * KA, ?_⟩
  filter_upwards [hGx, habs, hmelx,
    eventually_endpoint_bounds q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ hq hq₁ hq₀₁ hvlo
      halo hc J,
    eventually_cutoffPairing_eq q₀ c₀ C₀ vlo vhi κ hq₀ hκ J, eventually_card_dyads_le,
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hGx habs hmelx hG1 hG2 hcard hL
  intro ι _ _ P big hadm
  obtain ⟨hdisj, hs₁, hs₂, hb₁, hb₂, hV, hSm, hBg, hBi⟩ := hadm
  obtain ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U', hp₁, hp₂, hp₃, hp₄, hp₅, hp₆, hβ, hpair⟩ :=
    hGx P big hdisj hs₁ hs₂ hb₁ hb₂ hV hSm hBg hBi
  have hadm : GroupAdmissible c₀ C₀ vlo vhi x P big :=
    ⟨hdisj, hs₁, hs₂, hb₁, hb₂, hV, hSm, hBg, hBi⟩
  refine ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U',
    fun ν => ⟨fun g => hp₁ ν g, hp₂ ν, hp₃ ν, hp₄ ν, hp₅ ν, hp₆ ν⟩, hβ, ?_⟩
  intro r a u v Bc G Ψ hin hsl hBc hco hcu
  obtain ⟨α, hαi, hα₁, hαrep, hαt⟩ := hmelx Ψ hcu
  set F := centeredCore x q a u v Bc
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hK : ∀ ν p p' l, ‖comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) p p' l‖ ≤
      ‖β ν‖ := fun ν => norm_comparisonKernel_le (hp₄ ν)
  have hL3 : 2 * Real.pi ≤ L ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [Real.pi_le_four, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3]
  have hL2C : 2 ≤ L ^ (2 * C₃) := by
    calc (2 : ℝ) ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hL
      _ ≤ L ^ (2 * C₃) := Real.rpow_le_rpow_of_exponent_le hL1 (by
          have := le_max_right B₀ 0; linarith)
  set b₀ : ℝ := |Cgr| * L ^ (-A - 2) + 2 * KA * L ^ (-|A| - 4) with hb₀
  have hdy : ∀ m ∈ dyads x,
      ‖(((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ *
        ∫ ξ, α ξ *
          (patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
            ∑ ν, patternPairing P q₀ (fun h => Aν ν h ∪ Bν ν h)
              (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)))‖ ≤
        b₀ := by
    intro m hm
    obtain ⟨hX₁, hX₂⟩ := mem_dyads hm
    have hX : (0 : ℝ) < 2 ^ m := by positivity
    have hend := fun ξ => hG1 P big hadm r a u v Bc G hin hsl hBc hco m hm ξ
    have hin₁ : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf →
        ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
            ∑ ν, patternPairing P q₀ (fun h => Aν ν h ∪ Bν ν h)
              (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))‖ ≤
          |Cgr| * 2 ^ m * L ^ (-A - 2 - KΨ) := by
      intro ξ hξ
      obtain ⟨hf, hnf, hng⟩ := hend ξ
      have hζ : |-(2 * Real.pi * ξ)| ≤ L ^ (Cf + 3) := by
        rw [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, Real.rpow_add hL0]
        calc 2 * Real.pi * |ξ| ≤ L ^ (3 : ℝ) * L ^ Cf :=
              mul_le_mul hL3 hξ (abs_nonneg _) (by positivity)
          _ = L ^ Cf * L ^ (3 : ℝ) := mul_comm _ _
      have h := hpair (-(2 * Real.pi * ξ)) hζ (2 ^ m) hX₁ hX₂ (dyadSource (2 ^ m))
        (dyadTarget (2 ^ m)) (sourceEndpoint x q₀ P J F (2 ^ m) ξ)
        (targetEndpoint q₀ P J G (2 ^ m)) (fun n hn => mem_dyadSource hn) hf
        (fun n hn => targetEndpoint_eq_zero q₀ P J G _ hn)
        (hnf.trans (by nlinarith)) hng
      refine h.trans ?_
      rw [show -(A + 2 * C₃ + KΨ + 2) + 2 * C₃ = -A - 2 - KΨ by ring]
      gcongr
      exact le_abs_self _
    have hin₂ : ∀ ξ : ℝ,
        ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m)) +
            ∑ ν, patternPairing P q₀ (fun h => Aν ν h ∪ Bν ν h)
              (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν))
              (-(2 * Real.pi * ξ)) (dyadSource (2 ^ m))
              (sourceEndpoint x q₀ P J F (2 ^ m) ξ) (targetEndpoint q₀ P J G (2 ^ m))‖ ≤
          2 * L ^ |C₁| * 2 ^ m * L ^ |Cabs| := by
      intro ξ
      have hf := (hend ξ).1
      have h₀ := habs P big hadm (fun _ => ∅) (fun _ _ _ => 1) 1 (fun _ _ _ => by simp) G hco
        m hm (-(2 * Real.pi * ξ)) _ hf
      have hν := fun ν => habs P big hadm (fun h => Aν ν h ∪ Bν ν h)
        (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) ‖β ν‖ (hK ν) G hco m
        hm (-(2 * Real.pi * ξ)) _ hf
      have hC₁ : L ^ C₁ ≤ L ^ |C₁| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
      have hC₁' : 1 ≤ L ^ |C₁| := Real.one_le_rpow hL1 (abs_nonneg _)
      have hCa : L ^ Cabs ≤ L ^ |Cabs| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self _)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ 1 * 2 ^ m * L ^ Cabs + ∑ ν, ‖β ν‖ * 2 ^ m * L ^ Cabs := add_le_add h₀ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => hν ν))
        _ = (1 + ∑ ν, ‖β ν‖) * (2 ^ m * L ^ Cabs) := by
            rw [add_mul, Finset.sum_mul]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun ν _ => by ring
        _ ≤ (L ^ |C₁| + L ^ |C₁|) * (2 ^ m * L ^ |Cabs|) := by
            gcongr
            exact hβ.trans hC₁
        _ = 2 * L ^ |C₁| * 2 ^ m * L ^ |Cabs| := by ring
    have hsplit := norm_integral_mul_le_of_split hαi (by positivity) hin₁ hin₂
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le]
    calc (2 ^ m)⁻¹ * ‖∫ ξ, α ξ * _‖
        ≤ (2 ^ m)⁻¹ * (|Cgr| * 2 ^ m * L ^ (-A - 2 - KΨ) * L ^ KΨ +
            2 * L ^ |C₁| * 2 ^ m * L ^ |Cabs| * (KA * L ^ (-(|A| + |C₁| + |Cabs| + 4)))) := by
          gcongr
          refine hsplit.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left hα₁ (by positivity)
          · exact mul_le_mul_of_nonneg_left hαt (by positivity)
      _ = |Cgr| * (L ^ (-A - 2 - KΨ) * L ^ KΨ) +
            2 * KA * (L ^ |C₁| * L ^ |Cabs| * L ^ (-(|A| + |C₁| + |Cabs| + 4))) := by
          field_simp
      _ = b₀ := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, hb₀]
          congr 3 <;> ring
  rw [hG2 P big hadm N (fun ν h => Aν ν h ∪ Bν ν h)
    (fun ν => comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) F G Ψ α
    hcu.2.1 hαi hαrep]
  have hb₀0 : 0 ≤ b₀ := by positivity
  have e₁ : L * L * L ^ (-A - 2) = L ^ (-A) := by
    have h := Real.rpow_add hL0 (-A - 2) 2
    rw [show -A - 2 + 2 = -A by ring, Real.rpow_two] at h
    rw [h]
    ring
  have e₂ : L * L * L ^ (-|A| - 4) = L ^ (-|A| - 2) := by
    have h := Real.rpow_add hL0 (-|A| - 4) 2
    rw [show -|A| - 4 + 2 = -|A| - 2 by ring, Real.rpow_two] at h
    rw [h]
    ring
  have hA : L ^ (-|A| - 2) ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A])
  calc _ ≤ L * ∑ m ∈ dyads x, b₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hdy)
    _ = L * (dyads x).card * b₀ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ L * (4 * L) * b₀ := by gcongr
    _ = 4 * |Cgr| * (L * L * L ^ (-A - 2)) + 8 * KA * (L * L * L ^ (-|A| - 4)) := by
        rw [hb₀]; ring
    _ ≤ (4 * |Cgr| + 8 * KA) * L ^ (-A) := by
        rw [e₁, e₂]
        nlinarith [abs_nonneg Cgr]
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter MeasureTheory
theorem exists_comparison_bound
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hc₀ : 0 < c₀)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (hκ : 1 < κ) (m₀ : ℕ) (A'' : ℝ) :
    ∃ A' Cm : ℝ, ∀ E κ' : ℝ, ∃ CC : ℝ, ∀ᶠ x : ℝ in atTop,
      PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
          CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
          ∀ (J : ℕ) (Aν Bν : ι → Finset (Fin J)) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
            ComparisonPattern m₀ big Aν Bν φ φ' ψ ψ' U U' →
            ‖strippedComparison x q₀ P Aν Bν φ φ' ψ ψ' (centeredCore x q a u v Bc) G Ψ‖ ≤
              CC * Real.log x ^ (-A'') := by
  obtain ⟨n, ψ₁, y, M₁, hψ, hy, hsum⟩ := exists_partition κ hκ
  obtain ⟨Cf, KΨ, -, hmel⟩ := exists_mellinCutoff κ CΨ M hκ
  obtain ⟨C₅, habs⟩ := exists_norm_comparisonBilinear_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    B₀ κ hq hq₁ hq₀ hq₀₁ hvlo halo hc hκ m₀ (M₁ 0)
  obtain ⟨Carc, Ccost, harc⟩ := exists_norm_comparisonBilinear_le_arcs q q₀ c₀ C₀ vlo vhi alo
    ahi K₀ CN c d B₀ κ hq hq₁ hq₀ hq₀₁ hvlo halo hc hκ m₀ M₁ (A'' + KΨ)
  set Cm : ℝ := max Carc (Cf + 3) with hCm
  obtain ⟨A', hE⟩ := exists_endpoint_meanSquare q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d hq hq₁ hq₀
    hq₀₁ hc₀ hvlo halo hal hahi hc m₀ Cm (2 * (A'' + KΨ + Ccost)) M₁
  refine ⟨A', Cm, fun E κ' => ?_⟩
  obtain ⟨CE, hEx⟩ := hE E κ'
  obtain ⟨Karc, harcx⟩ := harc Cm (le_max_left _ _) (A'' + KΨ + Ccost)
  obtain ⟨KA, hKA, hmelx⟩ := hmel (|A''| + |C₅| + 1) (by positivity)
  set yb : ℝ := 2 * κ * Real.exp 2 with hyb
  refine ⟨n * yb * (|Karc| * (2 + Real.sqrt |CE|) + KA), ?_⟩
  filter_upwards [hEx, harcx, habs, hmelx,
    eventually_strippedComparison_eq q q₀ c₀ C₀ vlo vhi κ hκ m₀ (fun m => (hψ m).2.1) hy hsum,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with x hEx harcx habs hmelx hsep hL hx0
  intro hAP1 hAP2 ι _ _ P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu J Aν Bν φ φ' ψ ψ' U U'
    hpat
  obtain ⟨α, hαi, hα₁, hαrep, hαt⟩ := hmelx Ψ hcu
  rw [hsep P big hadm a u v Bc G Ψ J Aν Bν φ φ' ψ ψ' U U' hpat α hαi hcu.2.1 hαrep]
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hyb0 : 0 ≤ yb := by positivity
  have hCcard : ∀ g, (Aν g ∪ Bν g).card ≤ m₀ := fun g => (hpat.1 g).2
  have hCbig : ∀ g ∉ big, Aν g ∪ Bν g = ∅ := fun g hg => by
    rw [(hpat.2.1 g hg).1, (hpat.2.1 g hg).2, Finset.empty_union]
  have hb₁ : ∀ p : ι → Fin (J + 1) → ℕ, ‖ψ' (slotProduct Bν fun g i => p g i.castSucc)‖ ≤ 1 :=
    fun p => (hpat.2.2.2.1 _).2.2.2
  have hbb : ∀ p p' : ι → Fin (J + 1) → ℕ, (∀ g ∈ big, p g = p' g) →
      ψ' (slotProduct Bν fun g i => p g i.castSucc) =
        ψ' (slotProduct Bν fun g i => p' g i.castSucc) := by
    intro p p' hpp
    congr 1
    refine Finset.prod_congr rfl fun g _ => ?_
    show ∏ i ∈ Bν g, p g i.castSucc = ∏ i ∈ Bν g, p' g i.castSucc
    by_cases hg : g ∈ big
    · rw [hpp g hg]
    · rw [(hpat.2.1 g hg).2, Finset.prod_empty, Finset.prod_empty]
  have hσL : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf → |2 * Real.pi * ξ| ≤ L ^ Cm := by
    intro ξ hξ
    have hL3 : 2 * Real.pi ≤ L ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [Real.pi_le_four, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 3]
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    calc 2 * Real.pi * |ξ| ≤ L ^ (3 : ℝ) * L ^ Cf :=
          mul_le_mul hL3 hξ (abs_nonneg _) (by positivity)
      _ = L ^ (Cf + 3) := by rw [Real.rpow_add hL0]; ring
      _ ≤ L ^ Cm := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hsq : Real.sqrt (CE * L ^ (-(2 * (A'' + KΨ + Ccost)))) ≤
      Real.sqrt |CE| * L ^ (-(A'' + KΨ + Ccost)) := by
    calc Real.sqrt (CE * L ^ (-(2 * (A'' + KΨ + Ccost))))
        ≤ Real.sqrt (|CE| * L ^ (-(2 * (A'' + KΨ + Ccost)))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = Real.sqrt |CE| * L ^ (-(A'' + KΨ + Ccost)) := by
          rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hL0.le]
          congr 2
          ring
  have hpiece : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf → ∀ m,
      ‖(((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m) (y m * (x * U * U'))
            (2 * Real.pi * ξ)‖ ≤
        |Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ)) := by
    intro ξ hξ m
    have h := harcx P big hadm r a u v Bc G hin hsl hBc hco J Aν Bν φ φ' ψ ψ' U U' hpat (ψ₁ m)
      (hψ m).1 (hψ m).2.1 (hψ m).2.2 (y m) (2 * Real.pi * ξ)
      (CE * L ^ (-(2 * (A'' + KΨ + Ccost)))) (hy m).1 (hy m).2
      (fun hY₁ hY₂ k h hk₁ hk₂ => hEx hAP1 hAP2 P big hadm r a u v Bc hin hsl hBc J
        (fun g => Aν g ∪ Bν g) (fun p => ψ' (slotProduct Bν fun g i => p g i.castSucc)) hCcard
        hCbig hb₁ hbb (ψ₁ m) (hψ m).1 (hψ m).2.1 (hψ m).2.2 (y m * (x * U * U'))
        (2 * Real.pi * ξ) k h hY₁ hY₂ (hσL ξ hξ) hk₁ hk₂)
    refine h.trans ?_
    have e₁ : L ^ Ccost * L ^ (-(A'' + KΨ + Ccost)) = L ^ (-(A'' + KΨ)) := by
      rw [← Real.rpow_add hL0]
      ring_nf
    have hp : 0 ≤ L ^ (-(A'' + KΨ)) := by positivity
    calc Karc * (L ^ (-(A'' + KΨ)) + L ^ Ccost * (Real.sqrt (CE * L ^ (-(2 * (A'' + KΨ +
          Ccost)))) + L ^ (-(A'' + KΨ + Ccost))))
        ≤ |Karc| * (L ^ (-(A'' + KΨ)) + L ^ Ccost * (Real.sqrt |CE| *
            L ^ (-(A'' + KΨ + Ccost)) + L ^ (-(A'' + KΨ + Ccost)))) := by
          refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
          gcongr
      _ = |Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ)) := by
          rw [show L ^ Ccost * (Real.sqrt |CE| * L ^ (-(A'' + KΨ + Ccost)) +
              L ^ (-(A'' + KΨ + Ccost))) = (Real.sqrt |CE| + 1) *
              (L ^ Ccost * L ^ (-(A'' + KΨ + Ccost))) by ring, e₁]
          ring
  have hxσ : ∀ ξ : ℝ, ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    intro ξ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp
  have hsum_le : ∀ ξ B : ℝ, 0 ≤ B →
      (∀ m, ‖(((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
          comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m) (y m * (x * U * U'))
            (2 * Real.pi * ξ)‖ ≤ B) →
      ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
          ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
            comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m)
              (y m * (x * U * U')) (2 * Real.pi * ξ))‖ ≤ n * yb * B := by
    intro ξ B hB0 hB
    rw [norm_mul, hxσ, one_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m, ‖(y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
            comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m)
              (y m * (x * U * U')) (2 * Real.pi * ξ))‖
        ≤ ∑ _m : Fin n, yb * B := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hy0 : 0 ≤ y m := le_trans (by positivity) (hy m).1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0]
          exact mul_le_mul (hy m).2 (hB m) (norm_nonneg _) hyb0
      _ = n * yb * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h₁ : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf →
      ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
          ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
            comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m)
              (y m * (x * U * U')) (2 * Real.pi * ξ))‖ ≤
        n * yb * (|Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ))) :=
    fun ξ hξ => hsum_le ξ _ (by positivity) (hpiece ξ hξ)
  have h₂ : ∀ ξ : ℝ,
      ‖(x : ℂ) ^ (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
          ∑ m, (y m : ℂ) * ((((y m * (x * U * U')) : ℝ) : ℂ)⁻¹ *
            comparisonBilinear x q q₀ a u v Bc P Aν Bν φ φ' ψ ψ' G (ψ₁ m)
              (y m * (x * U * U')) (2 * Real.pi * ξ))‖ ≤ n * yb * L ^ C₅ :=
    fun ξ => hsum_le ξ _ (by positivity) fun m => habs P big hadm r a u v Bc G hin hsl hBc hco
      J Aν Bν φ φ' ψ ψ' U U' hpat (ψ₁ m) (y m) (2 * Real.pi * ξ) (hψ m).2.1
      (fun z => by simpa using (hψ m).2.2 0 z) (hy m).1 (hy m).2
  refine (norm_integral_mul_le_of_split hαi (by positivity) h₁ h₂).trans ?_
  have e₁ : L ^ (-(A'' + KΨ)) * L ^ KΨ = L ^ (-A'') := by
    rw [← Real.rpow_add hL0]
    ring_nf
  have e₂ : L ^ C₅ * L ^ (-(|A''| + |C₅| + 1)) ≤ L ^ (-A'') := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self A'', le_abs_self C₅])
  calc n * yb * (|Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ))) * (∫ ξ, ‖α ξ‖) +
        n * yb * L ^ C₅ * ∫ ξ in {ξ : ℝ | L ^ Cf < |ξ|}, ‖α ξ‖
      ≤ n * yb * (|Karc| * (2 + Real.sqrt |CE|) * L ^ (-(A'' + KΨ))) * L ^ KΨ +
          n * yb * L ^ C₅ * (KA * L ^ (-(|A''| + |C₅| + 1))) := add_le_add (mul_le_mul_of_nonneg_left hα₁ (by positivity))
          (mul_le_mul_of_nonneg_left hαt (by positivity))
    _ = n * yb * (|Karc| * (2 + Real.sqrt |CE|) * (L ^ (-(A'' + KΨ)) * L ^ KΨ) +
          KA * (L ^ C₅ * L ^ (-(|A''| + |C₅| + 1)))) := by ring
    _ ≤ n * yb * (|Karc| * (2 + Real.sqrt |CE|) * L ^ (-A'') + KA * L ^ (-A'')) := by
        rw [e₁]
        gcongr
    _ = n * yb * (|Karc| * (2 + Real.sqrt |CE|) + KA) * L ^ (-A'') := by ring
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Filter Finset
lemma groupAdmissible_facts {c₀ C₀ vlo vhi x: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big : Finset ι} (hL : 1 ≤ Real.log x)
    (h : GroupAdmissible c₀ C₀ vlo vhi x P big) :
    (∀ g h, g ≠ h → Disjoint (P g) (P h)) ∧
      (∀ g, ∀ p ∈ P g, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ))) ∧
      (∀ g, vlo ≤ harmonicMass (P g)) ∧
      (Fintype.card ι : ℝ) ≤ 2 * C₀ * Real.log (Real.log x) := by
  obtain ⟨hdisj, -, hs₂, -, hb₂, hV, hSm, hBg, -⟩ := h
  have hexp : ∀ {a b : ℝ}, a ≤ b → Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) :=
    fun hab => Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL hab)
  refine ⟨hdisj, fun g p hp => ?_, fun g => (hV g).1, ?_⟩
  · by_cases hg : g ∈ big
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 (hBg g hg hp)
      exact ⟨hpr, (hexp (by norm_num)).trans h₁, h₂⟩
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 (hSm g hg hp)
      exact ⟨hpr, h₁, h₂.trans (hexp (by norm_num))⟩
  · have hcard : ((univ \ big).card : ℝ) + big.card = Fintype.card ι := by
      rw [← card_univ]
      exact_mod_cast card_sdiff_add_card_eq_card (subset_univ big)
    linarith
lemma eventually_band_lt_and_le_slot {c: ℝ} (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧
      2 * Real.log x ^ (1 / 5 : ℝ) < Real.log x ^ (0.27 : ℝ) ∧
      Real.exp (Real.log x ^ (0.46 : ℝ)) ≤ x ^ (c / Real.log (Real.log x) ^ 20) := by
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.07)).comp Real.tendsto_log_atTop
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.14)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 3, h₁.eventually_gt_atTop 2,
    h₂.eventually_ge_atTop ((50 : ℝ) ^ 20 / c), eventually_gt_atTop 0] with x hL h₁ h₂ hx0
  simp only [Function.comp_apply] at h₁ h₂
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · calc 2 * L ^ (1 / 5 : ℝ) < L ^ (0.07 : ℝ) * L ^ (1 / 5 : ℝ) :=
          mul_lt_mul_of_pos_right h₁ (by positivity)
      _ = L ^ (0.27 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  · set T := Real.log L
    have hT0' : 0 < T := Real.log_pos (by linarith)
    have hT : T ≤ 50 * L ^ (0.02 : ℝ) := by
      have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 0.02)
      calc T ≤ L ^ (0.02 : ℝ) / 0.02 := this
        _ = 50 * L ^ (0.02 : ℝ) := by norm_num [div_eq_mul_inv, mul_comm]
    have hT20 : T ^ 20 ≤ 50 ^ 20 * L ^ (0.4 : ℝ) := by
      calc T ^ 20 ≤ (50 * L ^ (0.02 : ℝ)) ^ 20 := pow_le_pow_left₀ hT0'.le hT 20
        _ = 50 ^ 20 * L ^ (0.4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]
          norm_num
    have key : T ^ 20 * L ^ (0.46 : ℝ) ≤ c * L := by
      have hc' : (50 : ℝ) ^ 20 ≤ c * L ^ (0.14 : ℝ) := by
        rw [div_le_iff₀ hc] at h₂
        linarith
      calc T ^ 20 * L ^ (0.46 : ℝ) ≤ 50 ^ 20 * L ^ (0.4 : ℝ) * L ^ (0.46 : ℝ) :=
            mul_le_mul_of_nonneg_right hT20 (by positivity)
        _ ≤ c * L ^ (0.14 : ℝ) * L ^ (0.4 : ℝ) * L ^ (0.46 : ℝ) := by gcongr
        _ = c * L := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
            norm_num
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, mul_div_assoc', le_div_iff₀ (pow_pos hT0' 20)]
    linarith
theorem eventually_centeredCore_mul_prime (q c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          ∀ p ∈ Finset.univ.biUnion P, ∀ n : ℕ,
            centeredCore x q a u v Bc (p * n) = centeredCore x q a u v Bc n := by
  filter_upwards [eventually_band_lt_and_le_slot hc, eventually_gt_atTop 1]
    with x ⟨hL, hband, hslot⟩ hx1 ι _ _ P big hadm r a u v Bc ha hu p hp n
  obtain ⟨-, hP, -, -⟩ := groupAdmissible_facts hL hadm
  obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
  obtain ⟨hpr, hp₁, hp₂⟩ := hP g p hpg
  have hnb : ∀ i, p ∉ band x (a i) := by
    intro i hpb
    unfold band at hpb
    obtain ⟨hpb, -⟩ := mem_filter.1 hpb
    have h₂ : (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a i) :=
      (Nat.le_floor_iff (Real.exp_pos _).le).1 (mem_Icc.1 hpb).2
    have hai : Real.log x ^ a i ≤ Real.log x ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith [(ha.2.1 i).2])
    have : Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ Real.exp (2 * Real.log x ^ a i) := hp₁.trans h₂
    rw [Real.exp_le_exp] at this
    linarith
  have hpu : ∀ i, (p : ℝ) ≤ x ^ u i := fun i =>
    hp₂.trans (hslot.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (hu.1 i)))
  unfold centeredCore markedWeight
  rw [TypeII.slotCount_prime_mul u v Bc hpr hpu]
  simp_rw [TypeII.primeCount_prime_mul (fun q hq => TypeII.band_prime hq) hpr (hnb _)]
lemma coreAdmissible_mul_prime {B₀ x: ℝ} {ι: Type} [Fintype ι] {P: ι → Finset ℕ}
    {G : ℕ → ℝ} (hG : CoreAdmissible B₀ x P G) (hprime : ∀ g, ∀ p ∈ P g, p.Prime) :
    ∀ p ∈ Finset.univ.biUnion P, ∀ n, G (p * n) = G n := by
  intro p hp n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mul_zero]
  obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
  have hpr := hprime g p hpg
  rw [hG.1 (p * n), hG.1 n]
  congr 1
  refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero _ _) (stripPrimes_ne_zero _ _)
    fun r => ?_
  rw [factorization_stripPrimes, factorization_stripPrimes, Finsupp.filter_apply,
    Finsupp.filter_apply, Nat.factorization_mul hpr.ne_zero hn.ne']
  by_cases hr : r ∈ Finset.univ.biUnion P
  · simp [hr]
  · have hrp : r ≠ p := fun h => hr (h ▸ hp)
    simp [hr, Nat.Prime.factorization hpr, hrp.symm]
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} {J: ℕ}
def sharedSlots (C: ι → Finset (Fin J)) (g: ι): Finset (Fin J) :=
  univ \ C g
lemma castSucc_mem_unsharedSlots {C: ι → Finset (Fin J)} {g: ι} {i: Fin J} :
    i.castSucc ∈ unsharedSlots C g ↔ i ∈ C g := by
  simp [unsharedSlots, Fin.castSucc_ne_last]
lemma last_mem_unsharedSlots (C: ι → Finset (Fin J)) (g: ι) :
    Fin.last J ∈ unsharedSlots C g :=
  mem_insert_self _ _
def merge (C: ι → Finset (Fin J)) (s: ι → Fin J → ℕ) (l: ι → Fin (J + 1) → ℕ) :
    ι → Fin (J + 1) → ℕ :=
  fun g j => if j ∈ unsharedSlots C g then l g j else (Fin.snoc (s g) 1 : Fin (J + 1) → ℕ) j
def shared (C: ι → Finset (Fin J)) (p: ι → Fin (J + 1) → ℕ): ι → Fin J → ℕ :=
  fun g i => if i ∈ C g then 1 else p g i.castSucc
def pad (C: ι → Finset (Fin J)) (p: ι → Fin (J + 1) → ℕ): ι → Fin (J + 1) → ℕ :=
  fun g j => if j ∈ unsharedSlots C g then p g j else 1
lemma merge_of_mem {C: ι → Finset (Fin J)} {s: ι → Fin J → ℕ} {l: ι → Fin (J + 1) → ℕ}
    {g : ι} {j : Fin (J + 1)} (hj : j ∈ unsharedSlots C g) : merge C s l g j = l g j :=
  ite_eq_left hj
lemma merge_castSucc_of_notMem {C: ι → Finset (Fin J)} {s: ι → Fin J → ℕ}
    {l : ι → Fin (J + 1) → ℕ} {g : ι} {i : Fin J} (hi : i ∉ C g) :
    merge C s l g i.castSucc = s g i := by
  rw [merge, ite_eq_right (fun h => hi (castSucc_mem_unsharedSlots.1 h)), Fin.snoc_castSucc]
lemma exists_castSucc_of_notMem {C: ι → Finset (Fin J)} {g: ι} {j: Fin (J + 1)}
    (hj : j ∉ unsharedSlots C g) : ∃ i, i ∉ C g ∧ j = i.castSucc := by
  induction j using Fin.lastCases with
  | last => exact absurd (last_mem_unsharedSlots C g) hj
  | cast i => exact ⟨i, fun h => hj (castSucc_mem_unsharedSlots.2 h), rfl⟩
lemma merge_shared_pad (C: ι → Finset (Fin J)) (p: ι → Fin (J + 1) → ℕ) :
    merge C (shared C p) (pad C p) = p := by
  funext g j
  by_cases hj : j ∈ unsharedSlots C g
  · rw [merge_of_mem hj, pad, ite_eq_left hj]
  · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj
    rw [merge_castSucc_of_notMem hi, shared, ite_eq_right hi]
variable [Fintype ι] [DecidableEq ι]
noncomputable def allLists (P : ι → Finset ℕ) (M : ℕ) : Finset (ι → Fin M → ℕ) :=
  Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g
noncomputable def unsharedLists (P : ι → Finset ℕ) (C : ι → Finset (Fin J)) :
    Finset (ι → Fin (J + 1) → ℕ) :=
  Fintype.piFinset fun g => Fintype.piFinset fun j =>
    if j ∈ unsharedSlots C g then P g else {1}
def sharedProduct (C: ι → Finset (Fin J)) (s: ι → Fin J → ℕ): ℕ :=
  ∏ g, ∏ i ∈ sharedSlots C g, s g i
lemma mem_unsharedLists {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {l : ι → Fin (J + 1) → ℕ} :
    l ∈ unsharedLists P C ↔ ∀ g j, l g j ∈ if j ∈ unsharedSlots C g then P g else {1} := by
  simp only [unsharedLists, Fintype.mem_piFinset]
lemma mem_allLists {P: ι → Finset ℕ} {M: ℕ} {p: ι → Fin M → ℕ} :
    p ∈ allLists P M ↔ ∀ g j, p g j ∈ P g := by
  simp only [allLists, Fintype.mem_piFinset]
lemma eq_one_of_mem_sharedLabels {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) {g : ι} {i : Fin J}
    (hi : i ∈ C g) : s g i = 1 := by
  have := mem_auxLabels.1 hs g i
  rwa [ite_eq_right (by simp [sharedSlots, hi]), mem_singleton] at this
lemma mem_of_mem_sharedLabels {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) {g : ι} {i : Fin J}
    (hi : i ∉ C g) : s g i ∈ P g := by
  have := mem_auxLabels.1 hs g i
  rwa [ite_eq_left (by simp [sharedSlots, hi])] at this
lemma eq_one_of_mem_unsharedLists {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {l : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) {g : ι} {j : Fin (J + 1)}
    (hj : j ∉ unsharedSlots C g) : l g j = 1 := by
  have := mem_unsharedLists.1 hl g j
  rwa [ite_eq_right hj, mem_singleton] at this
lemma mem_of_mem_unsharedLists {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {l : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) {g : ι} {j : Fin (J + 1)}
    (hj : j ∈ unsharedSlots C g) : l g j ∈ P g := by
  have := mem_unsharedLists.1 hl g j
  rwa [ite_eq_left hj] at this
lemma pad_merge {P: ι → Finset ℕ} {C: ι → Finset (Fin J)} {s: ι → Fin J → ℕ}
    {l : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) : pad C (merge C s l) = l := by
  funext g j
  by_cases hj : j ∈ unsharedSlots C g
  · rw [pad, ite_eq_left hj, merge_of_mem hj]
  · rw [pad, ite_eq_right hj, eq_one_of_mem_unsharedLists hl hj]
lemma shared_merge {P: ι → Finset ℕ} {C: ι → Finset (Fin J)} {s: ι → Fin J → ℕ}
    (hs : s ∈ auxLabels P (sharedSlots C)) (l : ι → Fin (J + 1) → ℕ) :
    shared C (merge C s l) = s := by
  funext g i
  by_cases hi : i ∈ C g
  · rw [shared, ite_eq_left hi, eq_one_of_mem_sharedLabels hs hi]
  · rw [shared, ite_eq_right hi, merge_castSucc_of_notMem hi]
lemma sum_allLists_eq {R: Type*} [AddCommMonoid R] (P: ι → Finset ℕ)
    (C : ι → Finset (Fin J)) (f : (ι → Fin (J + 1) → ℕ) → R) :
    ∑ p ∈ allLists P (J + 1), f p =
      ∑ s ∈ auxLabels P (sharedSlots C), ∑ l ∈ unsharedLists P C, f (merge C s l) := by
  rw [← sum_product (f := fun sl : (ι → Fin J → ℕ) × (ι → Fin (J + 1) → ℕ) =>
    f (merge C sl.1 sl.2))]
  refine sum_nbij' (fun p => (shared C p, pad C p)) (fun sl => merge C sl.1 sl.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_allLists] at hp
    refine (mem_product.2 ⟨mem_auxLabels.2 fun g i => ?_,
      mem_unsharedLists.2 fun g j => ?_⟩)
    · dsimp only
      by_cases hi : i ∈ C g
      · rw [ite_eq_right (by simp [sharedSlots, hi]), shared, ite_eq_left hi]
        exact mem_singleton_self 1
      · rw [ite_eq_left (by simp [sharedSlots, hi]), shared, ite_eq_right hi]
        exact hp g _
    · dsimp only
      by_cases hj : j ∈ unsharedSlots C g
      · rw [ite_eq_left hj, pad, ite_eq_left hj]
        exact hp g j
      · rw [ite_eq_right hj, pad, ite_eq_right hj]
        exact mem_singleton_self 1
  · rintro ⟨s, l⟩ hsl
    obtain ⟨hs, hl⟩ := mem_product.1 hsl
    refine mem_allLists.2 fun g j => ?_
    by_cases hj : j ∈ unsharedSlots C g
    · rw [merge_of_mem hj]
      exact mem_of_mem_unsharedLists hl hj
    · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj
      rw [merge_castSucc_of_notMem hi]
      exact mem_of_mem_sharedLabels hs hi
  · intro p _
    exact merge_shared_pad C p
  · rintro ⟨s, l⟩ hsl
    obtain ⟨hs, hl⟩ := mem_product.1 hsl
    exact Prod.ext (shared_merge hs l) (pad_merge hl)
  · intro p _
    simp only [merge_shared_pad]
lemma eq_of_merge_castSucc {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {s s' : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hs' : s' ∈ auxLabels P (sharedSlots C)) {l l' : ι → Fin (J + 1) → ℕ}
    (h : ∀ g, ∀ i, i ∉ C g → merge C s' l' g i.castSucc = merge C s l g i.castSucc) :
    s' = s := by
  funext g i
  by_cases hi : i ∈ C g
  · rw [eq_one_of_mem_sharedLabels hs hi, eq_one_of_mem_sharedLabels hs' hi]
  · have := h g i hi
    rwa [merge_castSucc_of_notMem hi, merge_castSucc_of_notMem hi] at this
lemma sharedProduct_dvd {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hinj : ∀ g, Set.InjOn (s g) (sharedSlots C g)) {n : ℕ}
    (hdvd : ∀ g, ∀ i ∈ sharedSlots C g, s g i ∣ n) : sharedProduct C s ∣ n := by
  have hmem : ∀ g, ∀ i ∈ sharedSlots C g, s g i ∈ P g := fun g i hi =>
    mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi)
  have himg := prod_image (s := univ.sigma (sharedSlots C)) (g := fun x => s x.1 x.2)
    (f := fun q : ℕ => q)
  rw [sharedProduct, prod_sigma', ← himg]
  · refine prod_primes_dvd n (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨⟨g, i⟩, hx, rfl⟩ := mem_image.1 hq
      exact (hprime g _ (hmem g i (mem_sigma.1 hx).2)).prime
    · obtain ⟨⟨g, i⟩, hx, rfl⟩ := mem_image.1 hq
      exact hdvd g i (mem_sigma.1 hx).2
  · rintro ⟨g, i⟩ hx ⟨g', i'⟩ hy heq
    have hx' := (mem_sigma.1 (mem_coe.1 hx)).2
    have hy' := (mem_sigma.1 (mem_coe.1 hy)).2
    simp only at heq
    obtain rfl : g = g' := by
      by_contra hne
      exact disjoint_left.1 (hdisj g g' hne) (hmem g i hx') (heq ▸ hmem g' i' hy')
    have : i = i' := hinj g hx' hy' heq
    rw [this]
lemma sharedProduct_pos {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    {C : ι → Finset (Fin J)} {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) :
    0 < sharedProduct C s :=
  prod_pos fun g _ => prod_pos fun i hi =>
    (hprime g _ (mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi))).pos
end Restore
end Erdos408.TwoSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
