import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV13

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.Frame -/
section
noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical
namespace padicAlgCl_7

theorem padicAlgClEqA (p : ℕ) [Fact p.Prime] (γ a b : PadicAlgCl p)
    (ha : ‖γ * a - 1‖ ≤ ‖(p : PadicAlgCl p)‖) (hb : ‖γ * b - 1‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ‖c‖ ≤ 1 ∧ c * b = a := by
  have hb1 := normEqOne_41 p _ hb
  have hBBound_10 : γ * b ≠ 0 := by intro h; rw [h, norm_zero] at hb1; exact zero_ne_one hb1
  have hb0Impl : b ≠ 0 := right_ne_zero_of_mul hBBound_10
  have hc : ‖a / b - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    have e1 : a / b - 1 = ((γ * a - 1) + -(γ * b - 1)) / (γ * b) := by
      rw [eq_div_iff hBBound_10, sub_mul, show a / b * (γ * b) = γ * (a / b * b) by ring,
        div_mul_cancel₀ a hb0Impl]
      ring
    rw [e1, norm_div, hb1, div_one]
    refine (normLeMax_12 p _ _).trans (max_le ha ?_)
    rw [norm_neg]; exact hb
  refine ⟨a / b, hc, ?_, div_mul_cancel₀ a hb0Impl⟩
  have h := normLeMax_12 p (a / b - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le (hc.trans (padicAlgClLeOne_4 p)) le_rfl)

theorem normLePadicAlgCl_5 (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p))
    (hF : Frame p F e m ζ π u) (l l' : PadicAlgCl p → PadicAlgCl p)
    (hl : ValuationCondition p F l) (hl' : ValuationCondition p F l')
    (hR : ∀ r ∈ subringPadicAlgCl p ζ, ‖r * l r‖ ≤ ‖(p : PadicAlgCl p)‖)
    (hR' : ∀ r ∈ subringPadicAlgCl p ζ, ‖r * l' r‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨he, hm, -, hPowEqOne, hFMembership, hIdealIdentity_10, hu, -, hNormEqPadicAlgCl, hu1, hrep, -, hvalImpl⟩ := hF
  have hpne : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnπ : ‖π‖ ^ e = ‖(p : PadicAlgCl p)‖ := by
    rw [← norm_pow, hNormEqPadicAlgCl, norm_mul, hu1, mul_one]
  have hValueNeZero : π ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow he.ne'] at hnπ
    exact hpne (norm_eq_zero.mp hnπ.symm)
  have primrecSuccPolynomial : ‖π‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    have h2 := one_lt_pow₀ h he.ne'
    rw [hnπ] at h2
    linarith [padicAlgClLeOne_4 p]
  have hRLeG : ∀ r ∈ subringPadicAlgCl p ζ, r ∈ F ∧ ‖r‖ ≤ 1 := fun r hr => normLeOneInProof_41 p F ζ m hm hPowEqOne hFMembership hr
  have aevalEqEvalEval : ∀ U : Polynomial (PadicAlgCl p), (∀ k, U.coeff k ∈ subringPadicAlgCl p ζ) →
      ∃ T : PadicAlgCl p, U.eval π ∈ F ∧ ‖U.eval π‖ ≤ 1 ∧
        ‖U.eval π * l (U.eval π) - T * l π‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
        ‖U.eval π * l' (U.eval π) - T * l' π‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro U hU
    obtain ⟨h1, h2, h3⟩ := sumLePadicAlgCl p F l hl π hIdealIdentity_10 hValueNeZero primrecSuccPolynomial U.coeff
      (fun k => ⟨(hRLeG _ (hU k)).1, (hRLeG _ (hU k)).2, hR _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    obtain ⟨-, -, h4⟩ := sumLePadicAlgCl p F l' hl' π hIdealIdentity_10 hValueNeZero primrecSuccPolynomial U.coeff
      (fun k => ⟨(hRLeG _ (hU k)).1, (hRLeG _ (hU k)).2, hR' _ (hU k)⟩)
      (Finset.range (U.natDegree + 1))
    rw [Polynomial.eval_eq_sum_range]
    exact ⟨_, h1, h2, h3, h4⟩
  obtain ⟨ComapIdentitySubmoduleCondition_2, hFInProof_2, -, hPl, hIsDiscreteValuationRing⟩ := aevalEqEvalEval u hu
  obtain ⟨c, hc1, hcnImpl, hcb⟩ := padicAlgClEqA p _ _ _
    (padicAlgClBound_4 p F l hl π hIdealIdentity_10 hValueNeZero e _ hFInProof_2 hu1 hNormEqPadicAlgCl ComapIdentitySubmoduleCondition_2 hPl)
    (padicAlgClBound_4 p F l' hl' π hIdealIdentity_10 hValueNeZero e _ hFInProof_2 hu1 hNormEqPadicAlgCl ComapIdentitySubmoduleCondition_2 hIsDiscreteValuationRing)
  have hValuationEqOne : ∀ y ∈ F, ‖y‖ = 1 → ‖c * l' y - l y‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro y nonnegativeGt hy1
    obtain ⟨U, hU, hyU⟩ := hrep y nonnegativeGt hy1.le
    obtain ⟨T, -, -, h1, h2⟩ := aevalEqEvalEval U hU
    rw [← hyU] at h1 h2
    have e1 : y * (c * l' y - l y) =
        c * (y * l' y - T * l' π) - (y * l y - T * l π) + T * (c * l' π - l π) := by ring
    rw [hcb, sub_self, mul_zero, add_zero] at e1
    have h3 : ‖y * (c * l' y - l y)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
      rw [e1]; exact normLePadicAlgCl_9 p c _ _ hcnImpl h2 h1
    rwa [norm_mul, hy1, one_mul] at h3
  have hDpow : ∀ k : ℕ, ‖c * l' (π ^ k) - l (π ^ k)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro k
    have e1 : c * l' (π ^ k) - l (π ^ k) = (c * (l' (π ^ k) - k * l' π) - (l (π ^ k) - k * l π))
        + k * (c * l' π - l π) := by ring
    rw [e1, hcb, sub_self, mul_zero, add_zero]
    exact normLePadicAlgCl_9 p c _ _ hcnImpl (normLePadicAlgCl_10 p F l' hl' π hIdealIdentity_10 hValueNeZero k)
      (normLePadicAlgCl_10 p F l hl π hIdealIdentity_10 hValueNeZero k)
  have hMulEqRed : ∀ a ∈ F, ∀ b ∈ F, a ≠ 0 → b ≠ 0 →
      ‖(c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b)‖ ≤
        ‖(p : PadicAlgCl p)‖ := by
    intro a ha b hb ha0 hb0Impl
    have e1 : (c * l' (a * b) - l (a * b)) - (c * l' a - l a) - (c * l' b - l b) =
        c * (l' (a * b) - l' a - l' b) - (l (a * b) - l a - l b) := by ring
    rw [e1]
    exact normLePadicAlgCl_9 p c _ _ hcnImpl (hl'.1 a ha b hb ha0 hb0Impl) (hl.1 a ha b hb ha0 hb0Impl)
  refine ⟨c, hc1, fun x hxF hx0 => ?_⟩
  obtain ⟨n, hn⟩ := hvalImpl x hxF hx0
  have hPowNePowNeZero_9 : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr hValueNeZero
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast] at hn
    have hPowNePowNeZero_4 : π ^ k ≠ 0 := pow_ne_zero k hValueNeZero
    have nonnegativeGt : x / π ^ k ∈ F := div_mem hxF (pow_mem hIdealIdentity_10 k)
    have hy1 : ‖x / π ^ k‖ = 1 := by
      rw [norm_div, norm_pow, hn, div_self (pow_ne_zero k hPowNePowNeZero_9)]
    have hy0 : x / π ^ k ≠ 0 := div_ne_zero hx0 hPowNePowNeZero_4
    have h1 := hMulEqRed _ nonnegativeGt _ (pow_mem hIdealIdentity_10 k) hy0 hPowNePowNeZero_4
    rw [div_mul_cancel₀ x hPowNePowNeZero_4] at h1
    have e1 : c * l' x - l x = ((c * l' x - l x) - (c * l' (x / π ^ k) - l (x / π ^ k)) -
        (c * l' (π ^ k) - l (π ^ k))) + (c * l' (x / π ^ k) - l (x / π ^ k)) +
        (c * l' (π ^ k) - l (π ^ k)) := by ring
    rw [e1]
    exact normLeB_13 p _ _ _ _ h1 (hValuationEqOne _ nonnegativeGt hy1) (hDpow k)
  · rw [zpow_neg, zpow_natCast] at hn
    have hPowNePowNeZero_4 : π ^ k ≠ 0 := pow_ne_zero k hValueNeZero
    have nonnegativeGt : x * π ^ k ∈ F := mul_mem hxF (pow_mem hIdealIdentity_10 k)
    have hy1 : ‖x * π ^ k‖ = 1 := by
      rw [norm_mul, norm_pow, hn, inv_mul_cancel₀ (pow_ne_zero k hPowNePowNeZero_9)]
    have h1 := hMulEqRed x hxF _ (pow_mem hIdealIdentity_10 k) hx0 hPowNePowNeZero_4
    have e1 : c * l' x - l x = (c * l' (x * π ^ k) - l (x * π ^ k)) +
        -(c * l' (π ^ k) - l (π ^ k)) + -((c * l' (x * π ^ k) - l (x * π ^ k)) -
        (c * l' x - l x) - (c * l' (π ^ k) - l (π ^ k))) := by ring
    rw [e1]
    refine normLeB_13 p _ _ _ _ (hValuationEqOne _ nonnegativeGt hy1) ?_ ?_
    · rw [norm_neg]; exact hDpow k
    · rw [norm_neg]; exact h1

theorem valuationBound_39 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem padicAlgClLeOne_3 {p : ℕ} [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) p

theorem valuationCondition_6 {p : ℕ} [Fact p.Prime] {F F' : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (h : F ≤ F') {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F' l) : ValuationCondition p F l :=
  ⟨fun a ha b hb => hl.1 a (h ha) b (h hb), fun a ha b hb => hl.2.1 a (h ha) b (h hb),
    hl.2.2.1, hl.2.2.2⟩

theorem valuationConditionGtMul {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {l : PadicAlgCl p → PadicAlgCl p} (hl : ValuationCondition p F l) {c : PadicAlgCl p}
    (hc : ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖) : ValuationCondition p F (fun x => c * l x) := by
  have hc1 : ‖c‖ ≤ 1 := by
    have h := valuationBound_39 (c - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le (hc.trans padicAlgClLeOne_3) le_rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨fun a ha b hb ha0 hb0Impl => ?_, fun a ha b hb => ?_, ?_, fun b hb => ?_⟩
  · have e1 : c * l (a * b) - c * l a - c * l b = c * (l (a * b) - l a - l b) := by ring
    show ‖c * l (a * b) - c * l a - c * l b‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h1 a ha b hb ha0 hb0Impl)
  · have e1 : (a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b) =
        c * ((a + b) * l (a + b) - a * l a - b * l b) := by ring
    show ‖(a + b) * (c * l (a + b)) - a * (c * l a) - b * (c * l b)‖ ≤ _
    rw [e1, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h2 a ha b hb)
  · have e1 : c * l p - 1 = c * (l p - 1) + (c - 1) := by ring
    show ‖c * l p - 1‖ ≤ _
    rw [e1]
    refine (valuationBound_39 _ _).trans (max_le ?_ hc)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans h3
  · show ‖c * l (algebraMap ℚ_[p] (PadicAlgCl p) b)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (h4 b hb)

theorem existsPadicAlgClPolynomial (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] :
    ∃ (e m : ℕ) (ζ π : PadicAlgCl p) (u : Polynomial (PadicAlgCl p)), Frame p F e m ζ π u := by
  obtain ⟨π, hπ, e, he, hNormEqPadicAlgCl, hvalImpl⟩ := normIdentity_101 p F
  obtain ⟨ζ, hζ, m, hm, hpmImpl, hPowEqOne, hres, hValueEqZero_16⟩ := normEqPadicAlgCl_2 p F
  obtain ⟨u, hu⟩ := existsPolynomialPadicAlgCl p F π hπ e he hNormEqPadicAlgCl hvalImpl ζ hζ m hm hpmImpl hPowEqOne hres hValueEqZero_16
  exact ⟨e, m, ζ, π, u, hu⟩

theorem linearIndepOnMemSubmodule (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] : ∃ l : PadicAlgCl p → PadicAlgCl p, ValuationCondition p F l := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := existsPadicAlgClPolynomial p F
  exact existsPadicAlgClValuationCondition p F e m ζ π u hF
    (fun G H n hG hH hPolynomialDvdG hHn hGH => polynomialLePadicAlgCl_2 p F e m ζ π u hF G H n hG hH hPolynomialDvdG hHn hGH)

theorem normLePadicAlgCl (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] F] {l l' : PadicAlgCl p → PadicAlgCl p}
    (hl : ValuationCondition p F l) (hl' : ValuationCondition p F l') :
    ∃ c : PadicAlgCl p, ‖c - 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
      ∀ x ∈ F, x ≠ 0 → ‖c * l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨e, m, ζ, π, u, hF⟩ := existsPadicAlgClPolynomial p F
  have hF' := hF
  unfold Frame at hF'
  obtain ⟨-, hm, hpmImpl, hPowEqOne, hFMembership, -⟩ := hF'
  exact normLePadicAlgCl_5 p F e m ζ π u hF l l' hl hl' (normLePadicAlgCl_12 p F ζ m hm hpmImpl hPowEqOne hFMembership l hl)
    (normLePadicAlgCl_12 p F ζ m hm hpmImpl hPowEqOne hFMembership l' hl')

theorem normLePadicAlgCl_2 (p : ℕ) [Fact p.Prime] : ∃ l : PadicAlgCl p → PadicAlgCl p,
    (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
    (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
    ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨Fs, hmono, hfin, hcov⟩ := intermediateFieldMembership_12 p
  have step : ∀ (n : ℕ) (l : PadicAlgCl p → PadicAlgCl p), ValuationCondition p (Fs n) l →
      ∃ l' : PadicAlgCl p → PadicAlgCl p, ValuationCondition p (Fs (n + 1)) l' ∧
        ∀ x ∈ Fs n, x ≠ 0 → ‖l' x - l x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n l hl
    have := hfin n
    have := hfin (n + 1)
    obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := linearIndepOnMemSubmodule p (Fs (n + 1))
    obtain ⟨c, hc, hclImpl⟩ := normLePadicAlgCl p (Fs n) hl (valuationCondition_6 (hmono (Nat.le_succ n)) hAlgebraMapNeZero)
    exact ⟨fun x => c * analyticAtInProof x, valuationConditionGtMul hAlgebraMapNeZero hc, hclImpl⟩
  choose rangeEqD hSuccAbove using step
  have h0 : ∃ l : PadicAlgCl p → PadicAlgCl p, ValuationCondition p (Fs 0) l := by
    have := hfin 0
    exact linearIndepOnMemSubmodule p (Fs 0)
  let sq : (n : ℕ) → {l : PadicAlgCl p → PadicAlgCl p // ValuationCondition p (Fs n) l} := fun n =>
    Nat.rec (motive := fun n => {l : PadicAlgCl p → PadicAlgCl p // ValuationCondition p (Fs n) l})
      ⟨h0.choose, h0.choose_spec⟩ (fun n s => ⟨rangeEqD n s.1 s.2, (hSuccAbove n s.1 s.2).1⟩) n
  have hsucc : ∀ n, (sq (n + 1)).1 = rangeEqD n (sq n).1 (sq n).2 := fun n => rfl
  have aevalInProof_80 : ∀ m n, m ≤ n → ∀ x ∈ Fs m, x ≠ 0 →
      ‖(sq n).1 x - (sq m).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      intro x _ _
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    | succ n hmn ih =>
      intro x hx hx0
      have h1 := (hSuccAbove n (sq n).1 (sq n).2).2 x (hmono hmn hx) hx0
      rw [← hsucc] at h1
      have e1 : (sq (n + 1)).1 x - (sq m).1 x =
          ((sq (n + 1)).1 x - (sq n).1 x) + ((sq n).1 x - (sq m).1 x) := by ring
      rw [e1]
      exact (valuationBound_39 _ _).trans (max_le h1 (ih x hx hx0))
  let N : PadicAlgCl p → ℕ := fun x => Nat.find (hcov x)
  have hN : ∀ x, x ∈ Fs (N x) := fun x => Nat.find_spec (hcov x)
  have hNle : ∀ n x, x ∈ Fs n → N x ≤ n := fun n x hx => Nat.find_min' (hcov x) hx
  let L : PadicAlgCl p → PadicAlgCl p := fun x => (sq (N x)).1 x
  have key : ∀ n x, x ∈ Fs n → x ≠ 0 → ‖L x - (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ := by
    intro n x hx hx0
    rw [norm_sub_rev]
    exact aevalInProof_80 (N x) n (hNle n x hx) x (hN x) hx0
  have key2Impl : ∀ n x, x ∈ Fs n →
      ‖x * L x - x * (sq n).1 x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖ := by
    intro n x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (key n x hx hx0) (norm_nonneg _)
  have hinImpl : ∀ x n, N x ≤ n → x ∈ Fs n := fun x n h => hmono h (hN x)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro a b ha hb
    let n := max (max (N a) (N b)) (N (a * b))
    have han : a ∈ Fs n := hinImpl a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have hbnImpl : b ∈ Fs n := hinImpl b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have hMulEqLeMaxRight_6 : a * b ∈ Fs n := hinImpl (a * b) n (le_max_right _ _)
    have e1 : L (a * b) - L a - L b = ((L (a * b) - (sq n).1 (a * b)) +
        ((sq n).1 (a * b) - (sq n).1 a - (sq n).1 b)) + ((sq n).1 a - L a) +
        ((sq n).1 b - L b) := by ring
    rw [e1]
    refine (valuationBound_39 _ _).trans (max_le ((valuationBound_39 _ _).trans (max_le ((valuationBound_39 _ _).trans
      (max_le (key n _ hMulEqLeMaxRight_6 (mul_ne_zero ha hb)) ((sq n).2.1 a han b hbnImpl ha hb))) ?_)) ?_)
    · rw [norm_sub_rev]; exact key n a han ha
    · rw [norm_sub_rev]; exact key n b hbnImpl hb
  · intro a b
    let n := max (max (N a) (N b)) (N (a + b))
    have han : a ∈ Fs n := hinImpl a n (le_trans (le_max_left _ _) (le_max_left _ _))
    have hbnImpl : b ∈ Fs n := hinImpl b n (le_trans (le_max_right _ _) (le_max_left _ _))
    have hMulEqLeMaxRight_6 : a + b ∈ Fs n := hinImpl (a + b) n (le_max_right _ _)
    have hP := norm_nonneg (p : PadicAlgCl p)
    have e1 : (a + b) * L (a + b) - a * L a - b * L b =
        (((a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)) +
        ((a + b) * (sq n).1 (a + b) - a * (sq n).1 a - b * (sq n).1 b)) +
        (a * (sq n).1 a - a * L a) + (b * (sq n).1 b - b * L b) := by ring
    rw [e1]
    have t1 : ‖(a + b) * L (a + b) - (a + b) * (sq n).1 (a + b)‖ ≤
        ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ :=
      (key2Impl n (a + b) hMulEqLeMaxRight_6).trans (mul_le_mul_of_nonneg_left (valuationBound_39 a b) hP)
    have t3Impl : ‖a * (sq n).1 a - a * L a‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (key2Impl n a han).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hP)
    have univPiFinset : ‖b * (sq n).1 b - b * L b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖ := by
      rw [norm_sub_rev]
      exact (key2Impl n b hbnImpl).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hP)
    exact (valuationBound_39 _ _).trans (max_le ((valuationBound_39 _ _).trans (max_le ((valuationBound_39 _ _).trans
      (max_le t1 ((sq n).2.2.1 a han b hbnImpl))) t3Impl)) univPiFinset)
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp1 : (p : PadicAlgCl p) ∈ Fs 0 := natCast_mem (Fs 0) p
    have e1 : L p - 1 = (L p - (sq 0).1 p) + ((sq 0).1 p - 1) := by ring
    rw [e1]
    exact (valuationBound_39 _ _).trans (max_le (key 0 _ hp1 hp0) (sq 0).2.2.2.1)

end padicAlgCl_7

theorem padicAlgCl_7 : PrimePadicAlgClCondition := by
  intro p _
  exact padicAlgCl_7.normLePadicAlgCl_2 p

end Arithmetic.FourTermSeventhPowers
end
end
