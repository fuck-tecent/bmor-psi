import Mathlib.Order.OrderIsoNat
import Conjectures.QuantumProblems.SicAllDimensions.P001
import Conjectures.QuantumProblems.SicAllDimensions.P008
import Conjectures.QuantumProblems.SicAllDimensions.P011

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
namespace SIC
namespace BinaryQF
def IsHJReduced (Q : BinaryQF) : Prop := 0 < Q.a ∧ 0 < Q.c ∧ Q.a + Q.b + Q.c < 0
theorem IsHJReduced.a_pos {Q : BinaryQF} (h : Q.IsHJReduced) : 0 < Q.a := h.1
theorem IsHJReduced.c_pos {Q : BinaryQF} (h : Q.IsHJReduced) : 0 < Q.c := h.2.1
theorem IsHJReduced.add_neg {Q : BinaryQF} (h : Q.IsHJReduced) : Q.a + Q.b + Q.c < 0 := h.2.2
private lemma disc_cast_sub_two_mul_add_sq (Q : BinaryQF) :
    (Q.disc : ℝ) - (2 * (Q.a : ℝ) + Q.b) ^ 2 =
      -4 * (Q.a : ℝ) * (Q.a + Q.b + Q.c) := by
  rw [disc_cast_eq_coefficients]
  ring
theorem IsHJReduced.b_neg {Q : BinaryQF} (h : Q.IsHJReduced) : Q.b < 0 := by
  nlinarith [h.a_pos, h.c_pos, h.add_neg]
theorem IsHJReduced.two_mul_add_lt_disc {Q : BinaryQF} (h : Q.IsHJReduced) :
    2 * (Q.a + Q.c) < Q.disc := by
  have hadd := h.add_neg
  have hb : Q.b ≤ -(Q.a + Q.c) - 1 := by omega
  rw [disc_eq_coefficients]
  nlinarith [sq_nonneg (Q.a - Q.c), h.a_pos, h.c_pos]
theorem IsHJReduced.disc_pos {Q : BinaryQF} (h : Q.IsHJReduced) : 0 < Q.disc := by
  nlinarith [h.two_mul_add_lt_disc, h.a_pos, h.c_pos]
private lemma rootMinus_pos_iff {Q : BinaryQF} (ha : 0 < Q.a) :
    0 < Q.rootMinus ↔ Real.sqrt (Q.disc : ℝ) < -(Q.b : ℝ) := by
  have hden : 0 < 2 * (Q.a : ℝ) := by positivity
  rw [rootMinus, div_pos_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith
private lemma rootMinus_lt_one_and_one_lt_rootPlus_iff {Q : BinaryQF} (ha : 0 < Q.a) :
    (Q.rootMinus < 1 ∧ 1 < Q.rootPlus) ↔ |2 * (Q.a : ℝ) + Q.b| < Real.sqrt (Q.disc : ℝ) := by
  have hden : 0 < 2 * (Q.a : ℝ) := by positivity
  rw [rootMinus, rootPlus, div_lt_one hden, one_lt_div hden, abs_lt]
  constructor
  · intro h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem isHJReduced_iff_roots {Q : BinaryQF} (ha : 0 < Q.a) :
    Q.IsHJReduced ↔ 0 < Q.rootMinus ∧ Q.rootMinus < 1 ∧ 1 < Q.rootPlus := by
  have haR : 0 < (Q.a : ℝ) := by exact_mod_cast ha
  have hs : 0 ≤ Real.sqrt (Q.disc : ℝ) := Real.sqrt_nonneg _
  have hid := disc_cast_sub_two_mul_add_sq Q
  have hdisc_coeff := disc_cast_eq_coefficients Q
  rw [and_congr (rootMinus_pos_iff ha) (rootMinus_lt_one_and_one_lt_rootPlus_iff ha)]
  constructor
  · intro h
    have hs2 : Real.sqrt (Q.disc : ℝ) ^ 2 = (Q.disc : ℝ) :=
      Real.sq_sqrt (by exact_mod_cast h.disc_pos.le)
    have hbR : (Q.b : ℝ) < 0 := by exact_mod_cast h.b_neg
    have hcR : 0 < (Q.c : ℝ) := by exact_mod_cast h.c_pos
    have haddR : (Q.a + Q.b + Q.c : ℝ) < 0 := by exact_mod_cast h.add_neg
    refine ⟨by nlinarith, abs_lt_of_sq_lt_sq (by rw [hs2]; nlinarith) hs⟩
  · rintro ⟨hslt, habs⟩
    have hdisc : 0 ≤ (Q.disc : ℝ) := by
      rcases le_or_gt 0 (Q.disc : ℝ) with h | h
      · exact h
      · rw [Real.sqrt_eq_zero_of_nonpos h.le] at habs
        exact absurd (abs_nonneg _) (not_le.mpr habs)
    have hs2 : Real.sqrt (Q.disc : ℝ) ^ 2 = (Q.disc : ℝ) :=
      Real.sq_sqrt hdisc
    have hsq : (2 * (Q.a : ℝ) + Q.b) ^ 2 < (Q.disc : ℝ) := by
      rw [← hs2]; exact sq_lt_sq' (neg_lt_of_abs_lt habs) (lt_of_abs_lt habs)
    have hcR : 0 < (Q.c : ℝ) := by nlinarith
    have haddR : (Q.a + Q.b + Q.c : ℝ) < 0 := by nlinarith
    exact ⟨ha, by exact_mod_cast hcR, by exact_mod_cast haddR⟩
theorem IsHJReduced.rootMinus_pos {Q : BinaryQF} (h : Q.IsHJReduced) : 0 < Q.rootMinus :=
  ((isHJReduced_iff_roots h.a_pos).mp h).1
theorem IsHJReduced.rootMinus_lt_one {Q : BinaryQF} (h : Q.IsHJReduced) : Q.rootMinus < 1 :=
  ((isHJReduced_iff_roots h.a_pos).mp h).2.1
theorem IsHJReduced.one_lt_rootPlus {Q : BinaryQF} (h : Q.IsHJReduced) : 1 < Q.rootPlus :=
  ((isHJReduced_iff_roots h.a_pos).mp h).2.2
theorem IsHJReduced.irrational_rootPlus {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) : Irrational Q.rootPlus :=
  hirr.rootPlus_irrational h.disc_pos.le
noncomputable def hjRotateForm (Q : BinaryQF) : BinaryQF where
  a := Q.eval (hjLetter Q.rootPlus) 1
  b := -(2 * Q.a * hjLetter Q.rootPlus + Q.b)
  c := Q.a
@[simp] theorem disc_hjRotateForm (Q : BinaryQF) : Q.hjRotateForm.disc = Q.disc := by
  simp [disc, discrim, hjRotateForm, eval]
  ring
theorem isIrreducible_hjRotateForm {Q : BinaryQF} (hirr : Q.IsIrreducible) :
    Q.hjRotateForm.IsIrreducible := by
  simpa [IsIrreducible] using hirr
theorem a_hjRotateForm_pos {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) : 0 < Q.hjRotateForm.a := by
  have haR : 0 < (Q.a : ℝ) := by exact_mod_cast h.a_pos
  have hletterPlus : 0 < (hjLetter Q.rootPlus : ℝ) - Q.rootPlus :=
    hjLetter_sub_pos (h.irrational_rootPlus hirr)
  have hletterR : (2 : ℝ) ≤ hjLetter Q.rootPlus := by
    exact_mod_cast two_le_hjLetter h.one_lt_rootPlus
  have hletterMinus : 1 < (hjLetter Q.rootPlus : ℝ) - Q.rootMinus := by
    linarith [h.rootMinus_lt_one]
  have hfactor := eval_one_factorization Q (hjLetter Q.rootPlus) h.a_pos.ne' h.disc_pos.le
  have heval : 0 < (Q.eval (hjLetter Q.rootPlus) 1 : ℝ) := by
    rw [hfactor]
    positivity
  exact_mod_cast heval
private lemma hjRotateForm_root_aux {Q : BinaryQF} (h : Q.IsHJReduced) (hirr : Q.IsIrreducible)
    {ρ : ℝ} (hρ : (Q.a : ℝ) * ρ ^ 2 + (Q.b : ℝ) * ρ + (Q.c : ℝ) = 0)
    (hne : (hjLetter Q.rootPlus : ℝ) - ρ ≠ 0) :
    (2 * (Q.a : ℝ) * (hjLetter Q.rootPlus : ℝ) + (Q.b : ℝ) + (2 * (Q.a : ℝ) * ρ + (Q.b : ℝ))) /
        (2 * (Q.eval (hjLetter Q.rootPlus) 1 : ℝ)) =
      ((hjLetter Q.rootPlus : ℝ) - ρ)⁻¹ := by
  have heval : (Q.eval (hjLetter Q.rootPlus) 1 : ℝ) ≠ 0 := by
    exact_mod_cast (a_hjRotateForm_pos h hirr).ne'
  have hkey :
      ((hjLetter Q.rootPlus : ℝ) - ρ) *
          (2 * (Q.a : ℝ) * (hjLetter Q.rootPlus : ℝ) + (Q.b : ℝ) +
            (2 * (Q.a : ℝ) * ρ + (Q.b : ℝ))) =
        2 * (Q.eval (hjLetter Q.rootPlus) 1 : ℝ) := by
    simp only [eval, Int.cast_add, Int.cast_mul, Int.cast_pow, one_pow, mul_one]
    linear_combination (-2 : ℝ) * hρ
  field_simp
  linear_combination hkey
theorem rootPlus_hjRotateForm {Q : BinaryQF} (h : Q.IsHJReduced) (hirr : Q.IsIrreducible) :
    Q.hjRotateForm.rootPlus = hjRotate Q.rootPlus := by
  have hsqrt := two_mul_a_mul_rootPlus Q h.a_pos.ne'
  have hnum : Q.hjRotateForm.rootPlus =
      (2 * (Q.a : ℝ) * (hjLetter Q.rootPlus : ℝ) + (Q.b : ℝ) +
          (2 * (Q.a : ℝ) * Q.rootPlus + (Q.b : ℝ))) /
        (2 * (Q.eval (hjLetter Q.rootPlus) 1 : ℝ)) := by
    rw [rootPlus, disc_hjRotateForm]
    simp only [hjRotateForm]
    push_cast
    rw [hsqrt]
    ring
  rw [hnum, hjRotate]
  exact hjRotateForm_root_aux h hirr
    (rootPlus_satisfies_quadratic_of_disc_nonneg Q h.a_pos.ne' h.disc_pos.le)
    (hjLetter_sub_pos (h.irrational_rootPlus hirr)).ne'
theorem rootMinus_hjRotateForm {Q : BinaryQF} (h : Q.IsHJReduced) (hirr : Q.IsIrreducible) :
    Q.hjRotateForm.rootMinus = ((hjLetter Q.rootPlus : ℝ) - Q.rootMinus)⁻¹ := by
  have hletterR : (2 : ℝ) ≤ (hjLetter Q.rootPlus : ℝ) := by
    exact_mod_cast two_le_hjLetter h.one_lt_rootPlus
  have hgap : 0 < (hjLetter Q.rootPlus : ℝ) - Q.rootMinus := by
    linarith [h.rootMinus_lt_one]
  have hsqrt := two_mul_a_mul_rootMinus Q h.a_pos.ne'
  have hnum : Q.hjRotateForm.rootMinus =
      (2 * (Q.a : ℝ) * (hjLetter Q.rootPlus : ℝ) + (Q.b : ℝ) +
          (2 * (Q.a : ℝ) * Q.rootMinus + (Q.b : ℝ))) /
        (2 * (Q.eval (hjLetter Q.rootPlus) 1 : ℝ)) := by
    rw [rootMinus, disc_hjRotateForm]
    simp only [hjRotateForm]
    push_cast
    rw [hsqrt]
    ring
  rw [hnum]
  exact hjRotateForm_root_aux h hirr
    (rootMinus_satisfies_quadratic_of_disc_nonneg Q h.a_pos.ne' h.disc_pos.le)
    hgap.ne'
theorem isHJReduced_hjRotateForm {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) : Q.hjRotateForm.IsHJReduced := by
  apply (isHJReduced_iff_roots (a_hjRotateForm_pos h hirr)).2
  have hletterR : (2 : ℝ) ≤ hjLetter Q.rootPlus := by
    exact_mod_cast two_le_hjLetter h.one_lt_rootPlus
  have hminusGap : 1 < (hjLetter Q.rootPlus : ℝ) - Q.rootMinus := by
    linarith [h.rootMinus_lt_one]
  have hminusGapPos : 0 < (hjLetter Q.rootPlus : ℝ) - Q.rootMinus :=
    lt_trans zero_lt_one hminusGap
  constructor
  · rw [rootMinus_hjRotateForm h hirr]
    exact inv_pos.mpr hminusGapPos
  constructor
  · rw [rootMinus_hjRotateForm h hirr, inv_lt_one₀ hminusGapPos]
    exact hminusGap
  · rw [rootPlus_hjRotateForm h hirr]
    exact one_lt_hjRotate (h.irrational_rootPlus hirr)
@[simp] theorem disc_hjRotateForm_iterate (Q : BinaryQF) (n : ℕ) :
    (hjRotateForm^[n] Q).disc = Q.disc := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, ih, disc_hjRotateForm]
theorem isHJReduced_hjRotateForm_iterate {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) (n : ℕ) :
    (hjRotateForm^[n] Q).IsHJReduced ∧ (hjRotateForm^[n] Q).IsIrreducible := by
  induction n generalizing Q with
  | zero => exact ⟨h, hirr⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (isHJReduced_hjRotateForm h hirr) (isIrreducible_hjRotateForm hirr)
theorem rootPlus_hjRotateForm_iterate {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) (n : ℕ) :
    (hjRotateForm^[n] Q).rootPlus = hjPeriod Q.rootPlus n := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply,
        ih (isHJReduced_hjRotateForm h hirr) (isIrreducible_hjRotateForm hirr),
        hjPeriod_succ_left, rootPlus_hjRotateForm h hirr]
private lemma mem_reduced_box {Q : BinaryQF} (h : Q.IsHJReduced) :
    Q.a ∈ Set.Icc 1 Q.disc ∧ Q.b ∈ Set.Icc (-(1 + 2 * Q.disc)) (1 + 2 * Q.disc) ∧
      Q.c ∈ Set.Icc 1 Q.disc := by
  have haPos := h.a_pos
  have hcPos := h.c_pos
  have hbox := h.two_mul_add_lt_disc
  have haΔ : Q.a ≤ Q.disc := by omega
  have hcΔ : Q.c ≤ Q.disc := by omega
  have hac : Q.a * Q.c ≤ Q.disc * Q.disc := mul_le_mul haΔ hcΔ (by omega) (by omega)
  have hb2 : Q.b ^ 2 = Q.disc + 4 * Q.a * Q.c := by rw [disc_eq_coefficients]; ring
  have hsq : Q.b ^ 2 < (1 + 2 * Q.disc) ^ 2 := by nlinarith
  exact ⟨⟨by omega, haΔ⟩, ⟨by nlinarith, by nlinarith⟩, by omega, hcΔ⟩
theorem finite_setOf_isHJReduced (Δ : ℤ) :
    {Q : BinaryQF | Q.disc = Δ ∧ Q.IsHJReduced}.Finite := by
  refine Set.Finite.of_finite_image (f := fun Q ↦ (Q.a, Q.b, Q.c)) ?_ ?_
  · refine ((Set.finite_Icc 1 Δ).prod
      ((Set.finite_Icc (-(1 + 2 * Δ)) (1 + 2 * Δ)).prod (Set.finite_Icc 1 Δ))).subset ?_
    rintro _ ⟨Q, ⟨hdisc, hred⟩, rfl⟩
    obtain ⟨ha, hb, hc⟩ := mem_reduced_box hred
    rw [hdisc] at ha hb hc
    exact ⟨ha, hb, hc⟩
  · intro Q₁ _ Q₂ _ heq
    simp only [Prod.mk.injEq] at heq
    exact BinaryQF.ext heq.1 heq.2.1 heq.2.2
private lemma ceil_intCast_sub_eq (k : ℤ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ⌈(k : ℝ) - x⌉ = k := by
  rw [Int.ceil_eq_iff]
  constructor <;> linarith
theorem hjRotateForm_injOn :
    Set.InjOn hjRotateForm {Q : BinaryQF | Q.IsHJReduced ∧ Q.IsIrreducible} := by
  rintro Q₁ ⟨h₁, hirr₁⟩ Q₂ ⟨h₂, hirr₂⟩ heq
  have ha : Q₁.a = Q₂.a := by
    have hout := congrArg BinaryQF.c heq
    simpa [hjRotateForm] using hout
  have hroot := congrArg rootMinus heq
  rw [rootMinus_hjRotateForm h₁ hirr₁, rootMinus_hjRotateForm h₂ hirr₂] at hroot
  have hbase :
      (hjLetter Q₁.rootPlus : ℝ) - Q₁.rootMinus =
        (hjLetter Q₂.rootPlus : ℝ) - Q₂.rootMinus :=
    inv_injective hroot
  have hletter : hjLetter Q₁.rootPlus = hjLetter Q₂.rootPlus := by
    have hceil := congrArg Int.ceil hbase
    rw [ceil_intCast_sub_eq _ h₁.rootMinus_pos.le h₁.rootMinus_lt_one,
      ceil_intCast_sub_eq _ h₂.rootMinus_pos.le h₂.rootMinus_lt_one] at hceil
    exact hceil
  have hb : Q₁.b = Q₂.b := by
    have hout := congrArg BinaryQF.b heq
    simp only [hjRotateForm] at hout
    rw [ha, hletter] at hout
    omega
  have hc : Q₁.c = Q₂.c := by
    have hout := congrArg BinaryQF.a heq
    change Q₁.eval (hjLetter Q₁.rootPlus) 1 =
      Q₂.eval (hjLetter Q₂.rootPlus) 1 at hout
    simp only [eval, one_pow, mul_one] at hout
    rw [ha, hb, hletter] at hout
    omega
  exact BinaryQF.ext ha hb hc
private lemma hjRotateForm_iterate_injOn (m : ℕ) :
    Set.InjOn (hjRotateForm^[m]) {Q : BinaryQF | Q.IsHJReduced ∧ Q.IsIrreducible} := by
  exact hjRotateForm_injOn.iterate (fun _ h ↦
    ⟨isHJReduced_hjRotateForm h.1 h.2, isIrreducible_hjRotateForm h.2⟩) m
theorem exists_hjRotateForm_iterate_eq_self {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) : ∃ ℓ, 0 < ℓ ∧ hjRotateForm^[ℓ] Q = Q := by
  let t : Set BinaryQF := {Q' | Q'.disc = Q.disc ∧ Q'.IsHJReduced}
  have hmaps : Set.MapsTo (fun n ↦ hjRotateForm^[n] Q) (Set.univ : Set ℕ) t := by
    intro n _
    exact ⟨disc_hjRotateForm_iterate Q n, (isHJReduced_hjRotateForm_iterate h hirr n).1⟩
  obtain ⟨j, -, k, -, hjk, heq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ hmaps
      (finite_setOf_isHJReduced Q.disc)
  have close {j k : ℕ} (hlt : j < k)
      (heq : hjRotateForm^[j] Q = hjRotateForm^[k] Q) :
      ∃ ℓ, 0 < ℓ ∧ hjRotateForm^[ℓ] Q = Q := by
    refine ⟨k - j, Nat.sub_pos_of_lt hlt, ?_⟩
    apply hjRotateForm_iterate_injOn j
    · exact isHJReduced_hjRotateForm_iterate h hirr (k - j)
    · exact ⟨h, hirr⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact heq.symm
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact close hjk heq
  · exact close hkj heq.symm
theorem exists_hjPeriod_rootPlus_eq {Q : BinaryQF} (h : Q.IsHJReduced) (hirr : Q.IsIrreducible) :
    ∃ ℓ, 0 < ℓ ∧ hjPeriod Q.rootPlus ℓ = Q.rootPlus := by
  obtain ⟨ℓ, hℓ, hclose⟩ := exists_hjRotateForm_iterate_eq_self h hirr
  refine ⟨ℓ, hℓ, ?_⟩
  rw [← rootPlus_hjRotateForm_iterate h hirr, hclose]
theorem rootMinus_hjRotateForm_iterate_mem_Ioo {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) (n : ℕ) :
    0 < (hjRotateForm^[n] Q).rootMinus ∧ (hjRotateForm^[n] Q).rootMinus < 1 := by
  have hn := (isHJReduced_hjRotateForm_iterate h hirr n).1
  exact ⟨hn.rootMinus_pos, hn.rootMinus_lt_one⟩
theorem isHJCompanion_rootMinus_hjRotateForm_iterate {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) :
    IsHJCompanion Q.rootPlus (fun n ↦ (hjRotateForm^[n] Q).rootMinus) := by
  intro n
  let Qn := hjRotateForm^[n] Q
  have hn := isHJReduced_hjRotateForm_iterate h hirr n
  have hsucc : hjRotateForm^[n + 1] Q = Qn.hjRotateForm := by
    simpa [Qn] using Function.iterate_succ_apply' hjRotateForm n Q
  constructor
  · exact (rootMinus_hjRotateForm_iterate_mem_Ioo h hirr (n + 1)).1.ne'
  · change (hjRotateForm^[n] Q).rootMinus =
      (hjLetter (hjPeriod Q.rootPlus n) : ℝ) - 1 / (hjRotateForm^[n + 1] Q).rootMinus
    rw [hsucc, rootMinus_hjRotateForm hn.1 hn.2,
      ← rootPlus_hjRotateForm_iterate h hirr n]
    simp only [one_div, inv_inv]
    ring
theorem hjRotateForm_iterate_eq_self_of_hjPeriod_eq {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) {ℓ : ℕ} (hℓ : hjPeriod Q.rootPlus ℓ = Q.rootPlus) :
    hjRotateForm^[ℓ] Q = Q := by
  apply eq_of_rootPlus_eq_of_disc_eq hirr h.disc_pos.le h.a_pos
    (isHJReduced_hjRotateForm_iterate h hirr ℓ).1.a_pos
    (disc_hjRotateForm_iterate Q ℓ)
  rw [rootPlus_hjRotateForm_iterate h hirr ℓ, hℓ]
theorem rootMinus_hjRotateForm_iterate_of_hjPeriod_eq {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) {ℓ : ℕ} (hℓ : hjPeriod Q.rootPlus ℓ = Q.rootPlus) :
    (hjRotateForm^[ℓ] Q).rootMinus = Q.rootMinus := by
  rw [hjRotateForm_iterate_eq_self_of_hjPeriod_eq h hirr hℓ]
end BinaryQF
end SIC
end

section
noncomputable section
open NumberField
namespace SIC
namespace BinaryQF
def ofTraceNorm (t n : ℚ) : BinaryQF where
  a := t.den * n.den
  b := -(t.num * n.den)
  c := n.num * t.den
theorem a_ofTraceNorm_pos (t n : ℚ) : 0 < (ofTraceNorm t n).a := by
  change (0 : ℤ) < (t.den : ℤ) * (n.den : ℤ)
  positivity
theorem b_ofTraceNorm_cast (t n : ℚ) :
    (((ofTraceNorm t n).b : ℤ) : ℚ) = -(((ofTraceNorm t n).a : ℤ) : ℚ) * t := by
  change ((-(t.num * (n.den : ℤ)) : ℤ) : ℚ) =
    -(((t.den * n.den : ℕ) : ℤ) : ℚ) * t
  push_cast
  rw [← Rat.mul_den_eq_num t]
  ring
theorem c_ofTraceNorm_cast (t n : ℚ) :
    (((ofTraceNorm t n).c : ℤ) : ℚ) = (((ofTraceNorm t n).a : ℤ) : ℚ) * n := by
  change (((n.num * (t.den : ℤ) : ℤ)) : ℚ) =
    ((((t.den * n.den : ℕ) : ℤ)) : ℚ) * n
  push_cast
  rw [← Rat.mul_den_eq_num n]
  ring
theorem disc_ofTraceNorm_cast (t n : ℚ) :
    (((ofTraceNorm t n).disc : ℤ) : ℚ) = (((ofTraceNorm t n).a : ℤ) : ℚ) ^ 2 * (t ^ 2 - 4 * n) := by
  rw [disc_eq_coefficients]
  push_cast
  rw [b_ofTraceNorm_cast, c_ofTraceNorm_cast]
  ring
theorem add_eq_and_mul_eq_of_sq_eq {x y t n : ℝ} (hxy : x ≠ y) (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) : x + y = t ∧ x * y = n := by
  have hprod : (x - y) * (x + y - t) = 0 := by
    nlinarith [hx, hy]
  have hsum : x + y = t := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · linarith
  have hy' : y = t - x := by linarith
  refine ⟨hsum, ?_⟩
  rw [hy']
  nlinarith [hx]
theorem sqrt_disc_ofTraceNorm {t n : ℚ} {x y : ℝ} (hxy : y < x) (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) :
    Real.sqrt (((ofTraceNorm t n).disc : ℤ) : ℝ) = (((ofTraceNorm t n).a : ℤ) : ℝ) * (x - y) := by
  have hv := add_eq_and_mul_eq_of_sq_eq (ne_of_gt hxy) hx hy
  have hdisc : (((ofTraceNorm t n).disc : ℤ) : ℝ) =
      (((ofTraceNorm t n).a : ℤ) : ℝ) ^ 2 * ((t : ℝ) ^ 2 - 4 * (n : ℝ)) := by
    exact_mod_cast disc_ofTraceNorm_cast t n
  have hsquare : (((ofTraceNorm t n).a : ℤ) : ℝ) ^ 2 *
      ((t : ℝ) ^ 2 - 4 * (n : ℝ)) =
        ((((ofTraceNorm t n).a : ℤ) : ℝ) * (x - y)) ^ 2 := by
    rw [← hv.1, ← hv.2]
    ring
  rw [hdisc, hsquare, Real.sqrt_sq]
  exact mul_nonneg (by exact_mod_cast (a_ofTraceNorm_pos t n).le) (sub_nonneg.mpr hxy.le)
theorem rootPlus_ofTraceNorm {t n : ℚ} {x y : ℝ} (hxy : y < x) (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) : (ofTraceNorm t n).rootPlus = x := by
  have hv := add_eq_and_mul_eq_of_sq_eq (ne_of_gt hxy) hx hy
  have hb : (((ofTraceNorm t n).b : ℤ) : ℝ) =
      -(((ofTraceNorm t n).a : ℤ) : ℝ) * (t : ℝ) := by
    exact_mod_cast b_ofTraceNorm_cast t n
  have ha : (((ofTraceNorm t n).a : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (a_ofTraceNorm_pos t n).ne'
  unfold rootPlus
  rw [sqrt_disc_ofTraceNorm hxy hx hy, hb, ← hv.1]
  field_simp
  ring
theorem rootMinus_ofTraceNorm {t n : ℚ} {x y : ℝ} (hxy : y < x) (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) : (ofTraceNorm t n).rootMinus = y := by
  have hv := add_eq_and_mul_eq_of_sq_eq (ne_of_gt hxy) hx hy
  have hb : (((ofTraceNorm t n).b : ℤ) : ℝ) =
      -(((ofTraceNorm t n).a : ℤ) : ℝ) * (t : ℝ) := by
    exact_mod_cast b_ofTraceNorm_cast t n
  have ha : (((ofTraceNorm t n).a : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (a_ofTraceNorm_pos t n).ne'
  unfold rootMinus
  rw [sqrt_disc_ofTraceNorm hxy hx hy, hb, ← hv.1]
  field_simp
  ring
private lemma mem_range_ratCast_of_two_mul_mul_add_eq {a b k : ℤ} {x : ℝ}
    (ha : a ≠ 0) (h : 2 * (a : ℝ) * x + (b : ℝ) = (k : ℝ)) :
    x ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine ⟨(((k - b : ℤ) : ℚ) / ((2 * a : ℤ) : ℚ)), ?_⟩
  push_cast
  field_simp
  nlinarith [h]
theorem isIrreducible_ofTraceNorm {t n : ℚ} {x : ℝ} (hirr : Irrational x)
    (hx : x ^ 2 = t * x - n) : (ofTraceNorm t n).IsIrreducible := by
  intro hsquare
  apply hirr
  have hb : (((ofTraceNorm t n).b : ℤ) : ℝ) =
      -(((ofTraceNorm t n).a : ℤ) : ℝ) * (t : ℝ) := by
    exact_mod_cast b_ofTraceNorm_cast t n
  have hdisc : (((ofTraceNorm t n).disc : ℤ) : ℝ) =
      (((ofTraceNorm t n).a : ℤ) : ℝ) ^ 2 * ((t : ℝ) ^ 2 - 4 * (n : ℝ)) := by
    exact_mod_cast disc_ofTraceNorm_cast t n
  have hcomplete :
      (2 * (((ofTraceNorm t n).a : ℤ) : ℝ) * x +
        (((ofTraceNorm t n).b : ℤ) : ℝ)) ^ 2 =
          (((ofTraceNorm t n).disc : ℤ) : ℝ) := by
    rw [hdisc, hb]
    nlinarith [hx]
  rcases hsquare with ⟨k, hk⟩
  have hk' : (((ofTraceNorm t n).disc : ℤ) : ℝ) = (k : ℝ) ^ 2 := by
    rw [hk]
    push_cast
    ring
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hcomplete.trans hk')) with hlin | hlin
  · exact mem_range_ratCast_of_two_mul_mul_add_eq
      (a_ofTraceNorm_pos t n).ne' hlin
  · apply mem_range_ratCast_of_two_mul_mul_add_eq
      (a_ofTraceNorm_pos t n).ne' (k := -k)
    simpa only [Int.cast_neg] using hlin
theorem isHJReduced_ofTraceNorm {t n : ℚ} {x y : ℝ} (hx1 : 1 < x) (hy : y ∈ Set.Ioo 0 1)
    (hx : x ^ 2 = t * x - n) (hy' : y ^ 2 = t * y - n) : (ofTraceNorm t n).IsHJReduced := by
  have hxy : y < x := lt_trans hy.2 hx1
  apply (isHJReduced_iff_roots (a_ofTraceNorm_pos t n)).2
  rw [rootMinus_ofTraceNorm hxy hx hy', rootPlus_ofTraceNorm hxy hx hy']
  exact ⟨hy.1, hy.2, hx1⟩
end BinaryQF
variable {K : Type*} [Field K] [NumberField K]
def elementForm (β : K) : BinaryQF :=
  BinaryQF.ofTraceNorm (Algebra.trace ℚ K β) (Algebra.norm ℚ β)
namespace RealQuadraticFieldData
variable [NumberField.IsTotallyReal K] (F : RealQuadraticFieldData K)
theorem rootPlus_elementForm {w₂ : InfinitePlace K} {β : K}
    (h : realEmbeddingAt K w₂ β < realEmbeddingAt K F.place β) :
    (elementForm β).rootPlus = realEmbeddingAt K F.place β := by
  apply BinaryQF.rootPlus_ofTraceNorm h
  · exact map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K F.place) β
  · exact map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K w₂) β
theorem isIrreducible_elementForm {w₂ : InfinitePlace K} {β : K}
    (h : realEmbeddingAt K w₂ β ≠ realEmbeddingAt K F.place β) :
    (elementForm β).IsIrreducible := by
  apply BinaryQF.isIrreducible_ofTraceNorm (irrational_realEmbeddingAt_of_ne h.symm)
  exact map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K F.place) β
theorem isHJReduced_elementForm {w₂ : InfinitePlace K} {β : K}
    (h1 : 1 < realEmbeddingAt K F.place β) (h2 : realEmbeddingAt K w₂ β ∈ Set.Ioo 0 1) :
    (elementForm β).IsHJReduced := by
  apply BinaryQF.isHJReduced_ofTraceNorm h1 h2
  · exact map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K F.place) β
  · exact map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K w₂) β
theorem mem_periodicPts_hjRotate {w₂ : InfinitePlace K} {β : K}
    (h1 : 1 < realEmbeddingAt K F.place β) (h2 : realEmbeddingAt K w₂ β ∈ Set.Ioo 0 1) :
    realEmbeddingAt K F.place β ∈ Function.periodicPts hjRotate := by
  have hlt : realEmbeddingAt K w₂ β < realEmbeddingAt K F.place β := lt_trans h2.2 h1
  have hred := F.isHJReduced_elementForm h1 h2
  have hirr := F.isIrreducible_elementForm (ne_of_lt hlt)
  obtain ⟨ℓ, hℓ, hperiod⟩ := BinaryQF.exists_hjPeriod_rootPlus_eq hred hirr
  apply Function.mem_periodicPts.mpr
  refine ⟨ℓ, hℓ, ?_⟩
  change hjPeriod (realEmbeddingAt K F.place β) ℓ = realEmbeddingAt K F.place β
  rw [← F.rootPlus_elementForm hlt]
  exact hperiod
end RealQuadraticFieldData
end SIC
end
end

section
open MatrixGroups
namespace SIC.BinaryQF
theorem IsHJReduced.rootPlus_mem_periodicPts {Q : BinaryQF} (h : Q.IsHJReduced)
    (hirr : Q.IsIrreducible) : Q.rootPlus ∈ Function.periodicPts hjRotate := by
  obtain ⟨ℓ, hℓpos, hℓ⟩ := exists_hjPeriod_rootPlus_eq h hirr
  exact Function.mk_mem_periodicPts hℓpos hℓ
theorem exists_zpow_eq_of_flt_rootPlus_rootMinus_eq {Q : BinaryQF}
    (hirr : Q.IsIrreducible) (h : Q.IsHJReduced) {M : SL(2, ℤ)}
    (hM : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q.rootPlus = Q.rootPlus)
    (hM' : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q.rootMinus = Q.rootMinus)
    (hj : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q.rootPlus)
    (hj' : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) Q.rootMinus) :
    ∃ m : ℤ, M = hjCycleMatrix Q.rootPlus (Function.minimalPeriod hjRotate Q.rootPlus) ^ m := by
  apply exists_zpow_eq_of_flt_eq_self_of_isHJCompanion (h.irrational_rootPlus hirr)
    h.one_lt_rootPlus (isHJCompanion_rootMinus_hjRotateForm_iterate h hirr)
    (rootMinus_hjRotateForm_iterate_mem_Ioo h hirr) (h.rootPlus_mem_periodicPts hirr)
  · rw [rootMinus_hjRotateForm_iterate_of_hjPeriod_eq h hirr
      (hjPeriod_minimalPeriod Q.rootPlus)]
    rfl
  · exact hM
  · exact hM'
  · exact hj
  · exact hj'
theorem exists_zpow_eq_of_flt_eq_self_of_sq_eq {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hirr : Irrational x) (hx1 : 1 < x) (hy01 : y ∈ Set.Ioo 0 1)
    {M : SL(2, ℤ)} (hM : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) x = x)
    (hM' : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) y = y)
    (hj : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) x)
    (hj' : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) y) :
    ∃ m : ℤ, M = hjCycleMatrix x (Function.minimalPeriod hjRotate x) ^ m := by
  have hxy : y < x := hy01.2.trans hx1
  have hplus := rootPlus_ofTraceNorm hxy hx hy
  have hminus := rootMinus_ofTraceNorm hxy hx hy
  have h := exists_zpow_eq_of_flt_rootPlus_rootMinus_eq
    (isIrreducible_ofTraceNorm hirr hx) (isHJReduced_ofTraceNorm hx1 hy01 hx hy)
    (M := M) (by rw [hplus]; exact hM) (by rw [hminus]; exact hM')
    (by rw [hplus]; exact hj) (by rw [hminus]; exact hj')
  rwa [hplus] at h
end SIC.BinaryQF
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
theorem hjPeriod_sub_hjCompanion {x y : ℝ} (hx : Irrational x) (hy : Irrational y) (n : ℕ) :
    hjPeriod x n - hjCompanion x y n =
      (x - y) /
        (fltDenominator (((hjCycleMatrix x n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x *
          fltDenominator (((hjCycleMatrix x n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
            y) := by
  let A := (hjCycleMatrix x n)⁻¹
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := (A : SL(2, ℤ))
  have hdet : M.det = 1 := Matrix.SpecialLinearGroup.det_coe A
  have hxden := fltDenominator_ne_zero_of_irrational hx A
  have hyden := fltDenominator_ne_zero_of_irrational hy A
  rw [← (isHJCompanion_hjPeriod hx).flt_hjCycleMatrix_inv n,
    hjPeriod_zero, hjCompanion_eq_flt_inv hy]
  rw [flt_sub_flt M x y hxden hyden, hdet]
  norm_num
  rfl
theorem fltDenominator_mul_fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) {x y t n : ℝ}
    (hsum : x + y = t) (hprod : x * y = n) :
    fltDenominator M x * fltDenominator M y =
      (M 1 0 : ℝ) ^ 2 * n + (M 1 0 : ℝ) * (M 1 1 : ℝ) * t + (M 1 1 : ℝ) ^ 2 := by
  unfold fltDenominator
  rw [← hsum, ← hprod]
  ring
theorem a_mul_fltDenominator_mul_fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ))
    {t n : ℚ} {x y : ℝ} (hsum : x + y = t) (hprod : x * y = n) :
    ((BinaryQF.ofTraceNorm t n).a : ℝ) * (fltDenominator M x * fltDenominator M y) =
      ((BinaryQF.ofTraceNorm t n).eval (M 1 1) (-(M 1 0)) : ℝ) := by
  let Q := BinaryQF.ofTraceNorm t n
  have hb : ((Q.b : ℤ) : ℝ) = -((Q.a : ℤ) : ℝ) * (t : ℝ) := by
    exact_mod_cast BinaryQF.b_ofTraceNorm_cast t n
  have hc : ((Q.c : ℤ) : ℝ) = ((Q.a : ℤ) : ℝ) * (n : ℝ) := by
    exact_mod_cast BinaryQF.c_ofTraceNorm_cast t n
  rw [fltDenominator_mul_fltDenominator M hsum hprod]
  change (Q.a : ℝ) * ((M 1 0 : ℝ) ^ 2 * (n : ℝ) +
      (M 1 0 : ℝ) * (M 1 1 : ℝ) * (t : ℝ) + (M 1 1 : ℝ) ^ 2) = _
  rw [BinaryQF.eval]
  push_cast
  rw [hb, hc]
  ring
theorem exists_abs_hjPeriod_sub_hjCompanion_mul_eq {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (hirr : Irrational x) (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ |hjPeriod x k - hjCompanion x y k| * m =
      ((BinaryQF.ofTraceNorm t n).a : ℝ) * |x - y| := by
  let A := (hjCycleMatrix x k)⁻¹
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := (A : SL(2, ℤ))
  let Q := BinaryQF.ofTraceNorm t n
  let q := Q.eval (M 1 1) (-(M 1 0))
  obtain ⟨hsum, hprod⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
  have hyirr : Irrational y := by
    rw [show y = (t : ℝ) - x by linarith, irrational_ratCast_sub_iff]
    exact hirr
  have hdet : M.det = 1 := Matrix.SpecialLinearGroup.det_coe A
  have hD : fltDenominator M x * fltDenominator M y ≠ 0 :=
    mul_ne_zero (fltDenominator_ne_zero_of_irrational hirr A)
      (fltDenominator_ne_zero_of_irrational hyirr A)
  have haq : (Q.a : ℝ) * (fltDenominator M x * fltDenominator M y) = (q : ℝ) :=
    a_mul_fltDenominator_mul_fltDenominator M hsum hprod
  have ha : 0 < (Q.a : ℝ) := by exact_mod_cast BinaryQF.a_ofTraceNorm_pos t n
  have hgap : hjPeriod x k - hjCompanion x y k =
      (x - y) / (fltDenominator M x * fltDenominator M y) := by
    simpa [M, A] using hjPeriod_sub_hjCompanion hirr hyirr k
  have hq : q ≠ 0 := by
    intro hq
    rw [hq, Int.cast_zero] at haq
    rcases mul_eq_zero.mp haq with h | h
    · exact ha.ne' h
    · exact hD h
  refine ⟨q.natAbs, Int.natAbs_pos.mpr hq, ?_⟩
  rw [hgap, Nat.cast_natAbs, Int.cast_abs,
    ← haq, abs_div, abs_mul (Q.a : ℝ), abs_of_pos ha]
  field_simp [abs_ne_zero.mpr hD]
  simp [Q]
theorem hjCompanion_mem_Ioo_of_not_mem_Ioo {x y : ℝ} (hx : Irrational x) (hy : Irrational y)
    {n : ℕ}
    (h : hjCompanion x y n ∉
      Set.Ioo ((hjLetter (hjPeriod x n) : ℝ) - 1) (hjLetter (hjPeriod x n) : ℝ)) :
    hjCompanion x y (n + 1) ∈ Set.Ioo 0 1 ∨ hjCompanion x y (n + 2) ∈ Set.Ioo 0 1 := by
  have hyn := irrational_hjCompanion (β := x) hy n
  have hneUpper : hjCompanion x y n ≠ (hjLetter (hjPeriod x n) : ℝ) :=
    hyn.ne_int _
  have hneLower : hjCompanion x y n ≠ (hjLetter (hjPeriod x n) : ℝ) - 1 := by
    simpa using hyn.ne_int (hjLetter (hjPeriod x n) - 1)
  simp only [Set.mem_Ioo, not_and_or, not_lt] at h
  rcases h with hlow | hupp
  · left
    rw [hjCompanion_succ]
    have hden : 1 < (hjLetter (hjPeriod x n) : ℝ) - hjCompanion x y n := by
      have := lt_of_le_of_ne hlow hneLower
      linarith
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩
  · right
    have hy1neg : hjCompanion x y (n + 1) < 0 := by
      rw [hjCompanion_succ]
      exact inv_neg''.mpr (sub_neg.mpr (lt_of_le_of_ne hupp hneUpper.symm))
    rw [show n + 2 = (n + 1) + 1 by omega, hjCompanion_succ]
    have hb : (2 : ℝ) ≤ hjLetter (hjPeriod x (n + 1)) := by
      exact_mod_cast two_le_hjLetter (one_lt_hjPeriod_succ hx n)
    have hden : 1 < (hjLetter (hjPeriod x (n + 1)) : ℝ) -
        hjCompanion x y (n + 1) := by linarith
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩
theorem abs_hjPeriod_sub_hjCompanion_lt_succ {x y : ℝ} (hx : Irrational x) {n : ℕ}
    (hne : hjPeriod x n ≠ hjCompanion x y n)
    (h : hjCompanion x y n ∈
      Set.Ioo ((hjLetter (hjPeriod x n) : ℝ) - 1) (hjLetter (hjPeriod x n) : ℝ)) :
    |hjPeriod x n - hjCompanion x y n| < |hjPeriod x (n + 1) - hjCompanion x y (n + 1)| := by
  let a := (hjLetter (hjPeriod x n) : ℝ) - hjPeriod x n
  let c := (hjLetter (hjPeriod x n) : ℝ) - hjCompanion x y n
  have ha : a ∈ Set.Ioo 0 1 := ⟨hjLetter_sub_pos (irrational_hjPeriod hx n),
    hjLetter_sub_lt_one (hjPeriod x n)⟩
  have hc : c ∈ Set.Ioo 0 1 := by exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hac : 0 < a * c := mul_pos ha.1 hc.1
  have hac1 : a * c < 1 := by
    have : a * c < a * 1 := mul_lt_mul_of_pos_left hc.2 ha.1
    nlinarith [ha.2]
  have heq : a⁻¹ - c⁻¹ =
      (hjPeriod x n - hjCompanion x y n) / (a * c) := by
    field_simp [ha.1.ne', hc.1.ne']
    dsimp [a, c]
    ring
  rw [hjPeriod_succ, hjRotate, hjCompanion_succ]
  change |hjPeriod x n - hjCompanion x y n| < |a⁻¹ - c⁻¹|
  rw [heq, abs_div, abs_of_pos hac]
  rw [lt_div_iff₀ hac]
  nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
private theorem nat_lt_of_mul_eq_of_lt {a b C : ℝ} {m n : ℕ} (ha : 0 ≤ a) (hab : a < b)
    (hn : 0 < n) (hm : a * m = C) (hne : b * n = C) : n < m := by
  by_contra hnot
  have hmn : m ≤ n := Nat.le_of_not_gt hnot
  have hle : a * (m : ℝ) ≤ a * (n : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) ha
  have hlt : a * (n : ℝ) < b * (n : ℝ) :=
    mul_lt_mul_of_pos_right hab (by exact_mod_cast hn)
  nlinarith
private theorem false_of_nat_succ_lt (m : ℕ → ℕ) (hdec : ∀ k, m (k + 1) < m k) : False :=
  not_strictAnti_of_wellFoundedLT m (strictAnti_nat_of_succ_lt hdec)
theorem exists_hjCompanion_mem_Ioo {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (hirr : Irrational x) :
    ∃ N : ℕ, 0 < N ∧ hjCompanion x y N ∈ Set.Ioo 0 1 := by
  by_contra hnone
  have hyirr : Irrational y := by
    obtain ⟨hsum, _⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
    rw [show y = (t : ℝ) - x by linarith, irrational_ratCast_sub_iff]
    exact hirr
  choose m hmpos hmeq using fun k =>
    exists_abs_hjPeriod_sub_hjCompanion_mul_eq hx hy hxy hirr k
  have hne (k : ℕ) : hjPeriod x k ≠ hjCompanion x y k := by
    intro heq
    have heq' := hmeq k
    rw [heq, sub_self, abs_zero, zero_mul] at heq'
    have ha : 0 < ((BinaryQF.ofTraceNorm t n).a : ℝ) := by
      exact_mod_cast BinaryQF.a_ofTraceNorm_pos t n
    have hxyabs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    nlinarith
  have hinterval (k : ℕ) : hjCompanion x y k ∈
      Set.Ioo ((hjLetter (hjPeriod x k) : ℝ) - 1) (hjLetter (hjPeriod x k) : ℝ) := by
    by_contra hk
    rcases hjCompanion_mem_Ioo_of_not_mem_Ioo hirr hyirr hk with h1 | h2
    · exact hnone ⟨k + 1, by omega, h1⟩
    · exact hnone ⟨k + 2, by omega, h2⟩
  have hmdec (k : ℕ) : m (k + 1) < m k := by
    apply nat_lt_of_mul_eq_of_lt (abs_nonneg _)
      (abs_hjPeriod_sub_hjCompanion_lt_succ hirr (hne k) (hinterval k)) (hmpos (k + 1))
      (hmeq k) (hmeq (k + 1))
  exact false_of_nat_succ_lt m hmdec
theorem exists_flt_reduced_of_sq_eq {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (hirr : Irrational x) :
    ∃ R : SL(2, ℤ), 1 < flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) x ∧
      flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) y ∈ Set.Ioo 0 1 ∧
      0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) x := by
  have hyirr : Irrational y := by
    obtain ⟨hsum, _⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
    rw [show y = (t : ℝ) - x by linarith, irrational_ratCast_sub_iff]
    exact hirr
  obtain ⟨N, hN, hmem⟩ := exists_hjCompanion_mem_Ioo hx hy hxy hirr
  let R : SL(2, ℤ) := (hjCycleMatrix x N)⁻¹
  have hRx : flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) x = hjPeriod x N := by
    simpa only [R, hjPeriod_zero] using
      (isHJCompanion_hjPeriod hirr).flt_hjCycleMatrix_inv N
  have hRy : flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) y = hjCompanion x y N := by
    exact (hjCompanion_eq_flt_inv hyirr N).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hN)
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hRx]
    exact one_lt_hjPeriod_succ hirr k
  · rw [hRy]
    exact hmem
  · simpa only [R] using fltDenominator_hjCycleMatrix_inv_pos hirr (k + 1)
private lemma fltDenominator_mul_fltDenominator_eq_ratCast {x y : ℝ} {t n : ℚ}
    (hsum : x + y = t) (hprod : x * y = n) (R : (Matrix (Fin 2) (Fin 2) ℤ)) :
    fltDenominator R x * fltDenominator R y =
      (((R 1 0 : ℚ) ^ 2 * n + R 1 0 * R 1 1 * t + R 1 1 ^ 2 : ℚ) : ℝ) := by
  rw [fltDenominator_mul_fltDenominator R hsum hprod]
  push_cast
  ring
private lemma flt_add_flt_of_add_eq {x y : ℝ} {t n : ℚ} (hsum : x + y = t) (hprod : x * y = n)
    (R : (Matrix (Fin 2) (Fin 2) ℤ)) (hjx : fltDenominator R x ≠ 0)
    (hjy : fltDenominator R y ≠ 0) :
    flt R x + flt R y = (((2 * R 0 0 * R 1 0 * n + (R 0 0 * R 1 1 + R 0 1 * R 1 0) * t +
      2 * R 0 1 * R 1 1) / ((R 1 0 : ℚ) ^ 2 * n + R 1 0 * R 1 1 * t + R 1 1 ^ 2) : ℚ) : ℝ) := by
  have hD := fltDenominator_mul_fltDenominator_eq_ratCast hsum hprod R
  have hD0 : (((R 1 0 : ℚ) ^ 2 * n + R 1 0 * R 1 1 * t + R 1 1 ^ 2 : ℚ) : ℝ) ≠ 0 :=
    hD ▸ mul_ne_zero hjx hjy
  unfold fltDenominator at hjx hjy hD
  rw [Rat.cast_div, eq_div_iff hD0, ← hD]
  unfold flt
  rw [div_add_div _ _ hjx hjy, div_mul_cancel₀ _ (mul_ne_zero hjx hjy)]
  push_cast
  linear_combination (2 * (R 0 0 : ℝ) * R 1 0) * hprod +
    ((R 0 0 : ℝ) * R 1 1 + R 0 1 * R 1 0) * hsum
private lemma flt_mul_flt_of_add_eq {x y : ℝ} {t n : ℚ} (hsum : x + y = t) (hprod : x * y = n)
    (R : (Matrix (Fin 2) (Fin 2) ℤ)) (hjx : fltDenominator R x ≠ 0)
    (hjy : fltDenominator R y ≠ 0) :
    flt R x * flt R y = ((((R 0 0 : ℚ) ^ 2 * n + R 0 0 * R 0 1 * t + R 0 1 ^ 2) /
      ((R 1 0 : ℚ) ^ 2 * n + R 1 0 * R 1 1 * t + R 1 1 ^ 2) : ℚ) : ℝ) := by
  have hD := fltDenominator_mul_fltDenominator_eq_ratCast hsum hprod R
  have hD0 : (((R 1 0 : ℚ) ^ 2 * n + R 1 0 * R 1 1 * t + R 1 1 ^ 2 : ℚ) : ℝ) ≠ 0 :=
    hD ▸ mul_ne_zero hjx hjy
  unfold fltDenominator at hjx hjy hD
  rw [Rat.cast_div, eq_div_iff hD0, ← hD]
  unfold flt
  rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hjx hjy)]
  push_cast
  linear_combination ((R 0 0 : ℝ) ^ 2) * hprod + ((R 0 0 : ℝ) * R 0 1) * hsum
theorem exists_sq_eq_flt_of_sq_eq {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (R : (Matrix (Fin 2) (Fin 2) ℤ))
    (hjx : fltDenominator R x ≠ 0) (hjy : fltDenominator R y ≠ 0) :
    ∃ t' n' : ℚ, flt R x ^ 2 = t' * flt R x - n' ∧ flt R y ^ 2 = t' * flt R y - n' := by
  obtain ⟨hsum, hprod⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
  obtain ⟨t', ht'⟩ : ∃ t' : ℚ, flt R x + flt R y = t' :=
    ⟨_, flt_add_flt_of_add_eq hsum hprod R hjx hjy⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℚ, flt R x * flt R y = n' :=
    ⟨_, flt_mul_flt_of_add_eq hsum hprod R hjx hjy⟩
  exact ⟨t', n', by rw [← ht', ← hn']; ring, by rw [← ht', ← hn']; ring⟩
private lemma entry_relations_of_flt_eq_self_of_sq_eq {x : ℝ} {t n : ℚ}
    (hx : x ^ 2 = t * x - n) (hirr : Irrational x) {M : SL(2, ℤ)}
    (hM : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) x = x) :
    (M 1 0 : ℚ) * t + M 1 1 - M 0 0 = 0 ∧ (M 1 0 : ℚ) * n + M 0 1 = 0 := by
  have hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) x ≠ 0 :=
    fltDenominator_ne_zero_of_irrational hirr M
  change (M 1 0 : ℝ) * x + (M 1 1 : ℝ) ≠ 0 at hden
  rw [flt, div_eq_iff hden] at hM
  have hrel :
      (((M 1 0 : ℚ) * t + M 1 1 - M 0 0 : ℚ) : ℝ) * x =
        (((M 1 0 : ℚ) * n + M 0 1 : ℚ) : ℝ) := by
    push_cast
    linear_combination -hM - (M 1 0 : ℝ) * hx
  exact ratCast_eq_zero_of_irrational_mul hirr hrel
theorem flt_eq_self_of_flt_eq_self_of_sq_eq {x y : ℝ} {t n : ℚ} (hx : x ^ 2 = t * x - n)
    (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (hirr : Irrational x) {M : SL(2, ℤ)}
    (hM : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) x = x) :
    flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) y = y := by
  obtain ⟨hsum, _⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
  have hyirr : Irrational y := by
    rw [show y = (t : ℝ) - x by linarith, irrational_ratCast_sub_iff]
    exact hirr
  have hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) y ≠ 0 :=
    fltDenominator_ne_zero_of_irrational hyirr M
  have hden' : (M 1 0 : ℝ) * y + M 1 1 ≠ 0 := by
    simpa only [fltDenominator] using hden
  obtain ⟨hcoeff, hconst⟩ := entry_relations_of_flt_eq_self_of_sq_eq hx hirr hM
  have hcoeffR : (M 1 0 : ℝ) * t + M 1 1 - M 0 0 = 0 := by
    exact_mod_cast hcoeff
  have hconstR : (M 1 0 : ℝ) * n + M 0 1 = 0 := by
    exact_mod_cast hconst
  change ((M 0 0 : ℝ) * y + M 0 1) / ((M 1 0 : ℝ) * y + M 1 1) = y
  rw [div_eq_iff hden']
  linear_combination -(M 1 0 : ℝ) * hy - y * hcoeffR + hconstR
theorem fltDenominator_mul_fltDenominator_eq_one_of_sq_eq {x y : ℝ} {t n : ℚ}
    (hx : x ^ 2 = t * x - n) (hy : y ^ 2 = t * y - n) (hxy : x ≠ y) (hirr : Irrational x)
    {M : SL(2, ℤ)} (hM : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) x = x) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) x *
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) y = 1 := by
  obtain ⟨hsum, hprod⟩ := BinaryQF.add_eq_and_mul_eq_of_sq_eq hxy hx hy
  obtain ⟨hcoeff, hconst⟩ := entry_relations_of_flt_eq_self_of_sq_eq hx hirr hM
  have hcoeffR : (M 1 0 : ℝ) * t + M 1 1 - M 0 0 = 0 := by
    exact_mod_cast hcoeff
  have hconstR : (M 1 0 : ℝ) * n + M 0 1 = 0 := by
    exact_mod_cast hconst
  rw [fltDenominator_mul_fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) hsum hprod]
  have hdet : (M 0 0 : ℝ) * M 1 1 - (M 0 1 : ℝ) * M 1 0 = 1 :=
    det_fin_two_cast_eq_one M
  linear_combination (M 1 0 : ℝ) * hconstR + (M 1 1 : ℝ) * hcoeffR + hdet
section Element
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
theorem RealQuadraticFieldData.exists_flt_reduced (F : RealQuadraticFieldData K) {β : K}
    (hβ : realEmbeddingAt K F.otherPlace β ≠ realEmbeddingAt K F.place β) :
    ∃ R : SL(2, ℤ), 1 < realEmbeddingAt K F.place (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) ∧
      realEmbeddingAt K F.otherPlace (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β) ∈ Set.Ioo 0 1 ∧
      0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place β) := by
  obtain ⟨R, hRx, hRy, hj⟩ := exists_flt_reduced_of_sq_eq
    (map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K F.place) β)
    (map_sq_eq_trace_mul_sub_norm F.finrank_eq_two (realEmbeddingAt K F.otherPlace) β)
    hβ.symm (irrational_realEmbeddingAt_of_ne hβ.symm)
  refine ⟨R, ?_, ?_, hj⟩
  · simpa only [map_flt] using hRx
  · simpa only [map_flt] using hRy
end Element
end SIC
end
end
