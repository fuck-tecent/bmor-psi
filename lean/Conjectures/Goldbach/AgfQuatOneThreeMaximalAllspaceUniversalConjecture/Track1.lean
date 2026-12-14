import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Core

open scoped BigOperators

namespace MaxTrack1

open MeasureTheory Set Filter
open scoped BigOperators Interval

private theorem h1_e_add (s t : ℝ) :
    MaxCore.e (s + t) = MaxCore.e s * MaxCore.e t := by
  unfold MaxCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => MaxCore.e (k * α)) := by
  unfold MaxCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_integral_e_int_ne_zero (a : ℝ) (m : ℤ) (hm : m ≠ 0) :
    (∫ α in a..(a + 1), MaxCore.e ((m : ℝ) * α)) = 0 := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hω : ω ≠ 0 := by
    dsimp [ω]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hm
  have hderiv : ∀ α ∈ uIcc a (a + 1),
      HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (MaxCore.e ((m : ℝ) * α)) α := by
    intro α _
    have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) α :=
      ((hasDerivAt_id α).ofReal_comp).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω) α :=
      (h1.cexp).div_const ω
    have heq : Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω = MaxCore.e ((m : ℝ) * α) := by
      rw [mul_one, mul_div_cancel_right₀ _ hω]
      unfold MaxCore.e
      congr 1
      push_cast
      ring
    rwa [heq] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((h1_cont_e_mul (m : ℝ)).intervalIntegrable a (a + 1))]
  have hper : Complex.exp (ω * ((a + 1 : ℝ) : ℂ)) = Complex.exp (ω * (a : ℂ)) := by
    have hsplit : ω * ((a + 1 : ℝ) : ℂ) =
        ω * (a : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [ω]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

private theorem h1_cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prime_value_of_rcount_pos (P : MaxCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      0 < (P.Rcount T).re →
      ∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime := by
  refine Filter.Eventually.of_forall fun T hpos => ?_
  by_contra hno
  let I : Finset ℤ := Finset.Ioc (T : ℤ) (2 * (T : ℤ))
  let Pr : Finset ℕ := (Finset.Iic (P.U T)).filter Nat.Prime
  let a : ℝ := -2 * MaxCore.Δ T
  have hb : 1 - 2 * MaxCore.Δ T = a + 1 := by dsimp [a]; ring
  have hexp : ∀ α : ℝ, P.integrand T α =
      ∑ p ∈ Pr, ∑ x₃ ∈ I, ∑ x₂ ∈ I, ∑ x₁ ∈ I,
        (Real.log (p : ℝ) : ℂ) *
          MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold MaxCore.QuadParams.integrand MaxCore.QuadParams.S MaxCore.QuadParams.Psum
    change MaxCore.e ((P.c : ℝ) * α) *
        (∑ t ∈ I, MaxCore.e (α * (P.fInt P.b₁ t : ℝ))) *
        (∑ t ∈ I, MaxCore.e (α * (P.trip.fInt P.b₂ t : ℝ))) *
        (∑ t ∈ I, MaxCore.e (α * (P.trip.fInt P.b₃ t : ℝ))) *
        (∑ p ∈ Pr, (Real.log (p : ℝ) : ℂ) * MaxCore.e (-(p : ℝ) * α)) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₃ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₂ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₁ _ => ?_
    have he : MaxCore.e ((P.c : ℝ) * α) *
        MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
        MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
        MaxCore.e (α * (P.trip.fInt P.b₃ x₃ : ℝ)) *
        ((Real.log (p : ℝ) : ℂ) * MaxCore.e (-(p : ℝ) * α)) =
        (Real.log (p : ℝ) : ℂ) * (MaxCore.e ((P.c : ℝ) * α) *
          MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
          MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
          MaxCore.e (α * (P.trip.fInt P.b₃ x₃ : ℝ)) *
          MaxCore.e (-(p : ℝ) * α)) := by ring
    rw [he, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
    congr 2
    unfold MaxCore.QuadParams.FInt
    push_cast
    ring
  have hterm_cont : ∀ (x₁ x₂ x₃ : ℤ) (p : ℕ),
      Continuous (fun α : ℝ => (Real.log (p : ℝ) : ℂ) *
        MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) := by
    intro x₁ x₂ x₃ p
    exact continuous_const.mul
      (h1_cont_e_mul ((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ))
  have hterm_zero : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I, ∀ p ∈ Pr,
      (∫ α in a..(a + 1), (Real.log (p : ℝ) : ℂ) *
        MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) = 0 := by
    intro x₁ _ x₂ _ x₃ _ p hpPr
    have hp : p.Prime := (Finset.mem_filter.mp hpPr).2
    have hne : P.FInt x₁ x₂ x₃ - (p : ℤ) ≠ 0 := by
      intro hsub
      have heq : P.FInt x₁ x₂ x₃ = (p : ℤ) := sub_eq_zero.mp hsub
      apply hno
      refine ⟨x₁, x₂, x₃, ?_, ?_⟩
      · rw [heq]; exact_mod_cast hp.pos
      · rw [heq, Int.natAbs_natCast]; exact hp
    rw [intervalIntegral.integral_const_mul, h1_integral_e_int_ne_zero a _ hne, mul_zero]
  have hRzero : P.Rcount T = 0 := by
    unfold MaxCore.QuadParams.Rcount
    change (∫ α in a..(1 - 2 * MaxCore.Δ T), P.integrand T α) = 0
    rw [hb]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun x₃ hx₃ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun x₂ hx₂ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · exact Finset.sum_eq_zero fun x₁ hx₁ => hterm_zero x₁ hx₁ x₂ hx₂ x₃ hx₃ p hp
          · intro x₁ _; exact (hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
        · intro x₂ _
          exact (h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
      · intro x₃ _
        exact (h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
    · intro p _
      exact (h1_cont_sum I _ fun x₃ _ =>
        h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
  rw [hRzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem h1_one_sub_two_div_pi_le_integral_sinc {v : ℝ} (hv : Real.pi / 2 ≤ v) :
    1 - 2 / Real.pi ≤ ∫ x in (0 : ℝ)..v, Real.sinc x := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  have hav : a ≤ v := hv
  have hfirst : 1 ≤ ∫ x in (0 : ℝ)..a, Real.sinc x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha.le
      (intervalIntegrable_const (c := 2 / Real.pi))
      (Real.continuous_sinc.intervalIntegrable 0 a)
      (fun x hx => by
        by_cases hz : x = 0
        · subst x
          simpa only [Real.sinc_zero] using
            (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ 1 * Real.pi)
        · rw [Real.sinc_of_ne_zero hz]
          exact (le_div_iff₀ (lt_of_le_of_ne hx.1 (Ne.symm hz))).2
            (Real.mul_le_sin hx.1 hx.2))
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul, a] at h
    have hval : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    simpa only [hval] using h
  have hnonzero : ∀ x ∈ Icc a v, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a v) :=
    continuousOn_id.inv₀ hnonzero
  have hip : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Icc a v) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hnonzero x hx))).neg
  have he :
      (∫ x in a..v, x⁻¹ * Real.sin x) =
        v⁻¹ * (1 - Real.cos v) - a⁻¹ * (1 - Real.cos a) -
          ∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hav] using hi
    · exact (continuous_const.sub Real.continuous_cos).continuousOn
    · intro x hx
      rw [min_eq_left hav, max_eq_right hav] at hx
      simpa [one_div] using (hasDerivAt_inv ((ha.trans hx.1).ne'))
    · intro x _
      simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    · exact (by simpa [uIcc_of_le hav] using hip :
          ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) [[a, v]]).intervalIntegrable
    · exact Real.continuous_sin.intervalIntegrable a v
  have hnonpos : (∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x)) ≤ 0 := by
    have hn : 0 ≤ ∫ x in a..v, -((-(x ^ 2)⁻¹) * (1 - Real.cos x)) :=
      intervalIntegral.integral_nonneg hav fun x _ =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))) (sub_nonneg.mpr (Real.cos_le_one x)))
    rw [intervalIntegral.integral_neg] at hn
    linarith
  have hsecond : -(2 / Real.pi) ≤ ∫ x in a..v, Real.sinc x := by
    have hv' : 0 ≤ v := ha.le.trans hav
    have hv0 : 0 ≤ v⁻¹ * (1 - Real.cos v) :=
      mul_nonneg (inv_nonneg.mpr hv') (sub_nonneg.mpr (Real.cos_le_one v))
    have hcos : Real.cos a = 0 := Real.cos_pi_div_two
    have hinv : a⁻¹ = 2 / Real.pi := by dsimp [a]; field_simp [Real.pi_ne_zero]
    rw [hcos, hinv, sub_zero, mul_one] at he
    have hc : (∫ x in a..v, Real.sinc x) = ∫ x in a..v, x⁻¹ * Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hav] at hx
      rw [Real.sinc_of_ne_zero (hnonzero x hx), div_eq_mul_inv, mul_comm]
    rw [hc, he]
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a v)]
  linarith

private theorem h1_swap_of_cont (F : ℝ → ℝ → ℂ) {a b c d : ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F)
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private theorem h1_cont_paramC (f : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_paramR (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_I {u v : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun β : ℝ => ∫ x in u..v, MaxCore.e (β * g x)) := by
  refine h1_cont_paramC (fun β x => MaxCore.e (β * g x)) ?_ u v
  unfold MaxCore.e
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.mul (hg.comp continuous_snd))))

private theorem h1_pull_and_swap {δ u v : ℝ} {A B : ℝ → ℂ} {g : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hg : Continuous g) :
    (∫ β in (-δ)..δ, A β * (∫ x in u..v, MaxCore.e (β * g x)) * B β) =
      ∫ x in u..v, ∫ β in (-δ)..δ, (A β * MaxCore.e (β * g x)) * B β := by
  have hp : ∀ β : ℝ, A β * (∫ x in u..v, MaxCore.e (β * g x)) * B β =
      ∫ x in u..v, (A β * MaxCore.e (β * g x)) * B β := fun β => by
    rw [← intervalIntegral.integral_const_mul (A β), ← intervalIntegral.integral_mul_const (B β)]
  simp_rw [hp]
  refine h1_swap_of_cont (fun β x => (A β * MaxCore.e (β * g x)) * B β) ?_
  have he : Continuous (fun p : ℝ × ℝ => MaxCore.e (p.1 * g p.2)) := by
    unfold MaxCore.e
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.mul (hg.comp continuous_snd))))
  exact ((hA.comp continuous_fst).mul he).mul (hB.comp continuous_fst)

private theorem h1_box_bounds (P : MaxCore.QuadParams) (T : ℕ)
    (hT2 : 2 ≤ T)
    (hTB : P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs + 1 ≤ T)
    {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₂ : x₂ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₃ : x₃ ∈ Icc (T : ℝ) (2 * (T : ℝ))) :
    (T : ℝ) ^ 2 ≤ (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip.f P.b₃ x₃ ∧
      (T : ℝ) ^ 2 ≤ ((P.U T : ℕ) : ℝ) -
        ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip.f P.b₃ x₃) := by
  let a : ℝ := (T : ℝ)
  have ha_ge1 : (1 : ℝ) ≤ a := by
    dsimp [a]; exact_mod_cast (Nat.one_le_of_lt (lt_of_lt_of_le one_lt_two hT2))
  have ha_nn : (0 : ℝ) ≤ a := by linarith
  have ha_le_a2 : a ≤ a ^ 2 := by nlinarith [ha_ge1]
  have h1_le_a2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith [ha_ge1]
  have hA_ge4 : (4 : ℝ) ≤ (P.A : ℝ) := by
    have : 4 ≤ P.A := by unfold MaxCore.QuadParams.A; have := P.hD; omega
    exact_mod_cast this
  have hA_nn : (0 : ℝ) ≤ (P.A : ℝ) := by linarith
  have hAx_bnd : ∀ x : ℝ, x ∈ Icc a (2 * a) →
      4 * a ^ 2 ≤ (P.A : ℝ) * x ^ 2 ∧ (P.A : ℝ) * x ^ 2 ≤ 4 * (P.A : ℝ) * a ^ 2 := by
    intro x hx
    have hsq1 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, ha_nn]
    have hsq2 : x ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hx.1, hx.2, ha_nn]
    constructor
    · exact (mul_le_mul_of_nonneg_right hA_ge4 (sq_nonneg a)).trans
        (mul_le_mul_of_nonneg_left hsq1 hA_nn)
    · have := mul_le_mul_of_nonneg_left hsq2 hA_nn
      linarith
  have hz_bnd : ∀ z : ℤ, -((z.natAbs : ℕ) : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := by
    intro z
    rcases le_total 0 z with hz | hz
    · have h1 : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz
      have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have h3 : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) h1
      rw [h3]; constructor <;> linarith
    · have h1 : (((-z).natAbs : ℕ) : ℤ) = -z := Int.natAbs_of_nonneg (neg_nonneg.mpr hz)
      rw [Int.natAbs_neg] at h1
      have h2 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      have h3 : ((z.natAbs : ℕ) : ℝ) = -(z : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) h1
      rw [h3]; constructor <;> linarith
  have hbx_bnd : ∀ (bz : ℤ) (x : ℝ), x ∈ Icc a (2 * a) →
      -2 * ((bz.natAbs : ℕ) : ℝ) * a ≤ (bz : ℝ) * x ∧
        (bz : ℝ) * x ≤ 2 * ((bz.natAbs : ℕ) : ℝ) * a ^ 2 := by
    intro bz x hx
    have hx_nn : 0 ≤ x := ha_nn.trans hx.1
    have hnn : (0 : ℝ) ≤ ((bz.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
    have hneg := (hz_bnd bz).1
    have hpos := (hz_bnd bz).2
    constructor
    · have h1 : (-((bz.natAbs : ℕ) : ℝ)) * (2 * a) ≤ (-((bz.natAbs : ℕ) : ℝ)) * x :=
        mul_le_mul_of_nonpos_left hx.2 (by linarith)
      have h2 : (-((bz.natAbs : ℕ) : ℝ)) * x ≤ (bz : ℝ) * x :=
        mul_le_mul_of_nonneg_right hneg hx_nn
      linarith
    · have h1 : (bz : ℝ) * x ≤ ((bz.natAbs : ℕ) : ℝ) * x :=
        mul_le_mul_of_nonneg_right hpos hx_nn
      have h2 : ((bz.natAbs : ℕ) : ℝ) * x ≤ ((bz.natAbs : ℕ) : ℝ) * (2 * a) :=
        mul_le_mul_of_nonneg_left hx.2 hnn
      have h3 : ((bz.natAbs : ℕ) : ℝ) * a ≤ ((bz.natAbs : ℕ) : ℝ) * a ^ 2 :=
        mul_le_mul_of_nonneg_left ha_le_a2 hnn
      linarith
  have hAx1 := hAx_bnd x₁ hx₁
  have hAx2 := hAx_bnd x₂ hx₂
  have hAx3 := hAx_bnd x₃ hx₃
  have h1b := hbx_bnd P.b₁ x₁ hx₁
  have h2b := hbx_bnd P.b₂ x₂ hx₂
  have h3b := hbx_bnd P.b₃ x₃ hx₃
  have hc_posR : (0 : ℝ) < (P.c : ℝ) := by exact_mod_cast P.hc
  have hc_up : (P.c : ℝ) ≤ (P.c.natAbs : ℝ) * a ^ 2 := by
    have h1 := (hz_bnd P.c).2
    have h2 := mul_le_mul_of_nonneg_left h1_le_a2 (Nat.cast_nonneg P.c.natAbs)
    linarith
  let Bnat : ℕ := P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs
  have hB_def : (Bnat : ℝ) =
      (P.c.natAbs : ℝ) + (P.b₁.natAbs : ℝ) + (P.b₂.natAbs : ℝ) + (P.b₃.natAbs : ℝ) := by
    dsimp [Bnat]; push_cast; rfl
  have hBa_le : (Bnat : ℝ) * a ≤ a ^ 2 := by
    have hB_le : (Bnat : ℝ) ≤ a := by
      dsimp [a, Bnat]
      have : P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs ≤ T := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hB_le ha_nn
    simpa [pow_two] using this
  have hA_a2 : 4 * a ^ 2 ≤ (P.A : ℝ) * a ^ 2 :=
    mul_le_mul_of_nonneg_right hA_ge4 (sq_nonneg a)
  have hB_a2_nn : 0 ≤ (Bnat : ℝ) * a ^ 2 :=
    mul_nonneg (Nat.cast_nonneg Bnat) (sq_nonneg a)
  have hU_eq : ((P.U T : ℕ) : ℝ) =
      30 * (P.A : ℝ) * a ^ 2 + 10 * a ^ 2 + 10 * ((Bnat : ℝ) * a ^ 2) := by
    dsimp [a, Bnat, MaxCore.QuadParams.U, MaxCore.QuadParams.V]
    push_cast; ring
  have hBa2_split : (Bnat : ℝ) * a ^ 2 =
      (P.c.natAbs : ℝ) * a ^ 2 + (P.b₁.natAbs : ℝ) * a ^ 2 +
      (P.b₂.natAbs : ℝ) * a ^ 2 + (P.b₃.natAbs : ℝ) * a ^ 2 := by
    rw [hB_def]; ring
  have hBa_split : (Bnat : ℝ) * a =
      (P.c.natAbs : ℝ) * a + (P.b₁.natAbs : ℝ) * a +
      (P.b₂.natAbs : ℝ) * a + (P.b₃.natAbs : ℝ) * a := by
    rw [hB_def]; ring
  have hca_nn : 0 ≤ (P.c.natAbs : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha_nn
  unfold MaxCore.QuadParams.f
  rw [MaxCore.QuadParams.tripA]
  push_cast
  change a ^ 2 ≤ _ ∧ a ^ 2 ≤ _
  constructor
  · linarith [hAx1.1, hAx2.1, hAx3.1, h1b.1, h2b.1, h3b.1, hc_posR, hBa_le, hBa_split, hca_nn]
  · rw [hU_eq]
    linarith [hAx1.2, hAx2.2, hAx3.2, h1b.2, h2b.2, h3b.2, hc_up, hA_a2, hB_a2_nn, hBa2_split]

private theorem h1_integral_e_symm_sinc (δ y : ℝ) (hδ : 0 < δ) :
    (∫ β in (-δ)..δ, MaxCore.e (β * y)) =
      ((2 * δ * Real.sinc (2 * Real.pi * δ * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have he0 : ∀ β : ℝ, MaxCore.e (β * 0) = 1 := fun β => by
      unfold MaxCore.e; simp
    simp_rw [he0, mul_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const]
    simp [Complex.real_smul]
    ring
  · let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)
    have hω : ω ≠ 0 := by
      dsimp [ω]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hy
    have hcont : Continuous (fun β : ℝ => MaxCore.e (β * y)) := by
      simpa [mul_comm] using h1_cont_e_mul y
    have hderiv : ∀ β ∈ uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
          (MaxCore.e (β * y)) β := by
      intro β _
      have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) β :=
        ((hasDerivAt_id β).ofReal_comp).const_mul ω
      have h2 := (h1.cexp).div_const ω
      have heq : Complex.exp (ω * (β : ℂ)) * (ω * 1) / ω = MaxCore.e (β * y) := by
        rw [mul_one, mul_div_cancel_right₀ _ hω]
        unfold MaxCore.e; congr 1; push_cast; ring
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (-δ) δ)]
    let u : ℝ := 2 * Real.pi * δ * y
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hy
    have hexp_pos : Complex.exp (ω * (δ : ℂ)) = Complex.exp ((u : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (ω * ((-δ : ℝ) : ℂ)) = Complex.exp ((-(u : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    have hdiff : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I -
        (Complex.cos (u : ℂ) + -Complex.sin (u : ℂ) * Complex.I)) / ω =
        (2 * Complex.I) * ((Real.sin u : ℝ) : ℂ) / ((2 * Complex.I) * ((Real.pi * y : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin]
      dsimp [ω]
      push_cast
      ring
    rw [← sub_div, hdiff, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    rw [← Complex.ofReal_div, Real.sinc_of_ne_zero hu]
    congr 1
    dsimp [u]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0, hy]

private theorem h1_kernel_lower {δ U Φ : ℝ} (hδ : 0 < δ)
    (hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * Φ)
    (hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - Φ)) :
    (1 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t)) := by
  let c : ℝ := 2 * Real.pi * δ
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hrew : (∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t))) =
      2 * δ * ∫ t in (0 : ℝ)..U, Real.sinc (c * Φ - c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [c]; ring_nf
  rw [hrew, intervalIntegral.integral_comp_sub_mul Real.sinc hc_ne (c * Φ)]
  simp only [mul_zero, sub_zero, smul_eq_mul]
  let v1 : ℝ := c * Φ
  let v2 : ℝ := c * (U - Φ)
  have hlim : c * Φ - c * U = -v2 := by dsimp [v2]; ring
  rw [hlim]
  have hsplit : (∫ u in (-v2)..v1, Real.sinc u) =
      (∫ u in (-v2)..(0 : ℝ), Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (-v2) 0)
      (Real.continuous_sinc.intervalIntegrable 0 v1)).symm
  have hneg : (∫ u in (-v2)..(0 : ℝ), Real.sinc u) = ∫ u in (0 : ℝ)..v2, Real.sinc u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v2) Real.sinc
    simp only [Real.sinc_neg, neg_zero] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg]
  have hb1 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv1
  have hb2 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v2, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv2
  have hcoef : 2 * δ * (c⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u)) =
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    dsimp [c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0]
  rw [hcoef]
  have hsum_le : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) ≤
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le)
  have hnum : (1 / 5 : ℝ) ≤ Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have heq : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) = (2 * Real.pi - 4) / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq, le_div_iff₀ hpi_sq]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  exact hnum.trans hsum_le

private theorem h1_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  rw [hexp1]
  nlinarith

private noncomputable def h1_K (δ U y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))

private theorem h1_cont_K (δ U : ℝ) : Continuous (h1_K δ U) := by
  unfold h1_K
  refine h1_cont_paramR (fun y t => 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))) ?_ 0 U
  exact continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_fst.sub continuous_snd)))

private noncomputable def h1_Φ (P : MaxCore.QuadParams) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂ + P.trip.f P.b₃ x₃

private theorem h1_archMain_eq (P : MaxCore.QuadParams) (T : ℕ)
    (hδ_pos : 0 < MaxCore.Δ T) :
    P.archMain T =
      ((∫ x₁ in (T : ℝ)..(2 * (T : ℝ)),
          ∫ x₂ in (T : ℝ)..(2 * (T : ℝ)),
            ∫ x₃ in (T : ℝ)..(2 * (T : ℝ)),
              h1_K (MaxCore.Δ T) ((P.U T : ℕ) : ℝ) (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
  let δ : ℝ := MaxCore.Δ T
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  let U : ℝ := ((P.U T : ℕ) : ℝ)
  have hf1_cont : Continuous (P.f P.b₁) := by unfold MaxCore.QuadParams.f; fun_prop
  have hf2_cont : Continuous (P.trip.f P.b₂) := by unfold MaxCore.QuadParams.f; fun_prop
  have hf3_cont : Continuous (P.trip.f P.b₃) := by unfold MaxCore.QuadParams.f; fun_prop
  have hneg_cont : Continuous (fun t : ℝ => -t) := continuous_neg
  have hI2_cont : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β) := h1_cont_I hf2_cont
  have hI3_cont : Continuous (fun β : ℝ => P.trip.Iint P.b₃ T β) := h1_cont_I hf3_cont
  have hJ_eq : ∀ β : ℝ, P.Jint T β = ∫ t in (0 : ℝ)..U, MaxCore.e (β * (-t)) := fun β => by
    unfold MaxCore.QuadParams.Jint
    dsimp [U]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  have hJ_cont : Continuous (fun β : ℝ => P.Jint T β) := by
    simp_rw [hJ_eq]; exact h1_cont_I hneg_cont
  have hc_e : Continuous (fun β : ℝ => MaxCore.e ((P.c : ℝ) * β)) := h1_cont_e_mul (P.c : ℝ)
  have hce : ∀ (k : ℝ), Continuous (fun β : ℝ => MaxCore.e (β * k)) := fun k => by
    simpa [mul_comm] using h1_cont_e_mul k
  unfold MaxCore.QuadParams.archMain
  change (∫ β in (-δ)..δ,
      MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β) =
      ((∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ)
  have hassoc1 : ∀ β : ℝ,
      MaxCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β =
      MaxCore.e ((P.c : ℝ) * β) * (∫ x₁ in a..b, MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β) := fun β => by
    unfold MaxCore.QuadParams.Iint; dsimp [a, b]; ring
  simp_rw [hassoc1]
  have hB1 : Continuous (fun β : ℝ => P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β) :=
    (hI2_cont.mul hI3_cont).mul hJ_cont
  rw [h1_pull_and_swap (A := fun β => MaxCore.e ((P.c : ℝ) * β))
      (B := fun β => P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β) hc_e hB1 hf1_cont]
  have hstep1 : (∫ x₁ in a..b, ∫ β in (-δ)..δ,
      (MaxCore.e ((P.c : ℝ) * β) * MaxCore.e (β * P.f P.b₁ x₁)) *
        (P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β)) =
      ∫ x₁ in a..b, ((∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x₁ _ => ?_
    let A1 : ℝ → ℂ := fun β => MaxCore.e ((P.c : ℝ) * β) * MaxCore.e (β * P.f P.b₁ x₁)
    have hA1 : Continuous A1 := hc_e.mul (hce (P.f P.b₁ x₁))
    have hassoc2 : ∀ β : ℝ,
        (MaxCore.e ((P.c : ℝ) * β) * MaxCore.e (β * P.f P.b₁ x₁)) *
          (P.trip.Iint P.b₂ T β * P.trip.Iint P.b₃ T β * P.Jint T β) =
        A1 β * (∫ x₂ in a..b, MaxCore.e (β * P.trip.f P.b₂ x₂)) *
          (P.trip.Iint P.b₃ T β * P.Jint T β) := fun β => by
      dsimp [A1, a, b]; unfold MaxCore.QuadParams.Iint; ring
    simp_rw [hassoc2]
    have hB2 : Continuous (fun β : ℝ => P.trip.Iint P.b₃ T β * P.Jint T β) := hI3_cont.mul hJ_cont
    rw [h1_pull_and_swap (A := A1) (B := fun β => P.trip.Iint P.b₃ T β * P.Jint T β) hA1 hB2 hf2_cont]
    have hstep2 : (∫ x₂ in a..b, ∫ β in (-δ)..δ,
        (A1 β * MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip.Iint P.b₃ T β * P.Jint T β)) =
        ∫ x₂ in a..b, ((∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      let A2 : ℝ → ℂ := fun β => A1 β * MaxCore.e (β * P.trip.f P.b₂ x₂)
      have hA2 : Continuous A2 := hA1.mul (hce (P.trip.f P.b₂ x₂))
      have hassoc3 : ∀ β : ℝ,
          (A1 β * MaxCore.e (β * P.trip.f P.b₂ x₂)) * (P.trip.Iint P.b₃ T β * P.Jint T β) =
          A2 β * (∫ x₃ in a..b, MaxCore.e (β * P.trip.f P.b₃ x₃)) * P.Jint T β := fun β => by
        dsimp [A2, a, b]; unfold MaxCore.QuadParams.Iint; ring
      simp_rw [hassoc3]
      rw [h1_pull_and_swap (A := A2) (B := fun β => P.Jint T β) hA2 hJ_cont hf3_cont]
      have hstep3 : (∫ x₃ in a..b, ∫ β in (-δ)..δ,
          (A2 β * MaxCore.e (β * P.trip.f P.b₃ x₃)) * P.Jint T β) =
          ∫ x₃ in a..b, ((h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun x₃ _ => ?_
        let A3 : ℝ → ℂ := fun β => A2 β * MaxCore.e (β * P.trip.f P.b₃ x₃)
        have hA3 : Continuous A3 := hA2.mul (hce (P.trip.f P.b₃ x₃))
        have hassoc4 : ∀ β : ℝ,
            (A2 β * MaxCore.e (β * P.trip.f P.b₃ x₃)) * P.Jint T β =
            A3 β * (∫ t in (0 : ℝ)..U, MaxCore.e (β * (-t))) * (1 : ℂ) := fun β => by
          rw [hJ_eq β]; dsimp [A3]; ring
        simp_rw [hassoc4]
        rw [h1_pull_and_swap (A := A3) (B := fun _ => (1 : ℂ)) hA3 continuous_const hneg_cont]
        have hinner : ∀ t : ℝ,
            (∫ β in (-δ)..δ, (A3 β * MaxCore.e (β * (-t))) * (1 : ℂ)) =
              ((2 * δ * Real.sinc (2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - t)) : ℝ) : ℂ) := by
          intro t
          have heq : ∀ β : ℝ, (A3 β * MaxCore.e (β * (-t))) * (1 : ℂ) =
              MaxCore.e (β * (h1_Φ P x₁ x₂ x₃ - t)) := fun β => by
            dsimp [A3, A2, A1, h1_Φ]
            rw [mul_one, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
            congr 1; ring
          simp_rw [heq]
          exact h1_integral_e_symm_sinc δ (h1_Φ P x₁ x₂ x₃ - t) hδ_pos
        simp_rw [hinner]
        exact intervalIntegral.integral_ofReal
      rw [hstep3, intervalIntegral.integral_ofReal]
    rw [hstep2, intervalIntegral.integral_ofReal]
  rw [hstep1, intervalIntegral.integral_ofReal]

private noncomputable def h1_G1 (a b : ℝ) (g : ℝ → ℝ) (P : MaxCore.QuadParams) (u : ℝ) : ℝ :=
  ∫ x₃ in a..b, g (u + P.trip.f P.b₃ x₃)

private noncomputable def h1_G2 (a b : ℝ) (g : ℝ → ℝ) (P : MaxCore.QuadParams) (v : ℝ) : ℝ :=
  ∫ x₂ in a..b, h1_G1 a b g P (v + P.trip.f P.b₂ x₂)

private theorem h1_triple_lower {a b c : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (P : MaxCore.QuadParams)
    (hlow : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      c ≤ g (h1_Φ P x₁ x₂ x₃)) :
    c * (b - a) ^ 3 ≤
      ∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
  have hf1 : Continuous (P.f P.b₁) := by unfold MaxCore.QuadParams.f; fun_prop
  have hf2 : Continuous (P.trip.f P.b₂) := by unfold MaxCore.QuadParams.f; fun_prop
  have hf3 : Continuous (P.trip.f P.b₃) := by unfold MaxCore.QuadParams.f; fun_prop
  have hG1 : Continuous (h1_G1 a b g P) := by
    unfold h1_G1
    exact h1_cont_paramR (fun u x₃ => g (u + P.trip.f P.b₃ x₃))
      (hg.comp (continuous_fst.add (hf3.comp continuous_snd))) a b
  have hG2 : Continuous (h1_G2 a b g P) := by
    unfold h1_G2
    exact h1_cont_paramR (fun v x₂ => h1_G1 a b g P (v + P.trip.f P.b₂ x₂))
      (hG1.comp (continuous_fst.add (hf2.comp continuous_snd))) a b
  have hc1 : Continuous (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
    have heq : (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
        fun x₁ : ℝ => h1_G2 a b g P ((P.c : ℝ) + P.f P.b₁ x₁) := by
      ext x₁; rfl
    rw [heq]
    exact hG2.comp (continuous_const.add hf1)
  have hlow3 : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b,
      c * (b - a) ≤ ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂
    have hcont : Continuous (fun x₃ : ℝ => g (h1_Φ P x₁ x₂ x₃)) := by
      unfold h1_Φ
      exact hg.comp (continuous_const.add hf3)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c))
      (hcont.intervalIntegrable a b)
      (fun x₃ hx₃ => hlow x₁ hx₁ x₂ hx₂ x₃ hx₃)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    linarith
  have hlow2 : ∀ x₁ ∈ Icc a b,
      c * (b - a) ^ 2 ≤ ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁
    have hcont : Continuous (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
      have heq : (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
          fun x₂ : ℝ => h1_G1 a b g P ((P.c : ℝ) + P.f P.b₁ x₁ + P.trip.f P.b₂ x₂) := by
        ext x₂; rfl
      rw [heq]
      exact hG1.comp (continuous_const.add hf2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c * (b - a)))
      (hcont.intervalIntegrable a b)
      (fun x₂ hx₂ => hlow3 x₁ hx₁ x₂ hx₂)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    nlinarith
  have hm1 := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := c * (b - a) ^ 2))
    (hc1.intervalIntegrable a b)
    (fun x₁ hx₁ => hlow2 x₁ hx₁)
  rw [intervalIntegral.integral_const] at hm1
  simp only [smul_eq_mul] at hm1
  nlinarith

theorem archMain_real_and_lower (P : MaxCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re := by
  let Bnat : ℕ := P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs
  let T0 : ℕ := max 2 (Bnat + 1)
  refine Filter.eventually_atTop.mpr ⟨T0, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left 2 (Bnat + 1)).trans hT
  have hTB : Bnat + 1 ≤ T := (le_max_right 2 (Bnat + 1)).trans hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hT2)
  have hL_ge1 : 1 ≤ MaxCore.L T := by
    unfold MaxCore.L
    have h4 : Real.exp 1 ≤ 2 * (T : ℝ) := by
      have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        linarith
      exact h1_exp_one_le_four.trans h2T
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hL20_ge1 : 1 ≤ (MaxCore.L T) ^ 20 := one_le_pow₀ hL_ge1
  let δ : ℝ := MaxCore.Δ T
  have hδ_pos : 0 < δ := by
    dsimp [δ, MaxCore.Δ]
    exact div_pos (lt_of_lt_of_le zero_lt_one hL20_ge1) (sq_pos_of_pos hTR_pos)
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let U : ℝ := ((P.U T : ℕ) : ℝ)
  rw [h1_archMain_eq P T hδ_pos]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have hK_low : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      (1 / 5 : ℝ) ≤ h1_K δ U (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    have hbnd := h1_box_bounds P T hT2 hTB hx₁ hx₂ hx₃
    have hΦ_ge : a ^ 2 ≤ h1_Φ P x₁ x₂ x₃ := hbnd.1
    have hU_sub_ge : a ^ 2 ≤ U - h1_Φ P x₁ x₂ x₃ := hbnd.2
    have hδa2 : 1 ≤ δ * a ^ 2 := by
      dsimp [δ, a, MaxCore.Δ]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hTR_pos).ne']
      exact hL20_ge1
    have hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * h1_Φ P x₁ x₂ x₃ := by
      have h1 : δ * a ^ 2 ≤ δ * h1_Φ P x₁ x₂ x₃ := mul_le_mul_of_nonneg_left hΦ_ge hδ_pos.le
      nlinarith [Real.pi_pos, hδa2, h1]
    have hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - h1_Φ P x₁ x₂ x₃) := by
      have h1 : δ * a ^ 2 ≤ δ * (U - h1_Φ P x₁ x₂ x₃) := mul_le_mul_of_nonneg_left hU_sub_ge hδ_pos.le
      nlinarith [Real.pi_pos, hδa2, h1]
    exact h1_kernel_lower hδ_pos hv1 hv2
  have htri := h1_triple_lower hab (h1_cont_K δ U) P hK_low
  have hba : b - a = (T : ℝ) := by dsimp [a, b]; ring
  rw [hba] at htri
  exact htri

end MaxTrack1
