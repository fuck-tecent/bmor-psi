import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Weights

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Extract.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27
open MeasureTheory Set Filter
open scoped BigOperators Interval

private theorem h1_e_add (s t : ℝ) :
    Q27MaxCore.e (s + t) = Q27MaxCore.e s * Q27MaxCore.e t := by
  unfold Q27MaxCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => Q27MaxCore.e (k * α)) := by
  unfold Q27MaxCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_integral_e_int_ne_zero (a : ℝ) (m : ℤ) (hm : m ≠ 0) :
    (∫ α in a..(a + 1), Q27MaxCore.e ((m : ℝ) * α)) = 0 := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hω : ω ≠ 0 := by
    dsimp [ω]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hm
  have hderiv : ∀ α ∈ uIcc a (a + 1),
      HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Q27MaxCore.e ((m : ℝ) * α)) α := by
    intro α _
    have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) α :=
      ((hasDerivAt_id α).ofReal_comp).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω) α :=
      (h1.cexp).div_const ω
    have heq : Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω = Q27MaxCore.e ((m : ℝ) * α) := by
      rw [mul_one, mul_div_cancel_right₀ _ hω]
      unfold Q27MaxCore.e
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

private theorem extract_weight (P : Q27MaxCore.QuadParams) {T : ℕ}
    (hpos : 0 < (P.Rcount T).re) :
    ∃ x₁ x₂ x₃ : ℤ, P.w T (P.FInt x₁ x₂ x₃) ≠ 0 := by
  by_contra hno
  let I : Finset ℤ := Finset.Ioc (T : ℤ) (2 * (T : ℤ))
  let Pr : Finset ℤ := Finset.Icc 0 (P.U T : ℤ)
  let a : ℝ := -2 * Q27MaxCore.Δ T
  have hb : 1 - 2 * Q27MaxCore.Δ T = a + 1 := by dsimp [a]; ring
  have hexp : ∀ α : ℝ, P.integrand T α =
      ∑ p ∈ Pr, ∑ x₃ ∈ I, ∑ x₂ ∈ I, ∑ x₁ ∈ I,
        P.w T p *
          Q27MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold Q27MaxCore.QuadParams.integrand Q27MaxCore.QuadParams.S Q27MaxCore.QuadParams.Psum
    change Q27MaxCore.e ((P.c : ℝ) * α) *
        (∑ t ∈ I, Q27MaxCore.e (α * (P.fInt P.b₁ t : ℝ))) *
        (∑ t ∈ I, Q27MaxCore.e (α * (P.trip.fInt P.b₂ t : ℝ))) *
        (∑ t ∈ I, Q27MaxCore.e (α * (P.trip4.fInt P.b₃ t : ℝ))) *
        (∑ p ∈ Pr, P.w T p * Q27MaxCore.e (-(p : ℝ) * α)) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₃ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₂ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₁ _ => ?_
    have he : Q27MaxCore.e ((P.c : ℝ) * α) *
        Q27MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
        Q27MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
        Q27MaxCore.e (α * (P.trip4.fInt P.b₃ x₃ : ℝ)) *
        (P.w T p * Q27MaxCore.e (-(p : ℝ) * α)) =
        P.w T p * (Q27MaxCore.e ((P.c : ℝ) * α) *
          Q27MaxCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
          Q27MaxCore.e (α * (P.trip.fInt P.b₂ x₂ : ℝ)) *
          Q27MaxCore.e (α * (P.trip4.fInt P.b₃ x₃ : ℝ)) *
          Q27MaxCore.e (-(p : ℝ) * α)) := by ring
    rw [he, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
    congr 2
    unfold Q27MaxCore.QuadParams.FInt
    push_cast
    ring
  have hterm_cont : ∀ (x₁ x₂ x₃ : ℤ) (p : ℤ),
      Continuous (fun α : ℝ => P.w T p *
        Q27MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) := by
    intro x₁ x₂ x₃ p
    exact continuous_const.mul
      (h1_cont_e_mul ((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ))
  have hterm_zero : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I, ∀ p ∈ Pr,
      (∫ α in a..(a + 1), P.w T p *
        Q27MaxCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) = 0 := by
    intro x₁ _ x₂ _ x₃ _ p hpPr

    by_cases hw : P.w T p = 0
    · simp [hw]
    have hne : P.FInt x₁ x₂ x₃ - (p : ℤ) ≠ 0 := by
      intro hsub
      have heq : P.FInt x₁ x₂ x₃ = p := sub_eq_zero.mp hsub
      exact hno ⟨x₁, x₂, x₃, by rwa [heq]⟩
    rw [intervalIntegral.integral_const_mul, h1_integral_e_int_ne_zero a _ hne, mul_zero]
  have hRzero : P.Rcount T = 0 := by
    unfold Q27MaxCore.QuadParams.Rcount
    change (∫ α in a..(1 - 2 * Q27MaxCore.Δ T), P.integrand T α) = 0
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

private theorem recover_pair (P : Params) {T : ℕ} {s : ℤ} (hw : P.ww T s ≠ 0) :
    ∃ t ∈ Ts T, ∃ n ∈ P.Ns T, P.freq n t = s ∧ P.mass n t ≠ 0 := by
  by_contra hno
  apply hw
  unfold Params.ww
  have hz : (∑ t ∈ Ts T, ∑ n ∈ P.Ns T, if P.freq n t = s then P.mass n t else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun n hn => ?_
    split
    · next hf =>
        by_contra hm
        exact hno ⟨t,ht,n,hn,hf,hm⟩
    · rfl
  rw [hz, zero_div]

theorem extract (P : Params) {T : ℕ} (h : Ready P T)
    (hpos : 0 < (P.poly.Rcount T).re) : Success P := by
  obtain ⟨x,y,z,hw⟩ := extract_weight P.poly hpos
  obtain ⟨t,ht,n,hn,hf,hm⟩ := recover_pair P (T := T) (s := P.poly.FInt x y z) hw
  have he : P.F x y z t = (n:ℤ) := by
    simp only [Params.freq, Params.poly, Params.plan, Params.g, Q27MaxCore.QuadParams.FInt,
      Q27MaxCore.QuadParams.fInt, Q27MaxCore.QuadParams.c, Q27MaxCore.QuadParams.b₁,
      Q27MaxCore.QuadParams.trip, Q27MaxCore.QuadParams.trip4, Q27MaxCore.QuadParams.A] at hf
    unfold Params.F
    linear_combination -hf
  have hpn : (P.pn n).natAbs.Prime := by
    by_contra hp
    exact hm (by simp [Params.mass, θ, hp])
  have hpt : (P.pt n t).natAbs.Prime := by
    by_contra hp
    exact hm (by simp [Params.mass, θ, hp])
  obtain ⟨hn₁, hn₂⟩ := h.size n hn t ht
  refine ⟨x,y,z,t,?_⟩
  unfold Params.left Params.right
  rw [he]
  exact ⟨hn₁.1, hpn, hn₂.1, hpt⟩

end Q27
