import Conjectures.Goldbach.AgfQuatOneThreeMaximalAllspaceUniversalConjecture.Core

open scoped BigOperators

namespace MaxTrack2

open MaxCore Finset

private lemma h2_e_zero : e 0 = 1 := by
  simp [e]

private lemma h2_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

private lemma h2_e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, h2_e_add]

private lemma h2_e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma h2_e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [h2_e_add, h2_e_int, mul_one]

private lemma h2_e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

private lemma h2_e_conj (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma h2_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma h2_continuous_e : Continuous e := by
  unfold e
  fun_prop

private lemma h2_continuous_finset_sum {ι α E : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i t hi ih =>
    have hfi : Continuous (f i) := hf i (mem_insert_self i t)
    have hft : Continuous (fun a => ∑ j ∈ t, f j a) :=
      ih (fun j hj => hf j (mem_insert_of_mem hj))
    have hsum : (fun a => ∑ j ∈ insert i t, f j a) = fun a => f i a + ∑ j ∈ t, f j a := by
      funext a
      exact sum_insert hi
    rw [hsum]
    exact continuous_add.comp (hfi.prodMk hft)

private lemma h2_continuous_S (P : QuadParams) (b : ℤ) (T : ℕ) : Continuous (P.S b T) := by
  unfold QuadParams.S
  refine h2_continuous_finset_sum _ (fun t _ => ?_)
  exact h2_continuous_e.comp (continuous_id.mul continuous_const)

private lemma h2_continuous_Psum (P : QuadParams) (T : ℕ) : Continuous (P.Psum T) := by
  unfold QuadParams.Psum
  refine h2_continuous_finset_sum _ (fun p _ => ?_)
  exact continuous_const.mul (h2_continuous_e.comp (continuous_const.mul continuous_id))

private lemma h2_continuous_integrand (P : QuadParams) (T : ℕ) : Continuous (P.integrand T) := by
  unfold QuadParams.integrand
  have h0 : Continuous (fun α : ℝ => e ((P.c : ℝ) * α)) :=
    h2_continuous_e.comp (continuous_const.mul continuous_id)
  exact (((h0.mul (h2_continuous_S P P.b₁ T)).mul (h2_continuous_S P.trip P.b₂ T)).mul
    (h2_continuous_S P.trip P.b₃ T)).mul (h2_continuous_Psum P T)

private lemma h2_periodic_S (P : QuadParams) (b : ℤ) (T : ℕ) : Function.Periodic (P.S b T) 1 := by
  intro α
  unfold QuadParams.S
  refine sum_congr rfl (fun t _ => ?_)
  have h : (α + 1) * (P.fInt b t : ℝ) = α * (P.fInt b t : ℝ) + ((P.fInt b t : ℤ) : ℝ) := by
    ring
  rw [h, h2_e_add_int]

private lemma h2_periodic_Psum (P : QuadParams) (T : ℕ) : Function.Periodic (P.Psum T) 1 := by
  intro α
  unfold QuadParams.Psum
  refine sum_congr rfl (fun p _ => ?_)
  congr 1
  have h : -(p : ℝ) * (α + 1) = -(p : ℝ) * α + ((-(p : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, h2_e_add_int]

private lemma h2_integral_e_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, e ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [h2_e_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm'
    have hEq : ∀ α : ℝ, e ((m : ℝ) * α) = Complex.exp (c * (α : ℂ)) := by
      intro α
      unfold e
      congr 1
      simp only [c]
      push_cast; ring
    simp_rw [hEq]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c α := by
        simpa using ((hasDerivAt_id α).ofReal_comp.const_mul c)
      have h2 := h1.cexp.div_const c
      have h3 : Complex.exp (c * (α : ℂ)) * c / c = Complex.exp (c * (α : ℂ)) :=
        mul_div_cancel_right₀ _ hc
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← hEq 1, mul_one]
      exact h2_e_int m
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [h1, h0, sub_self]

private lemma h2_norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]

private lemma h2_integral_norm_sq_expSum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, ‖∑ x ∈ s, (w x : ℂ) * e ((g x : ℝ) * α)‖ ^ 2 =
      ∑ x ∈ s, ∑ y ∈ s, if g x = g y then w x * w y else 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ α : ℝ,
      ((‖∑ x ∈ s, (w x : ℂ) * e ((g x : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ s, ∑ y ∈ s, ((w x * w y : ℝ) : ℂ) * e (((g x - g y : ℤ) : ℝ) * α) := by
    intro α
    rw [h2_norm_sq_eq_mul_conj, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    rw [map_mul, Complex.conj_ofReal, h2_e_conj]
    have hexp : e ((g x : ℝ) * α) * e (-((g y : ℝ) * α)) = e (((g x - g y : ℤ) : ℝ) * α) := by
      rw [← h2_e_add]
      congr 1
      push_cast; ring
    calc
      (w x : ℂ) * e ((g x : ℝ) * α) * ((w y : ℂ) * e (-((g y : ℝ) * α)))
          = ((w x : ℂ) * (w y : ℂ)) * (e ((g x : ℝ) * α) * e (-((g y : ℝ) * α))) := by ring
      _ = ((w x * w y : ℝ) : ℂ) * e (((g x - g y : ℤ) : ℝ) * α) := by
          rw [hexp, Complex.ofReal_mul]
  simp_rw [hpoint]
  have hint_term : ∀ x y : ι,
      IntervalIntegrable (fun α : ℝ => ((w x * w y : ℝ) : ℂ) * e (((g x - g y : ℤ) : ℝ) * α))
        MeasureTheory.volume 0 1 := by
    intro x y
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul (h2_continuous_e.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_finsetSum, Complex.ofReal_sum]
  · refine sum_congr rfl (fun x _ => ?_)
    rw [intervalIntegral.integral_finsetSum, Complex.ofReal_sum]
    · refine sum_congr rfl (fun y _ => ?_)
      rw [intervalIntegral.integral_const_mul, h2_integral_e_int]
      by_cases hxy : g x = g y
      · simp [hxy]
      · have hsub : g x - g y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, hsub]
    · intro y _
      exact hint_term x y
  · intro x _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine h2_continuous_finset_sum _ (fun y _ => ?_)
    exact continuous_const.mul (h2_continuous_e.comp (continuous_const.mul continuous_id))

private lemma h2_cauchy_schwarz_interval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, f x ^ 2) * (∫ x in (0 : ℝ)..1, g x ^ 2) := by
  set A := ∫ x in (0 : ℝ)..1, f x ^ 2
  set B := ∫ x in (0 : ℝ)..1, f x * g x
  set C := ∫ x in (0 : ℝ)..1, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h0 : 0 ≤ ∫ x in (0 : ℝ)..1, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
    have hexp : ∀ x : ℝ, (t * f x - g x) ^ 2 = (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      intro x
      ring
    simp_rw [hexp] at h0
    have hf2 : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume 0 1 :=
      (hf.pow 2).intervalIntegrable 0 1
    have hfg : IntervalIntegrable (fun x => f x * g x) MeasureTheory.volume 0 1 :=
      (hf.mul hg).intervalIntegrable 0 1
    have hg2 : IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume 0 1 :=
      (hg.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    exact h0
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have ht := hquad ((C + 1) / (2 * B))
      rw [← hA0] at ht
      have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB]
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have ht := hquad (B / A)
    have hA_ne : A ≠ 0 := hApos.ne'
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hApos.le ht
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hA_ne]
      ring
    linarith

private lemma h2_harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hmem : k + 1 ∉ Icc 1 k := by simp
    have hset : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert hmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

private lemma h2_Psum_l2_bound (P : QuadParams) (T : ℕ) (hT : 1 ≤ T) (hV : P.V ≤ 2 * T) :
    ∫ α in (0 : ℝ)..1, ‖P.Psum T α‖ ^ 2 ≤
      9 * (P.V : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 2 := by
  set s := (Iic (P.U T)).filter Nat.Prime
  have hPeq : ∀ α : ℝ, P.Psum T α =
      ∑ p ∈ s, (Real.log (p : ℝ) : ℂ) * e (((-(p : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold QuadParams.Psum
    refine sum_congr rfl (fun p _ => ?_)
    simp [Int.cast_neg, Int.cast_natCast]
  simp_rw [hPeq]
  rw [h2_integral_norm_sq_expSum s (fun p => Real.log (p : ℝ)) (fun p => -(p : ℤ))]
  have hdiag : (∑ p ∈ s, ∑ q ∈ s, if -(p : ℤ) = -(q : ℤ) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
      ∑ p ∈ s, (Real.log (p : ℝ)) ^ 2 := by
    refine sum_congr rfl (fun p hp => ?_)
    have h1 : ∀ q ∈ s, (if -(p : ℤ) = -(q : ℤ) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
        if q = p then (Real.log (p : ℝ)) ^ 2 else 0 := by
      intro q _
      by_cases hqp : q = p
      · subst hqp
        simp [sq]
      · have hne : (-(p : ℤ)) ≠ (-(q : ℤ)) := by omega
        simp [hqp, hne]
    rw [sum_congr rfl h1, sum_ite_eq' s p]
    simp [hp]
  rw [hdiag]
  have hUpos : 1 ≤ P.U T := by
    unfold QuadParams.U
    have hVpos : 1 ≤ P.V := by unfold QuadParams.V QuadParams.A; have := P.hD; omega
    have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
    exact Nat.mul_pos hVpos hT2
  have hU_le : (P.U T : ℝ) ≤ (2 * (T : ℝ)) ^ 3 := by
    have hnat : P.U T ≤ (2 * T) ^ 3 := by
      unfold QuadParams.U
      calc
        P.V * T ^ 2 ≤ (2 * T) * (2 * T) ^ 2 := by
          gcongr
          omega
        _ = (2 * T) ^ 3 := by ring
    exact_mod_cast hnat
  have hterm : ∀ p ∈ s, (Real.log (p : ℝ)) ^ 2 ≤ (3 * L T) ^ 2 := by
    intro p hp
    have hp_mem : p ≤ P.U T ∧ p.Prime := by simpa [s] using hp
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 ≤ p := hp_mem.2.one_le
      exact_mod_cast this
    have hp_leU : (p : ℝ) ≤ (P.U T : ℝ) := by exact_mod_cast hp_mem.1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
    have hlog_le : Real.log (p : ℝ) ≤ 3 * L T := by
      have h1 : Real.log (p : ℝ) ≤ Real.log ((2 * (T : ℝ)) ^ 3) :=
        Real.log_le_log (by positivity) (hp_leU.trans hU_le)
      rw [Real.log_pow] at h1
      simpa [L] using h1
    exact pow_le_pow_left₀ hlog_nn hlog_le 2
  have hsum_le : ∑ p ∈ s, (Real.log (p : ℝ)) ^ 2 ≤ (s.card : ℝ) * (3 * L T) ^ 2 := by
    calc
      ∑ p ∈ s, (Real.log (p : ℝ)) ^ 2 ≤ ∑ _p ∈ s, (3 * L T) ^ 2 := sum_le_sum hterm
      _ = (s.card : ℝ) * (3 * L T) ^ 2 := by simp
  have hcard : s.card ≤ P.U T := by
    have hsub : s ⊆ Icc 1 (P.U T) := by
      intro p hp
      have hp_mem : p ≤ P.U T ∧ p.Prime := by simpa [s] using hp
      exact mem_Icc.mpr ⟨hp_mem.2.one_le, hp_mem.1⟩
    exact (card_le_card hsub).trans (by simp)
  have hcard_r : (s.card : ℝ) ≤ (P.V : ℝ) * (T : ℝ) ^ 2 := by
    have : (s.card : ℝ) ≤ (P.U T : ℝ) := by exact_mod_cast hcard
    simpa [QuadParams.U] using this
  calc
    ∑ p ∈ s, (Real.log (p : ℝ)) ^ 2 ≤ (s.card : ℝ) * (3 * L T) ^ 2 := hsum_le
    _ ≤ ((P.V : ℝ) * (T : ℝ) ^ 2) * (3 * L T) ^ 2 := by gcongr
    _ = 9 * (P.V : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 2 := by ring

private lemma h2_sum_divisors_sq_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ m ∈ Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) ≤
      (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
  set I := Icc 1 Y
  set S4 := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter (fun t => t.1.1 * t.1.2 * t.2.1 * t.2.2 ≤ Y)
  set D := I.sigma (fun m => m.divisors ×ˢ m.divisors)
  let φ : (Σ _m : ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x => ((Nat.gcd x.2.1 x.2.2, x.2.1 / Nat.gcd x.2.1 x.2.2),
              (x.2.2 / Nat.gcd x.2.1 x.2.2, x.1 / Nat.lcm x.2.1 x.2.2))
  have hprod_eq : ∀ x ∈ D,
      (φ x).1.1 * (φ x).1.2 * (φ x).2.1 * (φ x).2.2 = x.1 := by
    intro x hx
    rcases x with ⟨m, a, b⟩
    simp only [D, I, mem_sigma, mem_Icc, mem_product, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨hm1, _⟩, ⟨ha_dvd, _⟩, ⟨hb_dvd, _⟩⟩
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hga : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hgb : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hlcm_eq : a * (b / g) = Nat.lcm a b := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc
        g * (a * (b / g)) = a * (g * (b / g)) := by ring
        _ = a * b := by rw [hgb]
        _ = g * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
    have hlcm_dvd : Nat.lcm a b ∣ m := Nat.lcm_dvd ha_dvd hb_dvd
    show g * (a / g) * (b / g) * (m / Nat.lcm a b) = m
    rw [hga, hlcm_eq, Nat.mul_div_cancel' hlcm_dvd]
  have hmaps : Set.MapsTo φ (D : Set (Σ _m : ℕ, ℕ × ℕ)) (S4 : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro x hx
    have hpeq := hprod_eq x hx
    rcases x with ⟨m, a, b⟩
    simp only [mem_coe, D, I, mem_sigma, mem_Icc, mem_product,
      Nat.mem_divisors] at hx
    rcases hx with ⟨⟨hm1, hmY⟩, ⟨ha_dvd, _⟩, ⟨hb_dvd, _⟩⟩
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
    have ha_le : a ≤ m := Nat.le_of_dvd (by omega) ha_dvd
    have hb_le : b ≤ m := Nat.le_of_dvd (by omega) hb_dvd
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
    have hg_le : g ≤ a := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)
    have hag_pos : 0 < a / g := Nat.div_pos hg_le hg_pos
    have hbg_pos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right a b)) hg_pos
    have hlcm_dvd : Nat.lcm a b ∣ m := Nat.lcm_dvd ha_dvd hb_dvd
    have hlcm_pos : 0 < Nat.lcm a b := Nat.pos_of_dvd_of_pos hlcm_dvd (by omega)
    have hlcm_le : Nat.lcm a b ≤ m := Nat.le_of_dvd (by omega) hlcm_dvd
    have hml_pos : 0 < m / Nat.lcm a b := Nat.div_pos hlcm_le hlcm_pos
    simp only [mem_coe, S4, I, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hg_pos, le_trans hg_le (le_trans ha_le hmY)⟩,
             ⟨hag_pos, le_trans (Nat.div_le_self a g) (le_trans ha_le hmY)⟩⟩,
            ⟨⟨hbg_pos, le_trans (Nat.div_le_self b g) (le_trans hb_le hmY)⟩,
             ⟨hml_pos, le_trans (Nat.div_le_self m _) hmY⟩⟩⟩, ?_⟩
    simpa [φ] using hpeq.le.trans hmY
  have hinj : Set.InjOn φ (D : Set (Σ _m : ℕ, ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hp1 := hprod_eq x₁ hx₁
    have hp2 := hprod_eq x₂ hx₂
    rcases x₁ with ⟨m₁, a₁, b₁⟩
    rcases x₂ with ⟨m₂, a₂, b₂⟩
    dsimp only at hp1 hp2
    have hm_eq : m₁ = m₂ := by
      rw [← hp1, ← hp2, hEq]
    have h1 : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := congrArg (fun t => t.1.1) hEq
    have h2 : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.1.2) hEq
    have h3 : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.2.1) hEq
    have ha_eq : a₁ = a₂ := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂), h2, h1]
    have hb_eq : b₁ = b₂ := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂), h3, h1]
    subst hm_eq; subst ha_eq; subst hb_eq
    rfl
  have hcard_le : D.card ≤ S4.card := card_le_card_of_injOn φ hmaps hinj
  have hD_card : (D.card : ℝ) = ∑ m ∈ I, ((m.divisors.card : ℝ) ^ 2) := by
    simp only [D, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul, sq]
  have hS4_card : S4.card = ∑ u₁ ∈ I, ∑ u₂ ∈ I, ∑ u₃ ∈ I,
      (I.filter (fun u₄ => u₁ * u₂ * u₃ * u₄ ≤ Y)).card := by
    simp only [S4, card_filter, sum_product]
  have hinner : ∀ u₁ ∈ I, ∀ u₂ ∈ I, ∀ u₃ ∈ I,
      ((I.filter (fun u₄ => u₁ * u₂ * u₃ * u₄ ≤ Y)).card : ℝ) ≤
        (Y : ℝ) / ((u₁ : ℝ) * (u₂ : ℝ) * (u₃ : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ u₃ hu₃
    have h1 : 1 ≤ u₁ := (mem_Icc.mp hu₁).1
    have h2 : 1 ≤ u₂ := (mem_Icc.mp hu₂).1
    have h3 : 1 ≤ u₃ := (mem_Icc.mp hu₃).1
    set d := u₁ * u₂ * u₃
    have hd_pos : 0 < d := by positivity
    have hsub : I.filter (fun u₄ => d * u₄ ≤ Y) ⊆ Icc 1 (Y / d) := by
      intro u₄ hu₄
      simp only [mem_filter, I, mem_Icc] at hu₄ ⊢
      refine ⟨hu₄.1.1, ?_⟩
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hu₄.2)
    have hcle : (I.filter (fun u₄ => d * u₄ ≤ Y)).card ≤ Y / d :=
      (card_le_card hsub).trans (by simp)
    have hcle_r : ((I.filter (fun u₄ => d * u₄ ≤ Y)).card : ℝ) ≤ ((Y / d : ℕ) : ℝ) := by
      exact_mod_cast hcle
    have hdiv : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
    simpa [d, Nat.cast_mul] using hcle_r.trans hdiv
  have hS4_le : (S4.card : ℝ) ≤ (Y : ℝ) * (∑ u ∈ I, (1 : ℝ) / (u : ℝ)) ^ 3 := by
    rw [hS4_card]
    push_cast
    calc
      ∑ u₁ ∈ I, ∑ u₂ ∈ I, ∑ u₃ ∈ I, ((I.filter (fun u₄ => u₁ * u₂ * u₃ * u₄ ≤ Y)).card : ℝ)
          ≤ ∑ u₁ ∈ I, ∑ u₂ ∈ I, ∑ u₃ ∈ I, (Y : ℝ) / ((u₁ : ℝ) * (u₂ : ℝ) * (u₃ : ℝ)) := by
            refine sum_le_sum (fun u₁ hu₁ => sum_le_sum (fun u₂ hu₂ =>
              sum_le_sum (fun u₃ hu₃ => hinner u₁ hu₁ u₂ hu₂ u₃ hu₃)))
      _ = (Y : ℝ) * (∑ u ∈ I, (1 : ℝ) / (u : ℝ)) ^ 3 := by
            have hfact : ∀ u₁ u₂ u₃ : ℕ,
                (Y : ℝ) / ((u₁ : ℝ) * (u₂ : ℝ) * (u₃ : ℝ)) =
                  (Y : ℝ) * (((1 : ℝ) / (u₁ : ℝ)) * (((1 : ℝ) / (u₂ : ℝ)) * ((1 : ℝ) / (u₃ : ℝ)))) := by
              intro u₁ u₂ u₃
              ring
            simp_rw [hfact, ← mul_sum, ← sum_mul]
            ring
  have hharm := h2_harmonic_le_one_add_log Y hY
  have hharm_nn : 0 ≤ ∑ u ∈ I, (1 : ℝ) / (u : ℝ) :=
    sum_nonneg (fun u _ => by positivity)
  calc
    ∑ m ∈ I, ((m.divisors.card : ℝ) ^ 2) = (D.card : ℝ) := hD_card.symm
    _ ≤ (S4.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (Y : ℝ) * (∑ u ∈ I, (1 : ℝ) / (u : ℝ)) ^ 3 := hS4_le
    _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
        gcongr

private lemma h2_L_ge_two {T : ℕ} (hT : 8 ≤ T) : 2 ≤ L T := by
  unfold L
  have hexp : Real.exp 2 ≤ 2 * (T : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hT' : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_le_log (Real.exp_pos 2) hexp
  rwa [Real.log_exp] at hlog

private lemma h2_S_l4_bound (P : QuadParams) (b : ℤ) (T : ℕ)
    (hT : 8 ≤ T) (hTb : 4 * P.A + b.natAbs ≤ 2 * T) :
    ∫ α in (0 : ℝ)..1, ‖P.S b T α‖ ^ 4 ≤
      129 * ((4 * P.A + b.natAbs : ℕ) : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 3 := by
  set I := Ioc (T : ℤ) (2 * (T : ℤ))
  have hI_card : I.card = T := by
    simp only [I, Int.card_Ioc]
    omega
  have hSsq : ∀ α : ℝ, P.S b T α ^ 2 =
      ∑ p ∈ I ×ˢ I, ((1 : ℝ) : ℂ) * e (((P.fInt b p.1 + P.fInt b p.2 : ℤ) : ℝ) * α) := by
    intro α
    unfold QuadParams.S
    rw [sq, sum_mul_sum, ← sum_product']
    refine sum_congr rfl (fun p _ => ?_)
    rw [Complex.ofReal_one, one_mul, ← h2_e_add]
    congr 1
    push_cast; ring
  have hnorm4 : ∀ α : ℝ, ‖P.S b T α‖ ^ 4 =
      ‖∑ p ∈ I ×ˢ I, ((1 : ℝ) : ℂ) * e (((P.fInt b p.1 + P.fInt b p.2 : ℤ) : ℝ) * α)‖ ^ 2 := by
    intro α
    rw [← hSsq α, norm_pow]
    ring
  simp_rw [hnorm4]
  rw [h2_integral_norm_sq_expSum (I ×ˢ I) (fun _ => 1) (fun p => P.fInt b p.1 + P.fInt b p.2)]
  set K := 4 * P.A + b.natAbs
  set Y := K * T ^ 2
  have hA4 : 4 ≤ P.A := by
    unfold QuadParams.A
    have := P.hD
    omega
  have hKpos : 1 ≤ K := by omega
  have hYpos : 1 ≤ Y := Nat.mul_pos hKpos (one_le_pow₀ (show 1 ≤ T by omega))
  have hfactor : ∀ x y : ℤ, P.fInt b x - P.fInt b y = (x - y) * ((P.A : ℤ) * (x + y) + b) := by
    intro x y
    unfold QuadParams.fInt
    ring
  have hlin_pos : ∀ x ∈ I, ∀ y ∈ I, 0 < (P.A : ℤ) * (x + y) + b := by
    intro x hx y hy
    simp only [I, mem_Ioc] at hx hy
    have hb_ge : -(b.natAbs : ℤ) ≤ b := by
      rcases Int.natAbs_eq b with h | h <;> omega
    have hxy : 2 * (T : ℤ) < x + y := by omega
    have hTb_z : 4 * (P.A : ℤ) + (b.natAbs : ℤ) ≤ 2 * (T : ℤ) := by exact_mod_cast hTb
    have hA4_z : (4 : ℤ) ≤ (P.A : ℤ) := by exact_mod_cast hA4
    nlinarith
  have hlin_le : ∀ x ∈ I, ∀ y ∈ I, (P.A : ℤ) * (x + y) + b ≤ (K : ℤ) * (T : ℤ) := by
    intro x hx y hy
    simp only [I, mem_Ioc] at hx hy
    have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have hxy : x + y ≤ 4 * (T : ℤ) := by omega
    have hK_eq : (K : ℤ) = 4 * (P.A : ℤ) + (b.natAbs : ℤ) := by omega
    nlinarith
  have hdiff_bound : ∀ x ∈ I, ∀ y ∈ I, |P.fInt b x - P.fInt b y| ≤ (Y : ℤ) := by
    intro x hx y hy
    rw [hfactor x y, abs_mul]
    have hlp := hlin_pos x hx y hy
    have hll := hlin_le x hx y hy
    rw [abs_of_pos hlp]
    simp only [I, mem_Ioc] at hx hy
    have hxy_abs : |x - y| ≤ (T : ℤ) := by
      rw [abs_le]
      omega
    have hY_eq : (Y : ℤ) = (K : ℤ) * (T : ℤ) * (T : ℤ) := by
      simp only [Y]
      push_cast; ring
    nlinarith
  let cnt : ℤ → ℕ := fun d => ((I ×ˢ I).filter (fun p => P.fInt b p.1 - P.fInt b p.2 = d)).card
  have hsum_eq_cnt : (∑ p ∈ I ×ˢ I, ∑ q ∈ I ×ˢ I,
      if P.fInt b p.1 + P.fInt b p.2 = P.fInt b q.1 + P.fInt b q.2 then (1 : ℝ) * 1 else 0) =
      ∑ d ∈ Icc (-(Y : ℤ)) (Y : ℤ), ((cnt d : ℝ) ^ 2) := by
    set E := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
      (fun r => P.fInt b r.1.1 + P.fInt b r.1.2 = P.fInt b r.2.1 + P.fInt b r.2.2)
    have hnat : E.card = ∑ d ∈ Icc (-(Y : ℤ)) (Y : ℤ), cnt d * cnt d := by
      set E' := ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter
        (fun r => P.fInt b r.1.1 - P.fInt b r.1.2 = P.fInt b r.2.1 - P.fInt b r.2.2)
      have hEE' : E.card = E'.card := by
        refine card_nbij (fun r => ((r.1.1, r.2.1), (r.2.2, r.1.2))) ?_ ?_ ?_
        · intro r hr
          simp only [mem_coe, E, E', mem_filter, mem_product] at hr ⊢
          refine ⟨⟨⟨hr.1.1.1, hr.1.2.1⟩, ⟨hr.1.2.2, hr.1.1.2⟩⟩, ?_⟩
          omega
        · intro r₁ _ r₂ _ hEq
          rcases r₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
          rcases r₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
          simp only [Prod.mk.injEq] at hEq ⊢
          tauto
        · intro r hr
          simp only [mem_coe, E', mem_filter, mem_product] at hr
          refine ⟨((r.1.1, r.2.2), (r.1.2, r.2.1)), ?_, by simp⟩
          simp only [mem_coe, E, mem_filter, mem_product]
          refine ⟨⟨⟨hr.1.1.1, hr.1.2.2⟩, ⟨hr.1.1.2, hr.1.2.1⟩⟩, ?_⟩
          omega
      rw [hEE']
      have hmaps : ∀ r ∈ E', P.fInt b r.1.1 - P.fInt b r.1.2 ∈ Icc (-(Y : ℤ)) (Y : ℤ) := by
        intro r hr
        simp only [E', mem_filter, mem_product] at hr
        rw [mem_Icc]
        exact abs_le.mp (hdiff_bound r.1.1 hr.1.1.1 r.1.2 hr.1.1.2)
      rw [card_eq_sum_card_fiberwise hmaps]
      refine sum_congr rfl (fun d _ => ?_)
      have hfib : E'.filter (fun r => P.fInt b r.1.1 - P.fInt b r.1.2 = d) =
          ((I ×ˢ I).filter (fun p => P.fInt b p.1 - P.fInt b p.2 = d)) ×ˢ
          ((I ×ˢ I).filter (fun p => P.fInt b p.1 - P.fInt b p.2 = d)) := by
        ext r
        simp only [E', mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hd⟩
          exact ⟨⟨h1, hd⟩, ⟨h2, heq.symm.trans hd⟩⟩
        · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
          exact ⟨⟨⟨h1, h2⟩, hd1.trans hd2.symm⟩, hd1⟩
      rw [hfib, card_product]
    have hlhs : (∑ p ∈ I ×ˢ I, ∑ q ∈ I ×ˢ I,
        if P.fInt b p.1 + P.fInt b p.2 = P.fInt b q.1 + P.fInt b q.2 then (1 : ℝ) * 1 else 0) =
        (E.card : ℝ) := by
      simp only [E, card_filter, sum_product, mul_one, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    rw [hlhs, hnat]
    push_cast
    simp_rw [sq]
  rw [hsum_eq_cnt]
  have hcnt0 : cnt 0 = T := by
    have hset : (I ×ˢ I).filter (fun p => P.fInt b p.1 - P.fInt b p.2 = 0) =
        I.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, h0⟩
        rw [hfactor x y] at h0
        have hlp := (hlin_pos x hx y hy).ne'
        have hxy : x - y = 0 := (mul_eq_zero.mp h0).resolve_right hlp
        exact ⟨x, hx, rfl, by omega⟩
      · rintro ⟨z, hz, rfl, rfl⟩
        exact ⟨⟨hz, hz⟩, sub_self _⟩
    dsimp only [cnt]
    rw [hset, card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), hI_card]
  have hcnt_neg : ∀ m : ℕ, cnt (-(m : ℤ)) = cnt (m : ℤ) := by
    intro m
    refine card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2]; omega, by simp⟩
  have hcnt_pos : ∀ m : ℕ, 1 ≤ m → cnt (m : ℤ) ≤ m.divisors.card := by
    intro m hm
    let ψ : ℤ × ℤ → ℕ := fun p => (p.1 - p.2).toNat
    refine card_le_card_of_injOn ψ ?_ ?_
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product, Nat.mem_divisors] at hp ⊢
      have hfac := hfactor p.1 p.2
      rw [hp.2] at hfac
      have hlp := hlin_pos p.1 hp.1.1 p.2 hp.1.2
      have hsub_pos : 0 < p.1 - p.2 := by nlinarith
      have hcast : ((p.1 - p.2).toNat : ℤ) = p.1 - p.2 := Int.toNat_of_nonneg hsub_pos.le
      refine ⟨?_, by omega⟩
      have hdvd_int : ((ψ p : ℕ) : ℤ) ∣ (m : ℤ) := by
        refine ⟨(P.A : ℤ) * (p.1 + p.2) + b, ?_⟩
        dsimp [ψ]
        rw [hcast]
        exact hfac
      exact Int.ofNat_dvd.mp hdvd_int
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
      have hf1 := hfactor p₁.1 p₁.2
      have hf2 := hfactor p₂.1 p₂.2
      rw [hp₁.2] at hf1
      rw [hp₂.2] at hf2
      have hlp1 := hlin_pos p₁.1 hp₁.1.1 p₁.2 hp₁.1.2
      have hlp2 := hlin_pos p₂.1 hp₂.1.1 p₂.2 hp₂.1.2
      have hs1 : 0 < p₁.1 - p₁.2 := by nlinarith
      have hs2 : 0 < p₂.1 - p₂.2 := by nlinarith
      have hsub_eq : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        have h1 : ((ψ p₁ : ℕ) : ℤ) = p₁.1 - p₁.2 := Int.toNat_of_nonneg hs1.le
        have h2 : ((ψ p₂ : ℕ) : ℤ) = p₂.1 - p₂.2 := Int.toNat_of_nonneg hs2.le
        omega
      have hlin_eq : (P.A : ℤ) * (p₁.1 + p₁.2) + b = (P.A : ℤ) * (p₂.1 + p₂.2) + b := by
        have : (p₁.1 - p₁.2) * ((P.A : ℤ) * (p₁.1 + p₁.2) + b) =
            (p₁.1 - p₁.2) * ((P.A : ℤ) * (p₂.1 + p₂.2) + b) := by
          rw [← hf1, hsub_eq, ← hf2]
        exact mul_left_cancel₀ hs1.ne' this
      have hsum_eq : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by nlinarith
      rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
      simp only [Prod.mk.injEq]
      omega
  have hsplit : ∑ d ∈ Icc (-(Y : ℤ)) (Y : ℤ), ((cnt d : ℝ) ^ 2) =
      ((cnt 0 : ℝ) ^ 2) + 2 * ∑ m ∈ Icc 1 Y, ((cnt (m : ℤ) : ℝ) ^ 2) := by
    have hunion : Icc (-(Y : ℤ)) (Y : ℤ) =
        insert 0 (((Icc 1 Y).image (fun m : ℕ => (m : ℤ))) ∪
                  ((Icc 1 Y).image (fun m : ℕ => -(m : ℤ)))) := by
      ext d
      simp only [mem_Icc, mem_insert, mem_union, mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy d 0 with hd | rfl | hd
        · right; right
          exact ⟨(-d).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left
          exact ⟨d.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
    have hdisj0 : (0 : ℤ) ∉ ((Icc 1 Y).image (fun m : ℕ => (m : ℤ))) ∪
        ((Icc 1 Y).image (fun m : ℕ => -(m : ℤ))) := by
      simp only [mem_union, mem_image, mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro m hm <;> omega
    have hdisjpm : Disjoint ((Icc 1 Y).image (fun m : ℕ => (m : ℤ)))
        ((Icc 1 Y).image (fun m : ℕ => -(m : ℤ))) := by
      rw [disjoint_left]
      intro d hd1 hd2
      simp only [mem_image, mem_Icc] at hd1 hd2
      rcases hd1 with ⟨m₁, hm₁, rfl⟩
      rcases hd2 with ⟨m₂, hm₂, heq⟩
      omega
    rw [hunion, sum_insert hdisj0, sum_union hdisjpm,
      sum_image (fun a _ b _ h => by omega),
      sum_image (fun a _ b _ h => by omega)]
    have hneg_sum : ∑ m ∈ Icc 1 Y, ((cnt (-(m : ℤ)) : ℝ) ^ 2) =
        ∑ m ∈ Icc 1 Y, ((cnt (m : ℤ) : ℝ) ^ 2) := by
      refine sum_congr rfl (fun m _ => ?_)
      rw [hcnt_neg m]
    rw [hneg_sum]
    ring
  rw [hsplit, hcnt0]
  have hsum_div : ∑ m ∈ Icc 1 Y, ((cnt (m : ℤ) : ℝ) ^ 2) ≤
      (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := by
    calc
      ∑ m ∈ Icc 1 Y, ((cnt (m : ℤ) : ℝ) ^ 2)
          ≤ ∑ m ∈ Icc 1 Y, ((m.divisors.card : ℝ) ^ 2) := by
            refine sum_le_sum (fun m hm => ?_)
            have hle : (cnt (m : ℤ) : ℝ) ≤ (m.divisors.card : ℝ) := by
              exact_mod_cast hcnt_pos m (mem_Icc.mp hm).1
            exact pow_le_pow_left₀ (by positivity) hle 2
      _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3 := h2_sum_divisors_sq_le Y hYpos
  have hL2 : 2 ≤ L T := h2_L_ge_two hT
  have hY_le : (Y : ℝ) ≤ (2 * (T : ℝ)) ^ 3 := by
    have hnat : Y ≤ (2 * T) ^ 3 := by
      calc
        K * T ^ 2 ≤ (2 * T) * (2 * T) ^ 2 := by
          gcongr
          omega
        _ = (2 * T) ^ 3 := by ring
    exact_mod_cast hnat
  have hlogY : 1 + Real.log (Y : ℝ) ≤ 4 * L T := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log ((2 * (T : ℝ)) ^ 3) :=
      Real.log_le_log (by positivity) hY_le
    rw [Real.log_pow] at h1
    have h2 : Real.log (Y : ℝ) ≤ 3 * L T := by simpa [L] using h1
    linarith
  have hlogY_nn : 0 ≤ 1 + Real.log (Y : ℝ) := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hYpos
    linarith [Real.log_nonneg this]
  have hcube : (1 + Real.log (Y : ℝ)) ^ 3 ≤ 64 * (L T) ^ 3 := by
    calc
      (1 + Real.log (Y : ℝ)) ^ 3 ≤ (4 * L T) ^ 3 := pow_le_pow_left₀ hlogY_nn hlogY 3
      _ = 64 * (L T) ^ 3 := by ring
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
  have hL3_ge1 : (1 : ℝ) ≤ (L T) ^ 3 := one_le_pow₀ (by linarith)
  have hY_cast : (Y : ℝ) = (K : ℝ) * (T : ℝ) ^ 2 := by
    simp only [Y]
    push_cast; ring
  have hT2_le : (T : ℝ) ^ 2 ≤ (K : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) * (L T) ^ 3 := by nlinarith
    nlinarith [sq_nonneg (T : ℝ)]
  calc
    (T : ℝ) ^ 2 + 2 * ∑ m ∈ Icc 1 Y, ((cnt (m : ℤ) : ℝ) ^ 2)
        ≤ (T : ℝ) ^ 2 + 2 * ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ 3) := by linarith
    _ ≤ (T : ℝ) ^ 2 + 2 * ((Y : ℝ) * (64 * (L T) ^ 3)) := by gcongr
    _ = (T : ℝ) ^ 2 + 128 * (K : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 3 := by rw [hY_cast]; ring
    _ ≤ 129 * (K : ℝ) * (T : ℝ) ^ 2 * (L T) ^ 3 := by linarith

private noncomputable def h2_distZ (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

private lemma h2_distZ_nonneg (t : ℝ) : 0 ≤ h2_distZ t :=
  abs_nonneg _

private lemma h2_distZ_le_half (t : ℝ) : h2_distZ t ≤ 1 / 2 :=
  abs_sub_round t

private lemma h2_distZ_le_abs_sub_int (t : ℝ) (z : ℤ) : h2_distZ t ≤ |t - (z : ℝ)| :=
  round_le t z

private lemma h2_distZ_add_le (x y : ℝ) : h2_distZ (x + y) ≤ h2_distZ x + h2_distZ y := by
  calc
    h2_distZ (x + y) ≤ |(x + y) - (((round x + round y : ℤ) : ℝ))| := h2_distZ_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

private lemma h2_distZ_neg (x : ℝ) : h2_distZ (-x) = h2_distZ x := by
  apply le_antisymm
  · calc
      h2_distZ (-x) ≤ |-x - (((-round x : ℤ) : ℝ))| := h2_distZ_le_abs_sub_int _ _
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = h2_distZ x := abs_neg _
  · calc
      h2_distZ x ≤ |x - (((-round (-x) : ℤ) : ℝ))| := h2_distZ_le_abs_sub_int _ _
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = h2_distZ (-x) := abs_neg _

private lemma h2_distZ_div_ge {r : ℤ} {q : ℕ} (hq : 0 < q) (hnd : ¬ ((q : ℤ) ∣ r)) :
    (1 : ℝ) / (q : ℝ) ≤ h2_distZ ((r : ℝ) / (q : ℝ)) := by
  set z := round ((r : ℝ) / (q : ℝ))
  have hne : r - (q : ℤ) * z ≠ 0 := by
    intro h0
    apply hnd
    exact ⟨z, by omega⟩
  have h1 : (1 : ℤ) ≤ |r - (q : ℤ) * z| := Int.one_le_abs hne
  have h1r : (1 : ℝ) ≤ |(r : ℝ) - (q : ℝ) * (z : ℝ)| := by exact_mod_cast h1
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_le_iff₀ hqpos]
  calc
    (1 : ℝ) ≤ |(r : ℝ) - (q : ℝ) * (z : ℝ)| := h1r
    _ = |((r : ℝ) / (q : ℝ) - (z : ℝ)) * (q : ℝ)| := by
        congr 1
        field_simp [hqpos.ne']
    _ = h2_distZ ((r : ℝ) / (q : ℝ)) * (q : ℝ) := by
        rw [abs_mul, abs_of_pos hqpos]
        rfl

private lemma h2_norm_e_sub_one (t : ℝ) : 4 * h2_distZ t ≤ ‖e t - 1‖ := by
  set u := t - (round t : ℝ)
  have ht_eq : t = u + (round t : ℝ) := by ring
  rw [ht_eq, h2_e_add_int]
  set z : ℂ := ((Real.pi * u : ℝ) : ℂ) * Complex.I
  have hexp_eq : e u - 1 = Complex.exp z * (Complex.exp z - Complex.exp (-z)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 1
    unfold e
    congr 1
    simp only [z]
    push_cast; ring
  have hdiff : Complex.exp z - Complex.exp (-z) = (2 * Real.sin (Real.pi * u) : ℝ) * Complex.I := by
    have h1 : Complex.exp z = Complex.cos (Real.pi * u) + Complex.sin (Real.pi * u) * Complex.I := by
      simpa [z] using Complex.exp_mul_I (Real.pi * u : ℂ)
    have h2 : Complex.exp (-z) = Complex.cos (Real.pi * u) - Complex.sin (Real.pi * u) * Complex.I := by
      have : -z = ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I := by simp [z]
      rw [this, Complex.exp_mul_I]
      simp [sub_eq_add_neg]
    rw [h1, h2]
    push_cast; ring
  have hnorm_eq : ‖e u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    rw [hexp_eq, hdiff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  rw [hnorm_eq]
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hu_lo : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu_le).1
  have hu_hi : u ≤ 1 / 2 := (abs_le.mp hu_le).2
  have hpu_nn : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hpu_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu)
        (by nlinarith [Real.pi_pos])
    · have hsn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      rw [abs_of_neg hu]
      have hneg : Real.sin (Real.pi * (-u)) = -Real.sin (Real.pi * u) := by
        rw [mul_neg, Real.sin_neg]
      rw [hneg] at hsn ⊢
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have hjordan := Real.mul_le_sin hpu_nn hpu_le
  have h4 : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by
    field_simp [Real.pi_ne_zero]
    ring
  have hdist : h2_distZ (u + (round t : ℝ)) = |u| := by
    rw [← ht_eq]
    rfl
  rw [hdist]
  linarith

private noncomputable def h2_geomBound (T : ℕ) (θ : ℝ) : ℝ :=
  if h2_distZ θ = 0 then (T : ℝ) else min (T : ℝ) (1 / (2 * h2_distZ θ))

private lemma h2_geomBound_nonneg (T : ℕ) (θ : ℝ) : 0 ≤ h2_geomBound T θ := by
  unfold h2_geomBound
  split_ifs
  · positivity
  · exact le_min (by positivity) (by have := h2_distZ_nonneg θ; positivity)

private lemma h2_geomBound_le_T (T : ℕ) (θ : ℝ) : h2_geomBound T θ ≤ (T : ℝ) := by
  unfold h2_geomBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma h2_geomBound_le_inv {T : ℕ} {θ r : ℝ} (hr : 0 < r) (hθ : r ≤ h2_distZ θ) :
    h2_geomBound T θ ≤ 1 / (2 * r) := by
  unfold h2_geomBound
  have hne : h2_distZ θ ≠ 0 := by linarith
  simp only [hne, ite_false]
  refine (min_le_right _ _).trans ?_
  gcongr

private lemma h2_norm_geom_sum_le (T N : ℕ) (hN : N ≤ T) (θ : ℝ) :
    ‖∑ m ∈ range N, e ((m : ℝ) * θ)‖ ≤ h2_geomBound T θ := by
  have htriv : ‖∑ m ∈ range N, e ((m : ℝ) * θ)‖ ≤ (T : ℝ) := by
    calc
      ‖∑ m ∈ range N, e ((m : ℝ) * θ)‖
          ≤ ∑ m ∈ range N, ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [h2_norm_e]
      _ ≤ (T : ℝ) := by exact_mod_cast hN
  unfold h2_geomBound
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hpos : 0 < h2_distZ θ := lt_of_le_of_ne (h2_distZ_nonneg θ) (Ne.symm h0)
    have hden_ge : 4 * h2_distZ θ ≤ ‖e θ - 1‖ := h2_norm_e_sub_one θ
    have hne1 : e θ ≠ 1 := by
      intro heq
      rw [heq, sub_self, norm_zero] at hden_ge
      linarith
    have hpow : ∑ m ∈ range N, e ((m : ℝ) * θ) = ∑ m ∈ range N, (e θ) ^ m := by
      refine sum_congr rfl (fun m _ => h2_e_nat_mul m θ)
    rw [hpow, geom_sum_eq hne1, norm_div]
    have hnum : ‖(e θ) ^ N - 1‖ ≤ 2 := by
      calc
        ‖(e θ) ^ N - 1‖ ≤ ‖(e θ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, h2_norm_e, one_pow, norm_one]; norm_num
    calc
      ‖(e θ) ^ N - 1‖ / ‖e θ - 1‖ ≤ 2 / (4 * h2_distZ θ) := by
        exact div_le_div₀ (by norm_num) hnum (by positivity) hden_ge
      _ = 1 / (2 * h2_distZ θ) := by ring

private lemma h2_weyl_differencing (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ) :
    ‖P.S b T α‖ ^ 2 ≤ (T : ℝ) + 2 * ∑ k ∈ Icc 1 (2 * P.A * T), h2_geomBound T ((k : ℝ) * α) := by
  set I := Ioc (T : ℤ) (2 * (T : ℤ))
  have hI_card : I.card = T := by
    simp only [I, Int.card_Ioc]
    omega
  set F : ℤ × ℤ → ℂ := fun p => e (α * ((P.fInt b p.1 - P.fInt b p.2 : ℤ) : ℝ))
  have hsq : ((‖P.S b T α‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ I ×ˢ I, F p := by
    rw [h2_norm_sq_eq_mul_conj]
    unfold QuadParams.S
    rw [map_sum, sum_mul_sum, ← sum_product']
    refine sum_congr rfl (fun p _ => ?_)
    rw [h2_e_conj, ← h2_e_add]
    simp only [F]
    congr 1
    push_cast; ring
  set E0 := (I ×ˢ I).filter (fun p => p.1 = p.2)
  set Epos := (I ×ˢ I).filter (fun p => p.2 < p.1)
  set Eneg := (I ×ˢ I).filter (fun p => p.1 < p.2)
  have hsplit : ∑ p ∈ I ×ˢ I, F p = (∑ p ∈ E0, F p) + (∑ p ∈ Epos, F p) + (∑ p ∈ Eneg, F p) := by
    have h1 := (sum_filter_add_sum_filter_not (I ×ˢ I) (fun p => p.1 = p.2) F).symm
    have h2 := (sum_filter_add_sum_filter_not ((I ×ˢ I).filter (fun p => ¬ p.1 = p.2))
      (fun p => p.2 < p.1) F).symm
    have hEpos_eq : ((I ×ˢ I).filter (fun p => ¬ p.1 = p.2)).filter (fun p => p.2 < p.1) = Epos := by
      ext p
      simp only [Epos, mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_gt hlt⟩, hlt⟩
    have hEneg_eq : ((I ×ˢ I).filter (fun p => ¬ p.1 = p.2)).filter (fun p => ¬ p.2 < p.1) = Eneg := by
      ext p
      simp only [Eneg, mem_filter]
      constructor
      · rintro ⟨⟨hp, hne⟩, hnot⟩; exact ⟨hp, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
      · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, ne_of_lt hlt⟩, not_lt.mpr hlt.le⟩
    rw [hEpos_eq, hEneg_eq] at h2
    rw [h1, h2, add_assoc]
  have hE0 : ∑ p ∈ E0, F p = (T : ℂ) := by
    have hset : E0 = I.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [E0, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
    rw [hset, sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
    have hterm : ∀ x ∈ I, F (x, x) = 1 := by
      intro x _
      simp [F, h2_e_zero]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, hI_card]
  have hEneg : ‖∑ p ∈ Eneg, F p‖ = ‖∑ p ∈ Epos, F p‖ := by
    have hconj_eq : ∑ p ∈ Eneg, F p = starRingEnd ℂ (∑ p ∈ Epos, F p) := by
      rw [map_sum]
      refine sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Eneg, Epos, mem_filter, mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩
      · intro p hp
        simp only [mem_coe, Epos, mem_filter, mem_product] at hp
        exact ⟨(p.2, p.1), by simp [Eneg, hp.1.1, hp.1.2, hp.2], by simp⟩
      · intro p _
        simp only [F, h2_e_conj]
        congr 1
        push_cast; ring
    rw [hconj_eq, Complex.norm_conj]
  have hEpos_sum : ∑ p ∈ Epos, F p =
      ∑ h ∈ Ico 1 T, ∑ m ∈ range (T - h),
        F (((T + 1 + m + h : ℕ) : ℤ), ((T + 1 + m : ℕ) : ℤ)) := by
    rw [sum_sigma' (Ico 1 T) (fun h => range (T - h))
      (fun h m => F (((T + 1 + m + h : ℕ) : ℤ), ((T + 1 + m : ℕ) : ℤ)))]
    symm
    refine sum_nbij (fun q => (((T + 1 + q.2 + q.1 : ℕ) : ℤ), ((T + 1 + q.2 : ℕ) : ℤ))) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_sigma, mem_Ico, mem_range,
        Epos, I, mem_filter, mem_product, mem_Ioc] at hq ⊢
      omega
    · intro q₁ _ q₂ _ hEq
      rcases q₁ with ⟨h₁, m₁⟩; rcases q₂ with ⟨h₂, m₂⟩
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at hEq ⊢
      have hm : m₁ = m₂ := by omega
      have hh : h₁ = h₂ := by omega
      subst hh; subst hm
      exact ⟨rfl, HEq.rfl⟩
    · rintro ⟨x, y⟩ hp
      simp only [mem_coe, Epos, I, mem_filter, mem_product, mem_Ioc] at hp
      refine ⟨⟨(x - y).toNat, (y - (T : ℤ) - 1).toNat⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_Ico, mem_range]
        omega
      · simp only [Prod.mk.injEq]
        omega
    · intro q _
      rfl
  have hEpos_bound : ‖∑ p ∈ Epos, F p‖ ≤
      ∑ h ∈ Ico 1 T, h2_geomBound T (((2 * P.A * h : ℕ) : ℝ) * α) := by
    rw [hEpos_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun h hh => ?_))
    have hdiff_id : ∀ m : ℕ,
        P.fInt b ((T + 1 + m + h : ℕ) : ℤ) - P.fInt b ((T + 1 + m : ℕ) : ℤ) =
          ((2 * P.A * h : ℕ) : ℤ) * (m : ℤ) +
            (2 * (P.A : ℤ) * (h : ℤ) * ((T + 1 : ℕ) : ℤ) + (P.A : ℤ) * (h : ℤ) ^ 2 + b * (h : ℤ)) := by
      intro m
      unfold QuadParams.fInt
      push_cast; ring
    set c_h : ℤ := 2 * (P.A : ℤ) * (h : ℤ) * ((T + 1 : ℕ) : ℤ) + (P.A : ℤ) * (h : ℤ) ^ 2 + b * (h : ℤ)
    have hfact : ∑ m ∈ range (T - h),
        F (((T + 1 + m + h : ℕ) : ℤ), ((T + 1 + m : ℕ) : ℤ)) =
        e (α * (c_h : ℝ)) * ∑ m ∈ range (T - h), e ((m : ℝ) * (((2 * P.A * h : ℕ) : ℝ) * α)) := by
      rw [mul_sum]
      refine sum_congr rfl (fun m _ => ?_)
      simp only [F, hdiff_id m]
      rw [← h2_e_add]
      congr 1
      push_cast; ring
    rw [hfact, norm_mul, h2_norm_e, one_mul]
    exact h2_norm_geom_sum_le T (T - h) (Nat.sub_le T h) (((2 * P.A * h : ℕ) : ℝ) * α)
  have hA_pos : 0 < P.A := by
    unfold QuadParams.A
    have := P.hD
    omega
  have hEmbed : ∑ h ∈ Ico 1 T, h2_geomBound T (((2 * P.A * h : ℕ) : ℝ) * α) ≤
      ∑ k ∈ Icc 1 (2 * P.A * T), h2_geomBound T ((k : ℝ) * α) := by
    have hinj : Function.Injective (fun h : ℕ => 2 * P.A * h) := fun x y hxy =>
      mul_left_cancel₀ (by omega) hxy
    rw [← sum_image (f := fun k : ℕ => h2_geomBound T ((k : ℝ) * α))
      (fun x _ y _ hxy => hinj hxy)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => h2_geomBound_nonneg T _)
    intro k hk
    simp only [mem_image, mem_Ico, mem_Icc] at hk ⊢
    rcases hk with ⟨h, ⟨hh1, hhT⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hnorm_lhs : ‖((‖P.S b T α‖ ^ 2 : ℝ) : ℂ)‖ = ‖P.S b T α‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖P.S b T α‖ ^ 2 = ‖((‖P.S b T α‖ ^ 2 : ℝ) : ℂ)‖ := hnorm_lhs.symm
    _ = ‖(T : ℂ) + (∑ p ∈ Epos, F p) + (∑ p ∈ Eneg, F p)‖ := by rw [hsq, hsplit, hE0]
    _ ≤ ‖(T : ℂ) + (∑ p ∈ Epos, F p)‖ + ‖∑ p ∈ Eneg, F p‖ := norm_add_le _ _
    _ ≤ ‖(T : ℂ)‖ + ‖∑ p ∈ Epos, F p‖ + ‖∑ p ∈ Eneg, F p‖ := by linarith [norm_add_le (T : ℂ) (∑ p ∈ Epos, F p)]
    _ = (T : ℝ) + 2 * ‖∑ p ∈ Epos, F p‖ := by
        rw [hEneg, Complex.norm_natCast]
        ring
    _ ≤ (T : ℝ) + 2 * ∑ h ∈ Ico 1 T, h2_geomBound T (((2 * P.A * h : ℕ) : ℝ) * α) := by
        linarith
    _ ≤ (T : ℝ) + 2 * ∑ k ∈ Icc 1 (2 * P.A * T), h2_geomBound T ((k : ℝ) * α) := by
        linarith

private noncomputable def h2_cellWeight (T q : ℕ) (m : ℤ) : ℝ :=
  if m = 0 ∨ m = -1 then (T : ℝ)
  else if 1 ≤ m then (q : ℝ) / (m : ℝ)
  else (q : ℝ) / ((-(m + 1) : ℤ) : ℝ)

private lemma h2_cellWeight_nonneg (T q : ℕ) (m : ℤ) : 0 ≤ h2_cellWeight T q m := by
  unfold h2_cellWeight
  split_ifs with h1 h2
  · positivity
  · have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℤ) < m by omega)
    positivity
  · have hm : (0 : ℝ) < ((-(m + 1) : ℤ) : ℝ) := by
      have : (0 : ℤ) < -(m + 1) := by omega
      exact_mod_cast this
    positivity

private lemma h2_block_geomBound_sum (T q k₀ : ℕ) (a : ℤ) (α : ℝ)
    (hq : 2 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ s ∈ range (q / 2), h2_geomBound T (((k₀ + s : ℕ) : ℝ) * α) ≤
      2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  set B := q / 2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let x : ℕ → ℝ := fun s =>
    (((k₀ + s : ℕ) : ℝ) * α) - (round ((((k₀ + s : ℕ) : ℝ) * α)) : ℝ)
  let cell : ℕ → ℤ := fun s => Int.floor (2 * (q : ℝ) * x s)
  have hmaps : Set.MapsTo cell (range B : Set ℕ) (Icc (-(q : ℤ)) (q : ℤ) : Set ℤ) := by
    intro s _
    simp only [mem_coe, mem_Icc]
    have hx : |x s| ≤ 1 / 2 := abs_sub_round _
    have hlo : -(1 / 2 : ℝ) ≤ x s := (abs_le.mp hx).1
    have hhi : x s ≤ 1 / 2 := (abs_le.mp hx).2
    constructor
    · rw [Int.le_floor]
      push_cast
      nlinarith
    · have hlt : 2 * (q : ℝ) * x s < (((q : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast
        nlinarith
      exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt)
  have hinj : Set.InjOn cell (range B : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    by_contra hne
    simp only [mem_coe, mem_range] at hs₁ hs₂
    set h : ℤ := (s₁ : ℤ) - (s₂ : ℤ)
    have hh_ne : h ≠ 0 := by omega
    have hh_abs_pos : 0 < h.natAbs := Int.natAbs_pos.mpr hh_ne
    have hh_abs_lt : h.natAbs < B := by omega
    have hh_twice : 2 * h.natAbs < q := by omega
    have hnd_h : ¬ (q ∣ h.natAbs) := Nat.not_dvd_of_pos_of_lt hh_abs_pos (by omega)
    have hnd_ah_nat : ¬ (q ∣ (a * h).natAbs) := by
      rw [Int.natAbs_mul]
      intro hdvd
      exact hnd_h (hcop.symm.dvd_of_dvd_mul_left hdvd)
    have hnd_ah : ¬ ((q : ℤ) ∣ a * h) := by
      intro hdvd
      exact hnd_ah_nat (Int.natCast_dvd.mp hdvd)
    have hdist_frac : (1 : ℝ) / (q : ℝ) ≤ h2_distZ (((a * h : ℤ) : ℝ) / (q : ℝ)) :=
      h2_distZ_div_ge (by omega) hnd_ah
    have hdist_err : h2_distZ ((h : ℝ) * (α - (a : ℝ) / (q : ℝ))) < 1 / (2 * (q : ℝ)) := by
      have h1 : h2_distZ ((h : ℝ) * (α - (a : ℝ) / (q : ℝ))) ≤
          |(h : ℝ) * (α - (a : ℝ) / (q : ℝ))| := by
        simpa using h2_distZ_le_abs_sub_int ((h : ℝ) * (α - (a : ℝ) / (q : ℝ))) 0
      have h2 : |(h : ℝ)| = (h.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      have h3 : (h.natAbs : ℝ) < (q : ℝ) / 2 := by
        have : (2 * h.natAbs : ℝ) < (q : ℝ) := by exact_mod_cast hh_twice
        linarith
      calc
        h2_distZ ((h : ℝ) * (α - (a : ℝ) / (q : ℝ)))
            ≤ |(h : ℝ)| * |α - (a : ℝ) / (q : ℝ)| := by rwa [abs_mul] at h1
        _ ≤ (h.natAbs : ℝ) * (1 / ((q : ℝ) ^ 2)) := by rw [h2]; gcongr
        _ < ((q : ℝ) / 2) * (1 / ((q : ℝ) ^ 2)) := by
            exact mul_lt_mul_of_pos_right h3 (by positivity)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']
    have hdist_hα : 1 / (2 * (q : ℝ)) < h2_distZ ((h : ℝ) * α) := by
      have htri : h2_distZ (((a * h : ℤ) : ℝ) / (q : ℝ)) ≤
          h2_distZ ((h : ℝ) * α) + h2_distZ (-((h : ℝ) * (α - (a : ℝ) / (q : ℝ)))) := by
        have hdecomp : ((a * h : ℤ) : ℝ) / (q : ℝ) =
            (h : ℝ) * α + -((h : ℝ) * (α - (a : ℝ) / (q : ℝ))) := by
          push_cast; ring
        rw [hdecomp]
        exact h2_distZ_add_le _ _
      rw [h2_distZ_neg] at htri
      have : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
        field_simp [hq_pos.ne']
        ring
      linarith
    have hdist_x : h2_distZ ((h : ℝ) * α) ≤ |x s₁ - x s₂| := by
      set z : ℤ := round ((((k₀ + s₁ : ℕ) : ℝ) * α)) - round ((((k₀ + s₂ : ℕ) : ℝ) * α))
      have heq : (h : ℝ) * α - (z : ℝ) = x s₁ - x s₂ := by
        simp only [h, z, x]
        push_cast; ring
      rw [← heq]
      exact h2_distZ_le_abs_sub_int _ z
    have hcell_close : |x s₁ - x s₂| < 1 / (2 * (q : ℝ)) := by
      set m := cell s₁
      have h1lo : (m : ℝ) ≤ 2 * (q : ℝ) * x s₁ := Int.floor_le _
      have h1hi : 2 * (q : ℝ) * x s₁ < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have h2lo : (m : ℝ) ≤ 2 * (q : ℝ) * x s₂ := by rw [hEq]; exact Int.floor_le _
      have h2hi : 2 * (q : ℝ) * x s₂ < (m : ℝ) + 1 := by rw [hEq]; exact Int.lt_floor_add_one _
      have habs : |2 * (q : ℝ) * (x s₁ - x s₂)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))] at habs
      exact (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mpr habs
    linarith
  have hterm : ∀ s ∈ range B,
      h2_geomBound T (((k₀ + s : ℕ) : ℝ) * α) ≤ h2_cellWeight T q (cell s) := by
    intro s _
    set m := cell s
    have hdist_eq : h2_distZ (((k₀ + s : ℕ) : ℝ) * α) = |x s| := rfl
    have hlo : (m : ℝ) ≤ 2 * (q : ℝ) * x s := Int.floor_le _
    have hhi : 2 * (q : ℝ) * x s < (m : ℝ) + 1 := Int.lt_floor_add_one _
    unfold h2_cellWeight
    split_ifs with h1 h2
    · exact h2_geomBound_le_T T _
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℤ) < m by omega)
      have hx_ge : (m : ℝ) / (2 * (q : ℝ)) ≤ h2_distZ (((k₀ + s : ℕ) : ℝ) * α) := by
        rw [hdist_eq]
        have hx_pos : (m : ℝ) / (2 * (q : ℝ)) ≤ x s :=
          (div_le_iff₀' (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mpr hlo
        exact hx_pos.trans (le_abs_self _)
      have hgb := h2_geomBound_le_inv (T := T) (div_pos hm_pos (by positivity)) hx_ge
      have hsimp : 1 / (2 * ((m : ℝ) / (2 * (q : ℝ)))) = (q : ℝ) / (m : ℝ) := by
        field_simp [hq_pos.ne', hm_pos.ne']
      rwa [hsimp] at hgb
    · have hm_neg : (0 : ℤ) < -(m + 1) := by omega
      have hm_pos : (0 : ℝ) < ((-(m + 1) : ℤ) : ℝ) := by exact_mod_cast hm_neg
      have hx_ge : ((-(m + 1) : ℤ) : ℝ) / (2 * (q : ℝ)) ≤ h2_distZ (((k₀ + s : ℕ) : ℝ) * α) := by
        rw [hdist_eq]
        have hneg : ((-(m + 1) : ℤ) : ℝ) < 2 * (q : ℝ) * (-x s) := by
          push_cast
          linarith
        have hle : ((-(m + 1) : ℤ) : ℝ) / (2 * (q : ℝ)) ≤ -x s :=
          ((div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mpr hneg).le
        exact hle.trans (neg_le_abs _)
      have hgb := h2_geomBound_le_inv (T := T) (div_pos hm_pos (by positivity)) hx_ge
      have hsimp : 1 / (2 * (((-(m + 1) : ℤ) : ℝ) / (2 * (q : ℝ)))) =
          (q : ℝ) / ((-(m + 1) : ℤ) : ℝ) := by
        field_simp [hq_pos.ne', hm_pos.ne']
      rwa [hsimp] at hgb
  have hsum_cells : ∑ s ∈ range B, h2_geomBound T (((k₀ + s : ℕ) : ℝ) * α) ≤
      ∑ m ∈ Icc (-(q : ℤ)) (q : ℤ), h2_cellWeight T q m := by
    calc
      ∑ s ∈ range B, h2_geomBound T (((k₀ + s : ℕ) : ℝ) * α)
          ≤ ∑ s ∈ range B, h2_cellWeight T q (cell s) := sum_le_sum hterm
      _ = ∑ m ∈ (range B).image cell, h2_cellWeight T q m := by
          symm
          exact sum_image (fun x hx y hy hxy => hinj hx hy hxy)
      _ ≤ ∑ m ∈ Icc (-(q : ℤ)) (q : ℤ), h2_cellWeight T q m := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => h2_cellWeight_nonneg T q m)
          intro m hm
          rcases mem_image.mp hm with ⟨s, hs, rfl⟩
          exact hmaps hs
  have hcell_total : ∑ m ∈ Icc (-(q : ℤ)) (q : ℤ), h2_cellWeight T q m ≤
      2 * (T : ℝ) + 2 * (q : ℝ) * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
    set S0 : Finset ℤ := {0, -1}
    set Sp : Finset ℤ := (Icc 1 q).image (fun j : ℕ => (j : ℤ))
    set Sn : Finset ℤ := (Icc 1 (q - 1)).image (fun j : ℕ => -((j : ℤ) + 1))
    have hunion : Icc (-(q : ℤ)) (q : ℤ) = S0 ∪ (Sp ∪ Sn) := by
      ext m
      simp only [S0, Sp, Sn, mem_Icc, mem_union, mem_insert,
        mem_singleton, mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h0 : m = 0 ∨ m = -1
        · left; exact h0
        · right
          by_cases hp : 1 ≤ m
          · left
            exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
          · right
            exact ⟨(-(m + 1)).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro ((rfl | rfl) | (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) <;> omega
    have hdisj1 : Disjoint S0 (Sp ∪ Sn) := by
      rw [disjoint_left]
      intro m hm1 hm2
      simp only [S0, Sp, Sn, mem_insert, mem_singleton, mem_union,
        mem_image, mem_Icc] at hm1 hm2
      rcases hm1 with rfl | rfl <;> rcases hm2 with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;> omega
    have hdisj2 : Disjoint Sp Sn := by
      rw [disjoint_left]
      intro m hm1 hm2
      simp only [Sp, Sn, mem_image, mem_Icc] at hm1 hm2
      rcases hm1 with ⟨j₁, hj₁, rfl⟩
      rcases hm2 with ⟨j₂, hj₂, heq⟩
      omega
    rw [hunion, sum_union hdisj1, sum_union hdisj2]
    have hS0 : ∑ m ∈ S0, h2_cellWeight T q m = 2 * (T : ℝ) := by
      have hne : (0 : ℤ) ≠ -1 := by decide
      simp [S0, hne, h2_cellWeight, two_mul]
    have hSp : ∑ m ∈ Sp, h2_cellWeight T q m =
        (q : ℝ) * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [sum_image (fun x _ y _ h => by omega), mul_sum]
      refine sum_congr rfl (fun j hj => ?_)
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      unfold h2_cellWeight
      have h1 : ¬ ((j : ℤ) = 0 ∨ (j : ℤ) = -1) := by omega
      have h2 : (1 : ℤ) ≤ (j : ℤ) := by omega
      simp only [h1, h2, ite_false, ite_true]
      push_cast; ring
    have hSn : ∑ m ∈ Sn, h2_cellWeight T q m ≤
        (q : ℝ) * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      rw [sum_image (fun x _ y _ h => by omega)]
      have hrew : ∑ j ∈ Icc 1 (q - 1), h2_cellWeight T q (-((j : ℤ) + 1)) =
          (q : ℝ) * ∑ j ∈ Icc 1 (q - 1), (1 : ℝ) / (j : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl (fun j hj => ?_)
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        unfold h2_cellWeight
        have h1 : ¬ (-((j : ℤ) + 1) = 0 ∨ -((j : ℤ) + 1) = -1) := by omega
        have h2 : ¬ ((1 : ℤ) ≤ -((j : ℤ) + 1)) := by omega
        simp only [h1, h2, ite_false]
        have hneg : -(-((j : ℤ) + 1) + 1) = (j : ℤ) := by ring
        rw [hneg]
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.sub_le q 1))
          (fun j _ _ => by positivity))
        (by positivity)
    linarith
  have hharm := h2_harmonic_le_one_add_log q (by omega)
  calc
    ∑ s ∈ range B, h2_geomBound T (((k₀ + s : ℕ) : ℝ) * α)
        ≤ ∑ m ∈ Icc (-(q : ℤ)) (q : ℤ), h2_cellWeight T q m := hsum_cells
    _ ≤ 2 * (T : ℝ) + 2 * (q : ℝ) * ∑ j ∈ Icc 1 q, (1 : ℝ) / (j : ℝ) := hcell_total
    _ ≤ 2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by gcongr

private lemma h2_sum_geomBound_le (T K q : ℕ) (a : ℤ) (α : ℝ)
    (hq : 2 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ k ∈ Icc 1 K, h2_geomBound T ((k : ℝ) * α) ≤
      (3 * (K : ℝ) / (q : ℝ) + 1) * (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  set B := q / 2
  have hB_pos : 0 < B := by omega
  have hq_le_3B : q ≤ 3 * B := by omega
  set R := K / B + 1
  have hcov : Icc 1 K ⊆
      (range R).biUnion (fun r => (range B).image (fun s => 1 + r * B + s)) := by
    intro k hk
    simp only [mem_Icc, mem_biUnion, mem_range, mem_image] at hk ⊢
    refine ⟨(k - 1) / B, ?_, Nat.mod (k - 1) B, Nat.mod_lt (k - 1) hB_pos, ?_⟩
    · have : (k - 1) / B ≤ K / B := Nat.div_le_div_right (by omega)
      omega
    · have hdm := Nat.div_add_mod (k - 1) B
      change B * ((k - 1) / B) + Nat.mod (k - 1) B = k - 1 at hdm
      have hmul : (k - 1) / B * B = B * ((k - 1) / B) := Nat.mul_comm _ _
      omega
  have hdisj : Set.PairwiseDisjoint (range R : Set ℕ)
      (fun r => (range B).image (fun s => 1 + r * B + s)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro k hk₁ hk₂
    simp only [mem_image, mem_range] at hk₁ hk₂
    rcases hk₁ with ⟨s₁, hs₁, rfl⟩
    rcases hk₂ with ⟨s₂, hs₂, heq⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ + 1) * B ≤ r₂ * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hlt)
      nlinarith
    · have : (r₂ + 1) * B ≤ r₁ * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hgt)
      nlinarith
  have hsum_le : ∑ k ∈ Icc 1 K, h2_geomBound T ((k : ℝ) * α) ≤
      (R : ℝ) * (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    calc
      ∑ k ∈ Icc 1 K, h2_geomBound T ((k : ℝ) * α)
          ≤ ∑ k ∈ (range R).biUnion (fun r => (range B).image (fun s => 1 + r * B + s)),
              h2_geomBound T ((k : ℝ) * α) :=
            sum_le_sum_of_subset_of_nonneg hcov (fun k _ _ => h2_geomBound_nonneg T _)
      _ = ∑ r ∈ range R, ∑ k ∈ (range B).image (fun s => 1 + r * B + s),
              h2_geomBound T ((k : ℝ) * α) :=
            sum_biUnion hdisj
      _ = ∑ r ∈ range R, ∑ s ∈ range B,
              h2_geomBound T (((1 + r * B + s : ℕ) : ℝ) * α) := by
            refine sum_congr rfl (fun r _ => ?_)
            exact sum_image (fun x _ y _ h => by omega)
      _ ≤ ∑ _r ∈ range R, (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
            refine sum_le_sum (fun r _ => ?_)
            exact h2_block_geomBound_sum T q (1 + r * B) a α hq hcop hα
      _ = (R : ℝ) * (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by simp; ring
  have hR_le : (R : ℝ) ≤ 3 * (K : ℝ) / (q : ℝ) + 1 := by
    have hdiv : ((K / B : ℕ) : ℝ) ≤ (K : ℝ) / (B : ℝ) := Nat.cast_div_le
    have hq3B : (q : ℝ) ≤ 3 * (B : ℝ) := by exact_mod_cast hq_le_3B
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := by positivity
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by positivity
    have hKB : (K : ℝ) / (B : ℝ) ≤ 3 * (K : ℝ) / (q : ℝ) := by
      rw [div_le_div_iff₀ hB_pos_r hq_pos_r]
      nlinarith
    have hRcast : (R : ℝ) = ((K / B : ℕ) : ℝ) + 1 := by simp [R]
    linarith
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hrhs_nn : 0 ≤ 2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by positivity
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hR_le hrhs_nn)

private lemma h2_dirichlet_minor_arc (T : ℕ) (α : ℝ)
    (hL : 2 ≤ L T) (hTΔ : 3 * (L T) ^ 40 < (T : ℝ) ^ 2)
    (hα_mem : α ∈ Set.Ioc (-2 * Δ T) (1 - 2 * Δ T))
    (hα_not : α ∉ majorSet T) :
    ∃ (a : ℤ) (q : ℕ), Qcut T < q ∧ q ≤ Nat.ceil (1 / Δ T) ∧
      Nat.Coprime a.natAbs q ∧ |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  have hL_pos : 0 < L T := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    by_contra h
    have hT0 : T = 0 := by
      have : (T : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg T)
    rw [hT0] at hTΔ
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hTΔ
    have : 0 < 3 * (L 0) ^ 40 := by
      have : 0 < L 0 := by rwa [hT0] at hL_pos
      positivity
    linarith
  have hΔ_pos : 0 < Δ T := by
    unfold Δ
    positivity
  set M := Nat.ceil (1 / Δ T)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (one_div_pos.mpr hΔ_pos)
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hM_pos
  refine ⟨r.num, r.den, ?_, hr_den, r.reduced, ?_⟩
  · -- Prove Qcut T < r.den by contradiction
    by_contra hle
    have hq_le_Q : r.den ≤ Qcut T := not_lt.mp hle
    have hq_pos : 1 ≤ r.den := r.pos
    have hq_pos_r : (0 : ℝ) < (r.den : ℝ) := by positivity
    have hM_ge : 1 / Δ T ≤ (M : ℝ) := Nat.le_ceil _
    have hinvM : 1 / (M : ℝ) ≤ Δ T := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
      have := (div_le_iff₀ hΔ_pos).mp hM_ge
      linarith
    have happrox_Δ : |α - (r.num : ℝ) / (r.den : ℝ)| ≤ Δ T := by
      rw [← Rat.cast_def]
      calc
        |α - (r : ℝ)| ≤ 1 / (((M : ℝ) + 1) * (r.den : ℝ)) := hr_approx
        _ ≤ 1 / (M : ℝ) := by
            have h1 : (M : ℝ) ≤ ((M : ℝ) + 1) * (r.den : ℝ) := by
              have : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast hq_pos
              nlinarith
            exact one_div_le_one_div_of_le (by positivity) h1
        _ ≤ Δ T := hinvM
    have h3Δq : 3 * Δ T * (r.den : ℝ) < 1 := by
      have hQ_le : (Qcut T : ℝ) ≤ (L T) ^ 20 := Nat.floor_le (by positivity)
      have hq_le_L20 : (r.den : ℝ) ≤ (L T) ^ 20 :=
        (by exact_mod_cast hq_le_Q : (r.den : ℝ) ≤ (Qcut T : ℝ)).trans hQ_le
      calc
        3 * Δ T * (r.den : ℝ) ≤ 3 * Δ T * (L T) ^ 20 := by gcongr
        _ = 3 * (L T) ^ 40 / (T : ℝ) ^ 2 := by unfold Δ; ring
        _ < 1 := (div_lt_one (by positivity)).mpr hTΔ
    have hα_lo : -2 * Δ T < α := hα_mem.1
    have hα_hi : α ≤ 1 - 2 * Δ T := hα_mem.2
    have habs_lo : α - Δ T ≤ (r.num : ℝ) / (r.den : ℝ) := by linarith [(abs_sub_le_iff.mp happrox_Δ).1]
    have habs_hi : (r.num : ℝ) / (r.den : ℝ) ≤ α + Δ T := by linarith [(abs_sub_le_iff.mp happrox_Δ).2]
    have ha_gt : -(1 : ℝ) < (r.num : ℝ) := by
      have h1 : -3 * Δ T < (r.num : ℝ) / (r.den : ℝ) := by linarith
      have h2 := (lt_div_iff₀ hq_pos_r).mp h1
      linarith
    have ha_nonneg : 0 ≤ r.num := by
      have : (-1 : ℤ) < r.num := by exact_mod_cast ha_gt
      omega
    have ha_lt_q : (r.num : ℝ) < (r.den : ℝ) := by
      have h1 : (r.num : ℝ) / (r.den : ℝ) < 1 := by linarith
      exact (div_lt_one hq_pos_r).mp h1
    have ha_lt_q_int : r.num < (r.den : ℤ) := by exact_mod_cast ha_lt_q
    set aN : ℕ := r.num.toNat
    have haN_cast : (aN : ℤ) = r.num := Int.toNat_of_nonneg ha_nonneg
    have haN_abs : aN = r.num.natAbs := by omega
    have haN_lt : aN < r.den := by omega
    have hmem_major : α ∈ majorSet T := by
      unfold majorSet
      refine Set.mem_biUnion (mem_Icc.mpr ⟨hq_pos, hq_le_Q⟩) ?_
      refine Set.mem_biUnion (mem_filter.mpr ⟨mem_range.mpr haN_lt, ?_⟩) ?_
      · rw [haN_abs]; exact r.reduced
      · unfold majorArc
        have haN_r : (aN : ℝ) = (r.num : ℝ) := by exact_mod_cast haN_cast
        rw [haN_r]
        exact ⟨by linarith, by linarith⟩
    exact hα_not hmem_major
  · -- Prove |α - r.num / r.den| ≤ 1 / r.den ^ 2
    rw [← Rat.cast_def]
    have hq_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
    have hq_le_M : (r.den : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_den
    refine hr_approx.trans ?_
    have hden_le : (r.den : ℝ) ^ 2 ≤ ((M : ℝ) + 1) * (r.den : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma h2_minor_arc_weyl_sq (P : QuadParams) (b : ℤ) (T : ℕ) (α : ℝ)
    (hL : 2 ≤ L T) (hTΔ : 3 * (L T) ^ 40 < (T : ℝ) ^ 2)
    (hα_mem : α ∈ Set.Ioc (-2 * Δ T) (1 - 2 * Δ T))
    (hα_not : α ∉ majorSet T) :
    ‖P.S b T α‖ ^ 2 ≤ (96 * (P.A : ℝ) + 29) * (T : ℝ) ^ 2 / (L T) ^ 19 := by
  obtain ⟨a, q, hq_gt_Q, hq_le_M, hcop, hα_approx⟩ :=
    h2_dirichlet_minor_arc T α hL hTΔ hα_mem hα_not
  have hL_pos : 0 < L T := by linarith
  have hL20_ge2 : (2 : ℝ) ≤ (L T) ^ 20 := by
    have : (2 : ℝ) ^ 20 ≤ (L T) ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
    norm_num at this
    linarith
  have hQ_ge2 : 2 ≤ Qcut T := Nat.le_floor hL20_ge2
  have hq_ge2 : 2 ≤ q := by omega
  have hq_gt_L20 : (L T) ^ 20 < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hq_gt_Q
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    by_contra h
    have hT0 : T = 0 := by
      have : (T : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg T)
    rw [hT0] at hTΔ
    simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hTΔ
    have : 0 < 3 * (L 0) ^ 40 := by
      have : 0 < L 0 := by rwa [hT0] at hL_pos
      positivity
    linarith
  have hL20_lt_T : (L T) ^ 20 < (T : ℝ) := by
    have hsq : ((L T) ^ 20) ^ 2 < (T : ℝ) ^ 2 := by
      calc
        ((L T) ^ 20) ^ 2 = (L T) ^ 40 := by ring
        _ < 3 * (L T) ^ 40 := by linarith [pow_pos hL_pos 40]
        _ < (T : ℝ) ^ 2 := hTΔ
    nlinarith [pow_pos hL_pos 20]
  have hΔ_pos : 0 < Δ T := by unfold Δ; positivity
  have hinvΔ_gt1 : 1 < 1 / Δ T := by
    rw [one_lt_div hΔ_pos]
    unfold Δ
    rw [div_lt_one (by positivity)]
    have : (L T) ^ 20 < (L T) ^ 40 := by
      have h1 : (1 : ℝ) < (L T) ^ 20 := by linarith
      nlinarith [pow_pos hL_pos 20]
    linarith
  have hq_le_2invΔ : (q : ℝ) ≤ 2 * (T : ℝ) ^ 2 / (L T) ^ 20 := by
    have h1 : (q : ℝ) ≤ (Nat.ceil (1 / Δ T) : ℝ) := by exact_mod_cast hq_le_M
    have h2 : (Nat.ceil (1 / Δ T) : ℝ) < 1 / Δ T + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 / Δ T = (T : ℝ) ^ 2 / (L T) ^ 20 := by unfold Δ; field_simp
    rw [mul_div_assoc]
    linarith
  have h1_log_q : 1 + Real.log (q : ℝ) ≤ 3 * L T := by
    have hq_le_sq : (q : ℝ) ≤ (2 * (T : ℝ)) ^ 2 := by
      have hdiv : 2 * (T : ℝ) ^ 2 / (L T) ^ 20 ≤ 2 * (T : ℝ) ^ 2 :=
        div_le_self (by positivity) (by linarith)
      nlinarith
    have hlog : Real.log (q : ℝ) ≤ Real.log ((2 * (T : ℝ)) ^ 2) :=
      Real.log_le_log (by positivity) hq_le_sq
    rw [Real.log_pow] at hlog
    have hlog2 : Real.log (q : ℝ) ≤ 2 * L T := by simpa [L] using hlog
    linarith
  have hweyl := h2_weyl_differencing P b T α
  have hgeom := h2_sum_geomBound_le T (2 * P.A * T) q a α hq_ge2 hcop hα_approx
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hL19_pos : (0 : ℝ) < (L T) ^ 19 := pow_pos hL_pos 19
  have hL20_pos : (0 : ℝ) < (L T) ^ 20 := pow_pos hL_pos 20
  have hL19_le_L20 : (L T) ^ 19 ≤ (L T) ^ 20 := by
    have : (L T) ^ 20 = (L T) ^ 19 * L T := by ring
    nlinarith
  have ht1 : (T : ℝ) ≤ (T : ℝ) ^ 2 / (L T) ^ 19 := by
    rw [le_div_iff₀ hL19_pos]
    nlinarith
  have ht2 : (T : ℝ) ^ 2 / (q : ℝ) ≤ (T : ℝ) ^ 2 / (L T) ^ 19 := by
    exact div_le_div_of_nonneg_left (by positivity) hL19_pos (hL19_le_L20.trans hq_gt_L20.le)
  have ht3 : (T : ℝ) * (1 + Real.log (q : ℝ)) ≤ 3 * (T : ℝ) ^ 2 / (L T) ^ 19 := by
    have h1 : (T : ℝ) * (1 + Real.log (q : ℝ)) ≤ (T : ℝ) * (3 * L T) := by gcongr
    have h2 : (T : ℝ) * (3 * L T) ≤ 3 * (T : ℝ) ^ 2 / (L T) ^ 19 := by
      rw [le_div_iff₀ hL19_pos]
      have hpow : L T * (L T) ^ 19 = (L T) ^ 20 := by ring
      nlinarith
    exact h1.trans h2
  have ht4 : (q : ℝ) * (1 + Real.log (q : ℝ)) ≤ 6 * (T : ℝ) ^ 2 / (L T) ^ 19 := by
    have hlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      linarith [Real.log_nonneg this]
    calc
      (q : ℝ) * (1 + Real.log (q : ℝ))
          ≤ (2 * (T : ℝ) ^ 2 / (L T) ^ 20) * (3 * L T) :=
            mul_le_mul hq_le_2invΔ h1_log_q hlog_nn (by positivity)
      _ = 6 * (T : ℝ) ^ 2 / (L T) ^ 19 := by
            have hpow : (L T) ^ 20 = (L T) ^ 19 * L T := by ring
            rw [hpow]
            field_simp [hL19_pos.ne', hL_pos.ne']
            ring
  have hexpand :
      (T : ℝ) + 2 * ((3 * ((2 * P.A * T : ℕ) : ℝ) / (q : ℝ) + 1) *
        (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) =
      5 * (T : ℝ) + 24 * (P.A : ℝ) * ((T : ℝ) ^ 2 / (q : ℝ)) +
        24 * (P.A : ℝ) * ((T : ℝ) * (1 + Real.log (q : ℝ))) +
        4 * ((q : ℝ) * (1 + Real.log (q : ℝ))) := by
    push_cast
    field_simp [hq_pos.ne']
    ring
  have hA_nn : (0 : ℝ) ≤ (P.A : ℝ) := by positivity
  calc
    ‖P.S b T α‖ ^ 2
        ≤ (T : ℝ) + 2 * ((3 * ((2 * P.A * T : ℕ) : ℝ) / (q : ℝ) + 1) *
            (2 * (T : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by linarith
    _ = 5 * (T : ℝ) + 24 * (P.A : ℝ) * ((T : ℝ) ^ 2 / (q : ℝ)) +
          24 * (P.A : ℝ) * ((T : ℝ) * (1 + Real.log (q : ℝ))) +
          4 * ((q : ℝ) * (1 + Real.log (q : ℝ))) := hexpand
    _ ≤ 5 * ((T : ℝ) ^ 2 / (L T) ^ 19) + 24 * (P.A : ℝ) * ((T : ℝ) ^ 2 / (L T) ^ 19) +
          24 * (P.A : ℝ) * (3 * (T : ℝ) ^ 2 / (L T) ^ 19) +
          4 * (6 * (T : ℝ) ^ 2 / (L T) ^ 19) := by nlinarith
    _ = (96 * (P.A : ℝ) + 29) * (T : ℝ) ^ 2 / (L T) ^ 19 := by ring

private lemma h2_L40_lt_Tsq {T : ℕ} (hT1 : 8 ≤ T) (hT2 : 6 * Nat.factorial 40 < T) :
    3 * (L T) ^ 40 < (T : ℝ) ^ 2 := by
  have hL_nn : 0 ≤ L T := (by linarith [h2_L_ge_two hT1])
  have hfact := Real.pow_div_factorial_le_exp (L T) hL_nn 40
  have hexp : Real.exp (L T) = 2 * (T : ℝ) := by
    unfold L
    exact Real.exp_log (by positivity)
  rw [hexp] at hfact
  have hfac_pos : (0 : ℝ) < (Nat.factorial 40 : ℝ) := by positivity
  have hpow : (L T) ^ 40 ≤ (2 * (T : ℝ)) * (Nat.factorial 40 : ℝ) := by
    exact (div_le_iff₀ hfac_pos).mp hfact
  have hT_big : 6 * (Nat.factorial 40 : ℝ) < (T : ℝ) := by exact_mod_cast hT2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  nlinarith

private lemma h2_measurableSet_majorSet (T : ℕ) : MeasurableSet (majorSet T) := by
  unfold majorSet
  refine Finset.measurableSet_biUnion _ (fun q _ => ?_)
  refine Finset.measurableSet_biUnion _ (fun a _ => ?_)
  exact measurableSet_Icc

theorem minor_arc_integral_bound (P : MaxCore.QuadParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in Filter.atTop,
      ‖∫ α in (Set.Ioc (-2 * MaxCore.Δ T) (1 - 2 * MaxCore.Δ T) \ MaxCore.majorSet T),
        P.integrand T α‖ ≤ C * (T : ℝ) ^ 3 * (MaxCore.L T) ^ (-7 : ℝ) := by
  set K₂ : ℕ := 4 * P.trip.A + P.b₂.natAbs
  set K₃ : ℕ := 4 * P.trip.A + P.b₃.natAbs
  set Km : ℕ := max K₂ K₃
  set C₁ : ℝ := 96 * (P.A : ℝ) + 29
  set C₂ : ℝ := 129 * (Km : ℝ)
  set C₃ : ℝ := 9 * (P.V : ℝ)
  have hA_pos : 0 < P.A := by unfold QuadParams.A; have := P.hD; omega
  have hV_pos : 0 < P.V := by unfold QuadParams.V; omega
  have htr : 0 < P.trip.A := by rw [QuadParams.tripA]; omega
  have hKm_pos : 0 < Km := lt_of_lt_of_le (by omega : 0 < K₂) (le_max_left _ _)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  set C : ℝ := Real.sqrt (C₁ * C₂ * C₃)
  refine ⟨C, Real.sqrt_pos.mpr (by positivity), ?_⟩
  set T₀ : ℕ := max (6 * Nat.factorial 40 + 1) (max 8 (max P.V Km))
  rw [Filter.eventually_atTop]
  refine ⟨T₀, fun T hT => ?_⟩
  have hT8 : 8 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTfac : 6 * Nat.factorial 40 < T := by
    have : 6 * Nat.factorial 40 + 1 ≤ T := le_trans (le_max_left _ _) hT
    omega
  have hTV : P.V ≤ 2 * T := by
    have : P.V ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT
    omega
  have hTK₂ : K₂ ≤ 2 * T := by
    have : K₂ ≤ T := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hT
    omega
  have hTK₃ : K₃ ≤ 2 * T := by
    have : K₃ ≤ T := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hT
    omega
  have hL2 : 2 ≤ L T := h2_L_ge_two hT8
  have hL_pos : 0 < L T := by linarith
  have hTΔ : 3 * (L T) ^ 40 < (T : ℝ) ^ 2 := h2_L40_lt_Tsq hT8 hTfac
  set I_T : Set ℝ := Set.Ioc (-2 * Δ T) (1 - 2 * Δ T)
  set m_T : Set ℝ := I_T \ majorSet T
  set g : ℝ → ℝ := fun α => ‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖ * ‖P.Psum T α‖
  have hg_cont : Continuous g :=
    (((h2_continuous_S P.trip P.b₂ T).norm).mul ((h2_continuous_S P.trip P.b₃ T).norm)).mul
      ((h2_continuous_Psum P T).norm)
  have hg_per : Function.Periodic g 1 := by
    intro α
    simp only [g, h2_periodic_S P.trip P.b₂ T α, h2_periodic_S P.trip P.b₃ T α, h2_periodic_Psum P T α]
  have hg_nn : ∀ α, 0 ≤ g α := fun α => by positivity
  set M_sup : ℝ := Real.sqrt (C₁ * (T : ℝ) ^ 2 / (L T) ^ 19)
  have hM_nn : 0 ≤ M_sup := Real.sqrt_nonneg _
  have hM_sq : M_sup ^ 2 = C₁ * (T : ℝ) ^ 2 / (L T) ^ 19 := Real.sq_sqrt (by positivity)
  have hmeas_m : MeasurableSet m_T := measurableSet_Ioc.diff (h2_measurableSet_majorSet T)
  have hint_g_I : MeasureTheory.IntegrableOn g I_T :=
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_g_m : MeasureTheory.IntegrableOn g m_T :=
    hint_g_I.mono_set Set.sdiff_subset
  have hint_int_m : MeasureTheory.IntegrableOn (fun α => ‖P.integrand T α‖) m_T :=
    ((h2_continuous_integrand P T).norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
      Set.sdiff_subset
  have hpoint_minor : ∀ α ∈ m_T, ‖P.integrand T α‖ ≤ M_sup * g α := by
    intro α hα
    have hnorm_eq : ‖P.integrand T α‖ = ‖P.S P.b₁ T α‖ * g α := by
      unfold QuadParams.integrand
      simp only [g, norm_mul, h2_norm_e, one_mul]
      ring
    rw [hnorm_eq]
    have hS1_sq : ‖P.S P.b₁ T α‖ ^ 2 ≤ C₁ * (T : ℝ) ^ 2 / (L T) ^ 19 :=
      h2_minor_arc_weyl_sq P P.b₁ T α hL2 hTΔ hα.1 hα.2
    have hS1_le : ‖P.S P.b₁ T α‖ ≤ M_sup := Real.le_sqrt_of_sq_le hS1_sq
    exact mul_le_mul_of_nonneg_right hS1_le (hg_nn α)
  have hstep1 : ‖∫ α in m_T, P.integrand T α‖ ≤ M_sup * ∫ α in (0 : ℝ)..1, g α := by
    have h1 : ‖∫ α in m_T, P.integrand T α‖ ≤ ∫ α in m_T, ‖P.integrand T α‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h2 : ∫ α in m_T, ‖P.integrand T α‖ ≤ ∫ α in m_T, M_sup * g α :=
      MeasureTheory.setIntegral_mono_on hint_int_m (hint_g_m.const_mul M_sup) hmeas_m hpoint_minor
    have h3 : ∫ α in m_T, M_sup * g α = M_sup * ∫ α in m_T, g α :=
      MeasureTheory.integral_const_mul M_sup _
    have h4 : ∫ α in m_T, g α ≤ ∫ α in I_T, g α :=
      MeasureTheory.setIntegral_mono_set hint_g_I (Filter.Eventually.of_forall hg_nn)
        (Filter.Eventually.of_forall (fun _ hx => hx.1))
    have h5 : ∫ α in I_T, g α = ∫ α in (0 : ℝ)..1, g α := by
      have hle : -2 * Δ T ≤ 1 - 2 * Δ T := by linarith
      rw [← intervalIntegral.integral_of_le hle]
      have hshift : 1 - 2 * Δ T = (-2 * Δ T) + 1 := by ring
      rw [hshift, hg_per.intervalIntegral_add_eq (-2 * Δ T) 0, zero_add]
    calc
      ‖∫ α in m_T, P.integrand T α‖ ≤ M_sup * ∫ α in m_T, g α := by linarith
      _ ≤ M_sup * ∫ α in I_T, g α := mul_le_mul_of_nonneg_left h4 hM_nn
      _ = M_sup * ∫ α in (0 : ℝ)..1, g α := by rw [h5]
  have hf1_cont : Continuous (fun α => ‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) :=
    ((h2_continuous_S P.trip P.b₂ T).norm).mul ((h2_continuous_S P.trip P.b₃ T).norm)
  have hf2_cont : Continuous (fun α => ‖P.Psum T α‖) := (h2_continuous_Psum P T).norm
  have hCS : (∫ α in (0 : ℝ)..1, g α) ^ 2 ≤
      (∫ α in (0 : ℝ)..1, (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2) *
      (∫ α in (0 : ℝ)..1, ‖P.Psum T α‖ ^ 2) :=
    h2_cauchy_schwarz_interval hf1_cont hf2_cont
  have hS23_bound : ∫ α in (0 : ℝ)..1, (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2 ≤
      C₂ * (T : ℝ) ^ 2 * (L T) ^ 3 := by
    have hpt : ∀ α : ℝ, (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2 ≤
        (‖P.trip.S P.b₂ T α‖ ^ 4 + ‖P.trip.S P.b₃ T α‖ ^ 4) / 2 := by
      intro α
      nlinarith [sq_nonneg (‖P.trip.S P.b₂ T α‖ ^ 2 - ‖P.trip.S P.b₃ T α‖ ^ 2)]
    have h4_2 := h2_S_l4_bound P.trip P.b₂ T hT8 hTK₂
    have h4_3 := h2_S_l4_bound P.trip P.b₃ T hT8 hTK₃
    have hK2_le : (K₂ : ℝ) ≤ (Km : ℝ) := by exact_mod_cast le_max_left K₂ K₃
    have hK3_le : (K₃ : ℝ) ≤ (Km : ℝ) := by exact_mod_cast le_max_right K₂ K₃
    have hint1 : IntervalIntegrable (fun α => (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2)
        MeasureTheory.volume 0 1 := (hf1_cont.pow 2).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun α => ‖P.trip.S P.b₂ T α‖ ^ 4)
        MeasureTheory.volume 0 1 := (((h2_continuous_S P.trip P.b₂ T).norm).pow 4).intervalIntegrable 0 1
    have hint3 : IntervalIntegrable (fun α => ‖P.trip.S P.b₃ T α‖ ^ 4)
        MeasureTheory.volume 0 1 := (((h2_continuous_S P.trip P.b₃ T).norm).pow 4).intervalIntegrable 0 1
    have hmono : ∫ α in (0 : ℝ)..1, (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2 ≤
        ∫ α in (0 : ℝ)..1, (‖P.trip.S P.b₂ T α‖ ^ 4 + ‖P.trip.S P.b₃ T α‖ ^ 4) / 2 :=
      intervalIntegral.integral_mono_on (by norm_num) hint1 ((hint2.add hint3).div_const 2)
        (fun α _ => hpt α)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint2 hint3] at hmono
    have h4_2' : ∫ α in (0 : ℝ)..1, ‖P.trip.S P.b₂ T α‖ ^ 4 ≤ C₂ * (T : ℝ) ^ 2 * (L T) ^ 3 := by
      refine h4_2.trans ?_
      simp only [C₂]
      gcongr
    have h4_3' : ∫ α in (0 : ℝ)..1, ‖P.trip.S P.b₃ T α‖ ^ 4 ≤ C₂ * (T : ℝ) ^ 2 * (L T) ^ 3 := by
      refine h4_3.trans ?_
      simp only [C₂]
      gcongr
    linarith
  have hP_bound : ∫ α in (0 : ℝ)..1, ‖P.Psum T α‖ ^ 2 ≤ C₃ * (T : ℝ) ^ 2 * (L T) ^ 2 :=
    h2_Psum_l2_bound P T (by omega) hTV
  have hS23_nn : 0 ≤ ∫ α in (0 : ℝ)..1, (‖P.trip.S P.b₂ T α‖ * ‖P.trip.S P.b₃ T α‖) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => sq_nonneg _)
  have hP_nn : 0 ≤ ∫ α in (0 : ℝ)..1, ‖P.Psum T α‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => sq_nonneg _)
  have hg_int_nn : 0 ≤ ∫ α in (0 : ℝ)..1, g α :=
    intervalIntegral.integral_nonneg (by norm_num) (fun α _ => hg_nn α)
  have hprod_sq : (M_sup * ∫ α in (0 : ℝ)..1, g α) ^ 2 ≤
      (C * (T : ℝ) ^ 3 / (L T) ^ 7) ^ 2 := by
    have hCS' : (∫ α in (0 : ℝ)..1, g α) ^ 2 ≤
        (C₂ * (T : ℝ) ^ 2 * (L T) ^ 3) * (C₃ * (T : ℝ) ^ 2 * (L T) ^ 2) :=
      hCS.trans (mul_le_mul hS23_bound hP_bound hP_nn (by positivity))
    have hC_sq : C ^ 2 = C₁ * C₂ * C₃ := Real.sq_sqrt (by positivity)
    calc
      (M_sup * ∫ α in (0 : ℝ)..1, g α) ^ 2
          = M_sup ^ 2 * (∫ α in (0 : ℝ)..1, g α) ^ 2 := by ring
      _ ≤ (C₁ * (T : ℝ) ^ 2 / (L T) ^ 19) *
            ((C₂ * (T : ℝ) ^ 2 * (L T) ^ 3) * (C₃ * (T : ℝ) ^ 2 * (L T) ^ 2)) := by
            rw [hM_sq]
            exact mul_le_mul_of_nonneg_left hCS' (by positivity)
      _ = (C₁ * C₂ * C₃) * (T : ℝ) ^ 6 / (L T) ^ 14 := by
            field_simp [hL_pos.ne']
      _ = (C * (T : ℝ) ^ 3 / (L T) ^ 7) ^ 2 := by
            rw [← hC_sq]
            ring
  have hrhs_nn : 0 ≤ C * (T : ℝ) ^ 3 / (L T) ^ 7 := by positivity
  have hfinal_div : M_sup * ∫ α in (0 : ℝ)..1, g α ≤ C * (T : ℝ) ^ 3 / (L T) ^ 7 := by
    nlinarith [mul_nonneg hM_nn hg_int_nn]
  have hrpow : C * (T : ℝ) ^ 3 / (L T) ^ 7 = C * (T : ℝ) ^ 3 * (L T) ^ (-7 : ℝ) := by
    rw [div_eq_mul_inv, show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hL_pos.le, Real.rpow_natCast]
  rw [← hrpow]
  exact hstep1.trans hfinal_div

end MaxTrack2
