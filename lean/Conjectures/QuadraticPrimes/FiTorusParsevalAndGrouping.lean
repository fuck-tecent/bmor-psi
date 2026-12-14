import Mathlib

namespace FiTorusParsevalAndGroupingAux

private noncomputable def E (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

private def N (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 + x.2 ^ 2

private def grid (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d) ×ˢ (Finset.range d)

private def liftZ (i : ℕ × ℕ) : ℤ × ℤ :=
  ((i.1 : ℤ), (i.2 : ℤ))

private lemma nsmul_prod_fst (q : ℕ) (n : ℤ × ℤ) : (q • n).1 = (q : ℤ) * n.1 := by
  rw [Prod.smul_fst, nsmul_eq_mul]

private lemma nsmul_prod_snd (q : ℕ) (n : ℤ × ℤ) : (q • n).2 = (q : ℤ) * n.2 := by
  rw [Prod.smul_snd, nsmul_eq_mul]

private lemma zsmul_prod_fst (k : ℤ) (w : ℤ × ℤ) : (k • w).1 = k * w.1 := by
  rw [Prod.smul_fst, zsmul_eq_mul, Int.cast_id]

private lemma zsmul_prod_snd (k : ℤ) (w : ℤ × ℤ) : (k • w).2 = k * w.2 := by
  rw [Prod.smul_snd, zsmul_eq_mul, Int.cast_id]

private lemma E_add (s t : ℝ) : E (s + t) = E s * E t := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma E_neg_eq_conj (t : ℝ) : E (-t) = starRingEnd ℂ (E t) := by
  unfold E
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, mul_left_comm, mul_comm]

private lemma norm_E (t : ℝ) : ‖E t‖ = 1 := by
  unfold E
  have h : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

private lemma E_int (m : ℤ) : E (m : ℝ) = 1 := by
  unfold E
  rw [Complex.exp_eq_one_iff]
  refine ⟨m, ?_⟩
  push_cast
  ring

private lemma E_nat_mul (t : ℝ) (k : ℕ) : E ((k : ℝ) * t) = E t ^ k := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma ofReal_norm_sq' (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_E_div (d : ℕ) (hd : 0 < d) (m : ℤ) :
    (∑ j ∈ Finset.range d, E ((m : ℝ) * (j : ℝ) / (d : ℝ))) =
      if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hterm : ∀ j : ℕ, E ((m : ℝ) * (j : ℝ) / (d : ℝ)) = E ((m : ℝ) / (d : ℝ)) ^ j := by
    intro j
    rw [← E_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hdiv : (d : ℤ) ∣ m
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨k, rfl⟩
    have h1 : E (((d : ℝ) * (k : ℝ)) / (d : ℝ)) = 1 := by
      have : ((d : ℝ) * (k : ℝ)) / (d : ℝ) = (k : ℝ) := by
        field_simp [hdR]
      rw [this, E_int]
    simp only [Int.cast_mul, Int.cast_natCast, h1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · simp only [hdiv, ↓reduceIte]
    set ζ : ℂ := E ((m : ℝ) / (d : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have h2 := Complex.exp_eq_one_iff.mp h1
      rcases h2 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdivC : (((m : ℝ) / (d : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc
          2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (d : ℝ) : ℝ) : ℂ) =
              (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hdivR : (m : ℝ) / (d : ℝ) = (k : ℝ) := by
        exact_mod_cast hdivC
      have hmR : (m : ℝ) = (k : ℝ) * (d : ℝ) := (div_eq_iff hdR).mp hdivR
      have hmZ : m = (d : ℤ) * k := by
        have : (m : ℝ) = (((d : ℤ) * k : ℤ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      exact hdiv ⟨k, hmZ⟩
    rw [geom_sum_eq hζ_ne]
    have hζd : ζ ^ d = 1 := by
      rw [← E_nat_mul]
      have : (d : ℝ) * ((m : ℝ) / (d : ℝ)) = (m : ℝ) := by
        field_simp [hdR]
      rw [this, E_int]
    rw [hζd, sub_self, zero_div]

private lemma sum_E_sub_div (d : ℕ) (hd : 0 < d) {a b : ℕ} (ha : a < d) (hb : b < d) :
    (∑ i ∈ Finset.range d, E ((((b : ℤ) - (a : ℤ) : ℤ) : ℝ) * (i : ℝ) / (d : ℝ))) =
      if a = b then (d : ℂ) else 0 := by
  rw [sum_E_div d hd ((b : ℤ) - (a : ℤ))]
  have hiff : ((d : ℤ) ∣ (b : ℤ) - (a : ℤ)) ↔ a = b := by
    constructor
    · rintro ⟨k, hk⟩
      have hlt : -(d : ℤ) < (b : ℤ) - (a : ℤ) := by omega
      have hgt : (b : ℤ) - (a : ℤ) < (d : ℤ) := by omega
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    · rintro rfl
      simp
  simp [hiff]

private lemma plancherel_2d (d : ℕ) (hd : 0 < d) (c : ℕ × ℕ → ℂ) :
    (∑ i ∈ grid d,
      ‖∑ m ∈ grid d, E (-(((i.1 : ℝ) * (m.1 : ℝ) + (i.2 : ℝ) * (m.2 : ℝ)) / (d : ℝ))) * c m‖ ^ 2) =
      (d : ℝ) ^ 2 * ∑ m ∈ grid d, ‖c m‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hL :
      (∑ i ∈ grid d,
        ((‖∑ m ∈ grid d,
            E (-(((i.1 : ℝ) * (m.1 : ℝ) + (i.2 : ℝ) * (m.2 : ℝ)) / (d : ℝ))) * c m‖ : ℂ) ^ 2)) =
        ∑ m₁ ∈ grid d, ∑ m₂ ∈ grid d,
          c m₁ * starRingEnd ℂ (c m₂) *
            ((∑ i₁ ∈ Finset.range d,
                E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i₁ : ℝ) / (d : ℝ))) *
              (∑ i₂ ∈ Finset.range d,
                E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i₂ : ℝ) / (d : ℝ)))) := by
    have hstep : ∀ i ∈ grid d,
        ((‖∑ m ∈ grid d,
            E (-(((i.1 : ℝ) * (m.1 : ℝ) + (i.2 : ℝ) * (m.2 : ℝ)) / (d : ℝ))) * c m‖ : ℂ) ^ 2) =
          ∑ m₁ ∈ grid d, ∑ m₂ ∈ grid d,
            c m₁ * starRingEnd ℂ (c m₂) *
              (E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i.1 : ℝ) / (d : ℝ)) *
                E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i.2 : ℝ) / (d : ℝ))) := by
      intro i _
      rw [ofReal_norm_sq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [map_mul, ← E_neg_eq_conj, neg_neg]
      have hE :
          E (-(((i.1 : ℝ) * (m₁.1 : ℝ) + (i.2 : ℝ) * (m₁.2 : ℝ)) / (d : ℝ))) *
            E (((i.1 : ℝ) * (m₂.1 : ℝ) + (i.2 : ℝ) * (m₂.2 : ℝ)) / (d : ℝ)) =
            E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i.1 : ℝ) / (d : ℝ)) *
              E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i.2 : ℝ) / (d : ℝ)) := by
        rw [← E_add, ← E_add]
        congr 1
        push_cast
        ring
      calc
        E (-(((i.1 : ℝ) * (m₁.1 : ℝ) + (i.2 : ℝ) * (m₁.2 : ℝ)) / (d : ℝ))) * c m₁ *
            (E (((i.1 : ℝ) * (m₂.1 : ℝ) + (i.2 : ℝ) * (m₂.2 : ℝ)) / (d : ℝ)) * starRingEnd ℂ (c m₂)) =
          c m₁ * starRingEnd ℂ (c m₂) *
            (E (-(((i.1 : ℝ) * (m₁.1 : ℝ) + (i.2 : ℝ) * (m₁.2 : ℝ)) / (d : ℝ))) *
              E (((i.1 : ℝ) * (m₂.1 : ℝ) + (i.2 : ℝ) * (m₂.2 : ℝ)) / (d : ℝ))) := by ring
        _ = c m₁ * starRingEnd ℂ (c m₂) *
            (E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i.1 : ℝ) / (d : ℝ)) *
              E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i.2 : ℝ) / (d : ℝ))) := by rw [hE]
    rw [Finset.sum_congr rfl hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold grid
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hL]
  have hR :
      (∑ m₁ ∈ grid d, ∑ m₂ ∈ grid d,
        c m₁ * starRingEnd ℂ (c m₂) *
          ((∑ i₁ ∈ Finset.range d,
              E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i₁ : ℝ) / (d : ℝ))) *
            (∑ i₂ ∈ Finset.range d,
              E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i₂ : ℝ) / (d : ℝ))))) =
        (d : ℂ) ^ 2 * ∑ m ∈ grid d, c m * starRingEnd ℂ (c m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    have hm₁' : m₁.1 < d ∧ m₁.2 < d := by
      simpa [grid, Finset.mem_product, Finset.mem_range] using hm₁
    have hinner : ∀ m₂ ∈ grid d,
        c m₁ * starRingEnd ℂ (c m₂) *
          ((∑ i₁ ∈ Finset.range d,
              E ((((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℝ) * (i₁ : ℝ) / (d : ℝ))) *
            (∑ i₂ ∈ Finset.range d,
              E ((((m₂.2 : ℤ) - (m₁.2 : ℤ) : ℤ) : ℝ) * (i₂ : ℝ) / (d : ℝ)))) =
          if m₂ = m₁ then (d : ℂ) ^ 2 * (c m₁ * starRingEnd ℂ (c m₁)) else 0 := by
      intro m₂ hm₂
      have hm₂' : m₂.1 < d ∧ m₂.2 < d := by
        simpa [grid, Finset.mem_product, Finset.mem_range] using hm₂
      rw [sum_E_sub_div d hd hm₁'.1 hm₂'.1, sum_E_sub_div d hd hm₁'.2 hm₂'.2]
      by_cases heq : m₂ = m₁
      · subst heq
        simp [sq, mul_comm, mul_left_comm, mul_assoc]
      · simp only [heq, ↓reduceIte]
        have hne : m₁.1 ≠ m₂.1 ∨ m₁.2 ≠ m₂.2 := by
          by_contra h
          have h1 : m₁.1 = m₂.1 := Classical.byContradiction (fun hne1 => h (Or.inl hne1))
          have h2 : m₁.2 = m₂.2 := Classical.byContradiction (fun hne2 => h (Or.inr hne2))
          exact heq (Prod.ext h1.symm h2.symm)
        rcases hne with h1 | h2
        · simp [h1]
        · simp [h2]
    rw [Finset.sum_congr rfl hinner]
    simp [hm₁]
  rw [hR]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ofReal_norm_sq]

private lemma integral_E_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [E]
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (E ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t :=
        h2.cexp
      have h4 := h3.div_const c
      have hEq : Complex.exp (c * (t : ℂ)) * c / c = E ((m : ℝ) * t) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold E
        congr 1
        simp only [c]
        push_cast
        ring
      rwa [hEq] at h4
    have hint : IntervalIntegrable (fun t : ℝ => E ((m : ℝ) * t)) MeasureTheory.volume 0 1 :=
      (continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      have : Complex.exp c = E (m : ℝ) := by
        unfold E
        congr 1
      rw [this, E_int]
    simp [h1, div_eq_mul_inv]

private lemma intervalIntegral_finset_sum {ι : Type*} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] (s : Finset ι) (f : ι → ℝ → E') (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      have hsum := IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hfun : (∑ j ∈ s, f j) = (fun x => ∑ j ∈ s, f j x) := by
        ext x
        simp
      rwa [hfun] at hsum
    have hadd : (∫ x in a..b, f i x + ∑ j ∈ s, f j x) =
        (∫ x in a..b, f i x) + ∫ x in a..b, ∑ j ∈ s, f j x :=
      intervalIntegral.integral_add hfi hfs
    simp_rw [Finset.sum_insert hi]
    rw [hadd, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma continuous_sum_aux {α ι E' : Type*} [TopologicalSpace α] [AddCommMonoid E']
    [TopologicalSpace E'] [ContinuousAdd E'] (s : Finset ι) (f : ι → α → E')
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma parseval_2d_torus (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ‖∑ n ∈ S, c n * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hinner_cast : ∀ x : ℝ,
      ((∫ y in (0 : ℝ)..1, ‖∑ n ∈ S, c n * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)‖ ^ 2 : ℝ) : ℂ) =
        ∫ y in (0 : ℝ)..1, ((‖∑ n ∈ S, c n * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [intervalIntegral.integral_ofReal]
  simp_rw [hinner_cast]
  have hexpand : ∀ x y : ℝ,
      ((‖∑ n ∈ S, c n * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          (c n₁ * starRingEnd ℂ (c n₂) * E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) *
            E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y) := by
    intro x y
    rw [ofReal_norm_sq', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, ← E_neg_eq_conj]
    have hE :
        E ((n₁.1 : ℝ) * x + (n₁.2 : ℝ) * y) * E (-((n₂.1 : ℝ) * x + (n₂.2 : ℝ) * y)) =
          E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x) * E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y) := by
      rw [← E_add, ← E_add]
      congr 1
      push_cast
      ring
    calc
      c n₁ * E ((n₁.1 : ℝ) * x + (n₁.2 : ℝ) * y) *
          (starRingEnd ℂ (c n₂) * E (-((n₂.1 : ℝ) * x + (n₂.2 : ℝ) * y))) =
        c n₁ * starRingEnd ℂ (c n₂) *
          (E ((n₁.1 : ℝ) * x + (n₁.2 : ℝ) * y) * E (-((n₂.1 : ℝ) * x + (n₂.2 : ℝ) * y))) := by ring
      _ = c n₁ * starRingEnd ℂ (c n₂) *
          (E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x) * E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y)) := by rw [hE]
      _ = (c n₁ * starRingEnd ℂ (c n₂) * E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) *
            E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y) := by ring
  simp_rw [hexpand]
  have hint_y : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          (c n₁ * starRingEnd ℂ (c n₂) * E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) *
            E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y)) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          (c n₁ * starRingEnd ℂ (c n₂) * (if n₁.2 - n₂.2 = 0 then (1 : ℂ) else 0)) *
            E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x) := by
    intro x
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_E_int]
        ring
      · intro n₂ _
        exact (continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    · intro n₁ _
      have hcont : Continuous (fun y : ℝ => ∑ n₂ ∈ S,
          (c n₁ * starRingEnd ℂ (c n₂) * E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) *
            E (((n₁.2 - n₂.2 : ℤ) : ℝ) * y)) :=
        continuous_sum_aux S _ fun n₂ _ =>
          continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))
      exact hcont.intervalIntegrable 0 1
  simp_rw [hint_y]
  rw [intervalIntegral_finset_sum]
  · have hx :
        (∑ n₁ ∈ S, ∫ x in (0 : ℝ)..1, ∑ n₂ ∈ S,
          (c n₁ * starRingEnd ℂ (c n₂) * (if n₁.2 - n₂.2 = 0 then (1 : ℂ) else 0)) *
            E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) =
          ∑ n₁ ∈ S, c n₁ * starRingEnd ℂ (c n₁) := by
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [intervalIntegral_finset_sum]
      · have hterm : ∀ n₂ ∈ S,
            (∫ x in (0 : ℝ)..1,
              (c n₁ * starRingEnd ℂ (c n₂) * (if n₁.2 - n₂.2 = 0 then (1 : ℂ) else 0)) *
                E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) =
              if n₂ = n₁ then c n₁ * starRingEnd ℂ (c n₁) else 0 := by
          intro n₂ _
          rw [intervalIntegral.integral_const_mul, integral_E_int]
          by_cases heq : n₂ = n₁
          · subst heq
            simp
          · simp only [heq, ↓reduceIte]
            have hne : n₁.1 - n₂.1 ≠ 0 ∨ n₁.2 - n₂.2 ≠ 0 := by
              by_contra h
              have h1 : n₁.1 - n₂.1 = 0 := Classical.byContradiction (fun hne1 => h (Or.inl hne1))
              have h2 : n₁.2 - n₂.2 = 0 := Classical.byContradiction (fun hne2 => h (Or.inr hne2))
              exact heq (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
            rcases hne with h1 | h2
            · simp [h1]
            · simp [h2]
        rw [Finset.sum_congr rfl hterm]
        simp [hn₁]
      · intro n₂ _
        exact (continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [hx]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ofReal_norm_sq]
  · intro n₁ _
    have hcont : Continuous (fun x : ℝ => ∑ n₂ ∈ S,
        (c n₁ * starRingEnd ℂ (c n₂) * (if n₁.2 - n₂.2 = 0 then (1 : ℂ) else 0)) *
          E (((n₁.1 - n₂.1 : ℤ) : ℝ) * x)) :=
      continuous_sum_aux S _ fun n₂ _ =>
        continuous_const.mul (continuous_E.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable 0 1

private lemma modEq_N_add_mul (q : ℕ) (z u : ℤ × ℤ) :
    Int.ModEq (q : ℤ) (N (z + (q : ℤ) • u)) (N z) := by
  have h1 : Int.ModEq (q : ℤ) (z.1 + (q : ℤ) * u.1) z.1 := by
    have : Int.ModEq (q : ℤ) ((q : ℤ) * u.1) 0 := Int.modEq_zero_iff_dvd.mpr ⟨u.1, rfl⟩
    have h1' := (Int.ModEq.rfl (a := z.1) (n := (q : ℤ))).add this
    rwa [add_zero] at h1'
  have h2 : Int.ModEq (q : ℤ) (z.2 + (q : ℤ) * u.2) z.2 := by
    have : Int.ModEq (q : ℤ) ((q : ℤ) * u.2) 0 := Int.modEq_zero_iff_dvd.mpr ⟨u.2, rfl⟩
    have h2' := (Int.ModEq.rfl (a := z.2) (n := (q : ℤ))).add this
    rwa [add_zero] at h2'
  have hN : N (z + (q : ℤ) • u) = (z.1 + (q : ℤ) * u.1) ^ 2 + (z.2 + (q : ℤ) * u.2) ^ 2 := by
    simp only [N, Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
  rw [hN]
  exact (h1.pow 2).add (h2.pow 2)

private lemma ok_add_q_smul (q : ℕ) (a : ℤ) (w z u : ℤ × ℤ) :
    Int.ModEq (q : ℤ) (N (z + (q : ℤ) • u) * N w) a ↔
      Int.ModEq (q : ℤ) (N z * N w) a := by
  have h := (modEq_N_add_mul q z u).mul_right (N w)
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

private lemma ok_add_kq_smul (q : ℕ) (a : ℤ) (w z : ℤ × ℤ) (k : ℤ) :
    Int.ModEq (q : ℤ) (N (z + (k * (q : ℤ)) • w) * N w) a ↔
      Int.ModEq (q : ℤ) (N z * N w) a := by
  have hEq : z + (k * (q : ℤ)) • w = z + (q : ℤ) • (k • w) := by
    ext
    · simp only [Prod.fst_add, zsmul_prod_fst]; ring
    · simp only [Prod.snd_add, zsmul_prod_snd]; ring
  rw [hEq]
  exact ok_add_q_smul q a w z (k • w)

private lemma ok_liftZ_add_q_nsmul (q : ℕ) (a : ℤ) (w : ℤ × ℤ) (i : ℕ × ℕ) (n : ℤ × ℤ) :
    Int.ModEq (q : ℤ) (N (liftZ i + q • n) * N w) a ↔
      Int.ModEq (q : ℤ) (N (liftZ i) * N w) a := by
  have hEq : liftZ i + q • n = liftZ i + (q : ℤ) • n := by
    ext
    · simp only [Prod.fst_add, nsmul_prod_fst, zsmul_prod_fst]
    · simp only [Prod.snd_add, nsmul_prod_snd, zsmul_prod_snd]
  rw [hEq]
  exact ok_add_q_smul q a w (liftZ i) n

private lemma tsum_split_grid (q : ℕ) (hq : 0 < q) (φ : ℤ × ℤ → ℝ)
    (hfin : (Function.support φ).Finite) :
    (∑' z : ℤ × ℤ, φ z) = ∑ i ∈ grid q, ∑' n : ℤ × ℤ, φ (liftZ i + q • n) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  let S : Finset (ℤ × ℤ) := hfin.toFinset
  have hL : (∑' z : ℤ × ℤ, φ z) = ∑ z ∈ S, φ z := by
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr hne)
  rw [hL]
  let res : ℤ × ℤ → ℕ × ℕ := fun z =>
    ((z.1 % (q : ℤ)).toNat, (z.2 % (q : ℤ)).toNat)
  have hmaps : ∀ z ∈ S, res z ∈ grid q := by
    intro z _
    have h1 : 0 ≤ z.1 % (q : ℤ) := Int.emod_nonneg z.1 hqZ.ne'
    have h1' : z.1 % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z.1 hqZ
    have h2 : 0 ≤ z.2 % (q : ℤ) := Int.emod_nonneg z.2 hqZ.ne'
    have h2' : z.2 % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z.2 hqZ
    simp only [grid, res, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i.1 < q ∧ i.2 < q := by
    simpa [grid, Finset.mem_product, Finset.mem_range] using hi
  let Sf : Finset (ℤ × ℤ) := S.filter (fun z => res z = i)
  let Sn : Finset (ℤ × ℤ) := Sf.image (fun z => (z.1 / (q : ℤ), z.2 / (q : ℤ)))
  have hR : (∑' n : ℤ × ℤ, φ (liftZ i + q • n)) = ∑ n ∈ Sn, φ (liftZ i + q • n) := by
    apply tsum_eq_sum
    intro n hn
    by_contra hne
    have hmemS : liftZ i + q • n ∈ S := hfin.mem_toFinset.mpr hne
    have hres : res (liftZ i + q • n) = i := by
      have h1 : ((i.1 : ℤ) + (q : ℤ) * n.1) % (q : ℤ) = (i.1 : ℤ) := by
        rw [Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hi'.1)]
      have h2 : ((i.2 : ℤ) + (q : ℤ) * n.2) % (q : ℤ) = (i.2 : ℤ) := by
        rw [Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hi'.2)]
      ext
      · simp only [res, liftZ, Prod.fst_add, nsmul_prod_fst, h1, Int.toNat_natCast]
      · simp only [res, liftZ, Prod.snd_add, nsmul_prod_snd, h2, Int.toNat_natCast]
    have hmemSf : liftZ i + q • n ∈ Sf := Finset.mem_filter.mpr ⟨hmemS, hres⟩
    have hdiv : (((liftZ i + q • n).1 / (q : ℤ)), ((liftZ i + q • n).2 / (q : ℤ))) = n := by
      have h1 : ((i.1 : ℤ) + (q : ℤ) * n.1) / (q : ℤ) = n.1 := by
        rw [Int.add_mul_ediv_left _ _ hqZ.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hi'.1), zero_add]
      have h2 : ((i.2 : ℤ) + (q : ℤ) * n.2) / (q : ℤ) = n.2 := by
        rw [Int.add_mul_ediv_left _ _ hqZ.ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hi'.2), zero_add]
      ext
      · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, h1]
      · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, h2]
    exact hn (Finset.mem_image.mpr ⟨liftZ i + q • n, hmemSf, hdiv⟩)
  rw [hR]
  symm
  refine Finset.sum_bij (fun n _ => liftZ i + q • n) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    have hzr : res z = i := (Finset.mem_filter.mp hz).2
    have h1_nonneg : 0 ≤ z.1 % (q : ℤ) := Int.emod_nonneg z.1 hqZ.ne'
    have h2_nonneg : 0 ≤ z.2 % (q : ℤ) := Int.emod_nonneg z.2 hqZ.ne'
    have hi1 : (i.1 : ℤ) = z.1 % (q : ℤ) := by
      have := congrArg Prod.fst hzr
      simp only [res] at this
      rw [← this, Int.toNat_of_nonneg h1_nonneg]
    have hi2 : (i.2 : ℤ) = z.2 % (q : ℤ) := by
      have := congrArg Prod.snd hzr
      simp only [res] at this
      rw [← this, Int.toNat_of_nonneg h2_nonneg]
    have hreconst : liftZ i + q • (z.1 / (q : ℤ), z.2 / (q : ℤ)) = z := by
      ext
      · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, hi1]
        exact Int.emod_add_mul_ediv z.1 (q : ℤ)
      · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, hi2]
        exact Int.emod_add_mul_ediv z.2 (q : ℤ)
    rwa [hreconst]
  · intro n₁ _ n₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [liftZ, Prod.fst_add, Prod.snd_add, nsmul_prod_fst, nsmul_prod_snd] at h1 h2
    ext
    · exact mul_left_cancel₀ hqZ.ne' (by linarith)
    · exact mul_left_cancel₀ hqZ.ne' (by linarith)
  · intro z hz
    refine ⟨(z.1 / (q : ℤ), z.2 / (q : ℤ)), Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    have hzr : res z = i := (Finset.mem_filter.mp hz).2
    have h1_nonneg : 0 ≤ z.1 % (q : ℤ) := Int.emod_nonneg z.1 hqZ.ne'
    have h2_nonneg : 0 ≤ z.2 % (q : ℤ) := Int.emod_nonneg z.2 hqZ.ne'
    have hi1 : (i.1 : ℤ) = z.1 % (q : ℤ) := by
      have := congrArg Prod.fst hzr
      simp only [res] at this
      rw [← this, Int.toNat_of_nonneg h1_nonneg]
    have hi2 : (i.2 : ℤ) = z.2 % (q : ℤ) := by
      have := congrArg Prod.snd hzr
      simp only [res] at this
      rw [← this, Int.toNat_of_nonneg h2_nonneg]
    ext
    · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, hi1]
      exact Int.emod_add_mul_ediv z.1 (q : ℤ)
    · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, hi2]
      exact Int.emod_add_mul_ediv z.2 (q : ℤ)
  · intro n _
    rfl

private lemma part1_lifting (f : ℤ × ℤ → ℂ) (q : ℕ) (hq : 0 < q)
    (hf : (Function.support f).Finite) (x y : ℝ) (i : ℕ × ℕ) :
    (∑' n : ℤ × ℤ, f (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
      (∑ j ∈ grid q,
        E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
          (∑' z : ℤ × ℤ, f z * E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q)))) / (q : ℂ) ^ 2 := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  let Sf : Finset (ℤ × ℤ) := hf.toFinset
  have hF_sum : ∀ u v : ℝ,
      (∑' z : ℤ × ℤ, f z * E (z.1 * u + z.2 * v)) = ∑ z ∈ Sf, f z * E (z.1 * u + z.2 * v) := by
    intro u v
    apply tsum_eq_sum
    intro z hz
    have hfz : f z = 0 := by
      by_contra hne
      exact hz (hf.mem_toFinset.mpr hne)
    rw [hfz, zero_mul]
  have hB_sum :
      (∑ j ∈ grid q,
        E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
          (∑' z : ℤ × ℤ, f z * E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q)))) =
        ∑ z ∈ Sf, f z * E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
          ((∑ j₁ ∈ Finset.range q, E ((((z.1 - i.1 : ℤ) : ℝ) * (j₁ : ℝ)) / (q : ℝ))) *
            (∑ j₂ ∈ Finset.range q, E ((((z.2 - i.2 : ℤ) : ℝ) * (j₂ : ℝ)) / (q : ℝ)))) := by
    have hterm : ∀ j ∈ grid q,
        E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
          (∑' z : ℤ × ℤ, f z * E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q))) =
          ∑ z ∈ Sf, f z *
            (E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
              (E ((((z.1 - i.1 : ℤ) : ℝ) * (j.1 : ℝ)) / (q : ℝ)) *
                E ((((z.2 - i.2 : ℤ) : ℝ) * (j.2 : ℝ)) / (q : ℝ)))) := by
      intro j _
      rw [hF_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hE :
          E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
            E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q)) =
            E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
              (E ((((z.1 - i.1 : ℤ) : ℝ) * (j.1 : ℝ)) / (q : ℝ)) *
                E ((((z.2 - i.2 : ℤ) : ℝ) * (j.2 : ℝ)) / (q : ℝ))) := by
        rw [← E_add, ← E_add, ← E_add]
        congr 1
        push_cast
        ring
      calc
        E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
            (f z * E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q))) =
          f z * (E (-((i.1 : ℝ) * ((x + j.1) / q) + (i.2 : ℝ) * ((y + j.2) / q))) *
            E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q))) := by ring
        _ = f z * (E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
              (E ((((z.1 - i.1 : ℤ) : ℝ) * (j.1 : ℝ)) / (q : ℝ)) *
                E ((((z.2 - i.2 : ℤ) : ℝ) * (j.2 : ℝ)) / (q : ℝ)))) := by rw [hE]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hmul : ∀ j ∈ grid q,
        f z * (E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
          (E ((((z.1 - i.1 : ℤ) : ℝ) * (j.1 : ℝ)) / (q : ℝ)) *
            E ((((z.2 - i.2 : ℤ) : ℝ) * (j.2 : ℝ)) / (q : ℝ)))) =
        (f z * E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ))) *
          (E ((((z.1 - i.1 : ℤ) : ℝ) * (j.1 : ℝ)) / (q : ℝ)) *
            E ((((z.2 - i.2 : ℤ) : ℝ) * (j.2 : ℝ)) / (q : ℝ))) := fun j _ => by ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    congr 1
    unfold grid
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hB_sum]
  have hsimp : ∀ z ∈ Sf,
      f z * E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ)) *
        ((∑ j₁ ∈ Finset.range q, E ((((z.1 - i.1 : ℤ) : ℝ) * (j₁ : ℝ)) / (q : ℝ))) *
          (∑ j₂ ∈ Finset.range q, E ((((z.2 - i.2 : ℤ) : ℝ) * (j₂ : ℝ)) / (q : ℝ)))) =
        if (q : ℤ) ∣ (z.1 - i.1) ∧ (q : ℤ) ∣ (z.2 - i.2) then
          (f z * E ((((z.1 - i.1 : ℤ) : ℝ) * x + ((z.2 - i.2 : ℤ) : ℝ) * y) / (q : ℝ))) * (q : ℂ) ^ 2
        else 0 := by
    intro z _
    rw [sum_E_div q hq (z.1 - i.1), sum_E_div q hq (z.2 - i.2)]
    by_cases h1 : (q : ℤ) ∣ (z.1 - i.1) <;> by_cases h2 : (q : ℤ) ∣ (z.2 - i.2)
    · simp only [h1, h2, and_self, ↓reduceIte, sq]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, false_and, ↓reduceIte, zero_mul, mul_zero]
    · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, ← Finset.sum_mul]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hqC)]
  let Sfilt : Finset (ℤ × ℤ) := Sf.filter (fun z => (q : ℤ) ∣ (z.1 - i.1) ∧ (q : ℤ) ∣ (z.2 - i.2))
  let Sn : Finset (ℤ × ℤ) := Sfilt.image (fun z => ((z.1 - i.1) / (q : ℤ), (z.2 - i.2) / (q : ℤ)))
  have hG_sum :
      (∑' n : ℤ × ℤ, f (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
        ∑ n ∈ Sn, f (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y) := by
    apply tsum_eq_sum
    intro n hn
    have hfn : f (liftZ i + q • n) = 0 := by
      by_contra hne
      have hmemSf : liftZ i + q • n ∈ Sf := hf.mem_toFinset.mpr hne
      have hd1 : (q : ℤ) ∣ ((liftZ i + q • n).1 - i.1) := by
        refine ⟨n.1, ?_⟩
        simp only [liftZ, Prod.fst_add, nsmul_prod_fst]
        ring
      have hd2 : (q : ℤ) ∣ ((liftZ i + q • n).2 - i.2) := by
        refine ⟨n.2, ?_⟩
        simp only [liftZ, Prod.snd_add, nsmul_prod_snd]
        ring
      have hmemFilt : liftZ i + q • n ∈ Sfilt := Finset.mem_filter.mpr ⟨hmemSf, hd1, hd2⟩
      have himg : (((liftZ i + q • n).1 - i.1) / (q : ℤ), ((liftZ i + q • n).2 - i.2) / (q : ℤ)) = n := by
        ext
        · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, add_sub_cancel_left]
          exact Int.mul_ediv_cancel_left n.1 hqZ
        · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, add_sub_cancel_left]
          exact Int.mul_ediv_cancel_left n.2 hqZ
      exact hn (Finset.mem_image.mpr ⟨liftZ i + q • n, hmemFilt, himg⟩)
    rw [hfn, zero_mul]
  rw [hG_sum]
  refine Finset.sum_bij (fun n _ => liftZ i + q • n) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨z, hz, rfl⟩
    have hdiv := (Finset.mem_filter.mp hz).2
    have hreconst : liftZ i + q • (((z.1 - i.1) / (q : ℤ)), ((z.2 - i.2) / (q : ℤ))) = z := by
      ext
      · simp only [liftZ, Prod.fst_add, nsmul_prod_fst]
        linarith [Int.mul_ediv_cancel' hdiv.1]
      · simp only [liftZ, Prod.snd_add, nsmul_prod_snd]
        linarith [Int.mul_ediv_cancel' hdiv.2]
    rwa [hreconst]
  · intro n₁ _ n₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [liftZ, Prod.fst_add, Prod.snd_add, nsmul_prod_fst, nsmul_prod_snd] at h1 h2
    ext
    · exact mul_left_cancel₀ hqZ (by linarith)
    · exact mul_left_cancel₀ hqZ (by linarith)
  · intro z hz
    refine ⟨((z.1 - i.1) / (q : ℤ), (z.2 - i.2) / (q : ℤ)), Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    have hdiv := (Finset.mem_filter.mp hz).2
    ext
    · simp only [liftZ, Prod.fst_add, nsmul_prod_fst]
      linarith [Int.mul_ediv_cancel' hdiv.1]
    · simp only [liftZ, Prod.snd_add, nsmul_prod_snd]
      linarith [Int.mul_ediv_cancel' hdiv.2]
  · intro n _
    congr 2
    simp only [liftZ, Prod.fst_add, Prod.snd_add, nsmul_prod_fst, nsmul_prod_snd, add_sub_cancel_left]
    push_cast
    field_simp [hqR]

private lemma part3_grouping (A : ℕ × ℕ → ℂ) (q h : ℕ) (hq : 0 < q) (hh : h ∣ q)
    (x y : ℝ) (r : ℕ × ℕ) :
    let J := fun m : ℕ × ℕ => r + (q / h) • m
    (∑ i ∈ grid h, ‖(∑ m ∈ grid h,
      E (-((i.1 : ℝ) * ((x + (J m).1) / q) + (i.2 : ℝ) * ((y + (J m).2) / q))) * A (J m)) / (q : ℂ) ^ 2‖ ^ 2) =
      (h : ℝ) ^ 2 / (q : ℝ) ^ 4 * ∑ m ∈ grid h, ‖A (J m)‖ ^ 2 := by
  intro J
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh hq
  have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh_pos.ne'
  have hqhR : ((q / h : ℕ) : ℝ) / (q : ℝ) = 1 / (h : ℝ) := by
    have hmul : (q / h : ℕ) * h = q := Nat.div_mul_cancel hh
    have hmulR : ((q / h : ℕ) : ℝ) * (h : ℝ) = (q : ℝ) := by exact_mod_cast hmul
    field_simp [hqR, hhR]
    linarith
  have hnorm : ∀ i ∈ grid h,
      ‖(∑ m ∈ grid h,
        E (-((i.1 : ℝ) * ((x + (J m).1) / q) + (i.2 : ℝ) * ((y + (J m).2) / q))) * A (J m)) / (q : ℂ) ^ 2‖ ^ 2 =
        (1 / (q : ℝ) ^ 4) *
          ‖∑ m ∈ grid h,
            E (-(((i.1 : ℝ) * (m.1 : ℝ) + (i.2 : ℝ) * (m.2 : ℝ)) / (h : ℝ))) * A (J m)‖ ^ 2 := by
    intro i _
    have hsum :
        (∑ m ∈ grid h,
          E (-((i.1 : ℝ) * ((x + (J m).1) / q) + (i.2 : ℝ) * ((y + (J m).2) / q))) * A (J m)) =
        E (-((i.1 : ℝ) * ((x + r.1) / q) + (i.2 : ℝ) * ((y + r.2) / q))) *
          ∑ m ∈ grid h,
            E (-(((i.1 : ℝ) * (m.1 : ℝ) + (i.2 : ℝ) * (m.2 : ℝ)) / (h : ℝ))) * A (J m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [J, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_assoc, ← E_add]
      congr 2
      push_cast
      have h1 : ((q / h : ℕ) : ℝ) * (m.1 : ℝ) / (q : ℝ) = (m.1 : ℝ) / (h : ℝ) := by
        calc
          ((q / h : ℕ) : ℝ) * (m.1 : ℝ) / (q : ℝ) = (((q / h : ℕ) : ℝ) / (q : ℝ)) * (m.1 : ℝ) := by ring
          _ = (1 / (h : ℝ)) * (m.1 : ℝ) := by rw [hqhR]
          _ = (m.1 : ℝ) / (h : ℝ) := by ring
      have h2 : ((q / h : ℕ) : ℝ) * (m.2 : ℝ) / (q : ℝ) = (m.2 : ℝ) / (h : ℝ) := by
        calc
          ((q / h : ℕ) : ℝ) * (m.2 : ℝ) / (q : ℝ) = (((q / h : ℕ) : ℝ) / (q : ℝ)) * (m.2 : ℝ) := by ring
          _ = (1 / (h : ℝ)) * (m.2 : ℝ) := by rw [hqhR]
          _ = (m.2 : ℝ) / (h : ℝ) := by ring
      have h1' : (x + ((r.1 : ℝ) + ((q / h : ℕ) : ℝ) * (m.1 : ℝ))) / (q : ℝ) =
          (x + (r.1 : ℝ)) / (q : ℝ) + (m.1 : ℝ) / (h : ℝ) := by
        rw [← h1]
        ring
      have h2' : (y + ((r.2 : ℝ) + ((q / h : ℕ) : ℝ) * (m.2 : ℝ))) / (q : ℝ) =
          (y + (r.2 : ℝ)) / (q : ℝ) + (m.2 : ℝ) / (h : ℝ) := by
        rw [← h2]
        ring
      rw [h1', h2']
      ring
    rw [hsum, norm_div, norm_mul, norm_E, one_mul, norm_pow, Complex.norm_natCast]
    ring
  rw [Finset.sum_congr rfl hnorm, ← Finset.mul_sum, plancherel_2d h hh_pos (fun m => A (J m))]
  ring

private lemma part4_class (f : ℤ × ℤ → ℂ) (p : ℤ → ℂ) (q : ℕ) (a : ℤ) (w : ℤ × ℤ)
    (hq : 0 < q) (hp : (Function.support p).Finite)
    (hg_fin : (Function.support (fun z : ℤ × ℤ => ∑' k : ℤ,
      p k * (if Int.ModEq (q : ℤ) (N (z + (k * (q : ℤ)) • w) * N w) a then
        f (z + (k * (q : ℤ)) • w) else 0))).Finite)
    (hG_fin : ∀ i : ℕ × ℕ, (Function.support (fun n : ℤ × ℤ => f (liftZ i + q • n))).Finite)
    (i : ℕ × ℕ) :
    let G := fun (i : ℕ × ℕ) (x y : ℝ) => ∑' n : ℤ × ℤ, f (liftZ i + q • n) * E (n.1 * x + n.2 * y)
    let ok := fun z => Int.ModEq (q : ℤ) (N z * N w) a
    let g := fun z : ℤ × ℤ => ∑' k : ℤ,
      p k * (if ok (z + (k * (q : ℤ)) • w) then f (z + (k * (q : ℤ)) • w) else 0)
    let Phat := fun x y : ℝ => ∑' k : ℤ, p k * E (-(k : ℝ) * (w.1 * x + w.2 * y))
    (∑' n : ℤ × ℤ, ‖g (liftZ i + q • n)‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        if ok (liftZ i) then ‖Phat x y‖ ^ 2 * ‖G i x y‖ ^ 2 else 0 := by
  intro G ok g Phat
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  let Sp : Finset ℤ := hp.toFinset
  have hPhat_sum : ∀ x y : ℝ, Phat x y = ∑ k ∈ Sp, p k * E (-(k : ℝ) * (w.1 * x + w.2 * y)) := by
    intro x y
    apply tsum_eq_sum
    intro k hk
    have hpk : p k = 0 := by
      by_contra hne
      exact hk (hp.mem_toFinset.mpr hne)
    rw [hpk, zero_mul]
  by_cases hok : ok (liftZ i)
  · simp only [hok, ↓reduceIte]
    have hg_fin_i : (Function.support (fun n : ℤ × ℤ => g (liftZ i + q • n))).Finite := by
      let Sg : Finset (ℤ × ℤ) := hg_fin.toFinset
      let Sfilt : Finset (ℤ × ℤ) := Sg.filter (fun z => (q : ℤ) ∣ (z.1 - i.1) ∧ (q : ℤ) ∣ (z.2 - i.2))
      let Sn : Finset (ℤ × ℤ) := Sfilt.image (fun z => ((z.1 - i.1) / (q : ℤ), (z.2 - i.2) / (q : ℤ)))
      refine Sn.finite_toSet.subset ?_
      intro n hn
      rw [Function.mem_support] at hn
      have hmemSg : liftZ i + q • n ∈ Sg := hg_fin.mem_toFinset.mpr hn
      have hd1 : (q : ℤ) ∣ ((liftZ i + q • n).1 - i.1) :=
        ⟨n.1, by simp only [liftZ, Prod.fst_add, nsmul_prod_fst]; ring⟩
      have hd2 : (q : ℤ) ∣ ((liftZ i + q • n).2 - i.2) :=
        ⟨n.2, by simp only [liftZ, Prod.snd_add, nsmul_prod_snd]; ring⟩
      have himg : (((liftZ i + q • n).1 - i.1) / (q : ℤ), ((liftZ i + q • n).2 - i.2) / (q : ℤ)) = n := by
        ext
        · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, add_sub_cancel_left]
          exact Int.mul_ediv_cancel_left n.1 hqZ
        · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, add_sub_cancel_left]
          exact Int.mul_ediv_cancel_left n.2 hqZ
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨liftZ i + q • n, Finset.mem_filter.mpr ⟨hmemSg, hd1, hd2⟩, himg⟩)
    let Sgi : Finset (ℤ × ℤ) := hg_fin_i.toFinset
    have htsum_eq : (∑' n : ℤ × ℤ, ‖g (liftZ i + q • n)‖ ^ 2) =
        ∑ n ∈ Sgi, ‖g (liftZ i + q • n)‖ ^ 2 := by
      apply tsum_eq_sum
      intro n hn
      have h0 : g (liftZ i + q • n) = 0 := by
        by_contra hne
        exact hn (hg_fin_i.mem_toFinset.mpr hne)
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [htsum_eq, ← parseval_2d_torus Sgi (fun n => g (liftZ i + q • n))]
    have hhat : ∀ x y : ℝ,
        (∑ n ∈ Sgi, g (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
          Phat x y * G i x y := by
      intro x y
      have hgn : ∀ n : ℤ × ℤ,
          g (liftZ i + q • n) = ∑ k ∈ Sp, p k * f (liftZ i + q • (n + k • w)) := by
        intro n
        have h1 : g (liftZ i + q • n) = ∑ k ∈ Sp,
            p k * (if ok (liftZ i + q • n + (k * (q : ℤ)) • w) then
              f (liftZ i + q • n + (k * (q : ℤ)) • w) else 0) := by
          apply tsum_eq_sum
          intro k hk
          have hpk : p k = 0 := by
            by_contra hne
            exact hk (hp.mem_toFinset.mpr hne)
          rw [hpk, zero_mul]
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hok' : ok (liftZ i + q • n + (k * (q : ℤ)) • w) := by
          simp only [ok]
          rw [ok_add_kq_smul q a w (liftZ i + q • n) k, ok_liftZ_add_q_nsmul q a w i n]
          exact hok
        simp only [hok', ↓reduceIte]
        have hidx : liftZ i + q • n + (k * (q : ℤ)) • w = liftZ i + q • (n + k • w) := by
          ext
          · simp only [Prod.fst_add, nsmul_prod_fst, zsmul_prod_fst]; ring
          · simp only [Prod.snd_add, nsmul_prod_snd, zsmul_prod_snd]; ring
        rw [hidx]
      let Si : Finset (ℤ × ℤ) := (hG_fin i).toFinset
      let Sbig : Finset (ℤ × ℤ) := Sgi ∪ (Si ×ˢ Sp).image (fun mk => mk.1 - mk.2 • w)
      have hL2 : (∑ n ∈ Sgi, g (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
          ∑ n ∈ Sbig, g (liftZ i + q • n) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y) := by
        refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
        have h0 : g (liftZ i + q • n) = 0 := by
          by_contra hne
          exact hn (hg_fin_i.mem_toFinset.mpr hne)
        rw [h0, zero_mul]
      rw [hL2]
      simp_rw [hgn, Finset.sum_mul]
      rw [Finset.sum_comm, hPhat_sum x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hshift :
          (∑ n ∈ Sbig, p k * f (liftZ i + q • (n + k • w)) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
            p k * E (-(k : ℝ) * (w.1 * x + w.2 * y)) *
              ∑ m ∈ Si, f (liftZ i + q • m) * E ((m.1 : ℝ) * x + (m.2 : ℝ) * y) := by
        rw [Finset.mul_sum]
        have hLHS_filter :
            (∑ n ∈ Sbig, p k * f (liftZ i + q • (n + k • w)) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y)) =
              ∑ n ∈ Sbig.filter (fun n => n + k • w ∈ Si),
                p k * f (liftZ i + q • (n + k • w)) * E ((n.1 : ℝ) * x + (n.2 : ℝ) * y) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun n hnSbig hn => ?_
          have hnot : n + k • w ∉ Si := fun hm => hn (Finset.mem_filter.mpr ⟨hnSbig, hm⟩)
          have h0 : f (liftZ i + q • (n + k • w)) = 0 := by
            by_contra hne
            exact hnot ((hG_fin i).mem_toFinset.mpr hne)
          rw [h0, mul_zero, zero_mul]
        rw [hLHS_filter]
        refine Finset.sum_bij (fun n _ => n + k • w) ?_ ?_ ?_ ?_
        · intro n hn
          exact (Finset.mem_filter.mp hn).2
        · intro n₁ _ n₂ _ heq
          exact add_right_cancel heq
        · intro m hm
          refine ⟨m - k • w, ?_, sub_add_cancel m (k • w)⟩
          refine Finset.mem_filter.mpr ⟨?_, by rwa [sub_add_cancel]⟩
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨(m, k), Finset.mem_product.mpr ⟨hm, hk⟩, rfl⟩
        · intro n _
          have hE :
              E ((n.1 : ℝ) * x + (n.2 : ℝ) * y) =
                E (-(k : ℝ) * (w.1 * x + w.2 * y)) *
                  E (((n + k • w).1 : ℝ) * x + ((n + k • w).2 : ℝ) * y) := by
            rw [← E_add]
            congr 1
            simp only [Prod.fst_add, Prod.snd_add, zsmul_prod_fst, zsmul_prod_snd]
            push_cast
            ring
          rw [hE]
          ring
      rw [hshift]
      congr 1
      symm
      apply tsum_eq_sum
      intro m hm
      have h0 : f (liftZ i + q • m) = 0 := by
        by_contra hne
        exact hm ((hG_fin i).mem_toFinset.mpr hne)
      rw [h0, zero_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [hhat x y, norm_mul, mul_pow]
  · simp only [hok, ↓reduceIte]
    have hzero : ∀ n : ℤ × ℤ, g (liftZ i + q • n) = 0 := by
      intro n
      have hterm0 : ∀ k : ℤ,
          p k * (if ok (liftZ i + q • n + (k * (q : ℤ)) • w) then
            f (liftZ i + q • n + (k * (q : ℤ)) • w) else 0) = 0 := by
        intro k
        have hnot : ¬ ok (liftZ i + q • n + (k * (q : ℤ)) • w) := by
          simp only [ok]
          rw [ok_add_kq_smul q a w (liftZ i + q • n) k, ok_liftZ_add_q_nsmul q a w i n]
          exact hok
        simp only [hnot, ↓reduceIte, mul_zero]
      simp only [g, hterm0, tsum_zero]
    have hznorm : ∀ n : ℤ × ℤ, ‖g (liftZ i + q • n)‖ ^ 2 = 0 := fun n => by
      rw [hzero n, norm_zero, zero_pow two_ne_zero]
    simp only [hznorm, tsum_zero, intervalIntegral.integral_zero]

private lemma swap_sum_double_integral (S : Finset (ℕ × ℕ)) (P : ℝ → ℝ → ℂ)
    (H : ℕ × ℕ → ℝ → ℝ → ℂ) (ok : ℕ × ℕ → Prop) [DecidablePred ok]
    (hP : Continuous (fun xy : ℝ × ℝ => P xy.1 xy.2))
    (hH : ∀ i ∈ S, Continuous (fun xy : ℝ × ℝ => H i xy.1 xy.2)) :
    (∑ i ∈ S, ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ‖P x y‖ ^ 2 * ∑ i ∈ S, if ok i then ‖H i x y‖ ^ 2 else 0 := by
  have hcont_term : ∀ i ∈ S,
      Continuous (fun xy : ℝ × ℝ =>
        if ok i then ‖P xy.1 xy.2‖ ^ 2 * ‖H i xy.1 xy.2‖ ^ 2 else 0) := by
    intro i hi
    by_cases hok : ok i
    · simp only [hok, ↓reduceIte]
      exact (hP.norm.pow 2).mul ((hH i hi).norm.pow 2)
    · simp only [hok, ↓reduceIte]
      exact continuous_const
  have hcont_inner : ∀ i ∈ S,
      Continuous (fun x : ℝ =>
        ∫ y in (0 : ℝ)..1,
          if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0) := by
    intro i hi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcont_term i hi) 0 1
  rw [← intervalIntegral_finset_sum S
    (fun i x => ∫ y in (0 : ℝ)..1, if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0)
    0 1 (fun i hi => (hcont_inner i hi).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hint_y : ∀ i ∈ S,
      IntervalIntegrable (fun y : ℝ => if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0)
        MeasureTheory.volume 0 1 := by
    intro i hi
    have hcy : Continuous (fun y : ℝ =>
        if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0) :=
      (hcont_term i hi).comp (continuous_const.prodMk continuous_id)
    exact hcy.intervalIntegrable 0 1
  rw [← intervalIntegral_finset_sum S
    (fun i y => if ok i then ‖P x y‖ ^ 2 * ‖H i x y‖ ^ 2 else 0)
    0 1 hint_y]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hok : ok i
  · simp only [hok, ↓reduceIte]
  · simp only [hok, ↓reduceIte, mul_zero]

private lemma part4_parseval (f : ℤ × ℤ → ℂ) (p : ℤ → ℂ) (q : ℕ) (a : ℤ) (w : ℤ × ℤ)
    (hq : 0 < q) (hf : (Function.support f).Finite) (hp : (Function.support p).Finite) :
    let G := fun (i : ℕ × ℕ) (x y : ℝ) => ∑' n : ℤ × ℤ, f (liftZ i + q • n) * E (n.1 * x + n.2 * y)
    let ok := fun z => Int.ModEq (q : ℤ) (N z * N w) a
    let g := fun z : ℤ × ℤ => ∑' k : ℤ,
      p k * (if ok (z + (k * (q : ℤ)) • w) then f (z + (k * (q : ℤ)) • w) else 0)
    (∑' z, ‖g z‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        ‖∑' k : ℤ, p k * E (-(k : ℝ) * (w.1 * x + w.2 * y))‖ ^ 2 *
          ∑ i ∈ grid q, if ok (liftZ i) then ‖G i x y‖ ^ 2 else 0 := by
  intro G ok g
  have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
  let Sf : Finset (ℤ × ℤ) := hf.toFinset
  let Sp : Finset ℤ := hp.toFinset
  have hg_fin : (Function.support g).Finite := by
    let Sbox : Finset (ℤ × ℤ) := (Sf ×ˢ Sp).image (fun zk => zk.1 - (zk.2 * (q : ℤ)) • w)
    refine Sbox.finite_toSet.subset ?_
    intro z hz
    rw [Function.mem_support] at hz
    have hex : ∃ k : ℤ, p k * (if ok (z + (k * (q : ℤ)) • w) then f (z + (k * (q : ℤ)) • w) else 0) ≠ 0 := by
      by_contra hall
      have hall' : ∀ k : ℤ, p k * (if ok (z + (k * (q : ℤ)) • w) then f (z + (k * (q : ℤ)) • w) else 0) = 0 :=
        fun k => Classical.byContradiction (fun hne => hall ⟨k, hne⟩)
      exact hz (by simp only [g, hall', tsum_zero])
    rcases hex with ⟨k, hk⟩
    have hpk : p k ≠ 0 := left_ne_zero_of_mul hk
    have hif : (if ok (z + (k * (q : ℤ)) • w) then f (z + (k * (q : ℤ)) • w) else 0) ≠ 0 :=
      right_ne_zero_of_mul hk
    have hfk : f (z + (k * (q : ℤ)) • w) ≠ 0 := by
      split_ifs at hif with hok
      · exact hif
      · contradiction
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    refine ⟨(z + (k * (q : ℤ)) • w, k), Finset.mem_product.mpr ⟨hf.mem_toFinset.mpr hfk, hp.mem_toFinset.mpr hpk⟩, ?_⟩
    simp
  have hgnorm_fin : (Function.support (fun z => ‖g z‖ ^ 2)).Finite := by
    refine hg_fin.subset ?_
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro h0
    exact hz (by rw [h0, norm_zero, zero_pow two_ne_zero])
  rw [tsum_split_grid q hq (fun z => ‖g z‖ ^ 2) hgnorm_fin]
  let Phat : ℝ → ℝ → ℂ := fun x y => ∑' k : ℤ, p k * E (-(k : ℝ) * (w.1 * x + w.2 * y))
  have hPhat_sum : ∀ x y : ℝ, Phat x y = ∑ k ∈ Sp, p k * E (-(k : ℝ) * (w.1 * x + w.2 * y)) := by
    intro x y
    apply tsum_eq_sum
    intro k hk
    have hpk : p k = 0 := by
      by_contra hne
      exact hk (hp.mem_toFinset.mpr hne)
    rw [hpk, zero_mul]
  have hPhat_cont : Continuous (fun xy : ℝ × ℝ => Phat xy.1 xy.2) := by
    have : (fun xy : ℝ × ℝ => Phat xy.1 xy.2) =
        fun xy : ℝ × ℝ => ∑ k ∈ Sp, p k * E (-(k : ℝ) * (w.1 * xy.1 + w.2 * xy.2)) := by
      ext xy
      exact hPhat_sum xy.1 xy.2
    rw [this]
    exact continuous_sum_aux Sp _ fun k _ =>
      continuous_const.mul (continuous_E.comp (continuous_const.mul
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
  have hG_fin : ∀ i : ℕ × ℕ, (Function.support (fun n : ℤ × ℤ => f (liftZ i + q • n))).Finite := by
    intro i
    let Sfilt : Finset (ℤ × ℤ) := Sf.filter (fun z => (q : ℤ) ∣ (z.1 - i.1) ∧ (q : ℤ) ∣ (z.2 - i.2))
    let Sn : Finset (ℤ × ℤ) := Sfilt.image (fun z => ((z.1 - i.1) / (q : ℤ), (z.2 - i.2) / (q : ℤ)))
    refine Sn.finite_toSet.subset ?_
    intro n hn
    rw [Function.mem_support] at hn
    have hmemSf : liftZ i + q • n ∈ Sf := hf.mem_toFinset.mpr hn
    have hd1 : (q : ℤ) ∣ ((liftZ i + q • n).1 - i.1) :=
      ⟨n.1, by simp only [liftZ, Prod.fst_add, nsmul_prod_fst]; ring⟩
    have hd2 : (q : ℤ) ∣ ((liftZ i + q • n).2 - i.2) :=
      ⟨n.2, by simp only [liftZ, Prod.snd_add, nsmul_prod_snd]; ring⟩
    have himg : (((liftZ i + q • n).1 - i.1) / (q : ℤ), ((liftZ i + q • n).2 - i.2) / (q : ℤ)) = n := by
      ext
      · simp only [liftZ, Prod.fst_add, nsmul_prod_fst, add_sub_cancel_left]
        exact Int.mul_ediv_cancel_left n.1 hqZ
      · simp only [liftZ, Prod.snd_add, nsmul_prod_snd, add_sub_cancel_left]
        exact Int.mul_ediv_cancel_left n.2 hqZ
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨liftZ i + q • n, Finset.mem_filter.mpr ⟨hmemSf, hd1, hd2⟩, himg⟩)
  have hG_cont : ∀ i : ℕ × ℕ, Continuous (fun xy : ℝ × ℝ => G i xy.1 xy.2) := by
    intro i
    let Si : Finset (ℤ × ℤ) := (hG_fin i).toFinset
    have hEq : (fun xy : ℝ × ℝ => G i xy.1 xy.2) =
        fun xy : ℝ × ℝ => ∑ n ∈ Si, f (liftZ i + q • n) * E (n.1 * xy.1 + n.2 * xy.2) := by
      ext xy
      apply tsum_eq_sum
      intro n hn
      have hfn : f (liftZ i + q • n) = 0 := by
        by_contra hne
        exact hn ((hG_fin i).mem_toFinset.mpr hne)
      rw [hfn, zero_mul]
    rw [hEq]
    exact continuous_sum_aux Si _ fun n _ =>
      continuous_const.mul (continuous_E.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  have hclass : ∀ i ∈ grid q,
      (∑' n : ℤ × ℤ, ‖g (liftZ i + q • n)‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          if ok (liftZ i) then ‖Phat x y‖ ^ 2 * ‖G i x y‖ ^ 2 else 0 :=
    fun i _ => part4_class f p q a w hq hp hg_fin hG_fin i
  rw [Finset.sum_congr rfl hclass]
  exact swap_sum_double_integral (grid q) Phat G (fun i => ok (liftZ i)) hPhat_cont (fun i _ => hG_cont i)

end FiTorusParsevalAndGroupingAux

theorem Conjectures.QuadraticPrimes.FiTorusParsevalAndGrouping : (let E := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
let N := fun x : ℤ × ℤ => x.1^2 + x.2^2
let grid := fun d : ℕ => (Finset.range d) ×ˢ (Finset.range d)
let liftZ := fun i : ℕ × ℕ => ((i.1 : ℤ), (i.2 : ℤ))
∀ (f : ℤ × ℤ → ℂ) (p : ℤ → ℂ) (q : ℕ) (a : ℤ) (w : ℤ × ℤ),
  0 < q → (Function.support f).Finite → (Function.support p).Finite →
let F := fun x y : ℝ => ∑' z : ℤ × ℤ, f z * E (z.1*x + z.2*y)
let G := fun (i : ℕ × ℕ) (x y : ℝ) => ∑' n : ℤ × ℤ,
  f (liftZ i + q • n) * E (n.1*x + n.2*y)
let T := fun (x : ℝ) (j : ℕ) => (x+j)/q
let A := fun (x y : ℝ) (j : ℕ × ℕ) => F (T x j.1) (T y j.2)
let B := fun (x y : ℝ) (i j : ℕ × ℕ) =>
  E (-(i.1 * T x j.1 + i.2 * T y j.2)) * A x y j
let ok := fun z => Int.ModEq (q : ℤ) (N z * N w) a
let g := fun z : ℤ × ℤ => ∑' k : ℤ,
  p k * (if ok (z + (k*(q : ℤ)) • w) then f (z + (k*(q : ℤ)) • w) else 0)
(∀ x y : ℝ,
  (∀ i, G i x y = (∑ j ∈ grid q, B x y i j) / (q : ℂ)^2) ∧
  (∑ i ∈ grid q, ‖G i x y‖^2) = (∑ j ∈ grid q, ‖A x y j‖^2) / (q : ℝ)^2 ∧
  (∀ h : ℕ, h ∣ q → ∀ r ∈ grid (q/h),
    let J := fun m : ℕ × ℕ => r + (q/h) • m
    (∑ i ∈ grid h, ‖(∑ m ∈ grid h, B x y i (J m)) / (q : ℂ)^2‖^2) =
      (h : ℝ)^2 / (q : ℝ)^4 * ∑ m ∈ grid h, ‖A x y (J m)‖^2)) ∧
(∑' z, ‖g z‖^2) =
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ‖∑' k : ℤ, p k * E (-(k : ℝ) * (w.1*x + w.2*y))‖^2 *
      ∑ i ∈ grid q, if ok (liftZ i) then ‖G i x y‖^2 else 0) := by
  dsimp only
  intro f p q a w hq hf hp
  refine ⟨?_, FiTorusParsevalAndGroupingAux.part4_parseval f p q a w hq hf hp⟩
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact FiTorusParsevalAndGroupingAux.part1_lifting f q hq hf x y i
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    let A0 : ℕ × ℕ → ℂ := fun j =>
      ∑' z : ℤ × ℤ, f z * FiTorusParsevalAndGroupingAux.E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q))
    have h3 := FiTorusParsevalAndGroupingAux.part3_grouping A0 q q hq dvd_rfl x y (0, 0)
    have hJ : ∀ m : ℕ × ℕ, ((0 : ℕ), (0 : ℕ)) + (q / q) • m = m := by
      intro m
      ext <;> simp [Nat.div_self hq]
    simp_rw [hJ] at h3
    have hL :
        (∑ i ∈ FiTorusParsevalAndGroupingAux.grid q,
          ‖∑' n : ℤ × ℤ, f (FiTorusParsevalAndGroupingAux.liftZ i + q • n) *
            FiTorusParsevalAndGroupingAux.E (n.1 * x + n.2 * y)‖ ^ 2) =
          ∑ i ∈ FiTorusParsevalAndGroupingAux.grid q,
            ‖(∑ m ∈ FiTorusParsevalAndGroupingAux.grid q,
              FiTorusParsevalAndGroupingAux.E (-((i.1 : ℝ) * ((x + m.1) / q) + (i.2 : ℝ) * ((y + m.2) / q))) *
                A0 m) / (q : ℂ) ^ 2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [FiTorusParsevalAndGroupingAux.part1_lifting f q hq hf x y i]
    have hratio : (q : ℝ) ^ 2 / (q : ℝ) ^ 4 * (∑ m ∈ FiTorusParsevalAndGroupingAux.grid q, ‖A0 m‖ ^ 2) =
        (∑ m ∈ FiTorusParsevalAndGroupingAux.grid q, ‖A0 m‖ ^ 2) / (q : ℝ) ^ 2 := by
      have hq2 : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hqR
      have hfrac : (q : ℝ) ^ 2 / (q : ℝ) ^ 4 = ((q : ℝ) ^ 2)⁻¹ := by
        rw [show (q : ℝ) ^ 4 = (q : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring, div_mul_cancel_left₀ hq2]
      rw [hfrac, inv_mul_eq_div]
    exact hL.trans (h3.trans hratio)
  · intro h hh r _
    exact FiTorusParsevalAndGroupingAux.part3_grouping
      (fun j => ∑' z : ℤ × ℤ, f z *
        FiTorusParsevalAndGroupingAux.E (z.1 * ((x + j.1) / q) + z.2 * ((y + j.2) / q)))
      q h hq hh x y r
