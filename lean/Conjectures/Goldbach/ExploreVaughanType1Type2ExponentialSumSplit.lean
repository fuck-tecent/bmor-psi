import Mathlib

namespace ExploreVaughanSplit

private lemma vaughan_pointwise (U V n : ℕ) (Λ μ : ℕ → ℝ)
    (hV : 1 ≤ V) (hnU : U < n)
    (hμ : ∀ k : ℕ, 1 ≤ k → (∑ d ∈ k.divisors, μ d) = if k = 1 then 1 else 0) :
    let L : ℕ → ℝ := fun m => ∑ d ∈ m.divisors, Λ d
    let T₁ : ℕ → ℝ := fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d)
    let T₂ : ℕ → ℝ := fun n => ∑ c ∈ n.divisors,
      ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a)
    let T₃ : ℕ → ℝ := fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => U < m ∧ V < n / m),
      Λ m * (∑ d ∈ (n / m).divisors.filter (fun d : ℕ => d ≤ V), μ d)
    T₁ n = Λ n + T₂ n + T₃ n := by
  classical
  dsimp only
  have hn0 : n ≠ 0 := by omega
  have hT1_swap :
      (∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * ∑ a ∈ (n / d).divisors, Λ a) =
        ∑ a ∈ n.divisors, Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d := by
    have h1 : (∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * ∑ a ∈ (n / d).divisors, Λ a) =
        ∑ x ∈ (n.divisors.filter (fun d : ℕ => d ≤ V)).sigma (fun d => (n / d).divisors),
          μ x.1 * Λ x.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma]
    have h2 : (∑ a ∈ n.divisors, Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) =
        ∑ y ∈ n.divisors.sigma (fun a => (n / a).divisors.filter (fun d : ℕ => d ≤ V)),
          Λ y.1 * μ y.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma]
    rw [h1, h2]
    refine Finset.sum_nbij (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx ⊢
      rcases hx with ⟨hx1, hx2⟩
      rw [Finset.mem_filter, Nat.mem_divisors] at hx1
      rw [Nat.mem_divisors] at hx2
      have hdx : x.1 * x.2 ∣ n := by
        rcases hx2.1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc n = x.1 * (n / x.1) := (Nat.mul_div_cancel' hx1.1.1).symm
          _ = x.1 * (x.2 * k) := by rw [hk]
          _ = x.1 * x.2 * k := by ring
      have ha_dvd : x.2 ∣ n := dvd_trans (dvd_mul_left x.2 x.1) hdx
      have hd_dvd : x.1 ∣ n / x.2 := by
        rcases hdx with ⟨k, hk⟩
        have hx2pos : 0 < x.2 := Nat.pos_of_dvd_of_pos ha_dvd (Nat.pos_of_ne_zero hn0)
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hx2pos
        rw [Nat.mul_div_cancel' ha_dvd, hk]; ring
      refine ⟨Nat.mem_divisors.mpr ⟨ha_dvd, hn0⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, ?_⟩, hx1.2⟩
      intro h0
      have := Nat.mul_div_cancel' ha_dvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    · intro x _ y _ hxy
      cases x; cases y
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      rfl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hy
      rcases hy with ⟨hy1, hy2⟩
      rw [Nat.mem_divisors] at hy1
      rw [Finset.mem_filter, Nat.mem_divisors] at hy2
      have hprod : y.2 * y.1 ∣ n := by
        rcases hy2.1.1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc n = y.1 * (n / y.1) := (Nat.mul_div_cancel' hy1.1).symm
          _ = y.1 * (y.2 * k) := by rw [hk]
          _ = y.2 * y.1 * k := by ring
      have hd_dvd : y.2 ∣ n := dvd_trans (dvd_mul_right y.2 y.1) hprod
      have ha_dvd : y.1 ∣ n / y.2 := by
        rcases hprod with ⟨k, hk⟩
        have hy2pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hy2pos
        rw [Nat.mul_div_cancel' hd_dvd, hk]; ring
      refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn0⟩, hy2.2⟩,
        Nat.mem_divisors.mpr ⟨ha_dvd, ?_⟩⟩
      intro h0
      have := Nat.mul_div_cancel' hd_dvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    · intro x _
      ring
  have hT2_eq :
      (∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a)) =
        ∑ a ∈ n.divisors.filter (fun a : ℕ => a ≤ U),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d := by
    have h1 : (∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a)) =
        ∑ x ∈ n.divisors.sigma (fun c => c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V)),
          Λ x.2 * μ (x.1 / x.2) := by
      rw [Finset.sum_sigma]
    have h2 : (∑ a ∈ n.divisors.filter (fun a : ℕ => a ≤ U),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) =
        ∑ y ∈ (n.divisors.filter (fun a : ℕ => a ≤ U)).sigma
            (fun a => (n / a).divisors.filter (fun d : ℕ => d ≤ V)),
          Λ y.1 * μ y.2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma]
    rw [h1, h2]
    refine Finset.sum_nbij (fun x => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx ⊢
      rcases hx with ⟨hx1, hx2⟩
      rw [Nat.mem_divisors] at hx1
      rw [Finset.mem_filter, Nat.mem_divisors] at hx2
      have ha_dvd : x.2 ∣ n := dvd_trans hx2.1.1 hx1.1
      have hd_dvd : x.1 / x.2 ∣ n / x.2 := by
        rcases hx1.1 with ⟨k, hk⟩
        have hx2pos : 0 < x.2 := Nat.pos_of_dvd_of_pos ha_dvd (Nat.pos_of_ne_zero hn0)
        refine ⟨k, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hx2pos
        rw [Nat.mul_div_cancel' ha_dvd, hk, ← mul_assoc, Nat.mul_div_cancel' hx2.1.1]
      refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha_dvd, hn0⟩, hx2.2.1⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, ?_⟩, hx2.2.2⟩⟩
      intro h0
      have := Nat.mul_div_cancel' ha_dvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hx_div : x.2 ∣ x.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx.2).1).1
      have hy_div : y.2 ∣ y.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy.2).1).1
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
      rcases hxy with ⟨h2, hq⟩
      have h1' : x.1 = y.1 := by
        calc x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx_div).symm
          _ = y.2 * (y.1 / y.2) := by rw [hq, h2]
          _ = y.1 := Nat.mul_div_cancel' hy_div
      cases x; cases y
      simp only at h1' h2
      subst h1'; subst h2; rfl
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_sigma] at hy
      rcases hy with ⟨hy1, hy2⟩
      rw [Finset.mem_filter, Nat.mem_divisors] at hy1
      rw [Finset.mem_filter, Nat.mem_divisors] at hy2
      have hprod : y.1 * y.2 ∣ n := by
        rcases hy2.1.1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        calc n = y.1 * (n / y.1) := (Nat.mul_div_cancel' hy1.1.1).symm
          _ = y.1 * (y.2 * k) := by rw [hk]
          _ = y.1 * y.2 * k := by ring
      have hy1pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hy1.1.1 (Nat.pos_of_ne_zero hn0)
      have hc0 : y.1 * y.2 ≠ 0 := by
        intro h0
        have := Nat.eq_zero_of_zero_dvd (h0 ▸ hprod)
        exact hn0 this
      refine ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma]
        refine ⟨Nat.mem_divisors.mpr ⟨hprod, hn0⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, hc0⟩,
            hy1.2, by rw [Nat.mul_div_cancel_left y.2 hy1pos]; exact hy2.2⟩⟩
      · simp [Nat.mul_div_cancel_left y.2 hy1pos]
    · intro x _
      rfl
  have hsplit1 :
      (∑ a ∈ n.divisors, Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) =
        (∑ a ∈ n.divisors.filter (fun a : ℕ => a ≤ U),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) +
        (∑ a ∈ n.divisors.filter (fun a : ℕ => U < a),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun a : ℕ => a ≤ U)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, not_le]
  have hsplit2 :
      (∑ a ∈ n.divisors.filter (fun a : ℕ => U < a),
        Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) =
        (∑ a ∈ n.divisors.filter (fun a : ℕ => U < a ∧ n / a ≤ V),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) +
        (∑ a ∈ n.divisors.filter (fun a : ℕ => U < a ∧ V < n / a),
          Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun a : ℕ => U < a))
      (fun a : ℕ => n / a ≤ V)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, and_assoc]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, not_le, and_assoc]
  have hmain :
      (∑ a ∈ n.divisors.filter (fun a : ℕ => U < a ∧ n / a ≤ V),
        Λ a * ∑ d ∈ (n / a).divisors.filter (fun d : ℕ => d ≤ V), μ d) = Λ n := by
    have hn_mem : n ∈ n.divisors.filter (fun a : ℕ => U < a ∧ n / a ≤ V) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, hnU, ?_⟩
      rw [Nat.div_self (Nat.pos_of_ne_zero hn0)]
      exact hV
    rw [Finset.sum_eq_single n]
    · rw [Nat.div_self (Nat.pos_of_ne_zero hn0)]
      have hf : (1 : ℕ).divisors.filter (fun d : ℕ => d ≤ V) = (1 : ℕ).divisors := by
        apply Finset.filter_true_of_mem
        intro d hd
        have hd1 : d = 1 := by simpa using hd
        omega
      rw [hf, hμ 1 le_rfl, if_pos rfl, mul_one]
    · intro a ha hane
      rw [Finset.mem_filter, Nat.mem_divisors] at ha
      have hq_pos : 1 ≤ n / a := by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ha.1.1
        have hapos : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (Nat.pos_of_ne_zero hn0)
        exact Nat.div_pos hle hapos
      have hq_ne : n / a ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' ha.1.1
        rw [h1, mul_one] at this
        exact hane this
      have hf : (n / a).divisors.filter (fun d : ℕ => d ≤ V) = (n / a).divisors := by
        apply Finset.filter_true_of_mem
        intro d hd
        have hdle := Nat.le_of_dvd (by omega : 0 < n / a) (Nat.mem_divisors.mp hd).1
        exact hdle.trans ha.2.2
      rw [hf, hμ (n / a) hq_pos, if_neg hq_ne, mul_zero]
    · intro habs; exact absurd hn_mem habs
  linarith

end ExploreVaughanSplit

theorem Conjectures.Goldbach.ExploreVaughanType1Type2ExponentialSumSplit : (letI := Classical.propDecidable;
∀ (U V X : ℕ) (Λ μ : ℕ → ℝ) (e : ℕ → ℂ),
  1 ≤ U → 1 ≤ V → U < X →
  (∀ k : ℕ, 1 ≤ k → (∑ d ∈ k.divisors, μ d) = if k = 1 then 1 else 0) →
  let L : ℕ → ℝ := fun m => ∑ d ∈ m.divisors, Λ d;
  let T₁ : ℕ → ℝ := fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d);
  let T₂ : ℕ → ℝ := fun n => ∑ c ∈ n.divisors, ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a);
  let T₃ : ℕ → ℝ := fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => U < m ∧ V < n / m), Λ m * (∑ d ∈ (n / m).divisors.filter (fun d : ℕ => d ≤ V), μ d);
  ‖∑ n ∈ Finset.Ioc U X, (Λ n : ℂ) * e n‖ ≤
    ‖∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n‖ +
    ‖∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n‖ +
    ‖∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n‖) := by
  classical
  intro U V X Λ μ e _ hV _ hμ
  dsimp only
  set L : ℕ → ℝ := fun m => ∑ d ∈ m.divisors, Λ d
  set T₁ : ℕ → ℝ := fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => d ≤ V), μ d * L (n / d)
  set T₂ : ℕ → ℝ := fun n => ∑ c ∈ n.divisors,
    ∑ a ∈ c.divisors.filter (fun a : ℕ => a ≤ U ∧ c / a ≤ V), Λ a * μ (c / a)
  set T₃ : ℕ → ℝ := fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => U < m ∧ V < n / m),
    Λ m * (∑ d ∈ (n / m).divisors.filter (fun d : ℕ => d ≤ V), μ d)
  have hsum : (∑ n ∈ Finset.Ioc U X, (Λ n : ℂ) * e n) =
      (∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n) -
      (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n) -
      (∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnU : U < n := (Finset.mem_Ioc.mp hn).1
    have hpt := ExploreVaughanSplit.vaughan_pointwise U V n Λ μ hV hnU (fun k hk => by convert hμ k hk)
    have hpt' : Λ n = T₁ n - T₂ n - T₃ n := by
      have : T₁ n = Λ n + T₂ n + T₃ n := by
        dsimp only [T₁, T₂, T₃, L]
        convert hpt
      linarith
    have hC : (Λ n : ℂ) = (T₁ n : ℂ) - (T₂ n : ℂ) - (T₃ n : ℂ) := by
      exact_mod_cast hpt'
    rw [hC]
    ring
  have htri : ‖(∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n) -
      (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n) -
      (∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n)‖ ≤
      ‖∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n‖ +
      ‖∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n‖ +
      ‖∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n‖ := by
    have h1 := norm_sub_le
      ((∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n) - (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n))
      (∑ n ∈ Finset.Ioc U X, (T₃ n : ℂ) * e n)
    have h2 := norm_sub_le
      (∑ n ∈ Finset.Ioc U X, (T₁ n : ℂ) * e n)
      (∑ n ∈ Finset.Ioc U X, (T₂ n : ℂ) * e n)
    linarith
  rw [hsum]
  convert htri
