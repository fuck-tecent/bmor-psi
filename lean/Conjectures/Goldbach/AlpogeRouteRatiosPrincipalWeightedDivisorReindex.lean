import Mathlib

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalWeightedDivisorReindex : (∀ (a f : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ f n) →
      Summable (fun d : ℕ => a d/(d : ℝ)) →
      (∀ d : ℕ, 1 ≤ d →
        Summable (fun k : ℕ => f (d*(k+1))) ∧
          (∑' k : ℕ, f (d*(k+1))) ≤ B/(d : ℝ)) →
      Summable (fun n : ℕ => f n * ∑ d ∈ n.divisors, a d) ∧
      (∑' n : ℕ, f n * ∑ d ∈ n.divisors, a d) =
        ∑' d : ℕ, a (d+1) * (∑' k : ℕ, f ((d+1)*(k+1)))) := by
  intro a f B hB ha hf hsum_a hbound
  let g : ℕ × ℕ → ENNReal := fun p =>
    ENNReal.ofReal (a (p.1 + 1) * f ((p.1 + 1) * (p.2 + 1)))
  let Φ : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1)
  have hrow_eq : ∀ d : ℕ,
      (∑' k : ℕ, g (d, k)) = ENNReal.ofReal (a (d + 1) * ∑' k : ℕ, f ((d + 1) * (k + 1))) := by
    intro d
    have hsum_k : Summable (fun k : ℕ => f ((d + 1) * (k + 1))) :=
      (hbound (d + 1) (Nat.succ_pos d)).1
    have hmul : Summable (fun k : ℕ => a (d + 1) * f ((d + 1) * (k + 1))) :=
      hsum_k.mul_left (a (d + 1))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha _) (hf _)) hmul, tsum_mul_left]
  have houter_le : ∀ d : ℕ,
      a (d + 1) * (∑' k : ℕ, f ((d + 1) * (k + 1))) ≤ B * (a (d + 1) / ((d + 1 : ℕ) : ℝ)) := by
    intro d
    have hle := (hbound (d + 1) (Nat.succ_pos d)).2
    have h1 := mul_le_mul_of_nonneg_left hle (ha (d + 1))
    linarith [show a (d + 1) * (B / ((d + 1 : ℕ) : ℝ)) = B * (a (d + 1) / ((d + 1 : ℕ) : ℝ)) by ring]
  have hsum_rhs : Summable (fun d : ℕ => a (d + 1) * ∑' k : ℕ, f ((d + 1) * (k + 1))) := by
    have hshift : Summable (fun d : ℕ => B * (a (d + 1) / ((d + 1 : ℕ) : ℝ))) :=
      ((hsum_a.comp_injective Nat.succ_injective).mul_left B)
    refine Summable.of_nonneg_of_le (fun d => mul_nonneg (ha _) (tsum_nonneg (fun _ => hf _)))
      houter_le hshift
  have hprod_eq : (∑' p : ℕ × ℕ, g p) =
      ENNReal.ofReal (∑' d : ℕ, a (d + 1) * ∑' k : ℕ, f ((d + 1) * (k + 1))) := by
    rw [tsum_prod']
    simp_rw [hrow_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun d => mul_nonneg (ha _) (tsum_nonneg (fun _ => hf _))) hsum_rhs]
  have hfiber : ∀ n : ℕ,
      (∑' p : ↑(Φ ⁻¹' {n}), g p.1) =
        ENNReal.ofReal (f n * ∑ d ∈ n.divisors, a d) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hemp : IsEmpty ↑(Φ ⁻¹' {0}) := by
        refine ⟨fun ⟨p, hp⟩ => ?_⟩
        exact Nat.mul_ne_zero (Nat.succ_ne_zero p.1) (Nat.succ_ne_zero p.2) hp
      simp [tsum_empty]
    · have hdiv_pos : ∀ d ∈ n.divisors, 0 < d ∧ 0 < n / d := by
        intro d hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
        have hq0 : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd0
        exact ⟨hd0, hq0⟩
      let e : ↑(Φ ⁻¹' {n}) ≃ {d : ℕ // d ∈ n.divisors} :=
        { toFun := fun ⟨p, hp⟩ =>
            ⟨p.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.2 + 1, hp.symm⟩, hn⟩⟩
          invFun := fun ⟨d, hd⟩ =>
            ⟨(d - 1, n / d - 1), by
              have ⟨hd0, hq0⟩ := hdiv_pos d hd
              have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
              show Φ (d - 1, n / d - 1) = n
              dsimp only [Φ]
              rw [Nat.sub_add_cancel hd0, Nat.sub_add_cancel hq0]
              exact Nat.mul_div_cancel' hdvd⟩
          left_inv := fun ⟨⟨d, k⟩, hp⟩ => by
            ext
            · simp
            · have hp' : (d + 1) * (k + 1) = n := hp
              have hq : n / (d + 1) = k + 1 := by
                rw [← hp', Nat.mul_div_right (k + 1) (Nat.succ_pos d)]
              simp [hq]
          right_inv := fun ⟨d, hd⟩ => by
            ext
            exact Nat.sub_add_cancel (hdiv_pos d hd).1 }
      have hcongr : (∑' p : ↑(Φ ⁻¹' {n}), g p.1) =
          ∑' p : ↑(Φ ⁻¹' {n}), ENNReal.ofReal (a (e p).1 * f n) := by
        refine tsum_congr ?_
        rintro ⟨⟨d, k⟩, hp⟩
        have hp' : (d + 1) * (k + 1) = n := hp
        show ENNReal.ofReal (a (d + 1) * f ((d + 1) * (k + 1))) = ENNReal.ofReal (a (d + 1) * f n)
        rw [hp']
      rw [hcongr, e.tsum_eq (fun x => ENNReal.ofReal (a x.1 * f n))]
      rw [tsum_fintype, Finset.sum_coe_sort n.divisors (fun d => ENNReal.ofReal (a d * f n))]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => mul_nonneg (ha d) (hf n))]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d _
      ring
  have htsum_enn :
      (∑' n : ℕ, ENNReal.ofReal (f n * ∑ d ∈ n.divisors, a d)) =
        ENNReal.ofReal (∑' d : ℕ, a (d + 1) * ∑' k : ℕ, f ((d + 1) * (k + 1))) := by
    rw [← hprod_eq, ← tsum_fiberwise g Φ]
    exact (tsum_congr hfiber).symm
  have hsum_lhs : Summable (fun n : ℕ => f n * ∑ d ∈ n.divisors, a d) := by
    have hne : (∑' n : ℕ, ENNReal.ofReal (f n * ∑ d ∈ n.divisors, a d)) ≠ ⊤ := by
      rw [htsum_enn]
      exact ENNReal.ofReal_ne_top
    have hto := ENNReal.summable_toReal hne
    refine hto.congr (fun n => ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (hf n) (Finset.sum_nonneg (fun d _ => ha d)))
  refine ⟨hsum_lhs, ?_⟩
  have h1 := ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hf n) (Finset.sum_nonneg (fun d _ => ha d))) hsum_lhs
  rw [← h1] at htsum_enn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg (fun n => mul_nonneg (hf n) (Finset.sum_nonneg (fun d _ => ha d))))
    (tsum_nonneg (fun d => mul_nonneg (ha _) (tsum_nonneg (fun _ => hf _))))).mp htsum_enn
