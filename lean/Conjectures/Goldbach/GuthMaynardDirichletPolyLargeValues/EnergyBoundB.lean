import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.EnergyBoundA

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators


/-- Weighted Gaussian `L⁴` moment of `∑ c_i exp(i t_i u)` controlled by `gmEnergy t`. -/
lemma en_weighted_R_l4 {R : ℕ} {t : Fin R → ℝ} {c : Fin R → ℂ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : ∀ i, ‖c i‖ ≤ C₀) :
    ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) *
        ‖Finset.sum (Finset.univ : Finset (Fin R))
          (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))‖ ^ 4 ≤
      (Real.sqrt (4 * Real.pi) * (6 / (1 - Real.exp (-1)))) * C₀ ^ 4 * gmEnergy t := by
  let F : ℝ → ℂ := fun u => Finset.sum (Finset.univ : Finset (Fin R))
    (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))
  have hpi_div : Real.pi / ((1 : ℝ) / 4) = 4 * Real.pi := by ring
  let Q := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R))
  let coeff : Fin R × Fin R × Fin R × Fin R → ℂ :=
    fun q => c q.1 * c q.2.1 * star (c q.2.2.1) * star (c q.2.2.2)
  let freq : Fin R × Fin R × Fin R × Fin R → ℝ :=
    fun q => t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2
  have hcomp :
      ((∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4 : ℝ) : ℂ) =
      Finset.sum Q (fun q =>
        coeff q * (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (-((freq q ^ 2 : ℝ) : ℂ)))) := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ u : ℝ,
        ((Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4 : ℝ) : ℂ) =
        Finset.sum Q (fun q =>
          coeff q * Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
            ((freq q : ℝ) : ℂ) * Complex.I * (u : ℂ))) := by
      intro u
      rw [Complex.ofReal_mul]
      have h4 : ((‖F u‖ ^ 4 : ℝ) : ℂ) =
          F u * F u * (starRingEnd ℂ) (F u) * (starRingEnd ℂ) (F u) := by
        have hsq : ((‖F u‖ ^ 2 : ℝ) : ℂ) = F u * (starRingEnd ℂ) (F u) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hp4 : ‖F u‖ ^ 4 = (‖F u‖ ^ 2) * (‖F u‖ ^ 2) := by ring
        rw [hp4, Complex.ofReal_mul, hsq]
        ring
      rw [h4]
      dsimp [F, Q]
      simp_rw [Fintype.sum_prod_type]
      rw [map_sum]
      have hprod4 : ∀ (A B : Fin R → ℂ) (w : ℂ),
          w * ((Finset.sum Finset.univ A) * (Finset.sum Finset.univ A) *
            (Finset.sum Finset.univ B) * (Finset.sum Finset.univ B)) =
          Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
            Finset.sum Finset.univ (fun k => Finset.sum Finset.univ (fun l =>
              w * (A i * A j * B k * B l))))) := by
        intro A B w
        symm
        calc Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
              Finset.sum Finset.univ (fun k => Finset.sum Finset.univ (fun l =>
                w * (A i * A j * B k * B l)))))
            = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                Finset.sum Finset.univ (fun k => Finset.sum Finset.univ (fun l =>
                  (w * (A i * A j * B k)) * B l)))) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
                  Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))))
          _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                Finset.sum Finset.univ (fun k =>
                  (w * (A i * A j * B k)) * Finset.sum Finset.univ B))) := by
                simp_rw [← Finset.mul_sum]
          _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                Finset.sum Finset.univ (fun k =>
                  (w * (A i * A j) * Finset.sum Finset.univ B) * B k))) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
                  Finset.sum_congr rfl (fun k _ => by ring)))
          _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                (w * (A i * A j) * Finset.sum Finset.univ B) * Finset.sum Finset.univ B)) := by
                simp_rw [← Finset.mul_sum]
          _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                (w * A i * Finset.sum Finset.univ B * Finset.sum Finset.univ B) * A j)) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
          _ = Finset.sum Finset.univ (fun i =>
                (w * A i * Finset.sum Finset.univ B * Finset.sum Finset.univ B) *
                  Finset.sum Finset.univ A) := by
                simp_rw [← Finset.mul_sum]
          _ = Finset.sum Finset.univ (fun i =>
                (w * Finset.sum Finset.univ A * Finset.sum Finset.univ B *
                  Finset.sum Finset.univ B) * A i) := by
                refine Finset.sum_congr rfl (fun i _ => by ring)
          _ = (w * Finset.sum Finset.univ A * Finset.sum Finset.univ B *
                Finset.sum Finset.univ B) * Finset.sum Finset.univ A := by
                rw [← Finset.mul_sum]
          _ = w * ((Finset.sum Finset.univ A) * (Finset.sum Finset.univ A) *
                (Finset.sum Finset.univ B) * (Finset.sum Finset.univ B)) := by ring
      rw [hprod4]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
      rw [map_mul, map_mul, en_conj_cexp_real_mul_I, en_conj_cexp_real_mul_I, Complex.ofReal_exp]
      have hexp :
          Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
            Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)) *
            Complex.exp ((t j : ℂ) * Complex.I * (u : ℂ)) *
            Complex.exp (-(t k : ℂ) * Complex.I * (u : ℂ)) *
            Complex.exp (-(t l : ℂ) * Complex.I * (u : ℂ)) =
          Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
            ((freq (i, j, k, l) : ℝ) : ℂ) * Complex.I * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp [freq]
        push_cast
        ring
      calc Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
            (c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)) *
              (c j * Complex.exp ((t j : ℂ) * Complex.I * (u : ℂ))) *
              ((starRingEnd ℂ) (c k) * Complex.exp (-(t k : ℂ) * Complex.I * (u : ℂ))) *
              ((starRingEnd ℂ) (c l) * Complex.exp (-(t l : ℂ) * Complex.I * (u : ℂ))))
          = coeff (i, j, k, l) *
              (Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
                Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)) *
                Complex.exp ((t j : ℂ) * Complex.I * (u : ℂ)) *
                Complex.exp (-(t k : ℂ) * Complex.I * (u : ℂ)) *
                Complex.exp (-(t l : ℂ) * Complex.I * (u : ℂ))) := by
              dsimp [coeff]; ring
        _ = _ := by rw [hexp]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [integral_const_mul, en_gaussian_fourier (1 / 4) (by norm_num), hpi_div]
      congr 3
      ring
    · intro q _
      apply Integrable.const_mul
      have hq := integrable_cexp_quadratic (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num)
        (((freq q : ℝ) : ℂ) * Complex.I) 0
      refine hq.congr (Filter.Eventually.of_forall (fun u => ?_))
      simp only [add_zero]
  have hnonneg : 0 ≤ ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4 :=
    integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) 4))
  have hnorm_lhs :
      ‖((∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4 : ℝ) : ℂ)‖ =
      ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  -- Bound `∑ q ∈ Q, exp(-(freq q)²)` by `(6 / (1 - exp(-1))) * gmEnergy t`
  have hsum_exp : Finset.sum Q (fun q => Real.exp (-(freq q ^ 2))) ≤
      (6 / (1 - Real.exp (-1))) * gmEnergy t := by
    let M : ℕ := Q.sup (fun q => Int.natAbs (Int.floor (freq q))) + 1
    have hmaps : ∀ q ∈ Q, Int.floor (freq q) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      intro q hq
      have hle : Int.natAbs (Int.floor (freq q)) ≤ M :=
        le_trans (Finset.le_sup (f := fun q => Int.natAbs (Int.floor (freq q))) hq) (Nat.le_succ _)
      rw [Finset.mem_Icc]
      omega
    have hpart : Finset.sum Q (fun q => Real.exp (-(freq q ^ 2))) =
        Finset.sum (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun m =>
          Finset.sum (Q.filter (fun q => Int.floor (freq q) = m))
            (fun q => Real.exp (-(freq q ^ 2)))) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to hmaps _
    rw [hpart]
    -- Split `Icc (-M) M` into `m ≥ 0` (`m = k` for `k ∈ range (M + 1)`) and `m < 0` (`m = -(k + 1)`)
    let f_shell : ℤ → ℝ := fun m =>
      Finset.sum (Q.filter (fun q => Int.floor (freq q) = m)) (fun q => Real.exp (-(freq q ^ 2)))
    have hshell_nonneg : ∀ m : ℤ, 0 ≤ f_shell m := fun m =>
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    have hpos_shell : ∀ k : ℕ,
        f_shell (k : ℤ) ≤ 3 * gmEnergy t * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
      intro k
      have hpt : ∀ q ∈ Q.filter (fun q => Int.floor (freq q) = (k : ℤ)),
          Real.exp (-(freq q ^ 2)) ≤ Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
        intro q hq
        have hm := (Finset.mem_filter.mp hq).2
        have hfl : (k : ℝ) ≤ freq q := by
          have := Int.floor_le (freq q)
          rw [hm] at this
          exact_mod_cast this
        have hsq : (k : ℝ) ^ 2 ≤ freq q ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact Real.exp_le_exp.mpr (by linarith)
      calc f_shell (k : ℤ)
          ≤ Finset.sum (Q.filter (fun q => Int.floor (freq q) = (k : ℤ)))
              (fun _ => Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) := Finset.sum_le_sum hpt
        _ = ((Q.filter (fun q => Int.floor (freq q) = (k : ℤ))).card : ℝ) *
              Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * gmEnergy t) * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (en_energy_shift_card_le t (k : ℤ)) (Real.exp_pos _).le
    have hneg_shell : ∀ k : ℕ,
        f_shell (-(k : ℤ) - 1) ≤ 3 * gmEnergy t * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
      intro k
      have hpt : ∀ q ∈ Q.filter (fun q => Int.floor (freq q) = -(k : ℤ) - 1),
          Real.exp (-(freq q ^ 2)) ≤ Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
        intro q hq
        have hm := (Finset.mem_filter.mp hq).2
        have hlt : freq q < -(k : ℝ) := by
          have := Int.lt_floor_add_one (freq q)
          rw [hm] at this
          have hcast : ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = -(k : ℝ) := by push_cast; ring
          linarith
        have hsq : (k : ℝ) ^ 2 ≤ freq q ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact Real.exp_le_exp.mpr (by linarith)
      calc f_shell (-(k : ℤ) - 1)
          ≤ Finset.sum (Q.filter (fun q => Int.floor (freq q) = -(k : ℤ) - 1))
              (fun _ => Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) := Finset.sum_le_sum hpt
        _ = ((Q.filter (fun q => Int.floor (freq q) = -(k : ℤ) - 1)).card : ℝ) *
              Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * gmEnergy t) * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (en_energy_shift_card_le t (-(k : ℤ) - 1))
              (Real.exp_pos _).le
    have hsplit_Icc :
        Finset.sum (Finset.Icc (-(M : ℤ)) (M : ℤ)) f_shell =
        Finset.sum (Finset.range (M + 1)) (fun k => f_shell (k : ℤ)) +
        Finset.sum (Finset.range M) (fun k => f_shell (-(k : ℤ) - 1)) := by
      have hdisj : Disjoint ((Finset.range (M + 1)).image (fun k : ℕ => (k : ℤ)))
          ((Finset.range M).image (fun k : ℕ => -(k : ℤ) - 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨k₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨k₂, _, hEq⟩
        omega
      have hunion : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          (Finset.range (M + 1)).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.range M).image (fun k : ℕ => -(k : ℤ) - 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          by_cases hx0 : 0 ≤ x
          · left; exact ⟨x.toNat, by omega, by omega⟩
          · right; exact ⟨(-x - 1).toNat, by omega, by omega⟩
        · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hsplit_Icc]
    have hsum1 : Finset.sum (Finset.range (M + 1)) (fun k => f_shell (k : ℤ)) ≤
        3 * gmEnergy t * (1 / (1 - Real.exp (-1))) := by
      calc Finset.sum (Finset.range (M + 1)) (fun k => f_shell (k : ℤ))
          ≤ Finset.sum (Finset.range (M + 1))
              (fun k => 3 * gmEnergy t * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) :=
            Finset.sum_le_sum (fun k _ => hpos_shell k)
        _ = 3 * gmEnergy t *
              Finset.sum (Finset.range (M + 1)) (fun k => Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * gmEnergy t * (1 / (1 - Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left (en_geom_exp_sum_le zero_lt_one (M + 1))
              (mul_nonneg (by norm_num) (gmEnergy_nonneg t))
    have hsum2 : Finset.sum (Finset.range M) (fun k => f_shell (-(k : ℤ) - 1)) ≤
        3 * gmEnergy t * (1 / (1 - Real.exp (-1))) := by
      calc Finset.sum (Finset.range M) (fun k => f_shell (-(k : ℤ) - 1))
          ≤ Finset.sum (Finset.range M)
              (fun k => 3 * gmEnergy t * Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) :=
            Finset.sum_le_sum (fun k _ => hneg_shell k)
        _ = 3 * gmEnergy t *
              Finset.sum (Finset.range M) (fun k => Real.exp (-((1 : ℝ) * (k : ℝ) ^ 2))) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * gmEnergy t * (1 / (1 - Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left (en_geom_exp_sum_le zero_lt_one M)
              (mul_nonneg (by norm_num) (gmEnergy_nonneg t))
    have hsum_eq :
        3 * gmEnergy t * (1 / (1 - Real.exp (-1))) + 3 * gmEnergy t * (1 / (1 - Real.exp (-1))) =
        (6 / (1 - Real.exp (-1))) * gmEnergy t := by ring
    linarith
  rw [← hnorm_lhs, hcomp]
  calc ‖Finset.sum Q (fun q =>
          coeff q * (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (-((freq q ^ 2 : ℝ) : ℂ))))‖
      ≤ Finset.sum Q (fun q =>
          ‖coeff q * (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (-((freq q ^ 2 : ℝ) : ℂ)))‖) := norm_sum_le Q _
    _ ≤ Finset.sum Q (fun q => (C₀ ^ 4 * Real.sqrt (4 * Real.pi)) * Real.exp (-(freq q ^ 2))) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        simp only [coeff, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hexp_norm : ‖Complex.exp (-((freq q ^ 2 : ℝ) : ℂ))‖ = Real.exp (-(freq q ^ 2)) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        rw [hexp_norm]
        have h4c : ‖c q.1‖ * ‖c q.2.1‖ * ‖c q.2.2.1‖ * ‖c q.2.2.2‖ ≤ C₀ ^ 4 := by
          have h12 : ‖c q.1‖ * ‖c q.2.1‖ ≤ C₀ * C₀ :=
            mul_le_mul (hc q.1) (hc q.2.1) (norm_nonneg _) hC₀
          have h34 : ‖c q.2.2.1‖ * ‖c q.2.2.2‖ ≤ C₀ * C₀ :=
            mul_le_mul (hc q.2.2.1) (hc q.2.2.2) (norm_nonneg _) hC₀
          have hprod := mul_le_mul h12 h34
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hC₀ hC₀)
          linarith [show C₀ * C₀ * (C₀ * C₀) = C₀ ^ 4 by ring]
        calc ‖c q.1‖ * ‖c q.2.1‖ * ‖c q.2.2.1‖ * ‖c q.2.2.2‖ *
              (Real.sqrt (4 * Real.pi) * Real.exp (-(freq q ^ 2)))
            = (‖c q.1‖ * ‖c q.2.1‖ * ‖c q.2.2.1‖ * ‖c q.2.2.2‖) *
                Real.sqrt (4 * Real.pi) * Real.exp (-(freq q ^ 2)) := by ring
          _ ≤ (C₀ ^ 4 * Real.sqrt (4 * Real.pi)) * Real.exp (-(freq q ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_right h4c (Real.sqrt_nonneg _)
    _ = (C₀ ^ 4 * Real.sqrt (4 * Real.pi)) * Finset.sum Q (fun q => Real.exp (-(freq q ^ 2))) := by
        rw [← Finset.mul_sum]
    _ ≤ (C₀ ^ 4 * Real.sqrt (4 * Real.pi)) * ((6 / (1 - Real.exp (-1))) * gmEnergy t) :=
        mul_le_mul_of_nonneg_left hsum_exp (by positivity)
    _ = (Real.sqrt (4 * Real.pi) * (6 / (1 - Real.exp (-1)))) * C₀ ^ 4 * gmEnergy t := by ring

/-- Weighted Gaussian `L³` moment of `∑ c_i exp(i t_i u)` via `L²`/`L⁴` AM-GM interpolation. -/
lemma en_weighted_R_l3 {R : ℕ} {t : Fin R → ℝ} {c : Fin R → ℂ} {C₀ : ℝ}
    (hR : 1 ≤ R) (hC₀ : 0 < C₀) (hc : ∀ i, ‖c i‖ ≤ C₀) (hS : IsSep 1 t) :
    ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) *
        ‖Finset.sum (Finset.univ : Finset (Fin R))
          (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))‖ ^ 3 ≤
      (Real.sqrt (4 * Real.pi) * (Real.sqrt 24 / (1 - Real.exp (-1)))) * C₀ ^ 3 *
        Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by
  let F : ℝ → ℂ := fun u => Finset.sum (Finset.univ : Finset (Fin R))
    (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))
  have hF_cont : Continuous F := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  have hF_bound : ∀ u : ℝ, ‖F u‖ ≤ (R : ℝ) * C₀ := by
    intro u
    calc ‖F u‖
        ≤ Finset.sum (Finset.univ : Finset (Fin R))
            (fun i => ‖c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ))‖) :=
          norm_sum_le _ _
      _ ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun _ => C₀) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
          exact hc i
      _ = (R : ℝ) * C₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_pow : ∀ k : ℕ, Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ k) := by
    intro k
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (C := ((R : ℝ) * C₀) ^ k) (by norm_num)
      (f := fun u => ‖F u‖ ^ k) ((continuous_norm.comp hF_cont).pow k)
      (pow_nonneg (mul_nonneg (Nat.cast_nonneg R) hC₀.le) k)
      (fun u => by
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) k)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF_bound u) k)
    refine h1.congr (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    have hring : -(1 / 4 : ℝ) * u ^ 2 = -(u ^ 2 / 4) := by ring
    rw [hring]
  have hden_pos : 0 < 1 - Real.exp (-1) := by
    have hlt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hE_pos : 0 < gmEnergy t := lt_of_lt_of_le (sq_pos_of_pos hR_pos) (en_energy_ge_sq t)
  set A2 : ℝ := (Real.sqrt (4 * Real.pi) * (4 / (1 - Real.exp (-1)))) * C₀ ^ 2 * (R : ℝ)
  set B2 : ℝ := (Real.sqrt (4 * Real.pi) * (6 / (1 - Real.exp (-1)))) * C₀ ^ 4 * gmEnergy t
  have hA2_pos : 0 < A2 := by positivity
  have hB2_pos : 0 < B2 := by positivity
  set A : ℝ := Real.sqrt A2
  set B : ℝ := Real.sqrt B2
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hA2_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hB2_pos
  have hpt : ∀ u : ℝ,
      2 * A * B * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 3) ≤
        B ^ 2 * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2) +
        A ^ 2 * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4) := by
    intro u
    have hsq : 0 ≤ Real.exp (-(u ^ 2 / 4)) * (B * ‖F u‖ - A * ‖F u‖ ^ 2) ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    linarith
  have hint_lhs : Integrable (fun u : ℝ => 2 * A * B * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 3)) :=
    (hint_pow 3).const_mul (2 * A * B)
  have hint_rhs : Integrable (fun u : ℝ =>
      B ^ 2 * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2) +
      A ^ 2 * (Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4)) :=
    ((hint_pow 2).const_mul (B ^ 2)).add ((hint_pow 4).const_mul (A ^ 2))
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_add ((hint_pow 2).const_mul (B ^ 2))
    ((hint_pow 4).const_mul (A ^ 2)), integral_const_mul, integral_const_mul] at hmono
  have hl2 := en_weighted_R_l2 hC₀.le hc hS
  have hl4 := en_weighted_R_l4 (t := t) hC₀.le hc
  have hA_sq : A ^ 2 = A2 := Real.sq_sqrt hA2_pos.le
  have hB_sq : B ^ 2 = B2 := Real.sq_sqrt hB2_pos.le
  have h2AB : 2 * A * B * (∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 3) ≤
      2 * A ^ 2 * B ^ 2 := by
    have h1 : B ^ 2 * (∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2) ≤ B ^ 2 * A ^ 2 := by
      rw [hA_sq]; exact mul_le_mul_of_nonneg_left hl2 (sq_nonneg B)
    have h2 : A ^ 2 * (∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 4) ≤ A ^ 2 * B ^ 2 := by
      rw [hB_sq]; exact mul_le_mul_of_nonneg_left hl4 (sq_nonneg A)
    linarith
  have hAB : ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 3 ≤ A * B := by
    nlinarith [mul_pos hA_pos hB_pos]
  have hAB_eq : A * B =
      (Real.sqrt (4 * Real.pi) * (Real.sqrt 24 / (1 - Real.exp (-1)))) * C₀ ^ 3 *
        Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by
    rw [← Real.sqrt_mul hA2_pos.le]
    have hprod : A2 * B2 =
        ((Real.sqrt (4 * Real.pi) * (Real.sqrt 24 / (1 - Real.exp (-1)))) * C₀ ^ 3 *
          Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) ^ 2 := by
      have hsq1 : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
      have hsq3 : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hR_pos.le
      have hsq4 : Real.sqrt (gmEnergy t) ^ 2 = gmEnergy t := Real.sq_sqrt hE_pos.le
      dsimp [A2, B2]
      calc (Real.sqrt (4 * Real.pi) * (4 / (1 - Real.exp (-1)))) * C₀ ^ 2 * (R : ℝ) *
            ((Real.sqrt (4 * Real.pi) * (6 / (1 - Real.exp (-1)))) * C₀ ^ 4 * gmEnergy t)
          = Real.sqrt (4 * Real.pi) ^ 2 * (24 * (1 - Real.exp (-1))⁻¹ ^ 2) *
              C₀ ^ 6 * (R : ℝ) * gmEnergy t := by simp only [div_eq_mul_inv]; ring
        _ = Real.sqrt (4 * Real.pi) ^ 2 * (Real.sqrt 24 ^ 2 * (1 - Real.exp (-1))⁻¹ ^ 2) *
              C₀ ^ 6 * Real.sqrt (R : ℝ) ^ 2 * Real.sqrt (gmEnergy t) ^ 2 := by
            rw [hsq2, hsq3, hsq4]
        _ = ((Real.sqrt (4 * Real.pi) * (Real.sqrt 24 / (1 - Real.exp (-1)))) * C₀ ^ 3 *
              Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t)) ^ 2 := by
            simp only [div_eq_mul_inv]; ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rwa [← hAB_eq]

/-- Local Gaussian smoothing of `‖gmR t (exp u₀)‖³` at scale `1 / T`. -/
lemma en_R_cube_le_gaussian_avg {R : ℕ} {T : ℝ} {t : Fin R → ℝ}
    (hT : 2 ≤ T) (hI : InIcc T t) (u₀ : ℝ) (hu₀ : |u₀| ≤ 1) :
    let c : Fin R → ℂ := fun i => ((Real.exp ((t i / T) ^ 2) : ℝ) : ℂ)
    let Ftilde : ℝ → ℂ := fun u =>
      Finset.sum (Finset.univ : Finset (Fin R))
        (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))
    ‖gmR t (Real.exp u₀)‖ ^ 3 ≤
      (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
        ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
          (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8))) := by
  intro c Ftilde
  have hT_pos : 0 < T := by linarith
  have ha_pos : 0 < T ^ 2 / 4 := by positivity
  have hpi_a : Real.pi / (T ^ 2 / 4) = 4 * Real.pi / T ^ 2 := by ring
  have hsqrt_a : Real.sqrt (Real.pi / (T ^ 2 / 4)) = Real.sqrt (4 * Real.pi) / T := by
    rw [hpi_a, Real.sqrt_div (by positivity), Real.sqrt_sq hT_pos.le]
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  have hc_le : ∀ i : Fin R, ‖c i‖ ≤ Real.exp 1 := by
    intro i
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hti := hI i
    have hdiv1 : 0 ≤ t i / T := div_nonneg hti.1 hT_pos.le
    have hdiv2 : t i / T ≤ 1 := (div_le_one hT_pos).mpr hti.2
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hFtilde_bound : ∀ u : ℝ, ‖Ftilde u‖ ≤ (R : ℝ) * Real.exp 1 := by
    intro u
    calc ‖Ftilde u‖
        ≤ Finset.sum (Finset.univ : Finset (Fin R))
            (fun i => ‖c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ))‖) :=
          norm_sum_le _ _
      _ ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun _ => Real.exp 1) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
          exact hc_le i
      _ = (R : ℝ) * Real.exp 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let p : ℝ → ℝ := fun s => (T / Real.sqrt (4 * Real.pi)) * Real.exp (-(T ^ 2 / 4) * s ^ 2)
  have hp_nonneg : ∀ s, 0 ≤ p s := fun s => by dsimp [p]; positivity
  have hp_int : Integrable p := (integrable_exp_neg_mul_sq ha_pos).const_mul _
  have hp1 : ∫ s, p s = 1 := by
    have h := en_integral_gaussian_prob (T ^ 2 / 4) ha_pos
    rw [hsqrt_a, one_div_div] at h
    exact h
  -- Exact Gaussian convolution identity for `gmR t (Real.exp u₀)`
  have hconv :
      gmR t (Real.exp u₀) = ∫ s : ℝ, ((p s : ℝ) : ℂ) * Ftilde (u₀ - s) := by
    have hterm : ∀ s : ℝ, ((p s : ℝ) : ℂ) * Ftilde (u₀ - s) =
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          (((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * c i *
            Complex.exp ((t i : ℂ) * Complex.I * (u₀ : ℂ))) *
          Complex.exp (-((T ^ 2 / 4 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
            ((-t i : ℝ) : ℂ) * Complex.I * (s : ℂ))) := by
      intro s
      dsimp [Ftilde, p]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp :
          Complex.exp ((-(T ^ 2 / 4) * s ^ 2 : ℝ) : ℂ) *
            Complex.exp ((t i : ℂ) * Complex.I * ((u₀ - s : ℝ) : ℂ)) =
          Complex.exp ((t i : ℂ) * Complex.I * (u₀ : ℂ)) *
            Complex.exp (-((T ^ 2 / 4 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
              ((-t i : ℝ) : ℂ) * Complex.I * (s : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc ((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            Complex.exp ((-(T ^ 2 / 4) * s ^ 2 : ℝ) : ℂ) *
            (c i * Complex.exp ((t i : ℂ) * Complex.I * ((u₀ - s : ℝ) : ℂ)))
          = ((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * c i *
              (Complex.exp ((-(T ^ 2 / 4) * s ^ 2 : ℝ) : ℂ) *
                Complex.exp ((t i : ℂ) * Complex.I * ((u₀ - s : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hterm]
    rw [integral_finsetSum]
    · dsimp [gmR]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_const_mul, en_gaussian_fourier (T ^ 2 / 4) ha_pos (-t i), hsqrt_a]
      have hlog_abs : Real.log |Real.exp u₀| = u₀ := by
        rw [abs_of_pos (Real.exp_pos u₀), Real.log_exp]
      rw [hlog_abs]
      have hexp_eq : (-t i) ^ 2 / (4 * (T ^ 2 / 4)) = (t i / T) ^ 2 := by
        field_simp [hT_pos.ne']
      rw [hexp_eq]
      dsimp [c]
      have hcancel1 :
          ((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (4 * Real.pi) / T : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have hpos : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have : (T / Real.sqrt (4 * Real.pi)) * (Real.sqrt (4 * Real.pi) / T) = 1 := by
          field_simp [hT_pos.ne', hpos]
        rw [this, Complex.ofReal_one]
      have hcancel2 :
          ((Real.exp ((t i / T) ^ 2) : ℝ) : ℂ) * Complex.exp (-(((t i / T) ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        simp
      symm
      calc ((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            ((Real.exp ((t i / T) ^ 2) : ℝ) : ℂ) *
            Complex.exp ((t i : ℂ) * Complex.I * (u₀ : ℂ)) *
            (((Real.sqrt (4 * Real.pi) / T : ℝ) : ℂ) *
              Complex.exp (-(((t i / T) ^ 2 : ℝ) : ℂ)))
          = (((T / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
              ((Real.sqrt (4 * Real.pi) / T : ℝ) : ℂ)) *
            (((Real.exp ((t i / T) ^ 2) : ℝ) : ℂ) *
              Complex.exp (-(((t i / T) ^ 2 : ℝ) : ℂ))) *
            Complex.exp ((t i : ℂ) * Complex.I * (u₀ : ℂ)) := by ring
        _ = Complex.exp ((t i : ℂ) * Complex.I * (u₀ : ℂ)) := by
            rw [hcancel1, hcancel2, one_mul, one_mul]
    · intro i _
      apply Integrable.const_mul
      have hq := integrable_cexp_quadratic (b := ((T ^ 2 / 4 : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; exact ha_pos) (((-t i : ℝ) : ℂ) * Complex.I) 0
      refine hq.congr (Filter.Eventually.of_forall (fun s => ?_))
      simp only [add_zero]
  have hnorm_le : ‖gmR t (Real.exp u₀)‖ ≤ ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ := by
    rw [hconv]
    calc ‖∫ s : ℝ, ((p s : ℝ) : ℂ) * Ftilde (u₀ - s)‖
        ≤ ∫ s : ℝ, ‖((p s : ℝ) : ℂ) * Ftilde (u₀ - s)‖ := norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg s)]
  have hpf : Integrable (fun s => p s * ‖Ftilde (u₀ - s)‖) := by
    have h1 := en_integrable_gaussian_mul_real (C := (R : ℝ) * Real.exp 1) ha_pos
      (f := fun s => ‖Ftilde (u₀ - s)‖)
      (continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id)))
      (by positivity) (fun s => by rw [abs_of_nonneg (norm_nonneg _)]; exact hFtilde_bound _)
    simpa [p, mul_assoc] using h1.const_mul (T / Real.sqrt (4 * Real.pi))
  have hpf3 : Integrable (fun s => p s * ‖Ftilde (u₀ - s)‖ ^ 3) := by
    have h1 := en_integrable_gaussian_mul_real (C := ((R : ℝ) * Real.exp 1) ^ 3) ha_pos
      (f := fun s => ‖Ftilde (u₀ - s)‖ ^ 3)
      ((continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id))).pow 3)
      (by positivity)
      (fun s => by
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFtilde_bound _) 3)
    simpa [p, mul_assoc] using h1.const_mul (T / Real.sqrt (4 * Real.pi))
  have hcube1 : ‖gmR t (Real.exp u₀)‖ ^ 3 ≤ ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ ^ 3 := by
    calc ‖gmR t (Real.exp u₀)‖ ^ 3
        ≤ (∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
      _ ≤ ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ ^ 3 :=
          en_jensen_cube hp_nonneg hp_int hp1 (fun _ => norm_nonneg _) hpf hpf3
  -- Change variables `u = u₀ - s`
  have hsub : ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ ^ 3 =
      ∫ u : ℝ, p (u₀ - u) * ‖Ftilde u‖ ^ 3 := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => p (u₀ - u) * ‖Ftilde u‖ ^ 3) volume u₀
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    rw [sub_sub_cancel]
  have hint_left : Integrable (fun u : ℝ => p (u₀ - u) * ‖Ftilde u‖ ^ 3) := by
    have h := hpf3.comp_sub_left u₀
    refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only [Function.comp_apply]
    rw [sub_sub_cancel]
  have hint_right : Integrable (fun u : ℝ =>
      (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
        (Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
          (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8))))) := by
    have hcont_g : Continuous (fun u : ℝ =>
        ‖Ftilde u‖ ^ 3 * (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by
      refine ((continuous_norm.comp hFtilde_cont).pow 3).mul (continuous_const.mul ?_)
      exact Real.continuous_exp.comp
        (((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const (8 : ℝ)).neg)
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (by norm_num) hcont_g
      (C := ((R : ℝ) * Real.exp 1) ^ 3 * T) (by positivity)
      (fun u => by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (by positivity))]
        have hexp_le : Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (T * (u - u₀))])
        have hF3 : ‖Ftilde u‖ ^ 3 ≤ ((R : ℝ) * Real.exp 1) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFtilde_bound u) 3
        calc ‖Ftilde u‖ ^ 3 * (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))
            ≤ ((R : ℝ) * Real.exp 1) ^ 3 * (T * 1) :=
              mul_le_mul hF3 (mul_le_mul_of_nonneg_left hexp_le hT_pos.le)
                (by positivity) (by positivity)
          _ = ((R : ℝ) * Real.exp 1) ^ 3 * T := by ring)
    have h2 : Integrable (fun u : ℝ =>
        Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
          (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by
      refine h1.congr (Filter.Eventually.of_forall (fun u => ?_))
      dsimp only
      have hring : -(1 / 4 : ℝ) * u ^ 2 = -(u ^ 2 / 4) := by ring
      rw [hring, mul_assoc]
    exact h2.const_mul _
  have hpt_le : ∀ u : ℝ,
      p (u₀ - u) * ‖Ftilde u‖ ^ 3 ≤
        (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
          (Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
            (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by
    intro u
    have hu₀_sq : u₀ ^ 2 ≤ 1 := by
      have : |u₀| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg u₀]
      rwa [sq_abs, one_pow] at this
    have hT_sq : 4 ≤ T ^ 2 := by nlinarith
    have hquad : -(T ^ 2 / 4) * (u₀ - u) ^ 2 ≤
        1 / 2 - u ^ 2 / 4 - T ^ 2 * (u - u₀) ^ 2 / 8 := by
      have h1 : (u₀ - u) ^ 2 = (u - u₀) ^ 2 := by ring
      rw [h1]
      have h2 : u ^ 2 / 4 - 1 / 2 ≤ (u - u₀) ^ 2 / 2 := by
        nlinarith [sq_nonneg (u - 2 * u₀)]
      have h3 : (u - u₀) ^ 2 / 2 ≤ T ^ 2 * (u - u₀) ^ 2 / 8 := by
        nlinarith [sq_nonneg (u - u₀)]
      linarith
    have hexp : Real.exp (-(T ^ 2 / 4) * (u₀ - u) ^ 2) ≤
        Real.exp (1 / 2) * Real.exp (-(u ^ 2 / 4)) * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [p]
    have hmul : (T / Real.sqrt (4 * Real.pi)) * Real.exp (-(T ^ 2 / 4) * (u₀ - u) ^ 2) ≤
        (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
          (Real.exp (-(u ^ 2 / 4)) * (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by
      calc (T / Real.sqrt (4 * Real.pi)) * Real.exp (-(T ^ 2 / 4) * (u₀ - u) ^ 2)
          ≤ (T / Real.sqrt (4 * Real.pi)) *
              (Real.exp (1 / 2) * Real.exp (-(u ^ 2 / 4)) *
                Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
              (Real.exp (-(u ^ 2 / 4)) * (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by ring
    calc (T / Real.sqrt (4 * Real.pi)) * Real.exp (-(T ^ 2 / 4) * (u₀ - u) ^ 2) * ‖Ftilde u‖ ^ 3
        ≤ ((Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            (Real.exp (-(u ^ 2 / 4)) * (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8))))) *
            ‖Ftilde u‖ ^ 3 :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg (norm_nonneg _) 3)
      _ = (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            (Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
              (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) := by ring
  calc ‖gmR t (Real.exp u₀)‖ ^ 3
      ≤ ∫ s : ℝ, p s * ‖Ftilde (u₀ - s)‖ ^ 3 := hcube1
    _ = ∫ u : ℝ, p (u₀ - u) * ‖Ftilde u‖ ^ 3 := hsub
    _ ≤ ∫ u : ℝ, (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
          (Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
            (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8)))) :=
        integral_mono hint_left hint_right hpt_le
    _ = (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
          ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
            (T * Real.exp (-(T ^ 2 * (u - u₀) ^ 2 / 8))) := integral_const_mul _ _

/-- Piece 1: small-gcd (`gcd ≤ D`) contribution to `∑ |R(n₁ / n₂)|³`. -/
lemma en_small_gcd_bound {N R D : ℕ} {T : ℝ} {t : Fin R → ℝ}
    (hN : 2 ≤ N) (hR : 1 ≤ R) (hT : 2 ≤ T)
    (hD : (D : ℝ) ≤ (N : ℝ) ^ 2 / T)
    (hI : InIcc T t) (hS : IsSep 1 t) :
    Finset.sum (((Finset.Icc (N + 1) (2 * N) ×ˢ Finset.Icc (N + 1) (2 * N)).filter
        (fun p => Nat.gcd p.1 p.2 ≤ D)))
      (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
      (34 * Real.exp (7 / 2) * Real.sqrt 24 /
        ((1 - Real.exp (-(1 / 8))) * (1 - Real.exp (-1)))) *
        (N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by
  let S := Finset.Icc (N + 1) (2 * N)
  let A1 := (S ×ˢ S).filter (fun p => Nat.gcd p.1 p.2 ≤ D)
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Partition `A1` by `d = Nat.gcd p.1 p.2 ∈ Finset.Icc 1 D`
  have hmaps : ∀ p ∈ A1, Nat.gcd p.1 p.2 ∈ Finset.Icc 1 D := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp1 : N + 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem.1).1).1
    have hgcd_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    exact Finset.mem_Icc.mpr ⟨hgcd_pos, hmem.2⟩
  have hpart : Finset.sum A1 (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) =
      Finset.sum (Finset.Icc 1 D) (fun d =>
        Finset.sum (A1.filter (fun p => Nat.gcd p.1 p.2 = d))
          (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hpart]
  let c : Fin R → ℂ := fun i => ((Real.exp ((t i / T) ^ 2) : ℝ) : ℂ)
  let Ftilde : ℝ → ℂ := fun u =>
    Finset.sum (Finset.univ : Finset (Fin R))
      (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))
  have hc_le : ∀ i : Fin R, ‖c i‖ ≤ Real.exp 1 := by
    intro i
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hti := hI i
    have hdiv1 : 0 ≤ t i / T := div_nonneg hti.1 hT_pos.le
    have hdiv2 : t i / T ≤ 1 := (div_le_one hT_pos).mpr hti.2
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  have hFtilde_bound : ∀ u : ℝ, ‖Ftilde u‖ ≤ (R : ℝ) * Real.exp 1 := by
    intro u
    calc ‖Ftilde u‖
        ≤ Finset.sum (Finset.univ : Finset (Fin R))
            (fun i => ‖c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ))‖) :=
          norm_sum_le _ _
      _ ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun _ => Real.exp 1) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
          exact hc_le i
      _ = (R : ℝ) * Real.exp 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_F3 : Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3) := by
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (C := ((R : ℝ) * Real.exp 1) ^ 3)
      (by norm_num) (f := fun u => ‖Ftilde u‖ ^ 3) ((continuous_norm.comp hFtilde_cont).pow 3)
      (by positivity)
      (fun u => by
        rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFtilde_bound u) 3)
    refine h1.congr (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    have hring : -(1 / 4 : ℝ) * u ^ 2 = -(u ^ 2 / 4) := by ring
    rw [hring]
  -- Bound each `d`-fiber
  have hfiber : ∀ d ∈ Finset.Icc 1 D,
      Finset.sum (A1.filter (fun p => Nat.gcd p.1 p.2 = d))
        (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3) ≤
      (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
        ((2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T)) *
        ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    let Gd := A1.filter (fun p => Nat.gcd p.1 p.2 = d)
    let logf : ℕ × ℕ → ℝ := fun p => Real.log ((p.1 : ℝ) / (p.2 : ℝ))
    -- Separation of `logf` on `Gd`
    have hsep_Gd : ∀ p ∈ Gd, ∀ q ∈ Gd, p ≠ q →
        (d : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2) ≤ |logf p - logf q| := by
      intro p hp q hq hpq
      have hp_gcd : Nat.gcd p.1 p.2 = d := (Finset.mem_filter.mp hp).2
      have hq_gcd : Nat.gcd q.1 q.2 = d := (Finset.mem_filter.mp hq).2
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hq_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hp1 := Finset.mem_Icc.mp hp_prod.1
      have hp2 := Finset.mem_Icc.mp hp_prod.2
      have hq1 := Finset.mem_Icc.mp hq_prod.1
      have hq2 := Finset.mem_Icc.mp hq_prod.2
      have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
      have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.2)
      have hq1_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 0 < q.1)
      have hq2_pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (by omega : 0 < q.2)
      -- Coprime reduced coordinates
      have hd_p1 : d ∣ p.1 := hp_gcd ▸ Nat.gcd_dvd_left p.1 p.2
      have hd_p2 : d ∣ p.2 := hp_gcd ▸ Nat.gcd_dvd_right p.1 p.2
      have hd_q1 : d ∣ q.1 := hq_gcd ▸ Nat.gcd_dvd_left q.1 q.2
      have hd_q2 : d ∣ q.2 := hq_gcd ▸ Nat.gcd_dvd_right q.1 q.2
      let m₁ := p.1 / d
      let m₂ := p.2 / d
      let n₁ := q.1 / d
      let n₂ := q.2 / d
      have hmp1 : d * m₁ = p.1 := Nat.mul_div_cancel' hd_p1
      have hmp2 : d * m₂ = p.2 := Nat.mul_div_cancel' hd_p2
      have hnq1 : d * n₁ = q.1 := Nat.mul_div_cancel' hd_q1
      have hnq2 : d * n₂ = q.2 := Nat.mul_div_cancel' hd_q2
      have hcop_m : Nat.Coprime m₁ m₂ := by
        simpa [m₁, m₂, hp_gcd] using Nat.coprime_div_gcd_div_gcd (m := p.1) (n := p.2)
          (by rw [hp_gcd]; exact hd_pos)
      have hcop_n : Nat.Coprime n₁ n₂ := by
        simpa [n₁, n₂, hq_gcd] using Nat.coprime_div_gcd_div_gcd (m := q.1) (n := q.2)
          (by rw [hq_gcd]; exact hd_pos)
      have hne_cross : m₁ * n₂ ≠ n₁ * m₂ := by
        intro heq
        have h1 : m₁ ∣ n₁ * m₂ := ⟨n₂, heq.symm⟩
        have h2 : m₁ ∣ n₁ := hcop_m.dvd_of_dvd_mul_right h1
        have h3 : n₁ ∣ m₁ * n₂ := ⟨m₂, heq⟩
        have h4 : n₁ ∣ m₁ := hcop_n.dvd_of_dvd_mul_right h3
        have hm1_eq : m₁ = n₁ := Nat.dvd_antisymm h2 h4
        have hm1_pos : 0 < m₁ := by
          by_contra h0
          have hm0 : m₁ = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0)
          rw [hm0, mul_zero] at hmp1
          have := hp1.1
          omega
        have hm2_eq : m₂ = n₂ := by
          rw [hm1_eq] at heq
          have hn1_pos : 0 < n₁ := by rw [← hm1_eq]; exact hm1_pos
          exact (Nat.mul_left_cancel hn1_pos heq).symm
        apply hpq
        exact Prod.ext (by rw [← hmp1, ← hnq1, hm1_eq]) (by rw [← hmp2, ← hnq2, hm2_eq])
      have hdiff_int : (1 : ℝ) ≤ |((m₁ : ℝ) * (n₂ : ℝ) - (n₁ : ℝ) * (m₂ : ℝ))| := by
        have hne_z : (m₁ * n₂ : ℤ) ≠ (n₁ * m₂ : ℤ) := by exact_mod_cast hne_cross
        have h1 : (1 : ℤ) ≤ |(m₁ * n₂ : ℤ) - (n₁ * m₂ : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr hne_z)
        have h2 : (1 : ℝ) ≤ ((|(m₁ * n₂ : ℤ) - (n₁ * m₂ : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs] using h2
      have hratio_eq_p : (p.1 : ℝ) / (p.2 : ℝ) = (m₁ : ℝ) / (m₂ : ℝ) := by
        have h1 : (p.1 : ℝ) = (d : ℝ) * (m₁ : ℝ) := by exact_mod_cast hmp1.symm
        have h2 : (p.2 : ℝ) = (d : ℝ) * (m₂ : ℝ) := by exact_mod_cast hmp2.symm
        rw [h1, h2, mul_div_mul_left _ _ hd_rpos.ne']
      have hratio_eq_q : (q.1 : ℝ) / (q.2 : ℝ) = (n₁ : ℝ) / (n₂ : ℝ) := by
        have h1 : (q.1 : ℝ) = (d : ℝ) * (n₁ : ℝ) := by exact_mod_cast hnq1.symm
        have h2 : (q.2 : ℝ) = (d : ℝ) * (n₂ : ℝ) := by exact_mod_cast hnq2.symm
        rw [h1, h2, mul_div_mul_left _ _ hd_rpos.ne']
      have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by
        have h2 : (p.2 : ℝ) = (d : ℝ) * (m₂ : ℝ) := by exact_mod_cast hmp2.symm
        nlinarith
      have hn2_pos : (0 : ℝ) < (n₂ : ℝ) := by
        have h2 : (q.2 : ℝ) = (d : ℝ) * (n₂ : ℝ) := by exact_mod_cast hnq2.symm
        nlinarith
      have hfrac_diff : (d : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2) ≤
          |(p.1 : ℝ) / (p.2 : ℝ) - (q.1 : ℝ) / (q.2 : ℝ)| := by
        rw [hratio_eq_p, hratio_eq_q, div_sub_div _ _ hm2_pos.ne' hn2_pos.ne',
          abs_div, abs_of_pos (mul_pos hm2_pos hn2_pos)]
        have hm2_le : (d : ℝ) * (m₂ : ℝ) ≤ 2 * (N : ℝ) := by
          have : d * m₂ ≤ 2 * N := by rw [hmp2]; exact hp2.2
          exact_mod_cast this
        have hn2_le : (d : ℝ) * (n₂ : ℝ) ≤ 2 * (N : ℝ) := by
          have : d * n₂ ≤ 2 * N := by rw [hnq2]; exact hq2.2
          exact_mod_cast this
        have hden_le : (m₂ : ℝ) * (n₂ : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hd_rpos)]
          have : ((d : ℝ) * (m₂ : ℝ)) * ((d : ℝ) * (n₂ : ℝ)) ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) :=
            mul_le_mul hm2_le hn2_le (by positivity) (by positivity)
          linarith
        calc (d : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2)
            = 1 / (4 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2) := by field_simp [hd_rpos.ne', hN_pos.ne']
          _ ≤ 1 / ((m₂ : ℝ) * (n₂ : ℝ)) :=
              one_div_le_one_div_of_le (mul_pos hm2_pos hn2_pos) hden_le
          _ ≤ |(m₁ : ℝ) * (n₂ : ℝ) - (m₂ : ℝ) * (n₁ : ℝ)| / ((m₂ : ℝ) * (n₂ : ℝ)) := by
              rw [mul_comm (m₂ : ℝ) (n₁ : ℝ)]
              exact div_le_div_of_nonneg_right hdiff_int (mul_pos hm2_pos hn2_pos).le
      -- Convert ratio separation to log separation on `[1/2, 2]`
      set x : ℝ := (p.1 : ℝ) / (p.2 : ℝ)
      set y : ℝ := (q.1 : ℝ) / (q.2 : ℝ)
      have hx_pos : 0 < x := div_pos hp1_pos hp2_pos
      have hy_pos : 0 < y := div_pos hq1_pos hq2_pos
      have hx_le : x ≤ 2 := by
        rw [div_le_iff₀ hp2_pos]
        exact_mod_cast (by omega : p.1 ≤ 2 * p.2)
      have hy_le : y ≤ 2 := by
        rw [div_le_iff₀ hq2_pos]
        exact_mod_cast (by omega : q.1 ≤ 2 * q.2)
      have hlog_sep : |x - y| / 2 ≤ |Real.log x - Real.log y| := by
        rcases le_total y x with hyx | hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx),
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy_pos hyx))]
          have h1 : Real.log (y / x) ≤ y / x - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
          rw [Real.log_div hy_pos.ne' hx_pos.ne'] at h1
          have h2 : (x - y) / x ≤ Real.log x - Real.log y := by
            have : 1 - y / x = (x - y) / x := by field_simp [hx_pos.ne']
            linarith
          have h3 : (x - y) / 2 ≤ (x - y) / x :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hx_pos hx_le
          linarith
        · rw [abs_sub_comm x y, abs_sub_comm (Real.log x) (Real.log y),
            abs_of_nonneg (sub_nonneg.mpr hxy),
            abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx_pos hxy))]
          have h1 : Real.log (x / y) ≤ x / y - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
          rw [Real.log_div hx_pos.ne' hy_pos.ne'] at h1
          have h2 : (y - x) / y ≤ Real.log y - Real.log x := by
            have : 1 - x / y = (y - x) / y := by field_simp [hy_pos.ne']
            linarith
          have h3 : (y - x) / 2 ≤ (y - x) / y :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy_pos hy_le
          linarith
      change (d : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2) ≤ |Real.log x - Real.log y|
      have hhalf : (d : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2) = ((d : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2)) / 2 := by ring
      linarith
    -- Apply `en_R_cube_le_gaussian_avg` to each `p ∈ Gd`
    have hpt_Gd : ∀ p ∈ Gd,
        ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3 ≤
          (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
              (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8))) := by
      intro p hp
      have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      have hp1 := Finset.mem_Icc.mp hp_prod.1
      have hp2 := Finset.mem_Icc.mp hp_prod.2
      have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
      have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast (by omega : 0 < p.2)
      have hrat_pos : 0 < (p.1 : ℝ) / (p.2 : ℝ) := div_pos hp1_pos hp2_pos
      have hrat_le : (p.1 : ℝ) / (p.2 : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hp2_pos]; exact_mod_cast (by omega : p.1 ≤ 2 * p.2)
      have hrat_ge : (1 : ℝ) / 2 ≤ (p.1 : ℝ) / (p.2 : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hp2_pos]
        exact_mod_cast (by omega : 1 * p.2 ≤ p.1 * 2)
      have hlog_abs : |logf p| ≤ 1 := by
        dsimp [logf]
        apply abs_le.mpr
        constructor
        · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrat_pos)
          rw [Real.log_inv] at h1
          have hinv : ((p.1 : ℝ) / (p.2 : ℝ))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ hrat_pos (by norm_num)]; linarith
          linarith
        · have h1 := Real.log_le_sub_one_of_pos hrat_pos
          linarith
      have havg := en_R_cube_le_gaussian_avg hT hI (logf p) hlog_abs
      rwa [Real.exp_log hrat_pos] at havg
    have hint_p : ∀ p ∈ Gd, Integrable (fun u : ℝ =>
        Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
          (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)))) := by
      intro p _
      have hcont_g : Continuous (fun u : ℝ =>
          ‖Ftilde u‖ ^ 3 * (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)))) := by
        refine ((continuous_norm.comp hFtilde_cont).pow 3).mul (continuous_const.mul ?_)
        exact Real.continuous_exp.comp
          (((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const (8 : ℝ)).neg)
      have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (by norm_num) hcont_g
        (C := ((R : ℝ) * Real.exp 1) ^ 3 * T) (by positivity)
        (fun u => by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (by positivity))]
          have hexp_le : Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)) ≤ 1 := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (T * (u - logf p))])
          have hF3 : ‖Ftilde u‖ ^ 3 ≤ ((R : ℝ) * Real.exp 1) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) (hFtilde_bound u) 3
          calc ‖Ftilde u‖ ^ 3 * (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)))
              ≤ ((R : ℝ) * Real.exp 1) ^ 3 * (T * 1) :=
                mul_le_mul hF3 (mul_le_mul_of_nonneg_left hexp_le hT_pos.le)
                  (by positivity) (by positivity)
            _ = ((R : ℝ) * Real.exp 1) ^ 3 * T := by ring)
      refine h1.congr (Filter.Eventually.of_forall (fun u => ?_))
      dsimp only
      have hring : -(1 / 4 : ℝ) * u ^ 2 = -(u ^ 2 / 4) := by ring
      rw [hring, mul_assoc]
    -- Inner Gaussian sum bound for every `u : ℝ`
    have hinner : ∀ u : ℝ,
        Finset.sum Gd (fun p => T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8))) ≤
          (2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T) := by
      intro u
      rw [← Finset.mul_sum]
      have hsum_sep := en_gaussian_sum_sep Gd logf
        (δ := (d : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2)) (c := 1 / 8) (T := T)
        (by positivity) (by norm_num) hT_pos hsep_Gd u
      have hring_sum :
          Finset.sum Gd (fun p => Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8))) =
          Finset.sum Gd (fun p => Real.exp (-((1 / 8 : ℝ) * (T * (u - logf p)) ^ 2))) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        congr 1; ring
      rw [hring_sum]
      calc T * Finset.sum Gd (fun p => Real.exp (-((1 / 8 : ℝ) * (T * (u - logf p)) ^ 2)))
          ≤ T * ((2 / (1 - Real.exp (-(1 / 8)))) *
              (1 / (T * ((d : ℝ) ^ 2 / (8 * (N : ℝ) ^ 2))) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_sep hT_pos.le
        _ = (2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T) := by
            field_simp [hT_pos.ne', hd_rpos.ne', hN_pos.ne']
    calc Finset.sum Gd (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3)
        ≤ Finset.sum Gd (fun p => (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
              (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)))) :=
          Finset.sum_le_sum hpt_Gd
      _ = (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ∫ u : ℝ, Finset.sum Gd (fun p => Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 *
              (T * Real.exp (-(T ^ 2 * (u - logf p) ^ 2 / 8)))) := by
          rw [← Finset.mul_sum, ← integral_finsetSum _ hint_p]
      _ ≤ (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ∫ u : ℝ, ((2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T)) *
              (Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine integral_mono (integrable_finsetSum _ hint_p) (hint_F3.const_mul _) (fun u => ?_)
          rw [← Finset.mul_sum, mul_comm ((2 / (1 - Real.exp (-(1 / 8)))) * _)]
          exact mul_le_mul_of_nonneg_left (hinner u)
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) 3))
      _ = (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ((2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T)) *
            ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 := by
          rw [integral_const_mul]; ring
  -- Sum over `d ∈ Finset.Icc 1 D` and plug in `en_weighted_R_l3`
  have hl3 := en_weighted_R_l3 hR (Real.exp_pos 1) hc_le hS
  have hsum_d :
      Finset.sum (Finset.Icc 1 D) (fun d => 8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T) ≤
      17 * (N : ℝ) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have h1 : Finset.sum (Finset.Icc 1 D) (fun d => 8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2) ≤
        16 * (N : ℝ) ^ 2 := by
      have heq : Finset.sum (Finset.Icc 1 D) (fun d => 8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2) =
          (8 * (N : ℝ) ^ 2) * Finset.sum (Finset.Icc 1 D) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      rw [heq]
      linarith [mul_le_mul_of_nonneg_left (en_sum_inv_sq_one_to_le D)
        (by positivity : 0 ≤ 8 * (N : ℝ) ^ 2)]
    have h2 : Finset.sum (Finset.Icc 1 D) (fun _ => T) ≤ (N : ℝ) ^ 2 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : D + 1 - 1 = D := by omega
      rw [hcard]
      have hDT : (D : ℝ) * T ≤ (N : ℝ) ^ 2 := (le_div_iff₀ hT_pos).mp hD
      exact hDT
    linarith
  have hden1_pos : 0 < 1 - Real.exp (-(1 / 8)) := by
    have : Real.exp (-(1 / 8)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hden2_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hsqrt4pi_ne : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_nonneg : 0 ≤ ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3 :=
    integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (pow_nonneg (norm_nonneg _) 3))
  calc Finset.sum (Finset.Icc 1 D) (fun d =>
          Finset.sum (A1.filter (fun p => Nat.gcd p.1 p.2 = d))
            (fun p => ‖gmR t ((p.1 : ℝ) / (p.2 : ℝ))‖ ^ 3))
      ≤ Finset.sum (Finset.Icc 1 D) (fun d =>
          (Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) *
            ((2 / (1 - Real.exp (-(1 / 8)))) * (8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T)) *
            ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3) :=
        Finset.sum_le_sum hfiber
    _ = ((Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) * (2 / (1 - Real.exp (-(1 / 8)))) *
          ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖Ftilde u‖ ^ 3) *
          Finset.sum (Finset.Icc 1 D) (fun d => 8 * (N : ℝ) ^ 2 / (d : ℝ) ^ 2 + T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
    _ ≤ ((Real.exp (1 / 2) / Real.sqrt (4 * Real.pi)) * (2 / (1 - Real.exp (-(1 / 8)))) *
          ((Real.sqrt (4 * Real.pi) * (Real.sqrt 24 / (1 - Real.exp (-1)))) * (Real.exp 1) ^ 3 *
            Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t))) * (17 * (N : ℝ) ^ 2) := by
        apply mul_le_mul _ hsum_d
          (Finset.sum_nonneg (fun d _ => by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_left hl3 (by positivity)
    _ = (34 * Real.exp (7 / 2) * Real.sqrt 24 /
          ((1 - Real.exp (-(1 / 8))) * (1 - Real.exp (-1)))) *
          (N : ℝ) ^ 2 * Real.sqrt (R : ℝ) * Real.sqrt (gmEnergy t) := by
        have hexp : Real.exp (1 / 2) * (Real.exp 1) ^ 3 = Real.exp (7 / 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; norm_num
        field_simp [hsqrt4pi_ne, hden1_pos.ne', hden2_pos.ne']
        rw [← hexp]
        ring

/-!
Section 5: Discrete 2nd and 4th moments via `lindelof_heath_brown` & Piece 2
-/

/-- Extension of `lindelof_heath_brown` from `Icc (M + 1) (2 * M)` to `Icc (M + 1) (2 * M + 1)`. -/
lemma en_lhb_Icc_plus_one {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M R : ℕ) (T : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ),
        1 ≤ M → 2 ≤ T →
        (∀ n ∈ Finset.Icc (M + 1) (2 * M + 1), ‖a n‖ ≤ 1) →
        InIcc T t → IsSep 1 t →
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            ‖Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun n =>
              a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) ≤
          C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hhb⟩ := lindelof_heath_brown ε hε
  refine ⟨2 * C₀ + 2, by linarith, ?_⟩
  intro M R T a t hM hT ha hI hS
  have hins : Finset.Icc (M + 1) (2 * M + 1) =
      insert (2 * M + 1) (Finset.Icc (M + 1) (2 * M)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 2 * M + 1 ∉ Finset.Icc (M + 1) (2 * M) := by
    simp only [Finset.mem_Icc]; omega
  have ha_sub : ∀ n ∈ Finset.Icc (M + 1) (2 * M), ‖a n‖ ≤ 1 := fun n hn =>
    ha n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by have := (Finset.mem_Icc.mp hn).2; omega⟩)
  have ha_last : ‖a (2 * M + 1)‖ ≤ 1 := ha (2 * M + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsplit :
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          ‖Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun n =>
            a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
              (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) ≤
      2 * Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
            a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
              (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) +
      2 * (R : ℝ) ^ 2 := by
    have hpt : ∀ i j : Fin R,
        ‖Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun n =>
          a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
            (Real.log (n : ℝ) : ℂ)))‖ ^ 2 ≤
        2 * ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
          a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
            (Real.log (n : ℝ) : ℂ)))‖ ^ 2 + 2 := by
      intro i j
      rw [hins, Finset.sum_insert hnot]
      set z : ℂ := a (2 * M + 1) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
        (Real.log ((2 * M + 1 : ℕ) : ℝ) : ℂ))
      set w : ℂ := Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
        a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
      have hz : ‖z‖ ≤ 1 := by
        dsimp [z]
        rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
        exact ha_last
      have htri : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
      nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z + w), sq_nonneg (‖z‖ - ‖w‖)]
    calc Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              ‖Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun n =>
                a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  (Real.log (n : ℝ) : ℂ)))‖ ^ 2))
        ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              2 * ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
                a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  (Real.log (n : ℝ) : ℂ)))‖ ^ 2 + 2)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpt i j))
      _ = 2 * Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              ‖Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun n =>
                a n * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) + 2 * (R : ℝ) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmain := hhb M R T a t hM hT ha_sub hI hS
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMT1 : (1 : ℝ) ≤ (M : ℝ) * T := by nlinarith
  have hMT_rpow : (1 : ℝ) ≤ ((M : ℝ) * T) ^ ε := Real.one_le_rpow hMT1 hε.le
  have hR2 : (R : ℝ) ^ 2 ≤ ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2) := by
    have h1 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (R : ℝ), sq_nonneg (M : ℝ), Nat.cast_nonneg (α := ℝ) R]
    calc (R : ℝ) ^ 2
        = 1 * (R : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2) :=
          mul_le_mul hMT_rpow h1 (sq_nonneg _) (by positivity)
  linarith

/-- Discrete second moment of `gmR` on `Icc (M + 1) (2 * M + 1)` via `lindelof_heath_brown`. -/
lemma en_discrete_second_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M R : ℕ) (T : ℝ) (t : Fin R → ℝ),
        1 ≤ M → 2 ≤ T → InIcc T t → IsSep 1 t →
        Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun m₁ =>
          Finset.sum (Finset.Icc (M + 1) (2 * M + 1)) (fun m₂ =>
            ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2)) ≤
          C * ((M : ℝ) * T) ^ ε * ((R : ℝ) ^ 2 * (M : ℝ) + (R : ℝ) * (M : ℝ) ^ 2) := by
  obtain ⟨C, hC_pos, hlhb⟩ := en_lhb_Icc_plus_one hε
  refine ⟨C, hC_pos, ?_⟩
  intro M R T t hM hT hI hS
  let J := Finset.Icc (M + 1) (2 * M + 1)
  have hdual :
      Finset.sum J (fun m₁ => Finset.sum J (fun m₂ => ‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2)) =
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          ‖Finset.sum J (fun n => (1 : ℂ) *
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2)) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    have hlhs : ∀ m₁ ∈ J, ∀ m₂ ∈ J,
        ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (m₁ : ℝ) : ℂ)) *
            Complex.exp (-(((t i - t j : ℝ) : ℂ)) * Complex.I * (Real.log (m₂ : ℝ) : ℂ)))) := by
      intro m₁ hm₁ m₂ hm₂
      have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by
        have := (Finset.mem_Icc.mp hm₁).1; exact_mod_cast (by omega : 0 < m₁)
      have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by
        have := (Finset.mem_Icc.mp hm₂).1; exact_mod_cast (by omega : 0 < m₂)
      have habs : |(m₁ : ℝ) / (m₂ : ℝ)| = (m₁ : ℝ) / (m₂ : ℝ) :=
        abs_of_pos (div_pos hm₁_pos hm₂_pos)
      have hsq : ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          gmR t ((m₁ : ℝ) / (m₂ : ℝ)) * (starRingEnd ℂ) (gmR t ((m₁ : ℝ) / (m₂ : ℝ))) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      dsimp [gmR]
      rw [habs, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [en_conj_cexp_real_mul_I, ← Complex.exp_add, ← Complex.exp_add,
        Real.log_div hm₁_pos.ne' hm₂_pos.ne']
      congr 1
      push_cast
      ring
    have hrhs : ∀ i j : Fin R,
        ((‖Finset.sum J (fun n => (1 : ℂ) *
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
          Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (m₁ : ℝ) : ℂ)) *
          Complex.exp (-(((t i - t j : ℝ) : ℂ)) * Complex.I * (Real.log (m₂ : ℝ) : ℂ)))) := by
      intro i j
      set Z : ℂ := Finset.sum J (fun n => (1 : ℂ) *
        Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
      have hsq : ((‖Z‖ ^ 2 : ℝ) : ℂ) = Z * (starRingEnd ℂ) Z := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      dsimp [Z]
      simp_rw [one_mul]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m₂ _ => ?_)
      rw [en_conj_cexp_real_mul_I]
    calc Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
            ((‖gmR t ((m₁ : ℝ) / (m₂ : ℝ))‖ ^ 2 : ℝ) : ℂ)))
        = Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
                Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (m₁ : ℝ) : ℂ)) *
                Complex.exp (-(((t i - t j : ℝ) : ℂ)) * Complex.I * (Real.log (m₂ : ℝ) : ℂ)))))) :=
          Finset.sum_congr rfl (fun m₁ hm₁ => Finset.sum_congr rfl (fun m₂ hm₂ => hlhs m₁ hm₁ m₂ hm₂))
      _ = Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              Finset.sum J (fun m₁ => Finset.sum J (fun m₂ =>
                Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (m₁ : ℝ) : ℂ)) *
                Complex.exp (-(((t i - t j : ℝ) : ℂ)) * Complex.I * (Real.log (m₂ : ℝ) : ℂ)))))) := by
          conv_lhs =>
            arg 2; ext m₁
            rw [Finset.sum_comm]
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
      _ = Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              ((‖Finset.sum J (fun n => (1 : ℂ) *
                Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I *
                  (Real.log (n : ℝ) : ℂ)))‖ ^ 2 : ℝ) : ℂ))) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (hrhs i j).symm))
  rw [hdual]
  exact hlhb M R T (fun _ => 1) t hM hT (fun _ _ => by simp) hI hS


end
end GMProof
