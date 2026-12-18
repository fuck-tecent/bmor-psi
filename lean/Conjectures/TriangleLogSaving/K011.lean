import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

private lemma geom_sum_mul_sub_one (ω : ℂ) :
    ∀ m : ℕ, (∑ t ∈ Finset.range m, ω ^ t) * (ω - 1) = ω ^ m - 1
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, sub_self]
  | m + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one ω m, pow_succ]
    ring

private lemma ofReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, ((f i : ℝ) : ℂ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Complex.ofReal_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.ofReal_add, ih]

private lemma conj_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    starRingEnd ℂ (∑ i ∈ s, f i) = ∑ i ∈ s, starRingEnd ℂ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, map_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

private lemma conj_exp_I_ofReal (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

private lemma exp_I_mul_ne_one_of_abs_lt_two_pi {θ : ℝ} (h0 : θ ≠ 0)
    (hlt : |θ| < 2 * Real.pi) :
    Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
  intro heq
  have hre : Real.cos θ = 1 := by
    have h := congrArg Complex.re heq
    rw [Complex.exp_re] at h
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, Real.exp_zero,
      Complex.one_re] at h
    exact h
  have hcos_abs : Real.cos |θ| = 1 := by rwa [Real.cos_abs]
  have habs_pos : 0 < |θ| := abs_pos.2 h0
  by_cases hle : |θ| ≤ Real.pi
  · have hlt_cos : Real.cos |θ| < Real.cos 0 :=
      Real.strictAntiOn_cos
        (Set.mem_Icc.2 ⟨le_rfl, le_of_lt Real.pi_pos⟩)
        (Set.mem_Icc.2 ⟨le_of_lt habs_pos, hle⟩)
        habs_pos
    rw [Real.cos_zero, hcos_abs] at hlt_cos
    exact lt_irrefl 1 hlt_cos
  · push Not at hle
    have hphi_pos : 0 < 2 * Real.pi - |θ| := by linarith
    have hphi_le : 2 * Real.pi - |θ| ≤ Real.pi := by linarith
    have hcos_phi : Real.cos (2 * Real.pi - |θ|) = Real.cos |θ| := by
      rw [← Real.cos_neg]
      have h1 : -(2 * Real.pi - |θ|) = |θ| - ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [h1, Real.cos_sub_int_mul_two_pi]
    have hlt_cos : Real.cos (2 * Real.pi - |θ|) < Real.cos 0 :=
      Real.strictAntiOn_cos
        (Set.mem_Icc.2 ⟨le_rfl, le_of_lt Real.pi_pos⟩)
        (Set.mem_Icc.2 ⟨le_of_lt hphi_pos, hphi_le⟩)
        hphi_pos
    rw [hcos_phi, hcos_abs, Real.cos_zero] at hlt_cos
    exact lt_irrefl 1 hlt_cos

private lemma geom_orthog (m : ℕ) (hm : 1 ≤ m) (j k : Fin m) :
    (∑ t ∈ Finset.range m,
      Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)))
    = if j = k then (m : ℂ) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hjk, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    set θ : ℝ := 2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ)
    set ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hterm : ∀ t : ℕ,
        Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
        = ω ^ t := by
      intro t
      rw [← Complex.exp_nat_mul]
      congr 1
      have hr : 2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) = (t : ℝ) * θ := by
        dsimp only [θ]
        ring
      rw [hr]
      push_cast
      ring
    simp_rw [hterm]
    have hωm : ω ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (Complex.I * (θ : ℂ)) =
          (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hr : (m : ℝ) * θ = (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          dsimp only [θ]
          push_cast
          field_simp [hm_ne]
        calc
          (m : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) := by
            push_cast
            ring
          _ = Complex.I * (((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            rw [hr]
          _ = (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := by
      apply exp_I_mul_ne_one_of_abs_lt_two_pi
      · have hne_nat : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
        have hne_real : (j.1 : ℝ) - (k.1 : ℝ) ≠ 0 := by
          intro h
          apply hne_nat
          have h' : (j.1 : ℝ) = (k.1 : ℝ) := sub_eq_zero.1 h
          exact_mod_cast h'
        have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
        exact div_ne_zero (mul_ne_zero hpi_ne hne_real) hm_ne
      · have hj_lt : (j.1 : ℝ) < (m : ℝ) := by exact_mod_cast j.2
        have hk_lt : (k.1 : ℝ) < (m : ℝ) := by exact_mod_cast k.2
        have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
        have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
        have hdiff : |(j.1 : ℝ) - (k.1 : ℝ)| < (m : ℝ) := abs_lt.2 ⟨by linarith, by linarith⟩
        have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        rw [show θ = 2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) from rfl,
          abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hm_pos, div_lt_iff₀ hm_pos]
        nlinarith
    have hmul : (∑ t ∈ Finset.range m, ω ^ t) * (ω - 1) = 0 := by
      rw [geom_sum_mul_sub_one, hωm, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hω_ne)

theorem Conjectures.TriangleLogSaving.K011 : (∀ (m r : ℕ) (ρ : Fin m → ℝ),
  1 ≤ m → r ≤ m → (∀ j : Fin m, 0 ≤ ρ j ∧ ρ j ≤ (r : ℝ) / (m : ℝ)) →
  let P : Fin m → Fin m → ℂ := fun j k =>
    (1 / (m : ℂ)) * ∑ t : Fin r,
      Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
  let d : Fin m → ℝ := fun j =>
    if r = 0 then 0 else Real.sqrt ((m : ℝ) * ρ j / (r : ℝ))
  let K : Fin m → Fin m → ℂ := fun j k => ((d j : ℝ) : ℂ) * P j k * ((d k : ℝ) : ℂ)
  (∀ j : Fin m, 0 ≤ d j ∧ d j ≤ 1) ∧
  (∀ j : Fin m, K j j = ((ρ j : ℝ) : ℂ)) ∧
  (∀ j k : Fin m, K j k = starRingEnd ℂ (K k j)) ∧
  (∀ x : Fin m → ℂ,
    let q : ℂ := ∑ j : Fin m, ∑ k : Fin m, starRingEnd ℂ (x j) * K j k * x k
    0 ≤ q.re ∧ q.re ≤ ∑ j : Fin m, ‖x j‖ ^ 2)) := by
  intro m r ρ hm hrm hρ
  dsimp only
  set P : Fin m → Fin m → ℂ := fun j k =>
    (1 / (m : ℂ)) * ∑ t : Fin r,
      Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
  set d : Fin m → ℝ := fun j =>
    if r = 0 then 0 else Real.sqrt ((m : ℝ) * ρ j / (r : ℝ))
  set K : Fin m → Fin m → ℂ := fun j k => ((d j : ℝ) : ℂ) * P j k * ((d k : ℝ) : ℂ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm_neC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hd_bounds : ∀ j : Fin m, 0 ≤ d j ∧ d j ≤ 1 := by
    intro j
    dsimp only [d]
    split_ifs with hr0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have harg_nn : 0 ≤ (m : ℝ) * ρ j / (r : ℝ) :=
        div_nonneg (mul_nonneg (le_of_lt hm_pos) (hρ j).1) (le_of_lt hr_pos)
      have harg_le : (m : ℝ) * ρ j / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_pos]
        have h1 : (m : ℝ) * ρ j ≤ (m : ℝ) * ((r : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hρ j).2 (le_of_lt hm_pos)
        rwa [mul_div_cancel₀ (r : ℝ) hm_ne] at h1
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt harg_le
  have hKdiag : ∀ j : Fin m, K j j = ((ρ j : ℝ) : ℂ) := by
    intro j
    have hPjj : P j j = (r : ℂ) / (m : ℂ) := by
      dsimp only [P]
      simp only [sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    dsimp only [K]
    rw [hPjj]
    dsimp only [d]
    split_ifs with hr0
    · have hρ0 : ρ j = 0 := by
        have h1 := (hρ j).1
        have h2 := (hρ j).2
        rw [hr0, Nat.cast_zero, zero_div] at h2
        linarith
      rw [hρ0]
      simp only [Complex.ofReal_zero, zero_mul]
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      have harg_nn : 0 ≤ (m : ℝ) * ρ j / (r : ℝ) :=
        div_nonneg (mul_nonneg (le_of_lt hm_pos) (hρ j).1) (le_of_lt hr_pos)
      have hsq : Real.sqrt ((m : ℝ) * ρ j / (r : ℝ)) * Real.sqrt ((m : ℝ) * ρ j / (r : ℝ)) =
          (m : ℝ) * ρ j / (r : ℝ) := Real.mul_self_sqrt harg_nn
      calc
        ((Real.sqrt ((m : ℝ) * ρ j / (r : ℝ)) : ℝ) : ℂ) * ((r : ℂ) / (m : ℂ)) *
            ((Real.sqrt ((m : ℝ) * ρ j / (r : ℝ)) : ℝ) : ℂ)
            = (((Real.sqrt ((m : ℝ) * ρ j / (r : ℝ)) *
                Real.sqrt ((m : ℝ) * ρ j / (r : ℝ))) * ((r : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
              push_cast
              ring
        _ = (((((m : ℝ) * ρ j / (r : ℝ)) * ((r : ℝ) / (m : ℝ))) : ℝ) : ℂ) := by rw [hsq]
        _ = ((ρ j : ℝ) : ℂ) := by
              congr 1
              field_simp [hm_ne, hr_ne]
  have hKherm : ∀ j k : Fin m, K j k = starRingEnd ℂ (K k j) := by
    intro j k
    dsimp only [K, P]
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, map_mul]
    rw [map_div₀, map_one, Complex.conj_natCast, conj_finset_sum]
    have hsum :
        (∑ t : Fin r,
          starRingEnd ℂ (Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((k.1 : ℝ) - (j.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))))
        = ∑ t : Fin r,
          Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [conj_exp_I_ofReal]
      congr 2
      congr 1
      ring
    rw [hsum]
    ring
  refine ⟨hd_bounds, hKdiag, hKherm, ?_⟩
  intro x
  set y : Fin m → ℂ := fun j => ((d j : ℝ) : ℂ) * x j
  set e : ℕ → Fin m → ℂ := fun t j =>
    Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * (j.1 : ℝ) / (m : ℝ) : ℝ) : ℂ))
  set S : ℕ → ℂ := fun t => ∑ k : Fin m, starRingEnd ℂ (e t k) * y k
  have hquad_N : ∀ N : ℕ,
      (∑ j : Fin m, ∑ k : Fin m,
        starRingEnd ℂ (y j) *
          ((1 / (m : ℂ)) * ∑ t ∈ Finset.range N,
            Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
          y k)
      = (((1 / (m : ℝ)) * ∑ t ∈ Finset.range N, ‖S t‖ ^ 2 : ℝ) : ℂ) := by
    intro N
    have hsplit : ∀ (t : ℕ) (j k : Fin m),
        Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))
        = e t j * starRingEnd ℂ (e t k) := by
      intro t j k
      dsimp only [e]
      rw [conj_exp_I_ofReal, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hstep1 :
        (∑ j : Fin m, ∑ k : Fin m,
          starRingEnd ℂ (y j) *
            ((1 / (m : ℂ)) * ∑ t ∈ Finset.range N, e t j * starRingEnd ℂ (e t k)) * y k)
        = (1 / (m : ℂ)) * ∑ t ∈ Finset.range N,
            (∑ j : Fin m, starRingEnd ℂ (y j) * e t j) *
            (∑ k : Fin m, starRingEnd ℂ (e t k) * y k) := by
      calc
        (∑ j : Fin m, ∑ k : Fin m,
          starRingEnd ℂ (y j) *
            ((1 / (m : ℂ)) * ∑ t ∈ Finset.range N, e t j * starRingEnd ℂ (e t k)) * y k)
            = ∑ j : Fin m, ∑ k : Fin m, ∑ t ∈ Finset.range N,
                (1 / (m : ℂ)) * ((starRingEnd ℂ (y j) * e t j) * (starRingEnd ℂ (e t k) * y k)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ j : Fin m, ∑ t ∈ Finset.range N, ∑ k : Fin m,
              (1 / (m : ℂ)) * ((starRingEnd ℂ (y j) * e t j) * (starRingEnd ℂ (e t k) * y k)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ t ∈ Finset.range N, ∑ j : Fin m, ∑ k : Fin m,
              (1 / (m : ℂ)) * ((starRingEnd ℂ (y j) * e t j) * (starRingEnd ℂ (e t k) * y k)) :=
              Finset.sum_comm
        _ = (1 / (m : ℂ)) * ∑ t ∈ Finset.range N,
              (∑ j : Fin m, starRingEnd ℂ (y j) * e t j) *
              (∑ k : Fin m, starRingEnd ℂ (e t k) * y k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hsplit]
    rw [hstep1]
    have hnorm : ∀ t : ℕ,
        (∑ j : Fin m, starRingEnd ℂ (y j) * e t j) * (∑ k : Fin m, starRingEnd ℂ (e t k) * y k)
        = ((‖S t‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      have hconjS : (∑ j : Fin m, starRingEnd ℂ (y j) * e t j) = starRingEnd ℂ (S t) := by
        dsimp only [S]
        rw [conj_finset_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        symm
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [hconjS, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    rw [← ofReal_finset_sum]
    push_cast
    rfl
  have hq_eq :
      (∑ j : Fin m, ∑ k : Fin m, starRingEnd ℂ (x j) * K j k * x k)
      = (((1 / (m : ℝ)) * ∑ t ∈ Finset.range r, ‖S t‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs :
        (∑ j : Fin m, ∑ k : Fin m, starRingEnd ℂ (x j) * K j k * x k)
        = ∑ j : Fin m, ∑ k : Fin m,
            starRingEnd ℂ (y j) *
              ((1 / (m : ℂ)) * ∑ t ∈ Finset.range r,
                Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
              y k := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [K, P, y]
      rw [map_mul, Complex.conj_ofReal]
      have hfin :
          (∑ t : Fin r,
            Complex.exp (Complex.I * ((2 * Real.pi * (t.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)))
          = ∑ t ∈ Finset.range r,
            Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ)) :=
        Fin.sum_univ_eq_sum_range (fun t : ℕ =>
          Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) r
      rw [hfin]
      ring
    rw [hlhs, hquad_N r]
  have hq_re :
      (∑ j : Fin m, ∑ k : Fin m, starRingEnd ℂ (x j) * K j k * x k).re
      = (1 / (m : ℝ)) * ∑ t ∈ Finset.range r, ‖S t‖ ^ 2 := by
    rw [hq_eq, Complex.ofReal_re]
  have hparseval :
      (1 / (m : ℝ)) * ∑ t ∈ Finset.range m, ‖S t‖ ^ 2 = ∑ j : Fin m, ‖y j‖ ^ 2 := by
    have hC := hquad_N m
    have horth :
        (∑ j : Fin m, ∑ k : Fin m,
          starRingEnd ℂ (y j) *
            ((1 / (m : ℂ)) * ∑ t ∈ Finset.range m,
              Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
            y k)
        = ((∑ j : Fin m, ‖y j‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ∀ j k : Fin m,
          starRingEnd ℂ (y j) *
            ((1 / (m : ℂ)) * ∑ t ∈ Finset.range m,
              Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ)) / (m : ℝ) : ℝ) : ℂ))) *
            y k
          = if j = k then ((‖y j‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro j k
        rw [geom_orthog m hm j k]
        split_ifs with hjk
        · subst hjk
          rw [one_div_mul_cancel hm_neC, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp only [mul_zero, zero_mul]
      simp_rw [h1]
      rw [ofReal_finset_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [horth] at hC
    exact_mod_cast hC.symm
  rw [hq_re]
  constructor
  · exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hm_pos))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hsub : Finset.range r ⊆ Finset.range m := Finset.range_mono hrm
    have hle1 : (1 / (m : ℝ)) * ∑ t ∈ Finset.range r, ‖S t‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ t ∈ Finset.range m, ‖S t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
        (div_nonneg zero_le_one (le_of_lt hm_pos))
    have hle2 : ∑ j : Fin m, ‖y j‖ ^ 2 ≤ ∑ j : Fin m, ‖x j‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [y]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_bounds j).1, mul_pow]
      have hd_sq : d j ^ 2 ≤ 1 := by nlinarith [(hd_bounds j).1, (hd_bounds j).2]
      nlinarith [sq_nonneg ‖x j‖]
    linarith
