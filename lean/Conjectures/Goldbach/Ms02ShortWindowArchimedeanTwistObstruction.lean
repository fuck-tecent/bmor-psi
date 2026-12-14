import Mathlib

namespace Mx10Aux

lemma orth {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) {a k : ℕ}
    (ha : a < N) (hk : k < N) :
    ∑ j ∈ Finset.range N, ω ^ (j * a) * (ω ^ (j * k))⁻¹ = if a = k then (N : ℂ) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hterm : ∀ j : ℕ, ω ^ (j * a) * (ω ^ (j * k))⁻¹ = (ω ^ a * (ω ^ k)⁻¹) ^ j := by
    intro j
    rw [mul_comm j a, mul_comm j k, pow_mul, pow_mul, mul_pow, inv_pow]
  simp only [hterm]
  split_ifs with hak
  · subst hak
    rw [mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp
  · have hz1 : ω ^ a * (ω ^ k)⁻¹ ≠ 1 := by
      intro h
      apply hak
      exact hω.pow_inj ha hk ((mul_inv_eq_one₀ (pow_ne_zero k hω0)).mp h)
    have hzN : (ω ^ a * (ω ^ k)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm k N, pow_mul, pow_mul,
        hω.pow_eq_one]
      simp
    rw [geom_sum_eq hz1, hzN]
    simp

lemma dualOne {N H : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (hHN : H ≤ N)
    (b : ℕ → ℂ) {a : ℕ} (ha : a < H) :
    ∑ j ∈ Finset.range N, (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) * ω ^ (j * a)
      = (N : ℂ) * b a := by
  have h1 : ∀ j ∈ Finset.range N,
      (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) * ω ^ (j * a)
      = ∑ k ∈ Finset.range H, b k * (ω ^ (j * a) * (ω ^ (j * k))⁻¹) := by
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range H,
      ∑ j ∈ Finset.range N, b k * (ω ^ (j * a) * (ω ^ (j * k))⁻¹)
      = if a = k then (N : ℂ) * b k else 0 := by
    intro k hk
    rw [← Finset.mul_sum, orth hω hN (by omega) (lt_of_lt_of_le (Finset.mem_range.mp hk) hHN)]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  simp [ha]

lemma parsevalD {N L : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (hLN : L ≤ N) :
    ∑ j ∈ Finset.range N, ‖∑ l ∈ Finset.range L, ω ^ (j * l)‖ ^ 2 = (N : ℝ) * L := by
  have hnorm : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hc : ∀ j : ℕ, ((‖∑ l ∈ Finset.range L, ω ^ (j * l)‖ : ℝ) : ℂ) ^ 2
      = ∑ a ∈ Finset.range L,
          (∑ k ∈ Finset.range L, (1 : ℂ) * (ω ^ (j * k))⁻¹) * ω ^ (j * a) := by
    intro j
    rw [← Finset.mul_sum]
    have h3 : (∑ k ∈ Finset.range L, (1 : ℂ) * (ω ^ (j * k))⁻¹)
        = (starRingEnd ℂ) (∑ l ∈ Finset.range L, ω ^ (j * l)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [one_mul, Complex.inv_eq_conj (by rw [norm_pow, hnorm, one_pow])]
    rw [h3, mul_comm, Complex.mul_conj']
  have h4 : ((∑ j ∈ Finset.range N, ‖∑ l ∈ Finset.range L, ω ^ (j * l)‖ ^ 2 : ℝ) : ℂ)
      = (((N : ℝ) * L : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_comm]
    rw [Finset.sum_congr rfl
      (fun a ha => dualOne hω hN hLN (fun _ => (1 : ℂ)) (Finset.mem_range.mp ha))]
    simp [mul_comm]
  exact_mod_cast h4

lemma dual {N H L : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (hHN : H ≤ N)
    (hL : 1 ≤ L) (hLH : 2 * L ≤ H + 1) (b : ℕ → ℂ)
    (hb : ∀ k, k + 1 < 2 * L → ‖b k - 1‖ ≤ 1 / 4) :
    ∃ j, j < N ∧ (L : ℝ) / 2 ≤ ‖∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹‖ := by
  by_contra hcon
  push Not at hcon
  have I1 : ∑ j ∈ Finset.range N, (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) *
        ((∑ l ∈ Finset.range L, ω ^ (j * l)) * (∑ l ∈ Finset.range L, ω ^ (j * l)))
      = (N : ℂ) * ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l') := by
    have h1 : ∀ j ∈ Finset.range N, (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) *
        ((∑ l ∈ Finset.range L, ω ^ (j * l)) * (∑ l ∈ Finset.range L, ω ^ (j * l)))
        = ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L,
            (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) * ω ^ (j * (l + l')) := by
      intro j _
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      rw [mul_add, pow_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l' hl'
    have hl1 := Finset.mem_range.mp hl
    have hl2 := Finset.mem_range.mp hl'
    exact dualOne hω hN hHN b (by omega)
  have I2 := parsevalD (L := L) hω hN (by omega)
  -- lower bound
  have hlow : (3 / 4 : ℝ) * ((L : ℝ) * L)
      ≤ ‖∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l')‖ := by
    have h5 : ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, (b (l + l') - 1)
        = (∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l')) - (L : ℂ) * L := by
      simp [Finset.sum_sub_distrib]
    have h6 : ‖∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, (b (l + l') - 1)‖
        ≤ ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, (1 / 4 : ℝ) := by
      apply norm_sum_le_of_le
      intro l hl
      apply norm_sum_le_of_le
      intro l' hl'
      have hl1 := Finset.mem_range.mp hl
      have hl2 := Finset.mem_range.mp hl'
      exact hb _ (by omega)
    have h7 : ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, (1 / 4 : ℝ)
        = (L : ℝ) * L / 4 := by
      simp
      ring
    rw [h5, h7] at h6
    have h8 : ‖((L : ℂ) * L)‖ = (L : ℝ) * L := by
      rw [norm_mul, Complex.norm_natCast]
    have h9 := norm_sub_norm_le ((L : ℂ) * L)
      ((L : ℂ) * L - ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l'))
    have h10 : ‖(L : ℂ) * L - ((L : ℂ) * L -
        ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l'))‖
        = ‖∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l')‖ := by
      congr 1
      ring
    have h11 : ‖(L : ℂ) * L - ∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l')‖
        = ‖(∑ l ∈ Finset.range L, ∑ l' ∈ Finset.range L, b (l + l')) - (L : ℂ) * L‖ :=
      norm_sub_rev _ _
    rw [h10, h8, h11] at h9
    linarith
  -- upper bound
  have hup : ‖∑ j ∈ Finset.range N, (∑ k ∈ Finset.range H, b k * (ω ^ (j * k))⁻¹) *
        ((∑ l ∈ Finset.range L, ω ^ (j * l)) * (∑ l ∈ Finset.range L, ω ^ (j * l)))‖
      ≤ ∑ j ∈ Finset.range N, (L : ℝ) / 2 * ‖∑ l ∈ Finset.range L, ω ^ (j * l)‖ ^ 2 := by
    apply norm_sum_le_of_le
    intro j hj
    rw [norm_mul, norm_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (hcon j (Finset.mem_range.mp hj)).le (by positivity)
  rw [I1, ← Finset.mul_sum, I2, norm_mul, Complex.norm_natCast] at hup
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have h12 : (N : ℝ) * ((3 / 4 : ℝ) * ((L : ℝ) * L)) ≤ (L : ℝ) / 2 * ((N : ℝ) * L) :=
    le_trans (mul_le_mul_of_nonneg_left hlow hNpos.le) hup
  have h13 : 0 < (N : ℝ) * L * L := by positivity
  nlinarith

lemma polyExists (A B y1 K a y0 : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧ ∀ y : ℝ, P.eval y =
      A + B * (y - y1) +
        K * ∑ i ∈ Finset.range m, (a * (y - y0)) ^ (i + 1) / ((i : ℝ) + 1) := by
  refine ⟨Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C y1) +
    Polynomial.C K * ∑ i ∈ Finset.range m, Polynomial.C (1 / ((i : ℝ) + 1)) *
      (Polynomial.C a * (Polynomial.X - Polynomial.C y0)) ^ (i + 1), ?_, ?_⟩
  · apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_sub_C]
        exact hm
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h1 : (Polynomial.C a * (Polynomial.X - Polynomial.C y0)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_sub_C]
      have h2 := Finset.mem_range.mp hi
      calc (i + 1) * (Polynomial.C a * (Polynomial.X - Polynomial.C y0)).natDegree
          ≤ (i + 1) * 1 := Nat.mul_le_mul_left _ h1
        _ ≤ m := by omega
  · intro y
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_pow]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma expGlue (a p e d : ℝ) (h : a + 2 * Real.pi * p = e - d) :
    Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ))
      = Complex.exp (Complex.I * (e : ℂ)) * Complex.exp (-((d : ℂ) * Complex.I)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h' : (a : ℂ) + 2 * (Real.pi : ℂ) * (p : ℂ) = (e : ℂ) - (d : ℂ) := by exact_mod_cast h
  linear_combination Complex.I * h'

lemma phaseBound (s : ℕ) (C δ : ℝ) (hs : 3 ≤ s) (hC : 0 < C) (hδ0 : 0 < δ)
    (hδC : δ * C ≤ 1 / 4) (X H f : ℕ) (hX : 1 ≤ X)
    (hHC : (H : ℝ) ≤ C * (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ)))
    (hfle : (f : ℝ) ≤ δ * H) (y0 n : ℝ) (hy0 : (X : ℝ) ≤ y0) (hn : 0 < n)
    (hny : |n - y0| ≤ f) :
    |2 * (X : ℝ) ^ 2 * (Real.log n - Real.log y0 +
      ∑ i ∈ Finset.range (s - 1), ((-1 / y0) * (n - y0)) ^ (i + 1) / ((i : ℝ) + 1))|
      ≤ 1 / 4 := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hspos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hy0pos : 0 < y0 := lt_of_lt_of_le hXpos hy0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ)) := ⟨_, rfl⟩
  rw [← hρdef] at hHC
  have hρ0 : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos hXpos _
  have hρX : ρ ≤ X := by
    rw [hρdef]
    have h1 : (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : 0 ≤ (2 : ℝ) / (s : ℝ) := by positivity
      linarith
    rwa [Real.rpow_one] at h1
  have hρs : ρ ^ s * (X : ℝ) ^ 2 = (X : ℝ) ^ s := by
    rw [hρdef, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    have h1 : (1 - (2 : ℝ) / (s : ℝ)) * (s : ℝ) = (s : ℝ) - 2 := by field_simp
    rw [h1, Real.rpow_sub hXpos, Real.rpow_natCast, Real.rpow_two]
    field_simp
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (-1 / y0) * (n - y0) := ⟨_, rfl⟩
  rw [← hu]
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = δ * C * ρ / X := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have huv : |u| ≤ v := by
    have h1 : |u| = |n - y0| / y0 := by
      rw [hu, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hy0pos]
      ring
    rw [h1, hv]
    have h2 : |n - y0| ≤ δ * C * ρ := by
      calc |n - y0| ≤ f := hny
        _ ≤ δ * H := hfle
        _ ≤ δ * (C * ρ) := mul_le_mul_of_nonneg_left hHC hδ0.le
        _ = δ * C * ρ := by ring
    calc |n - y0| / y0 ≤ δ * C * ρ / y0 := div_le_div_of_nonneg_right h2 hy0pos.le
      _ ≤ δ * C * ρ / X := div_le_div_of_nonneg_left (by positivity) hXpos hy0
  have hv4 : v ≤ 1 / 4 := by
    rw [hv]
    have h1 : δ * C * ρ / X ≤ δ * C * X / X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρX (by positivity)) hXpos.le
    have h2 : δ * C * X / X = δ * C := by field_simp
    linarith
  have hvs : v ^ s * (X : ℝ) ^ 2 = (δ * C) ^ s := by
    have h1 : v ^ s * (X : ℝ) ^ 2 = (δ * C) ^ s * (ρ ^ s * (X : ℝ) ^ 2) / (X : ℝ) ^ s := by
      rw [hv, div_pow, mul_pow]
      ring
    rw [h1, hρs]
    field_simp
  have hdc : (δ * C) ^ s ≤ 1 / 64 := by
    have h1 : (δ * C) ^ s ≤ (1 / 4 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hδC s
    have h2 : (1 / 4 : ℝ) ^ s ≤ (1 / 4 : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    have h3 : (1 / 4 : ℝ) ^ 3 = 1 / 64 := by norm_num
    linarith
  have hu1 : |u| < 1 := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le hu1 (s - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hlog
  have h1u : Real.log (1 - u) = Real.log n - Real.log y0 := by
    have h1 : 1 - u = n / y0 := by
      rw [hu]
      field_simp
      ring
    rw [h1, Real.log_div hn.ne' hy0pos.ne']
  have hrew : Real.log n - Real.log y0 +
      ∑ i ∈ Finset.range (s - 1), u ^ (i + 1) / ((i : ℝ) + 1)
      = (∑ i ∈ Finset.range (s - 1), u ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - u) := by
    rw [h1u]
    ring
  rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (X : ℝ) ^ 2)]
  have h3 : |u| ^ s / (1 - |u|) ≤ v ^ s / (3 / 4) := by
    have h4 : |u| ^ s ≤ v ^ s := pow_le_pow_left₀ (abs_nonneg u) huv s
    have h5 : (3 / 4 : ℝ) ≤ 1 - |u| := by linarith
    calc |u| ^ s / (1 - |u|) ≤ v ^ s / (1 - |u|) :=
          div_le_div_of_nonneg_right h4 (by linarith)
      _ ≤ v ^ s / (3 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h5
  calc 2 * (X : ℝ) ^ 2 * |(∑ i ∈ Finset.range (s - 1), u ^ (i + 1) / ((i : ℝ) + 1))
        + Real.log (1 - u)|
      ≤ 2 * (X : ℝ) ^ 2 * (v ^ s / (3 / 4)) :=
        mul_le_mul_of_nonneg_left (le_trans hlog h3) (by positivity)
    _ = 8 / 3 * (v ^ s * (X : ℝ) ^ 2) := by ring
    _ ≤ 1 / 4 := by rw [hvs]; linarith

lemma main (s : ℕ) (C : ℝ) (hs : 3 ≤ s) (hC : 0 < C) (X x H : ℕ) (hX : 16 ≤ X) (hXx : X ≤ x)
    (hH : 1 ≤ H) (hHC : (H : ℝ) ≤ C * (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ))) :
    ∃ P : Polynomial ℝ, P.natDegree < s ∧
      min (1 / 4 : ℝ) (1 / (4 * C)) / 2 * (H : ℝ) ≤
        ‖(Finset.Icc (x + 1) (x + H)).sum (fun n =>
          Complex.exp (((2 * ((X : ℝ) ^ 2) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))‖ := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (1 / 4 : ℝ) (1 / (4 * C)) := ⟨_, rfl⟩
  rw [← hδdef]
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by rw [hδdef]; exact min_le_left _ _
  have hδC : δ * C ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * C) := by rw [hδdef]; exact min_le_right _ _
    have h2 : δ * C ≤ 1 / (4 * C) * C := mul_le_mul_of_nonneg_right h1 hC.le
    have h3 : 1 / (4 * C) * C = 1 / 4 := by field_simp
    linarith
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = ⌊δ * (H : ℝ)⌋₊ := ⟨_, rfl⟩
  have hfle : (f : ℝ) ≤ δ * H := by rw [hf]; exact Nat.floor_le (by positivity)
  have hflt : δ * (H : ℝ) < f + 1 := by rw [hf]; exact Nat.lt_floor_add_one _
  have hf4 : 4 * f ≤ H := by
    have h1 : ((4 * f : ℕ) : ℝ) ≤ (H : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right hδ4 hHpos.le
      linarith
    exact_mod_cast h1
  have hω := Complex.isPrimitiveRoot_exp H (by omega)
  obtain ⟨y0, hy0def⟩ : ∃ y0 : ℝ, y0 = (x : ℝ) + f + 1 := ⟨_, rfl⟩
  have hXx' : (X : ℝ) ≤ x := by exact_mod_cast hXx
  have hy0X : (X : ℝ) ≤ y0 := by
    rw [hy0def]
    have : (0 : ℝ) ≤ f := Nat.cast_nonneg f
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k : ℕ, E k = 2 * (X : ℝ) ^ 2 *
      (Real.log ((x + 1 + k : ℕ) : ℝ) - Real.log y0 +
        ∑ i ∈ Finset.range (s - 1),
          ((-1 / y0) * (((x + 1 + k : ℕ) : ℝ) - y0)) ^ (i + 1) / ((i : ℝ) + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hb : ∀ k, k + 1 < 2 * (f + 1) →
      ‖Complex.exp (Complex.I * ((E k : ℝ) : ℂ)) - 1‖ ≤ 1 / 4 := by
    intro k hk
    refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, hE k]
    apply phaseBound s C δ hs hC hδ0 hδC X H f (by omega) hHC hfle y0 _ hy0X
    · positivity
    · rw [hy0def]
      push_cast
      have hk' : (k : ℝ) ≤ 2 * f := by exact_mod_cast (by omega : k ≤ 2 * f)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_le]
      constructor <;> linarith
  obtain ⟨j, hjN, hj⟩ := dual hω (by omega) le_rfl (L := f + 1) (by omega) (by omega)
    (fun k => Complex.exp (Complex.I * ((E k : ℝ) : ℂ))) hb
  obtain ⟨P, hPdeg, hPeval⟩ := polyExists
    (-(2 * (X : ℝ) ^ 2 * Real.log y0) / (2 * Real.pi)) (-((j : ℝ) / H)) ((x : ℝ) + 1)
    (2 * (X : ℝ) ^ 2 / (2 * Real.pi)) (-1 / y0) y0 (s - 1) (by omega)
  refine ⟨P, by omega, ?_⟩
  have hsum : (Finset.Icc (x + 1) (x + H)).sum (fun n =>
      Complex.exp (((2 * ((X : ℝ) ^ 2) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))
      = ∑ k ∈ Finset.range H, Complex.exp (Complex.I * ((E k : ℝ) : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I / H) ^ (j * k))⁻¹ := by
    have hIcc : Finset.Icc (x + 1) (x + H) = Finset.Ico (x + 1) (x + H + 1) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    have h1 : x + H + 1 - (x + 1) = H := by omega
    rw [h1]
    apply Finset.sum_congr rfl
    intro k hk
    have hreal : 2 * (X : ℝ) ^ 2 * Real.log ((x + 1 + k : ℕ) : ℝ)
        + 2 * Real.pi * P.eval ((x + 1 + k : ℕ) : ℝ)
        = E k - 2 * Real.pi * ((j : ℝ) * k) / H := by
      rw [hPeval, hE k]
      have h2 : (((x + 1 + k : ℕ) : ℝ)) - ((x : ℝ) + 1) = k := by
        push_cast
        ring
      rw [h2]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [expGlue _ _ _ _ hreal]
    congr 1
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hsum]
  have h3 : ((f + 1 : ℕ) : ℝ) = (f : ℝ) + 1 := by push_cast; ring
  rw [h3] at hj
  linarith

end Mx10Aux

theorem Conjectures.Goldbach.Ms02ShortWindowArchimedeanTwistObstruction : (letI := Classical.propDecidable;
∀ (s : ℕ) (C : ℝ),
  3 ≤ s → 0 < C →
  ∃ (eta : ℝ) (X0 : ℕ), 0 < eta ∧ 16 ≤ X0 ∧
    ∀ (X x H : ℕ),
      X0 ≤ X → X ≤ x → x ≤ 2 * X → 1 ≤ H →
      (H : ℝ) ≤ C * (X : ℝ) ^ (1 - (2 : ℝ) / (s : ℝ)) →
      ∃ P : Polynomial ℝ, P.natDegree < s ∧
        eta * (H : ℝ) ≤
          ‖(Finset.Icc (x + 1) (x + H)).sum (fun n =>
            Complex.exp (((2 * ((X : ℝ) ^ 2) * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ)))‖) := by
  intro s C hs hC
  have hδ : 0 < min (1 / 4 : ℝ) (1 / (4 * C)) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 4 : ℝ) (1 / (4 * C)) / 2, 16, by positivity, le_refl _, ?_⟩
  intro X x H hX hXx _ hH hHC
  exact Mx10Aux.main s C hs hC X x H hX hXx hH hHC
