import Mathlib

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hEq : x - (k : ℝ) = ((⌊x⌋ - k : ℤ) : ℝ) + Int.fract x := by
    rw [Int.fract]
    push_cast
    ring
  rw [hEq]
  set d : ℤ := ⌊x⌋ - k
  by_cases hd0 : d = 0
  · rw [hd0, Int.cast_zero, zero_add, abs_of_nonneg h0]
    exact min_le_left _ _
  · by_cases hdm1 : d = -1
    · rw [hdm1, Int.cast_neg, Int.cast_one]
      have hneg : (-1 : ℝ) + Int.fract x ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have : -((-1 : ℝ) + Int.fract x) = 1 - Int.fract x := by ring
      rw [this]
      exact min_le_right _ _
    · have hcase : 1 ≤ d ∨ d ≤ -2 := by omega
      rcases hcase with hge | hle
      · have hgeR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
        have hpos : 0 ≤ (d : ℝ) + Int.fract x := by linarith
        rw [abs_of_nonneg hpos]
        exact le_trans (min_le_left _ _) (by linarith)
      · have hleR : (d : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hle
        have hneg : (d : ℝ) + Int.fract x ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right _ _) (by linarith)

private lemma exists_int_rho_eq (x : ℝ) : ∃ k : ℤ, rho x = |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hge
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left hle, Int.fract, abs_of_nonneg (by rw [← Int.fract]; exact h0)]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right hge]
    have hEq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      rw [Int.fract]
      push_cast
      ring
    rw [hEq, abs_neg, abs_of_nonneg (by linarith)]

private lemma rho_add_le (x y : ℝ) : rho (x + y) ≤ rho x + rho y := by
  obtain ⟨kx, hkx⟩ := exists_int_rho_eq x
  obtain ⟨ky, hky⟩ := exists_int_rho_eq y
  calc
    rho (x + y) ≤ |(x + y) - ((kx + ky : ℤ) : ℝ)| := rho_le_abs_sub_int (x + y) (kx + ky)
    _ = |(x - (kx : ℝ)) + (y - (ky : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (kx : ℝ)| + |y - (ky : ℝ)| := abs_add_le _ _
    _ = rho x + rho y := by rw [hkx, hky]

private lemma rho_nat_mul_le (n : ℕ) (x : ℝ) : rho ((n : ℝ) * x) ≤ (n : ℝ) * rho x := by
  obtain ⟨k, hk⟩ := exists_int_rho_eq x
  calc
    rho ((n : ℝ) * x) ≤ |(n : ℝ) * x - (((n : ℤ) * k : ℤ) : ℝ)| :=
      rho_le_abs_sub_int ((n : ℝ) * x) ((n : ℤ) * k)
    _ = |(n : ℝ) * (x - (k : ℝ))| := by push_cast; ring_nf
    _ = |(n : ℝ)| * |x - (k : ℝ)| := abs_mul _ _
    _ = (n : ℝ) * rho x := by rw [abs_of_nonneg (Nat.cast_nonneg n), hk]

private lemma geom_third_sum_le (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 / (3 : ℝ) ^ (m + 2)) ≤ 1 / 6 := by
  have heq : ∀ n : ℕ, ∑ m ∈ Finset.range n, (1 / (3 : ℝ) ^ (m + 2)) =
      (1 - (1 / (3 : ℝ)) ^ n) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (1 / (3 : ℝ)) ^ n = 1 / (3 : ℝ) ^ n := by rw [one_div_pow]
      have hpow1 : (1 / (3 : ℝ)) ^ (n + 1) = 1 / (3 : ℝ) ^ (n + 1) := by rw [one_div_pow]
      rw [hpow, hpow1, pow_succ, pow_succ]
      have h3 : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [h3]
      ring
  rw [heq k]
  have hnn : (0 : ℝ) ≤ (1 / (3 : ℝ)) ^ k := by positivity
  linarith

theorem Conjectures.LonelyRunner.TernaryResidueShift : (by
  classical
  exact ∀ (M e : ℕ), 2 ≤ M → 1 ≤ e → ∀ (a : ℤ) (u σ : Fin e → ℤ),
    (∀ i, σ i = -1 ∨ σ i = 1) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let c : Fin e → ℝ := fun i => 1 / (3 : ℝ) ^ (e - i.val)
    (∀ i, ρ ((a : ℝ) * (u i : ℝ) / (M : ℝ) - (σ i : ℝ) * c i) ≤ c i / 6) →
    let h : Fin e → ℤ := fun j => a * 3 ^ (e - 1 - j.val)
    let A : Fin e → Fin e → ℝ := fun i j => (u i : ℝ) * (h j : ℝ) / (M : ℝ)
    (∀ i, ρ (A i i - (σ i : ℝ) / 3) +
      (∑ j ∈ Finset.univ.filter (fun j => i < j), ρ (A i j)) ≤ 1 / 4) ∧
    (∀ (τ : ℝ) (ε : Fin e → ℤ),
      let H : ℤ := ∑ j, ε j * h j
      let t : ℝ := (τ + ((H % (M : ℤ) : ℤ) : ℝ)) / (M : ℝ)
      (∀ w : ℤ, Int.fract ((M : ℝ) * (w : ℝ) * t) = Int.fract ((w : ℝ) * τ)) ∧
      (∀ i, Int.fract ((u i : ℝ) * t) =
        Int.fract ((u i : ℝ) * τ / (M : ℝ) + ∑ j, A i j * (ε j : ℝ))))) := by
  classical
  intro M e hM _he a u σ hσ ρ c hclose h A
  have hrho_eq : ∀ x, ρ x = rho x := fun _ => rfl
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro i
    set x : ℝ := (a : ℝ) * (u i : ℝ) / (M : ℝ)
    have hA_eq : ∀ j : Fin e, A i j = (((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * x := by
      intro j
      dsimp only [A, h, x]
      push_cast
      ring
    have hpow_diag : (3 : ℝ) ^ (e - 1 - i.val) * c i = 1 / 3 := by
      dsimp only [c]
      have hexp : e - i.val = (e - 1 - i.val) + 1 := by omega
      rw [hexp, pow_succ]
      have h3ne : (3 : ℝ) ^ (e - 1 - i.val) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h3ne]
    have hdiag : rho (A i i - (σ i : ℝ) / 3) ≤ 1 / 18 := by
      have hrewrite : A i i - (σ i : ℝ) / 3 =
          (((3 ^ (e - 1 - i.val) : ℕ) : ℝ)) * (x - (σ i : ℝ) * c i) := by
        rw [hA_eq i]
        push_cast
        rw [mul_sub, ← mul_assoc, mul_comm ((3 : ℝ) ^ (e - 1 - i.val)) (σ i : ℝ),
          mul_assoc, hpow_diag]
        ring
      rw [hrewrite]
      calc
        rho ((((3 ^ (e - 1 - i.val) : ℕ) : ℝ)) * (x - (σ i : ℝ) * c i))
            ≤ (((3 ^ (e - 1 - i.val) : ℕ) : ℝ)) * rho (x - (σ i : ℝ) * c i) :=
          rho_nat_mul_le _ _
        _ ≤ (((3 ^ (e - 1 - i.val) : ℕ) : ℝ)) * (c i / 6) := by
          exact mul_le_mul_of_nonneg_left (hclose i) (Nat.cast_nonneg _)
        _ = ((3 : ℝ) ^ (e - 1 - i.val) * c i) / 6 := by push_cast; ring
        _ = (1 / 3) / 6 := by rw [hpow_diag]
        _ = 1 / 18 := by norm_num
    have hrho_x : rho x ≤ 7 / 6 * c i := by
      have hdecomp : x = (x - (σ i : ℝ) * c i) + (σ i : ℝ) * c i := by ring
      have h1 : rho x ≤ rho (x - (σ i : ℝ) * c i) + rho ((σ i : ℝ) * c i) := by
        conv_lhs => rw [hdecomp]
        exact rho_add_le _ _
      have h2 : rho ((σ i : ℝ) * c i) ≤ c i := by
        calc
          rho ((σ i : ℝ) * c i) ≤ |(σ i : ℝ) * c i - ((0 : ℤ) : ℝ)| :=
            rho_le_abs_sub_int _ 0
          _ = |(σ i : ℝ)| * |c i| := by rw [Int.cast_zero, sub_zero, abs_mul]
          _ = c i := by
            have hσabs : |(σ i : ℝ)| = 1 := by
              rcases hσ i with h1' | h1' <;> rw [h1'] <;> norm_num
            have hcnonneg : 0 ≤ c i := by dsimp only [c]; positivity
            rw [hσabs, one_mul, abs_of_nonneg hcnonneg]
      have h3 : rho (x - (σ i : ℝ) * c i) ≤ c i / 6 := hclose i
      linarith
    have htail : (∑ j ∈ Finset.univ.filter (fun j => i < j), rho (A i j)) ≤ 7 / 36 := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin e => i < j),
          rho (A i j) ≤ (7 / 6) * (1 / (3 : ℝ) ^ ((j.val - i.val - 1) + 2)) := by
        intro j hj
        have hij : i < j := (Finset.mem_filter.mp hj).2
        have hij_val : i.val < j.val := hij
        rw [hA_eq j]
        have hstep1 : rho ((((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * x) ≤
            (((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * (7 / 6 * c i) :=
          le_trans (rho_nat_mul_le _ _) (mul_le_mul_of_nonneg_left hrho_x (Nat.cast_nonneg _))
        have hexp : e - i.val = (e - 1 - j.val) + ((j.val - i.val - 1) + 2) := by omega
        have hpow_ratio : (((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * c i =
            1 / (3 : ℝ) ^ ((j.val - i.val - 1) + 2) := by
          dsimp only [c]
          rw [hexp, pow_add]
          push_cast
          have h3ne : (3 : ℝ) ^ (e - 1 - j.val) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [h3ne]
        calc
          rho ((((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * x)
              ≤ (((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * (7 / 6 * c i) := hstep1
          _ = (7 / 6) * ((((3 ^ (e - 1 - j.val) : ℕ) : ℝ)) * c i) := by ring
          _ = (7 / 6) * (1 / (3 : ℝ) ^ ((j.val - i.val - 1) + 2)) := by rw [hpow_ratio]
      calc
        ∑ j ∈ Finset.univ.filter (fun j => i < j), rho (A i j)
            ≤ ∑ j ∈ Finset.univ.filter (fun j => i < j),
                (7 / 6) * (1 / (3 : ℝ) ^ ((j.val - i.val - 1) + 2)) := Finset.sum_le_sum hterm
        _ = (7 / 6) * ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (1 / (3 : ℝ) ^ ((j.val - i.val - 1) + 2)) := by rw [← Finset.mul_sum]
        _ ≤ (7 / 6) * ∑ m ∈ Finset.range e, (1 / (3 : ℝ) ^ (m + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          let f : Fin e → ℕ := fun j => j.val - i.val - 1
          have hinj : Set.InjOn f (Finset.univ.filter (fun j : Fin e => i < j) : Set (Fin e)) := by
            intro j1 hj1 j2 hj2 heq
            have h1' : i.val < j1.val := (Finset.mem_filter.mp hj1).2
            have h2' : i.val < j2.val := (Finset.mem_filter.mp hj2).2
            dsimp only [f] at heq
            exact Fin.ext (by omega)
          rw [← Finset.sum_image (f := fun m => 1 / (3 : ℝ) ^ (m + 2)) (fun a ha b hb hab => hinj ha hb hab)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range]
          dsimp only [f]
          omega
        _ ≤ (7 / 6) * (1 / 6) := mul_le_mul_of_nonneg_left (geom_third_sum_le e) (by norm_num)
        _ = 7 / 36 := by norm_num
    change rho (A i i - (σ i : ℝ) / 3) +
        (∑ j ∈ Finset.univ.filter (fun j => i < j), rho (A i j)) ≤ 1 / 4
    linarith
  · intro τ ε H t
    constructor
    · intro w
      have hEq : (M : ℝ) * (w : ℝ) * t = (w : ℝ) * τ + ((w * (H % (M : ℤ)) : ℤ) : ℝ) := by
        dsimp only [t]
        push_cast
        field_simp [hMne]
      rw [hEq, Int.fract_add_intCast]
    · intro i
      have hdiv : (H % (M : ℤ) : ℤ) = H - (M : ℤ) * (H / (M : ℤ)) := by
        have := Int.emod_add_mul_ediv H (M : ℤ)
        linarith
      have hHsum : (u i : ℝ) * (H : ℝ) / (M : ℝ) = ∑ j : Fin e, A i j * (ε j : ℝ) := by
        dsimp only [H, A]
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      have hEq : (u i : ℝ) * t =
          ((u i : ℝ) * τ / (M : ℝ) + ∑ j : Fin e, A i j * (ε j : ℝ)) +
            ((-(u i * (H / (M : ℤ))) : ℤ) : ℝ) := by
        dsimp only [t]
        rw [hdiv, ← hHsum]
        push_cast
        field_simp [hMne]
        ring
      rw [hEq, Int.fract_add_intCast]
