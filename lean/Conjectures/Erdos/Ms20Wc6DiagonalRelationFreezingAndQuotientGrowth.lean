import Mathlib

namespace Es5Aux

theorem part1 (K : Type) [Field K] (s : ℕ) (z : ℕ → Fin s → Kˣ)
  (hd : ∀ (P : Polynomial K) (b : Fin s → ℤ),
    (Filter.Eventually (fun n : ℕ => P.eval (∏ i, ((z n i : K) ^ (b i))) = 0) Filter.atTop) ∨
    (Filter.Eventually (fun n : ℕ => P.eval (∏ i, ((z n i : K) ^ (b i))) ≠ 0) Filter.atTop))
  (m : ℕ) (b : Fin s → ℤ) (hm : 1 ≤ m) (c : K)
  (hc : Filter.Eventually (fun n : ℕ => (∏ i, ((z n i : K) ^ ((m : ℤ) * b i))) = c) Filter.atTop) :
  ∃ c' : K, Filter.Eventually (fun n : ℕ => (∏ i, ((z n i : K) ^ (b i))) = c') Filter.atTop := by
  classical
  by_contra hcon
  have hQ0 : (Polynomial.X ^ m - Polynomial.C c : Polynomial K) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C c (by omega)).ne_zero
  have h1 : ∀ r ∈ (Polynomial.X ^ m - Polynomial.C c : Polynomial K).roots.toFinset,
      ∀ᶠ n : ℕ in Filter.atTop, (∏ i, ((z n i : K) ^ (b i))) ≠ r := by
    intro r _
    rcases hd (Polynomial.X - Polynomial.C r) b with h | h
    · exact absurd ⟨r, h.mono (fun n hn => by simpa [sub_eq_zero] using hn)⟩ hcon
    · exact h.mono (fun n hn => by simpa [sub_eq_zero] using hn)
  have h2 := (Filter.eventually_all_finset _).2 h1
  obtain ⟨n, hn1, hn2⟩ := (h2.and hc).exists
  apply hn1 (∏ i, ((z n i : K) ^ (b i)))
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [sub_eq_zero, ← Finset.prod_pow, ← hn2]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [zpow_mul', zpow_natCast]
  · rfl

theorem part2 (s : ℕ) (w : Fin s → ℝ) (c C T : ℝ)
  (hs : 1 ≤ s) (hc : 0 < c) (hcC : c ≤ C) (hT : 1 ≤ T)
  (hw : ∀ i : Fin s, c ≤ w i ∧ w i ≤ C) :
  (⌊T / ((s : ℝ) * C)⌋₊ + 1) ^ s ≤ ((Fintype.piFinset (fun _ : Fin s => Finset.range (⌊T / c⌋₊ + 2))).filter
      (fun b => (Finset.univ : Finset (Fin s)).sum (fun i => (b i : ℝ) * w i) ≤ T)).card ∧
  ((Fintype.piFinset (fun _ : Fin s => Finset.range (⌊T / c⌋₊ + 2))).filter
      (fun b => (Finset.univ : Finset (Fin s)).sum (fun i => (b i : ℝ) * w i) ≤ T)).card ≤ (⌊T / c⌋₊ + 1) ^ s := by
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hsR).ne'
  have hT0 : 0 ≤ T := by linarith
  have hsC : 0 < (s : ℝ) * C := mul_pos (lt_of_lt_of_le one_pos hsR) hC
  constructor
  · have hcard : (Fintype.piFinset (fun _ : Fin s => Finset.range (⌊T / ((s : ℝ) * C)⌋₊ + 1))).card
        = (⌊T / ((s : ℝ) * C)⌋₊ + 1) ^ s := by
      simp [Fintype.card_piFinset]
    rw [← hcard]
    apply Finset.card_le_card
    intro b hb
    rw [Fintype.mem_piFinset] at hb
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    have hcs : c ≤ (s : ℝ) * C := by nlinarith [mul_le_mul_of_nonneg_right hsR hC.le]
    have hle : ⌊T / ((s : ℝ) * C)⌋₊ ≤ ⌊T / c⌋₊ := by
      apply Nat.floor_mono
      rw [div_le_div_iff₀ hsC hc]
      nlinarith
    refine ⟨fun i => ?_, ?_⟩
    · have := hb i
      rw [Finset.mem_range] at this ⊢
      omega
    · have hb' : ∀ i, (b i : ℝ) ≤ T / ((s : ℝ) * C) := by
        intro i
        have := hb i
        rw [Finset.mem_range] at this
        have h1 : (b i : ℝ) ≤ (⌊T / ((s : ℝ) * C)⌋₊ : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp this
        exact h1.trans (Nat.floor_le (div_nonneg hT0 hsC.le))
      calc ∑ i, (b i : ℝ) * w i ≤ ∑ i : Fin s, T / ((s : ℝ) * C) * C := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul (hb' i) (hw i).2 (by linarith [(hw i).1]) (div_nonneg hT0 hsC.le)
        _ = T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
  · have hcard : (Fintype.piFinset (fun _ : Fin s => Finset.range (⌊T / c⌋₊ + 1))).card
        = (⌊T / c⌋₊ + 1) ^ s := by
      simp [Fintype.card_piFinset]
    rw [← hcard]
    apply Finset.card_le_card
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ hc]
    have h1 : (b i : ℝ) * w i ≤ ∑ j, (b j : ℝ) * w j :=
      Finset.single_le_sum (f := fun j => (b j : ℝ) * w j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [(hw j).1])) (Finset.mem_univ i)
    have h2 : (b i : ℝ) * c ≤ (b i : ℝ) * w i :=
      mul_le_mul_of_nonneg_left (hw i).1 (Nat.cast_nonneg _)
    linarith [hb.2]

theorem part3 (R : Type) [CommRing R] (m : ℕ) (P : Finset (Fin m)) (g0 : R)
   (M : Matrix (Fin m) (Fin m) R)
  (h1 : ∀ r : Fin m, r ∉ P → ∀ col : Fin m, M r col = (if r = col then 1 else 0))
  (h2 : ∀ r : Fin m, r ∈ P → M r r = g0 ∧ ∀ col : Fin m, col < r → M r col = 0) :
  Matrix.det M = g0 ^ P.card := by
  classical
  have hT : M.BlockTriangular id := by
    intro i j hji
    by_cases hi : i ∈ P
    · exact (h2 i hi).2 j hji
    · have hne : i ≠ j := ne_of_gt hji
      rw [h1 i hi j, if_neg hne]
  rw [Matrix.det_of_upperTriangular hT]
  have key : ∀ i : Fin m, M i i = if i ∈ P then g0 else 1 := by
    intro i
    by_cases hi : i ∈ P
    · rw [if_pos hi, (h2 i hi).1]
    · rw [if_neg hi, h1 i hi i, if_pos rfl]
  simp only [key]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end Es5Aux

theorem Conjectures.Erdos.Ms20Wc6DiagonalRelationFreezingAndQuotientGrowth : ((∀ (K : Type) [Field K] (s : ℕ) (z : ℕ → Fin s → Kˣ),
  1 ≤ s →
  let u_mon : (Fin s → ℤ) → ℕ → K := fun b n =>
    (Finset.univ : Finset (Fin s)).prod (fun i => ((z n i : K) ^ (b i)))
  (∀ (P : Polynomial K) (b : Fin s → ℤ),
    (Filter.Eventually (fun n : ℕ => P.eval (u_mon b n) = 0) Filter.atTop) ∨
    (Filter.Eventually (fun n : ℕ => P.eval (u_mon b n) ≠ 0) Filter.atTop)) →
  let Lambda : Set (Fin s → ℤ) :=
    {b | ∃ c : K, Filter.Eventually (fun n : ℕ => u_mon b n = c) Filter.atTop}
  (0 : Fin s → ℤ) ∈ Lambda ∧
  (∀ b1 b2 : Fin s → ℤ, b1 ∈ Lambda → b2 ∈ Lambda → (b1 + b2) ∈ Lambda ∧ (-b1) ∈ Lambda) ∧
  (∀ (m : ℕ) (b : Fin s → ℤ), 1 ≤ m → (fun i => (m : ℤ) * b i) ∈ Lambda → b ∈ Lambda)) ∧
(∀ (s : ℕ) (w : Fin s → ℝ) (c C T : ℝ),
  1 ≤ s → 0 < c → c ≤ C → 1 ≤ T →
  (∀ i : Fin s, c ≤ w i ∧ w i ≤ C) →
  let box : Finset (Fin s → ℕ) :=
    (Fintype.piFinset (fun _ : Fin s => Finset.range (⌊T / c⌋₊ + 2))).filter
      (fun b => (Finset.univ : Finset (Fin s)).sum (fun i => (b i : ℝ) * w i) ≤ T)
  (⌊T / ((s : ℝ) * C)⌋₊ + 1) ^ s ≤ box.card ∧
  box.card ≤ (⌊T / c⌋₊ + 1) ^ s) ∧
(∀ (R : Type) [CommRing R] (m : ℕ) (P : Finset (Fin m)) (g0 : R)
   (M : Matrix (Fin m) (Fin m) R),
  1 ≤ m →
  (∀ r : Fin m, r ∉ P → ∀ col : Fin m, M r col = (if r = col then 1 else 0)) →
  (∀ r : Fin m, r ∈ P → M r r = g0 ∧ ∀ col : Fin m, col < r → M r col = 0) →
  Matrix.det M = g0 ^ P.card)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ s z hs u_mon hdich Lambda
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨1, Filter.Eventually.of_forall (fun n => ?_)⟩
      simp [u_mon]
    · intro b1 b2 hb1 hb2
      obtain ⟨c1, h1⟩ := hb1
      obtain ⟨c2, h2⟩ := hb2
      refine ⟨⟨c1 * c2, (h1.and h2).mono (fun n hn => ?_)⟩, ⟨c1⁻¹, h1.mono (fun n hn => ?_)⟩⟩
      · rw [← hn.1, ← hn.2]
        simp only [u_mon, Pi.add_apply]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => zpow_add₀ (z n i).ne_zero _ _)
      · rw [← hn]
        simp only [u_mon, Pi.neg_apply, zpow_neg]
        rw [Finset.prod_inv_distrib]
    · intro m b hm hb
      obtain ⟨c, hc⟩ := hb
      exact Es5Aux.part1 K s z hdich m b hm c hc
  · intro s w c C T hs hc hcC hT hw
    exact Es5Aux.part2 s w c C T hs hc hcC hT hw
  · intro R _ m P g0 M _ h1 h2
    exact Es5Aux.part3 R m P g0 M h1 h2
