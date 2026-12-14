import Mathlib

set_option maxHeartbeats 3000000 in
theorem Conjectures.Erdos.BealLocalValuationAndThreeFamilies : ((∀ (e α x₀ x m : Fin 3 → ℕ) (d₀ d : ℕ) (i : Fin 3),
  (∀ k, 2 ≤ e k) → (∃ k, x₀ k = 0) → (∃ k, x k = 0) →
  (∀ k, α k + e k * x₀ k = d₀) → (∀ k, α k + e k * x k = d + m k) →
  0 < m i → (∀ j, j ≠ i → m j = 0) →
  d₀ = Finset.univ.sup α ∧ d ≤ d₀ ∧
  (2 ≤ (Finset.univ.filter fun k => x₀ k = 0).card → d = d₀ ∧ e i ≤ m i) ∧
  ∀ j k : Fin 3, ({i, j, k} : Finset (Fin 3)) = Finset.univ →
    min (e i) (Nat.lcm (e j) (e k)) ≤ m i) ∧
(∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r →
  let σ := fun x y z : ℕ => 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)
  σ p q r < 1 →
  let b₁ := min p (Nat.lcm q r)
  let b₂ := min q (Nat.lcm p r)
  let b₃ := min r (Nat.lcm p q)
  let regular := (p, q) ≠ (2, 3) ∧ (p, q) ≠ (2, 4) ∧ (p, q) ≠ (3, 3)
  b₁ = p ∧ b₂ = q ∧ (σ b₁ b₂ b₃ < 1 ↔ regular) ∧
  (¬ regular → σ b₁ b₂ b₃ = 1) ∧
  (regular → σ b₁ b₂ b₃ ≤ 41 / 42 ∧ (3 ≤ p → σ b₁ b₂ b₃ ≤ 11 / 12))) ∧
(∀ (n : ℕ) (b : Fin 3 → ℕ) (u : Fin n → Fin 3 → ℕ),
  1 ≤ n → (∀ i, 1 ≤ b i ∧ b i ≤ n) → (∀ j i, 1 ≤ u j i) →
  (∀ j i k, i ≠ k → Nat.Coprime (u j i) (u j k)) →
  let P := Finset.univ.prod fun j => Finset.univ.prod (u j)
  (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ P →
    (∀ j, ℓ ∣ u j 0 * u j 1 * u j 2) ∨ (∃ j i, b i ≤ padicValNat ℓ (u j i))) →
  (P.primeFactors.sum fun ℓ => Real.log (ℓ : ℝ)) ≤
    (Finset.univ.sum fun j => Finset.univ.sum fun i => Real.log (u j i : ℝ) / (b i : ℝ))) ∧
(∀ (K : Type) [Field K] (n : ℕ) (P : MvPolynomial (Fin n) K) (D : ℕ) (T : Finset K),
  (∀ i, P.degreeOf i ≤ D) → D + 1 ≤ T.card →
  (∀ x : Fin n → K, (∀ i, x i ∈ T) → MvPolynomial.eval x P = 0) → P = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e α x₀ x m d₀ d i _ hz₀ hz h₀ h hm hone
    obtain ⟨t, ht⟩ := hz₀
    obtain ⟨s, hs⟩ := hz
    have ht₀ := h₀ t
    rw [ht, mul_zero, add_zero] at ht₀
    have hs₁ := h s
    rw [hs, mul_zero, add_zero] at hs₁
    have hdd : d ≤ d₀ := by have := h₀ s; omega
    have step (heq : d = d₀) : e i ≤ m i := by
      have h₁ := h₀ i
      have h₂ := h i
      have hx : 0 < e i * x i - e i * x₀ i := by omega
      have hu : e i ∣ e i * x i - e i * x₀ i :=
        Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have := Nat.le_of_dvd hx hu
      omega
    have eqat (u : Fin 3) (hu : x₀ u = 0) (hne : u ≠ i) : d = d₀ := by
      have ha := h₀ u
      have hb := h u
      rw [hu, mul_zero, add_zero] at ha
      rw [hone u hne] at hb
      omega
    refine ⟨?_, hdd, ?_, ?_⟩
    · apply le_antisymm
      · rw [← ht₀]
        exact Finset.le_sup (f := α) (Finset.mem_univ t)
      · exact Finset.sup_le fun k _ => by have := h₀ k; omega
    · intro hcard
      have hu : ∃ u : Fin 3, x₀ u = 0 ∧ u ≠ i := by
        by_contra! hn
        have hsub : (Finset.univ.filter fun k => x₀ k = 0) ⊆ ({i} : Finset (Fin 3)) := by
          intro k hk
          exact Finset.mem_singleton.mpr (hn k (Finset.mem_filter.mp hk).2)
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      obtain ⟨u, hu₀, hui⟩ := hu
      exact ⟨eqat u hu₀ hui, step (eqat u hu₀ hui)⟩
    · intro j k hjk
      by_cases hd : d = d₀
      · exact le_trans (min_le_left _ _) (step hd)
      have ht' : t = i := by by_contra hne; exact hd (eqat t ht hne)
      have hiz : x₀ i = 0 := ht' ▸ ht
      have ha := h₀ i
      rw [hiz, mul_zero] at ha
      have hb := h i
      have hdiff : d₀ - d ≤ m i := by omega
      have hdvd (u : Fin 3) (hne : u ≠ i) : e u ∣ d₀ - d := by
        have h₁ := h₀ u
        have h₂ := h u
        rw [hone u hne] at h₂
        rw [show d₀ - d = e u * x₀ u - e u * x u by omega]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have hne : ∀ i j k : Fin 3, ({i, j, k} : Finset (Fin 3)) = Finset.univ →
          j ≠ i ∧ k ≠ i := by decide
      have hdiv := Nat.lcm_dvd (hdvd j (hne i j k hjk).1) (hdvd k (hne i j k hjk).2)
      exact le_trans (min_le_right _ _) (le_trans (Nat.le_of_dvd (by omega) hdiv) hdiff)
  · intro p q r hp hpq hqr
    let σ := fun x y z : ℕ => 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)
    dsimp only
    intro h
    have hq : 0 < q := by omega
    have hr : 0 < r := by omega
    have hp0 : 0 < p := by omega
    have qr := Nat.le_of_dvd (Nat.lcm_pos hq hr) (Nat.dvd_lcm_left q r)
    have pr := Nat.le_of_dvd (Nat.lcm_pos hp0 hr) (Nat.dvd_lcm_right p r)
    have pq := Nat.le_of_dvd (Nat.lcm_pos hp0 hq) (Nat.dvd_lcm_right p q)
    have h₁ : min p (Nat.lcm q r) = p := min_eq_left (hpq.trans qr)
    have h₂ : min q (Nat.lcm p r) = q := min_eq_left (hqr.trans pr)
    let s := min r (Nat.lcm p q)
    let reg := (p, q) ≠ (2, 3) ∧ (p, q) ≠ (2, 4) ∧ (p, q) ≠ (3, 3)
    have hs : q ≤ s := le_min hqr pq
    rw [h₁, h₂]
    refine ⟨rfl, rfl, ?_⟩
    have hr' : (0 : ℚ) < r := by exact_mod_cast hr
    have past (t : ℕ) (ht : 1 / (r : ℚ) < 1 / (t : ℚ)) : t < r := by
      by_contra! hrt
      exact (not_le_of_gt ht) (one_div_le_one_div_of_le hr' (by exact_mod_cast hrt))
    have bound (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
        1 / (y : ℚ) ≤ 1 / (x : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)
    change σ p q r < 1 at h
    change (σ p q s < 1 ↔ reg) ∧ (¬ reg → σ p q s = 1) ∧
      (reg → σ p q s ≤ 41 / 42 ∧ (3 ≤ p → σ p q s ≤ 11 / 12))
    by_cases ht : reg
    · have hreg : σ p q s ≤ 11 / 12 := by
        by_cases hp3 : 3 ≤ p
        · have hq4 : 4 ≤ q := by
            by_contra! hn
            exact ht.2.2 (Prod.ext (by dsimp; omega) (by dsimp; omega))
          dsimp [σ]
          linarith only [bound 3 p (by decide) hp3, bound 4 q (by decide) hq4,
            bound 4 s (by decide) (hq4.trans hs)]
        have hp2 : p = 2 := by omega
        have hq5 : 5 ≤ q := by
          by_contra! hn
          rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with hq2 | hq3 | hq4
          · have hi : 0 < 1 / (r : ℚ) := by positivity
            norm_num [σ, hp2, hq2] at h
            linarith only [h, hi]
          · exact ht.1 (Prod.ext hp2 hq3)
          · exact ht.2.1 (Prod.ext hp2 hq4)
        dsimp [σ]
        linarith only [bound 2 p (by decide) hp, bound 5 q (by decide) hq5,
          bound 5 s (by decide) (hq5.trans hs)]
      exact ⟨⟨fun _ => ht, fun _ => by linarith only [hreg]⟩, fun hn => (hn ht).elim,
        fun _ => ⟨by linarith only [hreg], fun _ => hreg⟩⟩
    · have hex : (p, q) = (2, 3) ∨ (p, q) = (2, 4) ∨ (p, q) = (3, 3) := by
        by_contra! hc
        exact ht hc
      have hsum : σ p q s = 1 := by
        rcases hex with h23 | h24 | h33
        · have hp' : p = 2 := congrArg Prod.fst h23
          have hq' : q = 3 := congrArg Prod.snd h23
          have hrr : 6 < r := past 6 (by norm_num [σ, hp', hq'] at h ⊢; linarith)
          have hs6 : s = 6 := by
            dsimp [s]
            rw [hp', hq', show Nat.lcm 2 3 = 6 by decide, min_eq_right hrr.le]
          norm_num [σ, hp', hq', hs6]
        · have hp' : p = 2 := congrArg Prod.fst h24
          have hq' : q = 4 := congrArg Prod.snd h24
          have hs4 : s = 4 := by
            dsimp [s]
            rw [hp', hq', show Nat.lcm 2 4 = 4 by decide, min_eq_right (show 4 ≤ r by omega)]
          norm_num [σ, hp', hq', hs4]
        · have hp' : p = 3 := congrArg Prod.fst h33
          have hq' : q = 3 := congrArg Prod.snd h33
          have hs3 : s = 3 := by
            dsimp [s]
            rw [hp', hq', show Nat.lcm 3 3 = 3 by decide, min_eq_right (show 3 ≤ r by omega)]
          norm_num [σ, hp', hq', hs3]
      exact ⟨⟨fun hh => (lt_irrefl _ (hsum ▸ hh)).elim, fun hh => (ht hh).elim⟩,
        fun _ => hsum, fun hh => (ht hh).elim⟩
  · intro n b u hn hb hu _
    let P := Finset.univ.prod fun j => Finset.univ.prod (u j)
    dsimp only
    intro hP
    let W := fun (j : Fin n) (i : Fin 3) (p : ℕ) =>
      (((u j i).factorization p : ℝ) * Real.log (p : ℝ)) / (b i : ℝ)
    have pos (j : Fin n) (i : Fin 3) : u j i ≠ 0 := (show 0 < u j i from hu j i).ne'
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => pos j i
    have part (j : Fin n) (i : Fin 3) :
        (∑ p ∈ P.primeFactors, W j i p) = Real.log (u j i : ℝ) / (b i : ℝ) := by
      have hd : u j i ∣ P := dvd_trans (Finset.dvd_prod_of_mem (u j) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun k => Finset.univ.prod (u k)) (Finset.mem_univ j))
      have hsub : (u j i).primeFactors ⊆ P.primeFactors := by
        intro p hp
        obtain ⟨ha, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨ha, hdiv.trans hd, hP0⟩
      have hv : (u j i : ℝ) =
          ∏ p ∈ (u j i).primeFactors, (p : ℝ) ^ (u j i).factorization p := by
        exact_mod_cast Nat.prod_primeFactors_pow_factorization (pos j i)
      rw [← Finset.sum_subset hsub (f := W j i) (by
        intro p hp hnot
        have hnd : ¬ p ∣ u j i := fun h =>
          hnot (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h, pos j i⟩)
        simp [W, Nat.factorization_eq_zero_of_not_dvd hnd])]
      conv_rhs => rw [hv, Real.log_prod (fun p hp => pow_ne_zero _ (by
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      dsimp [W]
      rw [Real.log_pow]
    have nw (p : ℕ) (hp : p ∈ P.primeFactors) (j : Fin n) (i : Fin 3) : 0 ≤ W j i p := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
      exact div_nonneg (mul_nonneg (by positivity) hlog) (by positivity)
    have cover (p : ℕ) (hp : p ∈ P.primeFactors) :
        Real.log (p : ℝ) ≤ ∑ j, ∑ i, W j i p := by
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_le)
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
      have hb' (i : Fin 3) : (0 : ℝ) < b i := by
        exact_mod_cast (show 0 < b i from (hb i).1)
      rcases hP p hp' hd with ha | ⟨j, i, hi⟩
      · have row (j : Fin n) : Real.log (p : ℝ) / (n : ℝ) ≤ ∑ i, W j i p := by
          have hex : ∃ i : Fin 3, p ∣ u j i := by
            rcases hp'.dvd_mul.mp (ha j) with h | h
            · rcases hp'.dvd_mul.mp h with hh | hh
              · exact ⟨0, hh⟩
              · exact ⟨1, hh⟩
            · exact ⟨2, h⟩
          obtain ⟨i, hi⟩ := hex
          have hf : (1 : ℝ) ≤ (u j i).factorization p := by
            exact_mod_cast (show 1 ≤ (u j i).factorization p from
              hp'.factorization_pos_of_dvd (pos j i) hi)
          have hbi : (b i : ℝ) ≤ n := by exact_mod_cast (hb i).2
          calc
            _ ≤ Real.log (p : ℝ) / (b i : ℝ) := div_le_div_of_nonneg_left hlog (hb' i) hbi
            _ ≤ W j i p := div_le_div_of_nonneg_right
              (le_mul_of_one_le_left hlog hf) (hb' i).le
            _ ≤ _ := Finset.single_le_sum (fun k _ => nw p hp j k) (Finset.mem_univ i)
        calc
          _ = ∑ _j : Fin n, Real.log (p : ℝ) / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
          _ ≤ _ := Finset.sum_le_sum (fun j _ => row j)
      · have hf : (b i : ℝ) ≤ (u j i).factorization p := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp'] at hi
          exact_mod_cast hi
        calc
          _ ≤ W j i p := by
            apply (le_div_iff₀ (hb' i)).mpr
            rw [mul_comm (Real.log _)]
            exact mul_le_mul_of_nonneg_right hf hlog
          _ ≤ ∑ k, W j k p := Finset.single_le_sum (fun k _ => nw p hp j k) (Finset.mem_univ i)
          _ ≤ _ := Finset.single_le_sum
            (fun z _ => Finset.sum_nonneg (fun k _ => nw p hp z k)) (Finset.mem_univ j)
    calc
      _ ≤ ∑ p ∈ P.primeFactors, ∑ j, ∑ i, W j i p := Finset.sum_le_sum cover
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => part j i)
  · intro K _ n P D T hd ht he
    exact MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T)
      (fun i => Nat.lt_of_le_of_lt (hd i) ht) he
