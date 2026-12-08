import Mathlib

private lemma greedy_separated (L : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ S : Finset ℕ, ∃ (r : ℕ) (a : Fin r → ℕ),
      (∀ i : Fin r, a i ∈ S) ∧
      (∀ i j : Fin r, (i : ℕ) < (j : ℕ) → L (a i) + δ < L (a j)) ∧
      (∀ x ∈ S, ∃ i : Fin r, L (a i) ≤ L x ∧ L x ≤ L (a i) + δ) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S L hS
      let S' : Finset ℕ := S.filter (fun x => L m + δ < L x)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hm_not : m ∉ S' := by
        simp only [S', Finset.mem_filter, not_and, not_lt]
        intro _
        linarith
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun heq => hm_not (heq.symm ▸ hmS)⟩)
      obtain ⟨r', a', ha'_mem, ha'_sep, ha'_cov⟩ := ih S'.card hcard_lt S' rfl
      refine ⟨r' + 1, Fin.cons m a', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hmS
        · intro j
          exact hS'_sub (ha'_mem j)
      · intro i j
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases ?_ ?_ j
          · intro hij
            exact (lt_irrefl 0 hij).elim
          · intro j' _
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact (Finset.mem_filter.mp (ha'_mem j')).2
        · intro i'
          refine Fin.cases ?_ ?_ j
          · intro hij
            exact (Nat.not_lt_zero _ hij).elim
          · intro j' hij
            simp only [Fin.cons_succ]
            exact ha'_sep i' j' (Nat.lt_of_succ_lt_succ hij)
      · intro x hx
        rcases le_or_gt (L x) (L m + δ) with hle | hgt
        · exact ⟨0, hm_min x hx, hle⟩
        · have hx' : x ∈ S' := Finset.mem_filter.mpr ⟨hx, hgt⟩
          obtain ⟨j, hj1, hj2⟩ := ha'_cov x hx'
          exact ⟨j.succ, hj1, hj2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro x hx
        exact (Finset.notMem_empty x hx).elim

private lemma lam_pos_of_step {k : ℕ} {lam : ℕ → ℝ} (h1 : 0 < lam 1)
    (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < lam n := by
  intro n
  induction n with
  | zero =>
    intro h0 _
    omega
  | succ m ih =>
    intro _ hmk
    by_cases hm : m = 0
    · subst hm
      exact h1
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hmlt : m < k := Nat.lt_of_succ_le hmk
      have hpm : 0 < lam m := ih hm1 (le_of_lt hmlt)
      have hst : 7 * lam m ≤ lam (m + 1) := hstep m hm1 hmlt
      linarith

private lemma lam_two_lt_of_lt {k : ℕ} {lam : ℕ → ℝ} (h1 : 0 < lam 1)
    (hstep : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 2 * lam i < lam j := by
  intro i j
  induction j with
  | zero =>
    intro _ hij _
    omega
  | succ m ih =>
    intro hi hij hmk
    have hm1 : 1 ≤ m := by omega
    have hmlt : m < k := Nat.lt_of_succ_le hmk
    have hpm : 0 < lam m := lam_pos_of_step h1 hstep m hm1 (le_of_lt hmlt)
    have hst : 7 * lam m ≤ lam (m + 1) := hstep m hm1 hmlt
    by_cases him : i = m
    · subst him
      linarith
    · have hilt : i < m := by omega
      have hprev : 2 * lam i < lam m := ih hi hilt (le_of_lt hmlt)
      linarith

private lemma sum_varpi_le_one {k : ℕ} (P : Fin k → Finset ℕ)
    (hP_prime : ∀ i : Fin k, ∀ ℓ ∈ P i, Nat.Prime ℓ)
    (hP_disj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j))
    (Aset : Finset ℕ)
    (hA : ∀ a ∈ Aset, 1 ≤ a ∧ Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1) :
    let Vi := fun i : Fin k => ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)
    let ϖ := fun a : ℕ => ∏ i : Fin k, ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i),
      (1 : ℝ) / (Vi i * ((p : ℝ) + 1))
    (∀ a : ℕ, 0 ≤ ϖ a) ∧ (∑ a ∈ Aset, ϖ a ≤ 1) := by
  intro Vi ϖ
  have hVi_nonneg : ∀ i : Fin k, 0 ≤ Vi i := by
    intro i
    refine Finset.sum_nonneg ?_
    intro ℓ _
    positivity
  let g : Fin k → ℕ → ℝ := fun i p => (1 : ℝ) / (Vi i * ((p : ℝ) + 1))
  have hg_nonneg : ∀ i : Fin k, ∀ p : ℕ, 0 ≤ g i p := by
    intro i p
    dsimp [g]
    have := hVi_nonneg i
    positivity
  have hϖ_nonneg : ∀ a : ℕ, 0 ≤ ϖ a := by
    intro a
    refine Finset.prod_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro p _
    exact hg_nonneg i p
  refine ⟨hϖ_nonneg, ?_⟩
  let φ : ℕ → Fin k → ℕ := fun a i => ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), p
  have hφ_eq : ∀ a ∈ Aset, ∀ i : Fin k,
      a.primeFactors.filter (fun ℓ => ℓ ∈ P i) = {φ a i} := by
    intro a ha i
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp ((hA a ha).2.2.2 i)
    have hval : φ a i = p₀ := by
      dsimp [φ]
      rw [hp₀, Finset.sum_singleton]
    rw [hval, hp₀]
  have hφ_mem : ∀ a ∈ Aset, ∀ i : Fin k, φ a i ∈ a.primeFactors ∧ φ a i ∈ P i := by
    intro a ha i
    have hmem : φ a i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i) := by
      rw [hφ_eq a ha i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hmem
  have hφ_prod : ∀ a ∈ Aset, ∏ i : Fin k, φ a i = a := by
    intro a ha
    have hφ_inj : Function.Injective (φ a) := by
      intro i j hij
      by_contra hne
      have hi : φ a i ∈ P i := (hφ_mem a ha i).2
      have hj : φ a i ∈ P j := hij ▸ (hφ_mem a ha j).2
      exact Finset.disjoint_left.mp (hP_disj i j hne) hi hj
    have himg_sub : Finset.univ.image (φ a) ⊆ a.primeFactors := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hφ_mem a ha i).1
    have himg_card : (Finset.univ.image (φ a)).card = a.primeFactors.card := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
      exact (hA a ha).2.2.1.symm
    have himg_eq : Finset.univ.image (φ a) = a.primeFactors :=
      Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
    calc
      ∏ i : Fin k, φ a i = ∏ p ∈ Finset.univ.image (φ a), p := by
        rw [Finset.prod_image (fun i _ j _ h => hφ_inj h)]
      _ = ∏ p ∈ a.primeFactors, p := by rw [himg_eq]
      _ = a := Nat.prod_primeFactors_of_squarefree (hA a ha).2.1
  have hφ_injOn : Set.InjOn φ Aset := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 := hφ_prod a₁ ha₁
    have h2 := hφ_prod a₂ ha₂
    rw [heq] at h1
    exact h1.symm.trans h2
  have hϖ_eq : ∀ a ∈ Aset, ϖ a = ∏ i : Fin k, g i (φ a i) := by
    intro a ha
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [hφ_eq a ha i, Finset.sum_singleton]
  have himg_pi : Aset.image φ ⊆ Fintype.piFinset P := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    rw [Fintype.mem_piFinset]
    intro i
    exact (hφ_mem a ha i).2
  have hsum_step : ∑ a ∈ Aset, ϖ a ≤ ∏ i : Fin k, ∑ p ∈ P i, g i p := by
    calc
      ∑ a ∈ Aset, ϖ a = ∑ a ∈ Aset, ∏ i : Fin k, g i (φ a i) :=
        Finset.sum_congr rfl hϖ_eq
      _ = ∑ f ∈ Aset.image φ, ∏ i : Fin k, g i (f i) :=
        (Finset.sum_image (f := fun f : Fin k → ℕ => ∏ i : Fin k, g i (f i))
          (fun a₁ ha₁ a₂ ha₂ h => hφ_injOn ha₁ ha₂ h)).symm
      _ ≤ ∑ f ∈ Fintype.piFinset P, ∏ i : Fin k, g i (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_pi (fun f _ _ =>
          Finset.prod_nonneg (fun i _ => hg_nonneg i (f i)))
      _ = ∏ i : Fin k, ∑ p ∈ P i, g i p :=
        (Finset.prod_univ_sum P g).symm
  refine hsum_step.trans ?_
  refine Finset.prod_le_one₀ ?_ ?_
  · intro i _
    exact Finset.sum_nonneg (fun p _ => hg_nonneg i p)
  · intro i _
    by_cases hPi : (P i).Nonempty
    · have hVi_pos : 0 < Vi i := by
        refine Finset.sum_pos ?_ hPi
        intro ℓ hℓ
        have hpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (hP_prime i ℓ hℓ).pos
        positivity
      have hterm : ∀ p ∈ P i, g i p ≤ (1 / Vi i) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime i p hp).pos
        have h1 : (1 : ℝ) / ((p : ℝ) + 1) ≤ (1 : ℝ) / (p : ℝ) :=
          one_div_le_one_div_of_le hp_pos (by linarith)
        have h2 : g i p = (1 / Vi i) * ((1 : ℝ) / ((p : ℝ) + 1)) := by
          dsimp [g]
          rw [one_div_mul_one_div]
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      calc
        ∑ p ∈ P i, g i p ≤ ∑ p ∈ P i, (1 / Vi i) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
        _ = (1 / Vi i) * Vi i := by
          rw [← Finset.mul_sum]
        _ = 1 := by
          field_simp [hVi_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hPi
      rw [hPi, Finset.sum_empty]
      norm_num

theorem Conjectures.Goldbach.KcShiftLem93WindowCovering : (
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ B : ℝ, 2 ≤ B →
  ∀ k : ℕ, 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let L := Real.log x;
      ∀ lam : ℕ → ℝ, B * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
        let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
        let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
        let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
        let Vi := fun i : Fin k => ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
        let ϖ := fun a : ℕ => ∏ i : Fin k, ∑ p ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ P i), (1 : ℝ) / (Vi i * ((p : ℝ) + 1));
        ∀ l : ℝ, 0 < l → l ≤ x →
          ∀ Pa : ℕ → ℝ, (∀ a ∈ Aset, 0 ≤ Pa a ∧ Pa a + l ≤ x) →
            ∀ Y : ℝ, 0 < Y →
              ∀ U : Finset ℕ, U ⊆ Aset.filter (fun (a : ℕ) => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
                let win := fun (a : ℕ) (q : ℝ) => (Pa a - (N : ℝ)) / (a : ℝ) ≤ q ∧ q ≤ (Pa a + l - (N : ℝ)) / (a : ℝ);
                let meet := fun (a b : ℕ) => (Pa a - (N : ℝ)) / (a : ℝ) ≤ (Pa b + l - (N : ℝ)) / (b : ℝ) ∧ (Pa b - (N : ℝ)) / (b : ℝ) ≤ (Pa a + l - (N : ℝ)) / (a : ℝ);
                let nuY := fun a : ℕ => ∑ b ∈ Aset.filter (fun (b : ℕ) => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y ∧ meet a b), ϖ b;
                (∃ r : ℕ, ∃ c : Fin r → ℝ, (r : ℝ) ≤ 5 * x / l ∧ ∀ a ∈ U, ∀ q : ℝ, win a q → ∃ i : Fin r, |q - c i| ≤ 3 * l / (2 * Y)) ∧
                (∀ νs : ℝ, 0 < νs → (∀ a ∈ U, νs < nuY a) → ∃ r : ℕ, ∃ c : Fin r → ℝ, (r : ℝ) < 6 / νs ∧ ∀ a ∈ U, ∀ q : ℝ, win a q → ∃ i : Fin r, |q - c i| ≤ 3 * l / (2 * Y))
) := by
  intro θ₂ ζ ι ϱ _ _ _ _ _ _ _ B hB k _ N _
  refine ⟨max 3 (2 * |(N : ℝ)|), le_max_left _ _, ?_⟩
  intro x hx L lam hlam1 _ hlam_step P inA Aset Vi ϖ l hl hlx Pa hPa Y hY U hU win meet nuY
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxN : 2 * |(N : ℝ)| ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  constructor
  · -- Part 1: uniform bin covering of [-|N|/Y, (x + |N|)/Y]
    let A : ℝ := -|(N : ℝ)| / Y
    let Bpt : ℝ := (x + |(N : ℝ)|) / Y
    let W : ℝ := 3 * l / Y
    have hW_pos : 0 < W := by positivity
    let z : ℝ := (x + 2 * |(N : ℝ)|) / (3 * l)
    have hz_nonneg : 0 ≤ z := by positivity
    let r : ℕ := Nat.floor z + 1
    let c : Fin r → ℝ := fun i => A + ((i : ℝ) + 1 / 2) * W
    refine ⟨r, c, ?_, ?_⟩
    · have hr_le : (r : ℝ) ≤ z + 1 := by
        dsimp [r]
        push_cast
        linarith [Nat.floor_le hz_nonneg]
      have hz1_le : z + 1 ≤ 5 * x / l := by
        dsimp [z]
        rw [div_add_one (by positivity : (3 * l : ℝ) ≠ 0)]
        rw [div_le_div_iff₀ (by positivity) hl]
        nlinarith
      exact le_trans hr_le hz1_le
    · intro a ha q hq
      have ha_filt := hU ha
      rw [Finset.mem_filter] at ha_filt
      obtain ⟨haA, haY, _⟩ := ha_filt
      have ha_pos : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le hY haY
      obtain ⟨hPa0, hPal⟩ := hPa a haA
      have hAq : A ≤ q := by
        have h1 : -|(N : ℝ)| ≤ Pa a - (N : ℝ) := by
          linarith [le_abs_self (N : ℝ)]
        have h2 : -|(N : ℝ)| / (a : ℝ) ≤ (Pa a - (N : ℝ)) / (a : ℝ) :=
          div_le_div_of_nonneg_right h1 ha_pos.le
        have h3 : |(N : ℝ)| / (a : ℝ) ≤ |(N : ℝ)| / Y :=
          div_le_div_of_nonneg_left (abs_nonneg _) hY haY
        have h4 : A ≤ -|(N : ℝ)| / (a : ℝ) := by
          dsimp [A]
          rw [neg_div, neg_div]
          linarith
        exact le_trans h4 (le_trans h2 hq.1)
      have hqB : q ≤ Bpt := by
        have h1 : Pa a + l - (N : ℝ) ≤ x + |(N : ℝ)| := by
          linarith [neg_abs_le (N : ℝ)]
        have h2 : (Pa a + l - (N : ℝ)) / (a : ℝ) ≤ (x + |(N : ℝ)|) / (a : ℝ) :=
          div_le_div_of_nonneg_right h1 ha_pos.le
        have h3 : (x + |(N : ℝ)|) / (a : ℝ) ≤ Bpt :=
          div_le_div_of_nonneg_left (by positivity) hY haY
        exact le_trans hq.2 (le_trans h2 h3)
      let t : ℝ := (q - A) / W
      have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hAq) hW_pos.le
      have ht_le_z : t ≤ z := by
        have hBA : (Bpt - A) / W = z := by
          dsimp [A, Bpt, W, z]
          field_simp [hY.ne', hl.ne']
          ring
        rw [← hBA]
        exact div_le_div_of_nonneg_right (by linarith) hW_pos.le
      have ht_lt_r : t < (r : ℝ) := by
        dsimp [r]
        push_cast
        exact lt_of_le_of_lt ht_le_z (Nat.lt_floor_add_one z)
      let j : ℕ := Nat.floor t
      have hj_le : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt_j1 : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
      have hj_lt_r : j < r := by
        exact_mod_cast (lt_of_le_of_lt hj_le ht_lt_r)
      refine ⟨⟨j, hj_lt_r⟩, ?_⟩
      have hqA : q - A = t * W := (div_mul_cancel₀ (q - A) hW_pos.ne').symm
      have hdiff : q - c ⟨j, hj_lt_r⟩ = (t - (j : ℝ) - 1 / 2) * W := by
        dsimp [c]
        linarith
      have hW2 : W / 2 = 3 * l / (2 * Y) := by
        dsimp [W]
        ring
      rw [hdiff, ← hW2, abs_le]
      constructor <;> nlinarith
  · -- Part 2: greedy separated windows + total weight bound
    intro νs hνs hnu
    have hL_gt1 : 1 < L := by
      dsimp [L]
      rw [Real.lt_log_iff_exp_lt hx_pos]
      linarith [Real.exp_one_lt_d9]
    have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt1
    have hlam1_pos : 0 < lam 1 := by nlinarith
    have hP_prime : ∀ i : Fin k, ∀ ℓ ∈ P i, Nat.Prime ℓ := by
      intro i ℓ hℓ
      exact (Finset.mem_filter.mp hℓ).2.1
    have hP_disj : ∀ i j : Fin k, i ≠ j → Disjoint (P i) (P j) := by
      have hlt : ∀ i j : Fin k, (i : ℕ) < (j : ℕ) → Disjoint (P i) (P j) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro p hpi hpj
        have hp_le : (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
          (Finset.mem_filter.mp hpi).2.2.2
        have hp_gt : Real.exp (lam ((j : ℕ) + 1)) < (p : ℝ) :=
          (Finset.mem_filter.mp hpj).2.2.1
        have hgap : 2 * lam ((i : ℕ) + 1) < lam ((j : ℕ) + 1) :=
          lam_two_lt_of_lt hlam1_pos hlam_step ((i : ℕ) + 1) ((j : ℕ) + 1)
            (Nat.succ_pos _) (Nat.succ_lt_succ hij) j.isLt
        have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) < Real.exp (lam ((j : ℕ) + 1)) :=
          Real.exp_lt_exp.mpr hgap
        linarith
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hlt i j h
      · exact (hlt j i h).symm
    have hA : ∀ a ∈ Aset, 1 ≤ a ∧ Squarefree a ∧ a.primeFactors.card = k ∧
        ∀ i : Fin k, (a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1 := by
      intro a ha
      obtain ⟨hIcc, hsq, hcard, hfilt⟩ := Finset.mem_filter.mp ha
      exact ⟨(Finset.mem_Icc.mp hIcc).1, hsq, hcard, hfilt⟩
    obtain ⟨hϖ_nonneg, hsum_varpi_le⟩ := sum_varpi_le_one P hP_prime hP_disj Aset hA
    let Lfun : ℕ → ℝ := fun a => (Pa a - (N : ℝ)) / (a : ℝ)
    have hδ_pos : 0 < 2 * l / Y := by positivity
    obtain ⟨r, sel, hsel_mem, hsel_sep, hsel_cov⟩ := greedy_separated Lfun (2 * l / Y) hδ_pos U
    let c : Fin r → ℝ := fun i => Lfun (sel i) + 3 * l / (2 * Y)
    refine ⟨r, c, ?_, ?_⟩
    · by_cases hr : r = 0
      · subst hr
        simp only [Nat.cast_zero]
        positivity
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
        let M : ℕ → Finset ℕ := fun a =>
          Aset.filter (fun b => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y ∧ meet a b)
        have hM_disj : Pairwise (fun i j : Fin r => Disjoint (M (sel i)) (M (sel j))) := by
          have hlt : ∀ i j : Fin r, (i : ℕ) < (j : ℕ) → Disjoint (M (sel i)) (M (sel j)) := by
            intro i j hij
            rw [Finset.disjoint_left]
            intro b hbi hbj
            have hsi_Y : Y ≤ (sel i : ℝ) := (Finset.mem_filter.mp (hU (hsel_mem i))).2.1
            have hb_Y : Y ≤ (b : ℝ) := (Finset.mem_filter.mp hbi).2.1
            have hmeet_i : meet (sel i) b := (Finset.mem_filter.mp hbi).2.2.2
            have hmeet_j : meet (sel j) b := (Finset.mem_filter.mp hbj).2.2.2
            have hli : l / (sel i : ℝ) ≤ l / Y :=
              div_le_div_of_nonneg_left hl.le hY hsi_Y
            have hlb : l / (b : ℝ) ≤ l / Y :=
              div_le_div_of_nonneg_left hl.le hY hb_Y
            have hR_i : (Pa (sel i) + l - (N : ℝ)) / (sel i : ℝ) =
                Lfun (sel i) + l / (sel i : ℝ) := by
              dsimp [Lfun]; ring
            have hR_b : (Pa b + l - (N : ℝ)) / (b : ℝ) = Lfun b + l / (b : ℝ) := by
              dsimp [Lfun]; ring
            have h1 : Lfun b ≤ Lfun (sel i) + l / Y := by
              have := hmeet_i.2
              rw [hR_i] at this
              linarith
            have h2 : Lfun (sel j) ≤ Lfun b + l / Y := by
              have := hmeet_j.1
              rw [hR_b] at this
              linarith
            have hsep := hsel_sep i j hij
            have h2l : 2 * l / Y = l / Y + l / Y := by ring
            linarith
          intro i j hij
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
          · exact hlt i j h
          · exact (hlt j i h).symm
        have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
          ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
        have hlt_sum : (r : ℝ) * νs < ∑ i : Fin r, nuY (sel i) := by
          have h1 : ∑ _i : Fin r, νs < ∑ i : Fin r, nuY (sel i) :=
            Finset.sum_lt_sum_of_nonempty huniv_ne (fun i _ => hnu (sel i) (hsel_mem i))
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
        have hsum_eq : ∑ i : Fin r, nuY (sel i) =
            ∑ b ∈ Finset.univ.biUnion (fun i : Fin r => M (sel i)), ϖ b := by
          rw [Finset.sum_biUnion]
          intro i _ j _ hij
          exact hM_disj hij
        have hbi_sub : Finset.univ.biUnion (fun i : Fin r => M (sel i)) ⊆ Aset := by
          intro b hb
          obtain ⟨i, _, hbi⟩ := Finset.mem_biUnion.mp hb
          exact (Finset.mem_filter.mp hbi).1
        have hsum_le : ∑ b ∈ Finset.univ.biUnion (fun i : Fin r => M (sel i)), ϖ b ≤ 1 := by
          refine le_trans ?_ hsum_varpi_le
          exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub (fun b _ _ => hϖ_nonneg b)
        have hr_mul_lt : (r : ℝ) * νs < 6 := by linarith
        exact (lt_div_iff₀ hνs).mpr hr_mul_lt
    · intro a ha q hq
      obtain ⟨i, hi1, hi2⟩ := hsel_cov a ha
      have haY : Y ≤ (a : ℝ) := (Finset.mem_filter.mp (hU ha)).2.1
      have hla : l / (a : ℝ) ≤ l / Y := div_le_div_of_nonneg_left hl.le hY haY
      have hRa : (Pa a + l - (N : ℝ)) / (a : ℝ) = Lfun a + l / (a : ℝ) := by
        dsimp [Lfun]; ring
      have hq1 : Lfun a ≤ q := hq.1
      have hq2 : q ≤ Lfun a + l / (a : ℝ) := by
        rw [← hRa]
        exact hq.2
      refine ⟨i, ?_⟩
      dsimp [c]
      rw [abs_le]
      have h3l : 3 * l / (2 * Y) + 3 * l / (2 * Y) = 2 * l / Y + l / Y := by ring
      constructor <;> linarith
