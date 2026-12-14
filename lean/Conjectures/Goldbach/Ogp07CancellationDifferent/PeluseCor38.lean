import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseConcatMulti

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Peluse Corollary 3.8 (`PeluseCor38`): Polynomial-Phase Averages to Uniform Box Norms

Combines certified `PelusePETAnalytic.peluse_pet_box` with `PeluseConcatMulti.multilinear_box_concat`
and `PeluseConcatArith.boxPowR_replace_unifIcc_by_scale` via a 25-line `y`-Cauchy–Schwarz phase
elimination (`y_cs_phase_elim`) to prove `peluse_cor38_phase_box` — matching the exact verbatim
`Cor38PhaseBoxHyp` contract of `PeluseSlotPeelA`.
-/

/-! ## Section 1: `Polynomial ℤ → ZPoly d 0` Embedding & `DescendsFrom` -/

/-- Embed a `Polynomial ℤ` (ignoring its constant term) into `ZPoly d 0`. -/
def polyToZPoly (d : ℕ) (p : Polynomial ℤ) : ZPoly d 0 :=
  fun i _ => p.coeff (i.val + 1)

lemma evalZ_polyToZPoly {d : ℕ} {p : Polynomial ℤ} (hp0 : p.eval 0 = 0) (hdeg : p.natDegree ≤ d)
    (z : ℤ) : evalZ (polyToZPoly d p) z Fin.elim0 = p.eval z := by
  unfold evalZ polyToZPoly evalMPoly
  have huniv : (Finset.univ : Finset (Fin 0 → Fin (d + 1))) = {Fin.elim0} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  simp_rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
  have hc0 : p.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  rw [hc0, zero_mul, add_zero, Fin.sum_univ_eq_sum_range (fun k => p.coeff (k + 1) * z ^ (k + 1)) d]

lemma degZ_leadZ_polyToZPoly {d : ℕ} {p : Polynomial ℤ} (hdeg1 : 1 ≤ p.natDegree) (hdeg : p.natDegree ≤ d) :
    degZ (polyToZPoly d p) = p.natDegree ∧
    leadZ (polyToZPoly d p) = fun _ => p.leadingCoeff := by
  let k : Fin d := ⟨p.natDegree - 1, by omega⟩
  have hne_p : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg1; omega
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne_p
  have hk_eq : polyToZPoly d p k = fun _ => p.leadingCoeff := by
    ext u
    dsimp only [polyToZPoly, k]
    have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
    rw [h1, Polynomial.coeff_natDegree]
  have hk_ne : polyToZPoly d p k ≠ 0 := by
    rw [hk_eq]
    intro h0
    exact hlead_ne (congrFun h0 Fin.elim0)
  have hgt : ∀ j : Fin d, k.val < j.val → polyToZPoly d p j = 0 := by
    intro j hj
    ext u
    dsimp only [polyToZPoly, Pi.zero_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp only [k] at hj; omega)
  have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
  exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

/-- Index map `Fin ℓ → Fin (ℓ + 1)` placing `Fin.last ℓ` at `0` and covering all nonzero slots. -/
def topFirst (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin ℓ) : Fin (ℓ + 1) :=
  (Equiv.swap (⟨0, hℓ⟩ : Fin ℓ) ⟨ℓ - 1, by omega⟩ j).succ

lemma topFirst_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : topFirst ℓ hℓ ⟨0, hℓ⟩ = Fin.last ℓ := by
  unfold topFirst
  rw [Equiv.swap_apply_left]
  ext; simp [Fin.last]; omega

lemma topFirst_ne_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin ℓ) : topFirst ℓ hℓ j ≠ 0 :=
  Fin.succ_ne_zero _

lemma topFirst_injective (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Function.Injective (topFirst ℓ hℓ) :=
  (Fin.succ_injective _).comp (Equiv.injective _)

lemma topFirst_lt_last (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {j : Fin ℓ} (hj : j ≠ ⟨0, hℓ⟩) :
    topFirst ℓ hℓ j < Fin.last ℓ := by
  have hne : topFirst ℓ hℓ j ≠ Fin.last ℓ := fun heq =>
    hj (topFirst_injective ℓ hℓ (heq.trans (topFirst_zero ℓ hℓ).symm))
  exact lt_of_le_of_ne (Fin.le_last _) hne

lemma prod_univ_topFirst {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (G : Fin (ℓ + 1) → ℂ) :
    ∏ i : Fin (ℓ + 1), G i = G 0 * ∏ j : Fin ℓ, G (topFirst ℓ hℓ j) := by
  rw [Fin.prod_univ_succ]
  congr 1
  exact (Equiv.prod_comp (Equiv.swap (⟨0, hℓ⟩ : Fin ℓ) ⟨ℓ - 1, by omega⟩) (fun j : Fin ℓ => G j.succ)).symm

lemma distinct_deg_descends {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : Fin (ℓ + 1) → Polynomial ℤ)
    (hP0 : P 0 = 0)
    (hdeg_inc : ∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree) :
    let d := (P (Fin.last ℓ)).natDegree
    let c_top := (P (Fin.last ℓ)).leadingCoeff
    let Q : Fin ℓ → ZPoly d 0 := fun j => polyToZPoly d (P (topFirst ℓ hℓ j))
    DescendsFrom d c_top Q := by
  intro d c_top Q
  have h0_lt : ∀ i : Fin (ℓ + 1), i ≠ 0 → 1 ≤ (P i).natDegree := by
    intro i hi
    have hlt : (0 : Fin (ℓ + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
    have h := hdeg_inc 0 i hlt
    rw [hP0, Polynomial.natDegree_zero] at h
    omega
  have hd_pos : 1 ≤ d := h0_lt (Fin.last ℓ) (by intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
  have hc_ne : c_top ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
    have : d = 0 := by dsimp only [d]; rw [h0, Polynomial.natDegree_zero]
    omega)
  have hdeg_le : ∀ j : Fin ℓ, (P (topFirst ℓ hℓ j)).natDegree ≤ d := by
    intro j
    by_cases h0 : j = ⟨0, hℓ⟩
    · rw [h0, topFirst_zero]
    · exact le_of_lt (hdeg_inc _ _ (topFirst_lt_last ℓ hℓ h0))
  have hdegQ : ∀ j : Fin ℓ, degZ (Q j) = (P (topFirst ℓ hℓ j)).natDegree ∧
      leadZ (Q j) = fun _ => (P (topFirst ℓ hℓ j)).leadingCoeff := fun j =>
    degZ_leadZ_polyToZPoly (h0_lt _ (topFirst_ne_zero ℓ hℓ j)) (hdeg_le j)
  have hdegQ0 : degZ (Q ⟨0, hℓ⟩) = d ∧ leadZ (Q ⟨0, hℓ⟩) = fun _ => c_top := by
    have h := hdegQ ⟨0, hℓ⟩
    simpa only [topFirst_zero] using h
  have hPure_const : IsPureMultilinearHomog (((d.factorial / d.factorial : ℕ) : ℤ) * c_top) (d - d)
      (fun _ : Fin 0 → Fin (d + 1) => c_top) := by
    rw [Nat.div_self (Nat.factorial_pos d), Nat.cast_one, one_mul, Nat.sub_self]
    refine ⟨fun h0 => hc_ne (congrFun h0 Fin.elim0), fun u _ => ?_⟩
    exact ⟨fun k => Fin.elim0 k, by simp, rfl⟩
  refine
    { hs := hℓ
      hc := hc_ne
      nonzero := fun j => (degZ_pos_iff (Q j)).mp (by rw [(hdegQ j).1]; exact h0_lt _ (topFirst_ne_zero ℓ hℓ j))
      injective := fun j₁ j₂ h => by
        by_contra hne
        have htf_ne : topFirst ℓ hℓ j₁ ≠ topFirst ℓ hℓ j₂ := fun heq => hne (topFirst_injective ℓ hℓ heq)
        have hd_eq : (P (topFirst ℓ hℓ j₁)).natDegree = (P (topFirst ℓ hℓ j₂)).natDegree := by
          rw [← (hdegQ j₁).1, ← (hdegQ j₂).1, h]
        rcases lt_or_gt_of_ne htf_ne with hlt | hgt
        · exact absurd hd_eq (ne_of_lt (hdeg_inc _ _ hlt))
        · exact absurd hd_eq (ne_of_gt (hdeg_inc _ _ hgt))
      max_deg := fun j => by rw [(hdegQ j).1, hdegQ0.1]; exact hdeg_le j
      lead_zero := by rw [hdegQ0.1, hdegQ0.2]; exact hPure_const
      lead_diff := fun j hj => by
        have hlt_j : (P (topFirst ℓ hℓ j)).natDegree < d := hdeg_inc _ _ (topFirst_lt_last ℓ hℓ hj)
        let k_top : Fin d := ⟨d - 1, by omega⟩
        have hk_j0 : Q j k_top = 0 :=
          coeff_eq_zero_of_gt_degZ (Q j) (by rw [(hdegQ j).1]; dsimp only [k_top]; omega)
        have hk_0 : Q ⟨0, hℓ⟩ k_top = fun _ => c_top := by
          ext u; dsimp only [Q, polyToZPoly, k_top]
          rw [topFirst_zero, show d - 1 + 1 = d by omega, Polynomial.coeff_natDegree]
        have hk_diff : (Q ⟨0, hℓ⟩ - Q j) k_top = fun _ => c_top := by
          simp only [Pi.sub_apply, hk_0, hk_j0, sub_zero]
        have hk_ne : (Q ⟨0, hℓ⟩ - Q j) k_top ≠ 0 := by
          rw [hk_diff]; intro h0; exact hc_ne (congrFun h0 Fin.elim0)
        have hgt : ∀ i : Fin d, k_top.val < i.val → (Q ⟨0, hℓ⟩ - Q j) i = 0 := fun i hi => by
          dsimp only [k_top] at hi; omega
        have ⟨hd_diff, hl_diff⟩ := degZ_eq_of_coeff hk_ne hgt
        have hd_d : degZ (Q ⟨0, hℓ⟩ - Q j) = d := by dsimp only [k_top] at hd_diff; omega
        rw [hd_d, hl_diff, hk_diff]
        exact hPure_const }

/-! ## Section 2: `boxPowR` Fejér Cons, Odd Interval Lower Bound, and `y`-CS Phase Elimination -/

lemma boxPowR_cons_fejer_gen {s : ℕ} (μ₀ : DirWeight) (ν : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPowR (Fin.cons (α := fun _ => DirWeight) μ₀ ν) f =
      ∑ a ∈ μ₀.fejer.supp, μ₀.fejer.w a * boxPowR ν (delta1 a f) := by
  unfold boxPowR
  rw [boxPow_cons_fejer_gen, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma fejer_unifIcc_odd_ge (L : ℕ) {h : ℤ} (hh : h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) :
    ((2 * L + 1 : ℕ) : ℝ)⁻¹ ≤
      2 * (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)).fejer.w h := by
  set I := Finset.Icc (1 : ℤ) ((2 * L + 1 : ℕ) : ℤ)
  have hIcard : I.card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  set ν := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
  have hw_eq : ν.fejer.w h =
      (((2 * L + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ a ∈ I, ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0) := by
    apply Complex.ofReal_injective
    rw [DirWeight.w_eq_sum_ite]
    unfold DirWeight.fejer
    rw [DirWeight.sum_sub]
    have hw_pt : ∀ t ∈ I, (ν.w t : ℂ) = (((2 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹ := fun t ht => by
      dsimp only [ν]
      unfold DirWeight.unifIcc DirWeight.unif
      have ht' : t ∈ Finset.Icc (1 : ℤ) ((2 * L + 1 : ℕ) : ℤ) := ht
      simp only [eq_true ht', ↓reduceIte]
      rw [show (Finset.Icc (1 : ℤ) ((2 * L + 1 : ℕ) : ℤ)).card = 2 * L + 1 from hIcard]
      simp [one_div]
    change ∑ a ∈ I, ∑ b ∈ I, (ν.w a : ℂ) * (ν.w b : ℂ) * (if a - b = h then (1 : ℂ) else 0) = _
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hw_pt a ha, hw_pt b hb, ← mul_inv, ← sq]
    split_ifs <;> simp
  have hcnt : ((L + 1 : ℕ) : ℝ) ≤ ∑ a ∈ I, ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0) := by
    have hh' := Finset.mem_Icc.mp hh
    by_cases h0 : 0 ≤ h
    · have hsub : Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ) ⊆ I := fun b hb => by
        rw [Finset.mem_Icc] at hb ⊢; omega
      have h1 : ∀ b ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ),
          (1 : ℝ) ≤ ∑ a ∈ I, (if a - b = h then (1 : ℝ) else 0) := fun b hb => by
        have hb' := Finset.mem_Icc.mp hb
        have ha_mem : b + h ∈ I := Finset.mem_Icc.mpr (by omega)
        have hsingle := Finset.single_le_sum (f := fun a : ℤ => if a - b = h then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) ha_mem
        simpa [add_sub_cancel_left] using hsingle
      rw [Finset.sum_comm]
      calc ((L + 1 : ℕ) : ℝ)
          = ∑ _b ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ), (1 : ℝ) := by
            rw [Finset.sum_const, Int.card_Icc]; simp
        _ ≤ ∑ b ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ), ∑ a ∈ I, (if a - b = h then (1 : ℝ) else 0) :=
            Finset.sum_le_sum h1
        _ ≤ ∑ b ∈ I, ∑ a ∈ I, (if a - b = h then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · have hsub : Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ) ⊆ I := fun a ha => by
        rw [Finset.mem_Icc] at ha ⊢; omega
      have h1 : ∀ a ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ),
          (1 : ℝ) ≤ ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0) := fun a ha => by
        have ha' := Finset.mem_Icc.mp ha
        have hb_mem : a - h ∈ I := Finset.mem_Icc.mpr (by omega)
        have hsingle := Finset.single_le_sum (f := fun b : ℤ => if a - b = h then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hb_mem
        simpa [sub_sub_cancel] using hsingle
      calc ((L + 1 : ℕ) : ℝ)
          = ∑ _a ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ), (1 : ℝ) := by
            rw [Finset.sum_const, Int.card_Icc]; simp
        _ ≤ ∑ a ∈ Finset.Icc (1 : ℤ) ((L + 1 : ℕ) : ℤ), ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0) :=
            Finset.sum_le_sum h1
        _ ≤ ∑ a ∈ I, ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  rw [hw_eq]
  have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
  have h2L : ((2 * L + 1 : ℕ) : ℝ) ≤ 2 * ((L + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc ((2 * L + 1 : ℕ) : ℝ)⁻¹
      = (((2 * L + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((2 * L + 1 : ℕ) : ℝ) := by field_simp
    _ ≤ (((2 * L + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (2 * ((L + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2L (by positivity)
    _ ≤ 2 * ((((2 * L + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ a ∈ I, ∑ b ∈ I, (if a - b = h then (1 : ℝ) else 0)) := by
        have hmul := mul_le_mul_of_nonneg_left hcnt (by positivity : (0 : ℝ) ≤ 2 * (((2 * L + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        linarith

lemma y_cs_phase_elim {ℓ Y L : ℕ} (hℓ : 1 ≤ ℓ) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (P : Fin (ℓ + 1) → Polynomial ℤ) (hP0 : P 0 = 0)
    (hPeval0 : ∀ i, (P i).eval 0 = 0)
    (hdeg_inc : ∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree)
    (R : Polynomial ℝ) (f : Fin (ℓ + 1) → ℤ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf0_supp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L : ℤ) → f 0 n = 0)
    (hcorr : ρ * ((L : ℝ) * (Y : ℝ)) ≤
      ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
        eC (R.eval (y : ℝ)) *
          ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖) :
    let d := (P (Fin.last ℓ)).natDegree
    let Q : Fin ℓ → ZPoly d 0 := fun j => polyToZPoly d (P (topFirst ℓ hℓ j))
    ρ ^ 2 * (L : ℝ) ^ 2 ≤
      ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := by
  intro d Q
  set IY := Finset.Icc (1 : ℤ) (Y : ℤ)
  set IL := Finset.Icc (1 : ℤ) (L : ℤ)
  have hIY_card : IY.card = Y := by rw [Int.card_Icc]; omega
  -- Step 1: triangle inequality kills `eC (R.eval y)`!
  have htri : ρ * ((L : ℝ) * (Y : ℝ)) ≤
      ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ := by
    refine hcorr.trans ((norm_sum_le _ _).trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_mul, norm_eC, one_mul]
  -- Step 2: Cauchy–Schwarz in `y ∈ IY`
  have hcs : (ρ * ((L : ℝ) * (Y : ℝ))) ^ 2 ≤
      (Y : ℝ) * ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 := by
    calc (ρ * ((L : ℝ) * (Y : ℝ))) ^ 2
        ≤ (∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) htri 2
      _ ≤ (IY.card : ℝ) * ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [hIY_card]
  -- Step 3: expand `‖∑ x ∈ IL, ...‖²` and reindex `h = x' - x ∈ [-L, L]`!
  have hdeg_le : ∀ j : Fin ℓ, (P (topFirst ℓ hℓ j)).natDegree ≤ d := fun j => by
    by_cases h0 : j = ⟨0, hℓ⟩
    · rw [h0, topFirst_zero]
    · exact le_of_lt (hdeg_inc _ _ (topFirst_lt_last ℓ hℓ h0))
  have hexp_y : ∀ y ∈ IY,
      ((‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ∑ x ∈ IL, delta1 h (f 0) x *
          ∏ j : Fin ℓ, delta1 h (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0) := by
    intro y _
    have hnorm_sq : ((‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 : ℝ) : ℂ) =
        (∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)) *
        star (∑ x' ∈ IL, ∏ i : Fin (ℓ + 1), f i (x' + (P i).eval y)) := by
      change _ = _ * starRingEnd ℂ _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm_sq, star_sum, Finset.sum_mul_sum]
    have hterm_prod : ∀ x x' : ℤ,
        (∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)) * star (∏ i : Fin (ℓ + 1), f i (x' + (P i).eval y)) =
        delta1 (x' - x) (f 0) x *
          ∏ j : Fin ℓ, delta1 (x' - x) (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0) := by
      intro x x'
      rw [star_prod, ← Finset.prod_mul_distrib, prod_univ_topFirst hℓ]
      congr 1
      · simp only [hP0, Polynomial.eval_zero, add_zero, delta1, add_sub_cancel]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [evalZ_polyToZPoly (hPeval0 _) (hdeg_le j) y]
        unfold delta1
        have hadd : x + (P (topFirst ℓ hℓ j)).eval y + (x' - x) = x' + (P (topFirst ℓ hℓ j)).eval y := by ring
        rw [hadd]
    simp_rw [hterm_prod]
    -- Reindex `∑ x ∈ IL, ∑ x' ∈ IL, g (x' - x) x` to `∑ h ∈ [-L, L], ∑ x ∈ IL, g h x`!
    refine (Finset.sum_congr rfl fun x hx => ?_).trans Finset.sum_comm
    have hx' := Finset.mem_Icc.mp hx
    let Sx : Finset ℤ := IL.image (fun x' => x' - x)
    have hsub_Sx : Sx ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨x', hx'm, rfl⟩
      have hx'r := Finset.mem_Icc.mp hx'm
      exact Finset.mem_Icc.mpr (by omega)
    have hbij : ∑ x' ∈ IL, delta1 (x' - x) (f 0) x *
          ∏ j : Fin ℓ, delta1 (x' - x) (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0) =
        ∑ h ∈ Sx, delta1 h (f 0) x *
          ∏ j : Fin ℓ, delta1 h (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0) := by
      dsimp only [Sx]
      exact (Finset.sum_image (f := fun h : ℤ => delta1 h (f 0) x *
        ∏ j : Fin ℓ, delta1 h (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0))
        (g := fun x' : ℤ => x' - x) (fun a _ b _ h => by dsimp only at h; omega)).symm
    rw [hbij]
    refine Finset.sum_subset hsub_Sx fun h _ hh => ?_
    have hnot : x + h ∉ IL := fun hmem =>
      hh (Finset.mem_image.mpr ⟨x + h, hmem, by ring⟩)
    unfold delta1
    rw [hf0_supp _ hnot, star_zero, mul_zero, zero_mul]
  -- Step 4: sum over `y ∈ IY`, swap `∑ h` outside, identify `Y * polyAvg`, take `.re ≤ ‖·‖`!
  have hsum_eq :
      ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 =
      (∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (Y : ℂ) * polyAvg Y Q Fin.elim0 (delta1 h (f 0))
          (fun j => delta1 h (f (topFirst ℓ hℓ j)))).re := by
    have hC :
        ((∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          (Y : ℂ) * polyAvg Y Q Fin.elim0 (delta1 h (f 0))
            (fun j => delta1 h (f (topFirst ℓ hℓ j))) := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl hexp_y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      unfold polyAvg
      have htsum :
          ∑' x : ℤ, delta1 h (f 0) x * ((Y : ℂ)⁻¹ *
            ∑ y ∈ IY, ∏ j : Fin ℓ, delta1 h (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0)) =
          ∑ x ∈ IL, delta1 h (f 0) x * ((Y : ℂ)⁻¹ *
            ∑ y ∈ IY, ∏ j : Fin ℓ, delta1 h (f (topFirst ℓ hℓ j)) (x + evalZ (Q j) y Fin.elim0)) := by
        refine tsum_eq_sum fun x hx => ?_
        unfold delta1
        rw [hf0_supp x hx, zero_mul, zero_mul]
      rw [htsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hYne : (Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, mul_comm (Y : ℂ) (delta1 h (f 0) x), mul_assoc, ← mul_assoc (Y : ℂ),
        mul_inv_cancel₀ hYne, one_mul, Finset.mul_sum]
    have hre := congrArg Complex.re hC
    simpa only [Complex.ofReal_re] using hre
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le :
      ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 ≤
      (Y : ℝ) * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := by
    rw [hsum_eq]
    calc (∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (Y : ℂ) * polyAvg Y Q Fin.elim0 (delta1 h (f 0))
              (fun j => delta1 h (f (topFirst ℓ hℓ j)))).re
        ≤ ‖∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            (Y : ℂ) * polyAvg Y Q Fin.elim0 (delta1 h (f 0))
              (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := Complex.re_le_norm _
      _ ≤ ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖(Y : ℂ) * polyAvg Y Q Fin.elim0 (delta1 h (f 0))
              (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := norm_sum_le _ _
      _ = (Y : ℝ) * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [norm_mul, Complex.norm_natCast]
  have hcomb : ρ ^ 2 * (L : ℝ) ^ 2 * (Y : ℝ) ^ 2 ≤
      (Y : ℝ) ^ 2 * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ := by
    calc ρ ^ 2 * (L : ℝ) ^ 2 * (Y : ℝ) ^ 2 = (ρ * ((L : ℝ) * (Y : ℝ))) ^ 2 := by ring
      _ ≤ (Y : ℝ) * ∑ y ∈ IY, ‖∑ x ∈ IL, ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ ^ 2 := hcs
      _ ≤ (Y : ℝ) * ((Y : ℝ) * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖) :=
          mul_le_mul_of_nonneg_left hsum_le (le_of_lt hYpos)
      _ = _ := by ring
  nlinarith [sq_pos_of_pos hYpos]

/-! ## Section 3: Modular Helpers & Main Theorem `peluse_cor38_phase_box` (`Cor38PhaseBoxHyp`) -/

private def consToAppendEquiv (m : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun i := if h : i.val < m then (⟨i.val, h⟩ : Fin m).succ else 0
  invFun i := i.cases (Fin.last m) Fin.castSucc
  left_inv i := by
    by_cases h : i.val < m
    · simp only [eq_true h, ↓reduceDIte, Fin.cases_succ]; ext; rfl
    · simp only [eq_false h, ↓reduceDIte, Fin.cases_zero]; ext; dsimp only [Fin.last]; omega
  right_inv i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [j.isLt]

private lemma cor38_supp_triple {C_P L : ℕ} (hL : 1 ≤ L) {g : ℤ → ℂ}
    (hbd : ∀ n, ‖g n‖ ≤ 1)
    (hsupp : ∀ n, n ∉ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) → g n = 0) :
    SuppTriple ((2 * C_P + 2) * L) 3 g := by
  have hN_pos : 1 ≤ (2 * C_P + 2) * L := Nat.mul_pos (by omega) hL
  refine suppTriple_of_Icc hN_pos (-((C_P * L : ℕ) : ℤ)) hbd ?_
  intro x hx
  refine hsupp x fun hmem => hx ?_
  rw [Finset.mem_Icc] at hmem ⊢
  have h3 : (((C_P + 1) * L : ℕ) : ℤ) ≤ -((C_P * L : ℕ) : ℤ) + (((2 * C_P + 2) * L : ℕ) : ℤ) - 1 := by
    push_cast; nlinarith
  exact ⟨hmem.1, hmem.2.trans h3⟩

private lemma cor38_supp_bounded_d1 {C_P L : ℕ} (hL : 1 ≤ L) {g : ℤ → ℂ}
    (hbd : ∀ n, ‖g n‖ ≤ 1)
    (hsupp : ∀ n, n ∉ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) → g n = 0)
    (h : ℤ) :
    SuppBounded ((2 * C_P + 2) * L) (delta1 h g) := by
  let B_env : Finset ℤ := Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ)
  have hcard : B_env.card ≤ (2 * C_P + 2) * L := by
    rw [Int.card_Icc]
    have h1 : (((C_P + 1) * L : ℕ) : ℤ) + 1 - -((C_P * L : ℕ) : ℤ) =
        (((2 * C_P + 1) * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.toNat_natCast]
    nlinarith
  exact ⟨fun x => by
    unfold delta1; rw [norm_mul, norm_star]
    exact (mul_le_mul (hbd x) (hbd _) (norm_nonneg _) zero_le_one).trans (by norm_num),
    B_env, hcard, fun x hx => by unfold delta1; rw [hsupp x hx, zero_mul]⟩

private lemma cor38_absorb_fejer {s' N L : ℕ} (hs' : 1 ≤ s') (hN : 1 ≤ N)
    {B : Finset ℤ} {F : ℤ → ℂ} (hF : SupportedOn B F) (μv : Fin s' → DirWeight) :
    ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (N : ℝ)⁻¹ * boxPowR μv (delta1 h F) ≤
    2 * ((N : ℝ)⁻¹ * boxPowR
      (Fin.append μv (fun _ : Fin 1 => DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) F) := by
  let ILs := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let ν_L : DirWeight := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
  have hsupp_d1 : ∀ h : ℤ, SupportedOn B (delta1 h F) := fun h x hx => by
    unfold delta1; rw [hF x hx, zero_mul]
  have hsub_fejer : ILs ⊆ ν_L.fejer.supp := fun h hh => by
    by_contra hnot
    have h0 := ν_L.fejer.zero_of_not_mem h hnot
    have hge := fejer_unifIcc_odd_ge L hh
    rw [h0, mul_zero] at hge
    have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hterm_le : ∀ h ∈ ILs,
      ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ((N : ℝ)⁻¹ * boxPowR μv (delta1 h F)) ≤
      2 * (N : ℝ)⁻¹ * (ν_L.fejer.w h * boxPowR μv (delta1 h F)) := fun h hh => by
    have hbox_nn : 0 ≤ boxPowR μv (delta1 h F) := boxPowR_nonneg hs' μv (hsupp_d1 h)
    have hfe := fejer_unifIcc_odd_ge L hh
    have hmul := mul_le_mul_of_nonneg_right hfe (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹) hbox_nn)
    linarith
  have hsum_le :
      ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs, (N : ℝ)⁻¹ * boxPowR μv (delta1 h F) ≤
      2 * ((N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) ν_L μv) F) := by
    rw [Finset.mul_sum, boxPowR_cons_fejer_gen]
    calc ∑ h ∈ ILs, ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ((N : ℝ)⁻¹ * boxPowR μv (delta1 h F))
        ≤ ∑ h ∈ ILs, 2 * (N : ℝ)⁻¹ * (ν_L.fejer.w h * boxPowR μv (delta1 h F)) :=
          Finset.sum_le_sum hterm_le
      _ = 2 * ((N : ℝ)⁻¹ * ∑ h ∈ ILs, ν_L.fejer.w h * boxPowR μv (delta1 h F)) := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ((N : ℝ)⁻¹ * ∑ h ∈ ν_L.fejer.supp, ν_L.fejer.w h * boxPowR μv (delta1 h F)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_fejer fun h _ _ =>
            mul_nonneg (ν_L.fejer.nonneg h) (boxPowR_nonneg hs' μv (hsupp_d1 h))
  have hcomp : Fin.append μv (fun _ : Fin 1 => ν_L) =
      (Fin.cons (α := fun _ => DirWeight) ν_L μv) ∘ consToAppendEquiv s' := by
    ext i; dsimp only [Function.comp_apply, consToAppendEquiv, Equiv.coe_fn_mk]
    cases i using Fin.addCases with
    | left j =>
      have hlt : (Fin.castAdd 1 j).val < s' := j.isLt
      simp only [eq_true hlt, ↓reduceDIte, Fin.append_left]
      have hs : (⟨(Fin.castAdd 1 j).val, hlt⟩ : Fin s') = j := by ext; rfl
      rw [hs, Fin.cons_succ]
    | right j => fin_cases j; simp [Fin.append_right, Fin.val_natAdd]
  refine hsum_le.trans (le_of_eq ?_)
  exact congrArg (fun x => 2 * ((N : ℝ)⁻¹ * x)) (by rw [hcomp, boxPowR_perm (consToAppendEquiv s')])

private lemma cor38_box_convert {s_out q_out H_s L : ℕ} (hsq : 2 ≤ s_out + q_out)
    (hHL : 2 * H_s + 1 ≤ L) {C_lead : ℤ} (hC : C_lead ≠ 0)
    {B : Finset ℤ} {F : ℤ → ℂ} (hF : SupportedOn B F) :
    let H : ℕ := 2 * H_s + 1
    let q₀ : ℕ := C_lead.natAbs
    boxPowR
      (Fin.append
        (fun _ : Fin s_out => (DirWeight.unifSymm H_s).scale C_lead)
        (fun _ : Fin q_out => DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) F ≤
    (4 * (q₀ : ℝ)) ^ (2 * q_out) *
      boxPowR
        (fun _ : Fin (s_out + q_out) =>
          (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) F := by
  intro H q₀
  have hH_pos : 1 ≤ H := by omega
  have hq₀_pos : 1 ≤ q₀ := Int.natAbs_pos.mpr hC
  let ν_L : DirWeight := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
  have hpref_eq :
      boxPowR
        (Fin.append
          (fun _ : Fin s_out => (DirWeight.unifSymm H_s).scale C_lead)
          (fun _ : Fin q_out => ν_L)) F =
      boxPowR
        (Fin.append
          (fun _ : Fin s_out => (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ))
          (fun _ : Fin q_out => ν_L)) F := by
    refine boxPowR_congr_fejer_w _ _ (fun i z => ?_) _
    cases i using Fin.addCases with
    | left _ =>
      simp only [Fin.append_left]
      have hHcast : (H : ℤ) = ((2 * H_s + 1 : ℕ) : ℤ) := rfl
      have h1 : ((DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)).fejer.w z =
          ((DirWeight.unifSymm H_s).scale (q₀ : ℤ)).fejer.w z := by
        simpa only [hHcast] using DirWeight.fejer_scale_unifIcc_odd_w H_s (q₀ : ℤ) z
      rw [h1]
      by_cases hC0 : 0 ≤ C_lead
      · have : (q₀ : ℤ) = C_lead := Int.natAbs_of_nonneg hC0
        rw [this]
      · have : (q₀ : ℤ) = -C_lead := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [this, DirWeight.fejer_scale_unifSymm_neg_w]
    | right _ => simp only [Fin.append_right]
  rw [hpref_eq]
  have hrep := boxPowR_replace_unifIcc_by_scale hsq hH_pos hHL hq₀_pos
    (fun _ : Fin s_out => (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) hF
  refine hrep.trans (le_of_eq ?_)
  exact congrArg (fun μ => (4 * (q₀ : ℝ)) ^ (2 * q_out) * boxPowR μ F) (by
    ext i; cases i using Fin.addCases with
    | left _ => simp [Fin.append_left]
    | right _ => simp [Fin.append_right])

private lemma cor38_pet_step {d r s' N L H_step L_step Y p_pet : ℕ}
    (hs' : 1 ≤ s') (hN : 1 ≤ N) (hL : 1 ≤ L) (hY : 1 ≤ Y)
    (hH_le_L : H_step ≤ L_step) (hLstep_pos : 1 ≤ L_step)
    (A_pet B_pet K₀ ρ : ℝ) (hApet : 1 ≤ A_pet) (hBpet : 1 ≤ B_pet) (hK₀ : 1 ≤ K₀)
    (hρ_pos : 0 < ρ)
    (c_dir : Fin s' → MPoly d r) {B : Finset ℤ} {F : ℤ → ℂ} (hF : SupportedOn B F)
    (val : ℤ → ℝ) (hval_nn : ∀ h, 0 ≤ val h)
    (havg_ycs : ρ ^ 2 / K₀ ≤ ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), val h)
    (hpet_pt : ∀ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (val h) ^ p_pet ≤
        A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
          ∑ h_vec ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H_step : ℤ)) (H_step : ℤ)),
            (N : ℝ)⁻¹ * boxPowR
              (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
              (delta1 h F)) +
        B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ)))
    (hLstep_le : (L_step : ℝ) ≤ (Y : ℝ) * ρ ^ (2 * p_pet) / (16 * B_pet * K₀ ^ p_pet)) :
    ρ ^ (2 * p_pet) / (4 * A_pet * K₀ ^ p_pet) ≤
      (((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
        ∑ h_vec ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H_step : ℤ)) (H_step : ℤ)),
          (N : ℝ)⁻¹ * boxPowR
            (Fin.append
              (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
              (fun _ : Fin 1 => DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) F := by
  let ILs := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let P_h := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H_step : ℤ)) (H_step : ℤ))
  let ν_L : DirWeight := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
  have hILs_card : ILs.card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hW_sum : ∑ _h ∈ ILs, ((2 * L + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, hILs_card, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have hj := sum_mul_pow_le_of_prob ILs (fun _ => ((2 * L + 1 : ℕ) : ℝ)⁻¹)
    (fun _ _ => by positivity) hW_sum val (fun h _ => hval_nn h) p_pet
  have h1 : (ρ ^ 2 / K₀) ^ p_pet ≤ ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs, (val h) ^ p_pet := by
    calc (ρ ^ 2 / K₀) ^ p_pet
        ≤ (((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs, val h) ^ p_pet :=
          pow_le_pow_left₀ (by positivity) havg_ycs p_pet
      _ ≤ _ := by simpa only [← Finset.mul_sum] using hj
  have hpet_avg :
      (ρ ^ 2 / K₀) ^ p_pet ≤
      (2 * A_pet) * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
        ∑ h_vec ∈ P_h, (N : ℝ)⁻¹ * boxPowR
          (Fin.append
            (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
            (fun _ : Fin 1 => ν_L)) F) +
      B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ)) := by
    refine h1.trans ?_
    calc ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs, (val h) ^ p_pet
        ≤ ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs,
            (A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
              ∑ h_vec ∈ P_h, (N : ℝ)⁻¹ * boxPowR
                (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
                (delta1 h F)) +
            B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpet_pt) (by positivity)
      _ = A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
            ∑ h_vec ∈ P_h, ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs,
              (N : ℝ)⁻¹ * boxPowR
                (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
                (delta1 h F)) +
          B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ)) := by
          rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, hILs_card, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          refine congrArg (· + _) ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          conv_rhs => rw [← Finset.mul_sum]
          ring
      _ ≤ _ := by
          refine add_le_add ?_ le_rfl
          calc A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ * ∑ h_vec ∈ P_h, _)
              ≤ A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
                  ∑ h_vec ∈ P_h, 2 * ((N : ℝ)⁻¹ * boxPowR
                    (Fin.append
                      (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
                      (fun _ : Fin 1 => ν_L)) F)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun h_vec _ => cor38_absorb_fejer hs' hN hF _) (by positivity)) (by linarith)
            _ = _ := by rw [← Finset.mul_sum]; ring
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr_pet : B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ)) ≤
      (1 / 2 : ℝ) * (ρ ^ 2 / K₀) ^ p_pet := by
    have hnum : (H_step : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) ≤ 4 * (L_step : ℝ) := by
      have h1 : (1 : ℝ) ≤ (L_step : ℝ) := by exact_mod_cast hLstep_pos
      have hHL : (H_step : ℝ) ≤ (L_step : ℝ) := by exact_mod_cast hH_le_L
      push_cast; linarith
    calc B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ))
        = B_pet * (((H_step : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ)) / (Y : ℝ)) := by ring
      _ ≤ B_pet * (4 * (L_step : ℝ) / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (le_of_lt hY_pos)) (by linarith)
      _ ≤ B_pet * (4 * ((Y : ℝ) * ρ ^ (2 * p_pet) / (16 * B_pet * K₀ ^ p_pet)) / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLstep_le (by norm_num)) (le_of_lt hY_pos)) (by linarith)
      _ = (1 / 4 : ℝ) * (ρ ^ 2 / K₀) ^ p_pet := by
          rw [div_pow, ← pow_mul]; field_simp; ring
      _ ≤ (1 / 2 : ℝ) * (ρ ^ 2 / K₀) ^ p_pet := by
          have hnn : 0 ≤ (ρ ^ 2 / K₀) ^ p_pet := by positivity
          linarith
  dsimp only [P_h, ν_L] at hpet_avg
  have hdiv : (1 / 2 : ℝ) * (ρ ^ 2 / K₀) ^ p_pet / (2 * A_pet) = ρ ^ (2 * p_pet) / (4 * A_pet * K₀ ^ p_pet) := by
    rw [div_pow, ← pow_mul]; field_simp; ring
  rw [← hdiv, div_le_iff₀ (by positivity), mul_comm]
  linarith

private lemma cor38_finish_box {N L H_s s_out q_out exp_c C_A C_M C_H E_pet E_tot : ℕ}
    (hN : 1 ≤ N) (hL_le_N : L ≤ N) (hHstep_pos : 1 ≤ H_s)
    (hsq : 2 ≤ s_out + q_out) (hHL : 2 * H_s + 1 ≤ L)
    (hEtot : E_tot = E_pet * exp_c)
    {C_lead : ℤ} (hC : C_lead ≠ 0)
    {D₁ C_main C_err C_Mcut C_Lstep ρ : ℝ}
    (hD₁ : 1 ≤ D₁) (hCmain : 1 ≤ C_main) (hCerr : 1 ≤ C_err) (hCMcut : 4 ≤ C_Mcut)
    (hCLstep : 16 ≤ C_Lstep) (hρ_pos : 0 < ρ)
    (M_cut H_step Y : ℕ) (hMcut_pos : 1 ≤ M_cut) (hH_pos : 1 ≤ H_step) (hY_pos : 1 ≤ Y)
    (hMcut_ge : C_Mcut / ρ ^ E_tot ≤ (M_cut : ℝ))
    (hMcut_le : (M_cut : ℝ) ≤ 2 * C_Mcut / ρ ^ E_tot)
    (hCMcut_def : C_Mcut = 4 * (3 : ℝ) ^ C_A * C_err * D₁ ^ exp_c)
    (hHstep_low : (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) ≤ (H_step : ℝ))
    (hY_low2 : (4 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_err * (2 * C_Mcut) ^ C_H * (48 * C_Lstep)) /
        ρ ^ (E_tot * (C_H + 1) + E_pet) ≤ (Y : ℝ))
    {B_s : Finset ℤ} {F : ℤ → ℂ} (hF : SupportedOn B_s F)
    (hcc_lhs : (ρ ^ E_pet / D₁) ^ exp_c ≤
      (3 : ℝ) ^ C_A *
        (C_main * (M_cut : ℝ) ^ C_M *
          ((N : ℝ)⁻¹ * boxPowR
            (Fin.append
              (fun _ : Fin s_out => (DirWeight.unifSymm H_s).scale C_lead)
              (fun _ : Fin q_out => DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) F) +
        C_err * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H * (H_step : ℝ)⁻¹))) :
    let q₀ : ℕ := C_lead.natAbs
    let H : ℕ := 2 * H_s + 1
    (2 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_main * (2 * C_Mcut) ^ C_M * (4 * (q₀ : ℝ)) ^ (2 * q_out))⁻¹ *
        ρ ^ (E_tot * (C_M + 1)) * (L : ℝ) ≤
      boxPowR
        (fun _ : Fin (s_out + q_out) => (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) F := by
  intro q₀ H
  have _ := hHstep_pos
  have hq₀_pos : 1 ≤ q₀ := Int.natAbs_pos.mpr hC
  have hY_rpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr_M : (3 : ℝ) ^ C_A * C_err * (M_cut : ℝ)⁻¹ ≤ (1 / 4 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) := by
    have hinv : (M_cut : ℝ)⁻¹ ≤ ρ ^ E_tot / C_Mcut := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact hMcut_ge
    calc (3 : ℝ) ^ C_A * C_err * (M_cut : ℝ)⁻¹
        ≤ (3 : ℝ) ^ C_A * C_err * (ρ ^ E_tot / C_Mcut) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (1 / 4 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) := by rw [hCMcut_def]; field_simp
  have herr_H : (3 : ℝ) ^ C_A * C_err * ((M_cut : ℝ) ^ C_H * (H_step : ℝ)⁻¹) ≤
      (1 / 4 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) := by
    have hHinv : (H_step : ℝ)⁻¹ ≤ (48 * C_Lstep) / ((Y : ℝ) * ρ ^ E_pet) := by
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact hHstep_low
    have hMC_pow : (M_cut : ℝ) ^ C_H ≤ (2 * C_Mcut) ^ C_H / ρ ^ (E_tot * C_H) := by
      calc (M_cut : ℝ) ^ C_H ≤ (2 * C_Mcut / ρ ^ E_tot) ^ C_H := pow_le_pow_left₀ (by positivity) hMcut_le C_H
        _ = (2 * C_Mcut) ^ C_H / ρ ^ (E_tot * C_H) := by rw [div_pow, ← pow_mul]
    have hY_mul := (div_le_iff₀ (pow_pos hρ_pos (E_tot * (C_H + 1) + E_pet))).mp hY_low2
    calc (3 : ℝ) ^ C_A * C_err * ((M_cut : ℝ) ^ C_H * (H_step : ℝ)⁻¹)
        ≤ (3 : ℝ) ^ C_A * C_err * (((2 * C_Mcut) ^ C_H / ρ ^ (E_tot * C_H)) *
            ((48 * C_Lstep) / ((Y : ℝ) * ρ ^ E_pet))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hMC_pow hHinv (by positivity) (by positivity)) (by positivity)
      _ ≤ (1 / 4 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) := by
          have hpow_E : ρ ^ (E_tot * (C_H + 1) + E_pet) = ρ ^ (E_tot * C_H) * ρ ^ E_pet * ρ ^ E_tot := by
            rw [← pow_add, ← pow_add]; congr 1; ring
          rw [hpow_E] at hY_mul
          rw [div_mul_div_comm, ← mul_div_assoc,
            show (1 / 4 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) = ρ ^ E_tot / (4 * D₁ ^ exp_c) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hY_mul]
  have hmain_ge :
      (1 / 2 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) ≤
      (3 : ℝ) ^ C_A * C_main * (M_cut : ℝ) ^ C_M *
        ((N : ℝ)⁻¹ * boxPowR
          (Fin.append
            (fun _ : Fin s_out => (DirWeight.unifSymm H_s).scale C_lead)
            (fun _ : Fin q_out => DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) F) := by
    have hlhs_r : (ρ ^ E_pet / D₁) ^ exp_c = ρ ^ E_tot / D₁ ^ exp_c := by
      rw [hEtot, div_pow, ← pow_mul]
    rw [hlhs_r] at hcc_lhs
    linarith
  have hbox_conv := cor38_box_convert hsq hHL hC hF
  have hM_pow_M : (M_cut : ℝ) ^ C_M ≤ (2 * C_Mcut) ^ C_M / ρ ^ (E_tot * C_M) := by
    calc (M_cut : ℝ) ^ C_M ≤ (2 * C_Mcut / ρ ^ E_tot) ^ C_M := pow_le_pow_left₀ (by positivity) hMcut_le C_M
      _ = (2 * C_Mcut) ^ C_M / ρ ^ (E_tot * C_M) := by rw [div_pow, ← pow_mul]
  have hchain :
      (1 / 2 : ℝ) * (ρ ^ E_tot / D₁ ^ exp_c) ≤
      (3 : ℝ) ^ C_A * C_main * ((2 * C_Mcut) ^ C_M / ρ ^ (E_tot * C_M)) *
        ((4 * (q₀ : ℝ)) ^ (2 * q_out) *
          ((N : ℝ)⁻¹ * boxPowR
            (fun _ : Fin (s_out + q_out) => (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) F)) := by
    refine hmain_ge.trans ?_
    have hstep1 := mul_le_mul_of_nonneg_left hbox_conv (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    calc (3 : ℝ) ^ C_A * C_main * (M_cut : ℝ) ^ C_M * ((N : ℝ)⁻¹ * boxPowR _ F)
        ≤ (3 : ℝ) ^ C_A * C_main * ((2 * C_Mcut) ^ C_M / ρ ^ (E_tot * C_M)) *
            ((N : ℝ)⁻¹ * ((4 * (q₀ : ℝ)) ^ (2 * q_out) * boxPowR _ F)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_pow_M (by positivity)) hstep1
            (mul_nonneg (by positivity) (boxPowR_nonneg (by omega) _ hF)) (by positivity)
      _ = _ := by ring
  have hN_mul :
      (2 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_main * (2 * C_Mcut) ^ C_M * (4 * (q₀ : ℝ)) ^ (2 * q_out))⁻¹ *
          ρ ^ (E_tot * (C_M + 1)) ≤
      (N : ℝ)⁻¹ * boxPowR
        (fun _ : Fin (s_out + q_out) => (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) F := by
    have hpow_E : ρ ^ (E_tot * (C_M + 1)) = ρ ^ E_tot * ρ ^ (E_tot * C_M) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow_E]
    have hden_pos : 0 < 2 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_main * (2 * C_Mcut) ^ C_M * (4 * (q₀ : ℝ)) ^ (2 * q_out) := by
      positivity
    rw [← div_eq_inv_mul, div_le_iff₀ hden_pos]
    have hmul_rho := mul_le_mul_of_nonneg_right hchain (pow_nonneg (le_of_lt hρ_pos) (E_tot * C_M))
    have hmul_D := mul_le_mul_of_nonneg_left hmul_rho (by positivity : (0 : ℝ) ≤ 2 * D₁ ^ exp_c)
    field_simp at hmul_D ⊢
    exact hmul_D.trans (le_of_eq (by ring))
  have hN_ge_L : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_le_N
  calc (2 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_main * (2 * C_Mcut) ^ C_M * (4 * (q₀ : ℝ)) ^ (2 * q_out))⁻¹ *
        ρ ^ (E_tot * (C_M + 1)) * (L : ℝ)
      ≤ _ * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge_L (by positivity)
    _ ≤ ((N : ℝ)⁻¹ * boxPowR _ F) * (N : ℝ) := mul_le_mul_of_nonneg_right hN_mul (by positivity)
    _ = boxPowR _ F := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

private lemma cor38_thresh_bound {E_thresh Y : ℕ} (hEthresh : 1 ≤ E_thresh)
    {C_thresh ρ : ℝ} (hρ_pos : 0 < ρ)
    (hY100 : 100 ≤ Y) (hY_ceil : Nat.ceil (C_thresh ^ 2) ≤ Y)
    (hsmall : (Y : ℝ) ^ (-(1 / (2 * (E_thresh : ℝ)))) < ρ) :
    C_thresh / ρ ^ E_thresh ≤ (Y : ℝ) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_lt : ((Y : ℝ) ^ (-(1 / (2 * (E_thresh : ℝ))))) ^ (2 * E_thresh) < ρ ^ (2 * E_thresh) :=
    pow_lt_pow_left₀ hsmall (by positivity) (by omega)
  have hlhs_inv : ((Y : ℝ) ^ (-(1 / (2 * (E_thresh : ℝ))))) ^ (2 * E_thresh) = (Y : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hY_pos)]
    have hexp : -(1 / (2 * (E_thresh : ℝ))) * ((2 * E_thresh : ℕ) : ℝ) = -1 := by
      have hne : (E_thresh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    rw [hexp, Real.rpow_neg_one]
  rw [hlhs_inv] at hpow_lt
  have hCsq : C_thresh ^ 2 ≤ (Y : ℝ) :=
    (Nat.le_ceil (C_thresh ^ 2)).trans (by exact_mod_cast hY_ceil)
  have hsq_le : (C_thresh / ρ ^ E_thresh) ^ 2 ≤ (Y : ℝ) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm E_thresh 2]
    rw [div_le_iff₀ (pow_pos hρ_pos _)]
    have h1 : (Y : ℝ) * (Y : ℝ)⁻¹ ≤ (Y : ℝ) * ρ ^ (2 * E_thresh) :=
      mul_le_mul_of_nonneg_left (le_of_lt hpow_lt) (le_of_lt hY_pos)
    rw [mul_inv_cancel₀ (ne_of_gt hY_pos)] at h1
    calc C_thresh ^ 2 ≤ (Y : ℝ) := hCsq
      _ = (Y : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Y : ℝ) * ((Y : ℝ) * ρ ^ (2 * E_thresh)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hY_pos)
      _ = (Y : ℝ) ^ 2 * ρ ^ (2 * E_thresh) := by ring
  nlinarith

private lemma cor38_scale_bounds {d E_pet E_thresh Y : ℕ}
    (hd : 1 ≤ d) (hE_le : E_pet ≤ E_thresh) (hY100 : 100 ≤ Y)
    {C_Lstep C_thresh ρ : ℝ} (hCL : 16 ≤ C_Lstep) (hCt_ge : 24 * C_Lstep ≤ C_thresh)
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (hY_thresh : C_thresh / ρ ^ E_thresh ≤ (Y : ℝ)) :
    let L_step : ℕ := Nat.floor ((Y : ℝ) * ρ ^ E_pet / C_Lstep)
    let H_step : ℕ := Nat.floor ((L_step : ℝ) / 12)
    let H_s : ℕ := (6 * H_step) ^ (d - 1) * L_step
    let H : ℕ := 2 * H_s + 1
    24 ≤ L_step ∧ 2 ≤ H_step ∧ 2 * H_step ≤ L_step ∧ 2 * L_step + 1 ≤ Y ∧ H_step ≤ Y ∧
      H ≤ Y ^ d ∧ (L_step : ℝ) ≤ (Y : ℝ) * ρ ^ E_pet / C_Lstep ∧
      (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) ≤ (H_step : ℝ) ∧
      (1 / (48 * C_Lstep)) ^ d * ρ ^ (E_pet * d) * ((Y ^ d : ℕ) : ℝ) ≤ (H : ℝ) := by
  intro L_step H_step H_s H
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρE_le : ρ ^ E_thresh ≤ ρ ^ E_pet :=
    pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 hE_le
  have h24_le : 24 ≤ (Y : ℝ) * ρ ^ E_pet / C_Lstep := by
    have h1 : 24 * C_Lstep / ρ ^ E_pet ≤ (Y : ℝ) := by
      calc 24 * C_Lstep / ρ ^ E_pet
          ≤ C_thresh / ρ ^ E_pet := div_le_div_of_nonneg_right hCt_ge (pow_nonneg (le_of_lt hρ_pos) _)
        _ ≤ C_thresh / ρ ^ E_thresh := div_le_div_of_nonneg_left (by linarith) (pow_pos hρ_pos _) hρE_le
        _ ≤ (Y : ℝ) := hY_thresh
    rw [le_div_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ (pow_pos hρ_pos E_pet)).mp h1
    linarith
  have hLstep_ge24 : 24 ≤ L_step := Nat.le_floor h24_le
  have hLstep_le : (L_step : ℝ) ≤ (Y : ℝ) * ρ ^ E_pet / C_Lstep := Nat.floor_le (by positivity)
  have hLstep_ge : (Y : ℝ) * ρ ^ E_pet / (2 * C_Lstep) ≤ (L_step : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Y : ℝ) * ρ ^ E_pet / C_Lstep)
    have hhalf : (Y : ℝ) * ρ ^ E_pet / (2 * C_Lstep) = ((Y : ℝ) * ρ ^ E_pet / C_Lstep) / 2 := by ring
    dsimp only [L_step]
    have h1 : (2 : ℝ) ≤ (Y : ℝ) * ρ ^ E_pet / C_Lstep := by linarith
    linarith
  have hHstep_ge2 : 2 ≤ H_step := Nat.le_floor (by
    have : (24 : ℝ) ≤ (L_step : ℝ) := by exact_mod_cast hLstep_ge24
    linarith)
  have hHstep_le_div12 : (H_step : ℝ) ≤ (L_step : ℝ) / 12 := Nat.floor_le (by positivity)
  have hHstep_ge_div24 : (L_step : ℝ) / 24 ≤ (H_step : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((L_step : ℝ) / 12)
    have h24 : (24 : ℝ) ≤ (L_step : ℝ) := by exact_mod_cast hLstep_ge24
    dsimp only [H_step]; linarith
  have h2H_le_Lstep : 2 * H_step ≤ L_step := by
    have : (2 * H_step : ℝ) ≤ (L_step : ℝ) := by linarith
    exact_mod_cast this
  have h6H_le_halfL : 6 * H_step ≤ L_step / 2 := by
    have h1 : 12 * H_step ≤ L_step := by
      have : (12 * H_step : ℝ) ≤ (L_step : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hLstep_le_div8 : L_step ≤ Y / 8 := by
    have h1 : (L_step : ℝ) ≤ (Y : ℝ) / 16 := by
      calc (L_step : ℝ) ≤ (Y : ℝ) * ρ ^ E_pet / C_Lstep := hLstep_le
        _ ≤ (Y : ℝ) * 1 / 16 := by
          have hρ1 : ρ ^ E_pet ≤ 1 := pow_le_one₀ (le_of_lt hρ_pos) hρ_le1
          calc (Y : ℝ) * ρ ^ E_pet / C_Lstep
              ≤ (Y : ℝ) * 1 / C_Lstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ1 (le_of_lt hY_pos)) (by positivity)
            _ ≤ (Y : ℝ) * 1 / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hCL
        _ = (Y : ℝ) / 16 := by ring
    have h2 : 8 * L_step ≤ Y := by
      have : (8 * L_step : ℝ) ≤ (Y : ℝ) := by linarith
      exact_mod_cast this
    omega
  have h2L1_le_Y : 2 * L_step + 1 ≤ Y := by omega
  have hHstep_le_Y : H_step ≤ Y := by omega
  have hH_le_L : H ≤ Y ^ d := by
    have h6H_leY : 6 * H_step ≤ Y := by omega
    have hpow_le : (6 * H_step) ^ (d - 1) ≤ Y ^ (d - 1) := Nat.pow_le_pow_left h6H_leY (d - 1)
    have hHs_le : 2 * H_s ≤ Y ^ (d - 1) * (2 * L_step) := by
      dsimp only [H_s]
      calc 2 * ((6 * H_step) ^ (d - 1) * L_step) = (6 * H_step) ^ (d - 1) * (2 * L_step) := by ring
        _ ≤ Y ^ (d - 1) * (2 * L_step) := Nat.mul_le_mul_right _ hpow_le
    have h1le : 1 ≤ Y ^ (d - 1) := Nat.pow_pos (by omega)
    have hYd : Y ^ (d - 1) * Y = Y ^ d := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    calc H = 2 * H_s + 1 := rfl
      _ ≤ Y ^ (d - 1) * (2 * L_step) + Y ^ (d - 1) * 1 := by omega
      _ = Y ^ (d - 1) * (2 * L_step + 1) := by ring
      _ ≤ Y ^ (d - 1) * Y := Nat.mul_le_mul_left _ h2L1_le_Y
      _ = Y ^ d := hYd
  have hHstep_low : (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) ≤ (H_step : ℝ) := by
    calc (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) = ((Y : ℝ) * ρ ^ E_pet / (2 * C_Lstep)) / 24 := by ring
      _ ≤ (L_step : ℝ) / 24 := div_le_div_of_nonneg_right hLstep_ge (by norm_num)
      _ ≤ (H_step : ℝ) := hHstep_ge_div24
  have hLstep_low : (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) ≤ (L_step : ℝ) := by
    calc (Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep) ≤ (Y : ℝ) * ρ ^ E_pet / (2 * C_Lstep) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ (L_step : ℝ) := hLstep_ge
  have hH_low : (1 / (48 * C_Lstep)) ^ d * ρ ^ (E_pet * d) * ((Y ^ d : ℕ) : ℝ) ≤ (H : ℝ) := by
    have hHs_ge : (H_step : ℝ) ^ (d - 1) * (L_step : ℝ) ≤ (H : ℝ) := by
      have hnat : H_step ^ (d - 1) * L_step ≤ H := by
        have h1 : H_step ^ (d - 1) ≤ (6 * H_step) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
        have h2 : H_step ^ (d - 1) * L_step ≤ H_s := Nat.mul_le_mul_right _ h1
        dsimp only [H]; omega
      exact_mod_cast hnat
    have hsplit : d = (d - 1) + 1 := by omega
    calc (1 / (48 * C_Lstep)) ^ d * ρ ^ (E_pet * d) * ((Y ^ d : ℕ) : ℝ)
        = ((Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep)) ^ d := by
            rw [Nat.cast_pow, div_pow, one_pow, div_pow, mul_pow, pow_mul]; ring
      _ = ((Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep)) ^ (d - 1) * ((Y : ℝ) * ρ ^ E_pet / (48 * C_Lstep)) := by
            conv_lhs => rw [hsplit, pow_succ]
      _ ≤ (H_step : ℝ) ^ (d - 1) * (L_step : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hHstep_low _) hLstep_low (by positivity) (by positivity)
      _ ≤ (H : ℝ) := hHs_ge
  exact ⟨hLstep_ge24, hHstep_ge2, h2H_le_Lstep, h2L1_le_Y, hHstep_le_Y, hH_le_L,
    hLstep_le, hHstep_low, hH_low⟩

/-- **Peluse Corollary 3.8 (`peluse_cor38_phase_box`)**:
    Matches `PeluseSlotPeelA.Cor38PhaseBoxHyp` verbatim (including dependent `∃ (H : ℕ) (hH : 1 ≤ H)`). -/
theorem peluse_cor38_phase_box :
    ∀ (ℓ : ℕ) (P : Fin (ℓ + 1) → Polynomial ℤ) (D_max : ℕ),
      1 ≤ ℓ → P 0 = 0 → (∀ i, (P i).eval 0 = 0) →
      (∀ i j : Fin (ℓ + 1), i < j → (P i).natDegree < (P j).natDegree) →
      (P (Fin.last ℓ)).natDegree ≤ D_max →
      let C_P : ℕ := 1 + ∑ i : Fin (ℓ + 1), ∑ t ∈ Finset.range ((P i).natDegree + 1), ((P i).coeff t).natAbs
      ∃ (s q₀ : ℕ) (c B c₀ : ℝ) (Y₀ : ℕ),
        2 ≤ s ∧ 1 ≤ q₀ ∧ 0 < c ∧ 1 ≤ B ∧ 0 < c₀ ∧ 1 ≤ Y₀ ∧
        ∀ (Y : ℕ), Y₀ ≤ Y →
          let L : ℕ := Y ^ (P (Fin.last ℓ)).natDegree
          ∀ (R : Polynomial ℝ), R.natDegree ≤ D_max →
          ∀ (f : Fin (ℓ + 1) → ℤ → ℂ) (ρ : ℝ),
            0 < ρ → ρ ≤ 1 →
            (∀ i n, ‖f i n‖ ≤ 1) →
            (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (L : ℤ) → f 0 n = 0) →
            (∀ i n, n ∉ Finset.Icc (-((C_P * L : ℕ) : ℤ)) (((C_P + 1) * L : ℕ) : ℤ) → f i n = 0) →
            ρ * ((L : ℝ) * (Y : ℝ)) ≤
              ‖∑ y ∈ Finset.Icc (1 : ℤ) (Y : ℤ),
                eC (R.eval (y : ℝ)) *
                  ∑ x ∈ Finset.Icc (1 : ℤ) (L : ℤ), ∏ i : Fin (ℓ + 1), f i (x + (P i).eval y)‖ →
            ρ ≤ (Y : ℝ) ^ (-c₀) ∨
              ∃ (H : ℕ) (hH : 1 ≤ H), c * ρ ^ B * (L : ℝ) ≤ (H : ℝ) ∧ H ≤ L ∧
                c * ρ ^ B * (L : ℝ) ≤
                  boxPowR
                    (fun _ : Fin s => (DirWeight.unifIcc 1 (H : ℤ) (by exact_mod_cast hH)).scale (q₀ : ℤ))
                    (f (Fin.last ℓ)) := by
  intro ℓ P D_max hℓ hP0 hPeval0 hdeg_inc _hDmax C_P
  let d : ℕ := (P (Fin.last ℓ)).natDegree
  let c_top : ℤ := (P (Fin.last ℓ)).leadingCoeff
  let Q : Fin ℓ → ZPoly d 0 := fun j => polyToZPoly d (P (topFirst ℓ hℓ j))
  have hDesc : DescendsFrom d c_top Q := distinct_deg_descends hℓ P hP0 hdeg_inc
  have hd_pos : 1 ≤ d := by
    have hlt : (0 : Fin (ℓ + 1)) < Fin.last ℓ := Fin.pos_iff_ne_zero.mpr (by
      intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega)
    have h := hdeg_inc 0 (Fin.last ℓ) hlt
    rw [hP0, Polynomial.natDegree_zero] at h
    exact h
  -- Step 1: Certified PET box-norm theorem
  obtain ⟨r, s', hs', c_dir, A_pet, B_pet, _hs2, hApet, hBpet, hc_pure, hpet⟩ :=
    peluse_pet_box Q hDesc
  -- Step 2: Multilinear concatenation with 1 passive `ν_pass = unifIcc 1 (2 * L + 1)`
  let C_lead : ℤ := (d.factorial : ℤ) * c_top
  have hClead_ne : C_lead ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero d) hDesc.hc
  let q₀ : ℕ := C_lead.natAbs
  have hq₀_pos : 1 ≤ q₀ := Int.natAbs_pos.mpr hClead_ne
  obtain ⟨s_out, q_out, exp_c, C_A, C_M, C_H, C_main, C_err,
      hs_out, hsq_out, hexp_c, hCmain, hCerr, hconcat⟩ :=
    multilinear_box_concat hd_pos r s' 1 hs' (by omega) C_lead c_dir (fun _ => d - 1)
      (fun _ => le_rfl) hc_pure
  -- Explicit parameters depending ONLY on `(ℓ, P)`!
  let s : ℕ := s_out + q_out
  let p_pet : ℕ := 2 ^ (r + s')
  have hp_pet_pos : 1 ≤ p_pet := Nat.pow_pos (by norm_num)
  let E_pet : ℕ := 2 * p_pet
  let E_tot : ℕ := E_pet * exp_c
  let K₀ : ℝ := 3 * (2 * (C_P : ℝ) + 2)
  have hK₀_ge1 : 1 ≤ K₀ := by
    dsimp only [K₀]
    have hCP0 : (0 : ℝ) ≤ (C_P : ℝ) := Nat.cast_nonneg _
    linarith
  let D₁ : ℝ := 4 * A_pet * K₀ ^ p_pet
  have hD₁_ge1 : 1 ≤ D₁ :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK₀_ge1)
  let C_Mcut : ℝ := 4 * (3 : ℝ) ^ C_A * C_err * D₁ ^ exp_c
  have hCMcut_ge4 : 4 ≤ C_Mcut := by
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ C_A := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ D₁ ^ exp_c := one_le_pow₀ hD₁_ge1
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ C_A * C_err * D₁ ^ exp_c :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hCerr) h2
    dsimp only [C_Mcut]; linarith
  let C_Lstep : ℝ := 16 * B_pet * K₀ ^ p_pet
  have hCLstep_ge16 : 16 ≤ C_Lstep := by
    have h1 : (1 : ℝ) ≤ B_pet * K₀ ^ p_pet := one_le_mul_of_one_le_of_one_le hBpet (one_le_pow₀ hK₀_ge1)
    dsimp only [C_Lstep]; linarith
  let C_thresh : ℝ := max (24 * C_Lstep)
    (4 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_err * (2 * C_Mcut) ^ C_H * (48 * C_Lstep))
  have hCthresh_ge1 : 1 ≤ C_thresh :=
    le_trans (by linarith) (le_max_left _ _)
  let E_thresh : ℕ := E_tot * (C_H + 1) + E_pet
  have hEthresh_pos : 1 ≤ E_thresh := by
    have : 1 ≤ E_pet := by dsimp only [E_pet]; omega
    dsimp only [E_thresh]; omega
  let c₀ : ℝ := 1 / (2 * (E_thresh : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let Y₀ : ℕ := max 100 (Nat.ceil (C_thresh ^ 2) + 1)
  have hY₀_pos : 1 ≤ Y₀ := le_trans (by norm_num) (le_max_left _ _)
  let B_nat : ℕ := max (E_pet * d) (E_tot * (C_M + 1))
  have hBnat_pos : 1 ≤ B_nat := by
    have : 1 ≤ E_pet * d := Nat.mul_pos (by dsimp only [E_pet]; omega) hd_pos
    exact le_trans this (le_max_left _ _)
  let B : ℝ := (B_nat : ℝ)
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; exact_mod_cast hBnat_pos
  let c_H : ℝ := (1 / (48 * C_Lstep)) ^ d
  let c_box : ℝ := (2 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_main * (2 * C_Mcut) ^ C_M * (4 * (q₀ : ℝ)) ^ (2 * q_out))⁻¹
  have hc_H_pos : 0 < c_H := by dsimp only [c_H]; positivity
  have hc_box_pos : 0 < c_box := by dsimp only [c_box]; positivity
  let c : ℝ := min c_H c_box
  have hc_pos : 0 < c := lt_min hc_H_pos hc_box_pos
  refine ⟨s, q₀, c, B, c₀, Y₀, hsq_out, hq₀_pos, hc_pos, hB_ge1, hc₀_pos, hY₀_pos, ?_⟩
  intro Y hY L R _hR f ρ hρ_pos hρ_le1 hf_bd hf0_supp hfi_supp hcorr
  by_cases hsmall : ρ ≤ (Y : ℝ) ^ (-c₀)
  · exact Or.inl hsmall
  · right
    push Not at hsmall
    have hY_ge100 : 100 ≤ Y := le_trans (le_max_left _ _) hY
    have hY_ceil : Nat.ceil (C_thresh ^ 2) ≤ Y := by
      have := le_trans (le_max_right 100 (Nat.ceil (C_thresh ^ 2) + 1)) hY; omega
    have hL_pos : 1 ≤ L := Nat.pow_pos (by omega)
    have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hY_thresh : C_thresh / ρ ^ E_thresh ≤ (Y : ℝ) :=
      cor38_thresh_bound hEthresh_pos hρ_pos hY_ge100 hY_ceil hsmall
    let L_step : ℕ := Nat.floor ((Y : ℝ) * ρ ^ E_pet / C_Lstep)
    let H_step : ℕ := Nat.floor ((L_step : ℝ) / 12)
    let M_cut : ℕ := Nat.ceil (C_Mcut / ρ ^ E_tot)
    let H_s : ℕ := (6 * H_step) ^ (d - 1) * L_step
    let H : ℕ := 2 * H_s + 1
    have hH_pos : 1 ≤ H := by dsimp only [H]; omega
    obtain ⟨hLstep_ge24, hHstep_ge2, h2H_le_Lstep, h2L1_le_Y, hHstep_le_Y, hH_le_L,
        hLstep_le, hHstep_low, hH_low⟩ :=
      cor38_scale_bounds (E_pet := E_pet) hd_pos (by dsimp only [E_thresh]; omega) hY_ge100
        hCLstep_ge16 (le_max_left _ _) hρ_pos hρ_le1 hY_thresh
    change 24 ≤ L_step at hLstep_ge24
    change 2 ≤ H_step at hHstep_ge2
    change 2 * H_step ≤ L_step at h2H_le_Lstep
    change 2 * L_step + 1 ≤ Y at h2L1_le_Y
    change H_step ≤ Y at hHstep_le_Y
    change H ≤ L at hH_le_L
    have hH_ge_bound : c * ρ ^ B * (L : ℝ) ≤ (H : ℝ) := by
      have hρB_le : ρ ^ B ≤ ρ ^ (E_pet * d) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (le_max_left _ _)
      calc c * ρ ^ B * (L : ℝ)
          ≤ c_H * ρ ^ (E_pet * d) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (min_le_left _ _) hρB_le (Real.rpow_nonneg (le_of_lt hρ_pos) B) (le_of_lt hc_H_pos))
              (le_of_lt hL_rpos)
        _ ≤ (H : ℝ) := hH_low
    -- Now prove the `boxPowR` lower bound via our modular helpers!
    let N : ℕ := (2 * C_P + 2) * L
    have hN_pos : 1 ≤ N := Nat.mul_pos (by omega) hL_pos
    have hL_le_N : L ≤ N := by dsimp only [N]; nlinarith
    have hSuppT_top : SuppTriple N 3 (f (Fin.last ℓ)) :=
      cor38_supp_triple hL_pos (hf_bd (Fin.last ℓ)) (hfi_supp (Fin.last ℓ))
    have hSuppB_d1 : ∀ (i : Fin (ℓ + 1)) (h : ℤ), SuppBounded N (delta1 h (f i)) := fun i h =>
      cor38_supp_bounded_d1 hL_pos (hf_bd i) (hfi_supp i) h
    have hycs := y_cs_phase_elim hℓ (by omega) hL_pos P hP0 hPeval0 hdeg_inc R f ρ (le_of_lt hρ_pos) hf0_supp hcorr
    let ILs := Finset.Icc (-(L : ℤ)) (L : ℤ)
    let val : ℤ → ℝ := fun h =>
      (N : ℝ)⁻¹ * ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖
    have havg_ycs : ρ ^ 2 / K₀ ≤ ((2 * L + 1 : ℕ) : ℝ)⁻¹ * ∑ h ∈ ILs, val h := by
      have h2L1_le : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) := by
        have : 2 * L + 1 ≤ 3 * L := by omega
        exact_mod_cast this
      have hN_eq : (N : ℝ) = (2 * (C_P : ℝ) + 2) * (L : ℝ) := by dsimp only [N]; push_cast; ring
      dsimp only [val]
      rw [← Finset.mul_sum, ← mul_assoc]
      calc ρ ^ 2 / K₀
          = (3 * (L : ℝ) * ((2 * (C_P : ℝ) + 2) * (L : ℝ)))⁻¹ * (ρ ^ 2 * (L : ℝ) ^ 2) := by
            dsimp only [K₀]; field_simp
        _ ≤ (((2 * L + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ * (ρ ^ 2 * (L : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
            rw [hN_eq]; exact mul_le_mul_of_nonneg_right h2L1_le (by positivity)
        _ ≤ (((2 * L + 1 : ℕ) : ℝ) * (N : ℝ))⁻¹ * ∑ h ∈ ILs,
              ‖polyAvg Y Q Fin.elim0 (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))‖ :=
            mul_le_mul_of_nonneg_left hycs (by positivity)
        _ = _ := by rw [mul_inv]
    let P_h := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H_step : ℤ)) (H_step : ℤ))
    have hpet_pt : ∀ h ∈ ILs,
        (val h) ^ p_pet ≤
        A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ *
          ∑ h_vec ∈ P_h, (N : ℝ)⁻¹ * boxPowR
            (fun k : Fin s' => (DirWeight.unifSymm L_step).scale (evalMPoly (c_dir k) h_vec))
            (delta1 h (f (Fin.last ℓ)))) +
        B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ)) := by
      intro h _
      have hp := hpet N Y H_step (2 * L_step + 1) hN_pos (by omega) (by omega) hHstep_le_Y (by omega) h2L1_le_Y
        (delta1 h (f 0)) (fun j => delta1 h (f (topFirst ℓ hℓ j)))
        (hSuppB_d1 0 h) (fun j => hSuppB_d1 (topFirst ℓ hℓ j) h)
      refine hp.trans (le_of_eq ?_)
      refine congrArg (fun x => A_pet * ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ * x) +
        B_pet * ((H_step : ℝ) / (Y : ℝ) + ((2 * L_step + 1 : ℕ) : ℝ) / (Y : ℝ))) ?_
      refine Finset.sum_congr rfl fun h_vec _ => congrArg ((N : ℝ)⁻¹ * ·) ?_
      have h0_eq : delta1 h (f (topFirst ℓ hℓ ⟨0, hDesc.hs⟩)) = delta1 h (f (Fin.last ℓ)) := by
        rw [topFirst_zero]
      rw [h0_eq]
      exact boxPowR_unifIcc_odd_eq_unifSymm L_step (fun k => evalMPoly (c_dir k) h_vec) _
    have havg_ge := cor38_pet_step hs' hN_pos hL_pos (by omega) (by omega) (by omega)
      A_pet B_pet K₀ ρ hApet hBpet hK₀_ge1 hρ_pos c_dir hSuppT_top.2.choose_spec.2.2
      val (fun _ => by dsimp only [val]; positivity) havg_ycs hpet_pt hLstep_le
    -- Apply `multilinear_box_concat` and finish via `cor38_finish_box`!
    have hMcut_ge1 : 1 ≤ M_cut := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have h0le := Nat.ceil_eq_zero.mp h0
      have hpos : (0 : ℝ) < C_Mcut / ρ ^ E_tot := by positivity
      linarith)
    have hMcut_ge_r : C_Mcut / ρ ^ E_tot ≤ (M_cut : ℝ) := Nat.le_ceil _
    have hMcut_le_r : (M_cut : ℝ) ≤ 2 * C_Mcut / ρ ^ E_tot := by
      have h1 : (1 : ℝ) ≤ C_Mcut / ρ ^ E_tot := by
        rw [one_le_div (pow_pos hρ_pos E_tot)]
        exact le_trans (pow_le_one₀ (le_of_lt hρ_pos) hρ_le1) (by linarith)
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ C_Mcut / ρ ^ E_tot)
      have h2 : 2 * C_Mcut / ρ ^ E_tot = 2 * (C_Mcut / ρ ^ E_tot) := by ring
      dsimp only [M_cut]; linarith
    let ν_L : DirWeight := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
    have hcc := hconcat (N := N) (H := H_step) (L₀ := L_step) (M_cut := M_cut)
      hN_pos (by omega) h2H_le_Lstep hMcut_ge1 (by norm_num : (1 : ℝ) ≤ 3) ν_L hSuppT_top
    have hcc_lhs :
        (ρ ^ E_pet / D₁) ^ exp_c ≤
        (3 : ℝ) ^ C_A *
          (C_main * (M_cut : ℝ) ^ C_M *
            ((N : ℝ)⁻¹ * boxPowR
              (Fin.append
                (fun _ : Fin s_out => (DirWeight.unifSymm H_s).scale C_lead)
                (fun _ : Fin q_out => ν_L)) (f (Fin.last ℓ))) +
          C_err * ((M_cut : ℝ)⁻¹ + (M_cut : ℝ) ^ C_H * (H_step : ℝ)⁻¹)) := by
      have hpow_le : (ρ ^ E_pet / D₁) ^ exp_c ≤ _ :=
        pow_le_pow_left₀ (by positivity) havg_ge exp_c
      refine hpow_le.trans ((le_of_eq ?_).trans hcc)
      refine congrArg (fun x => ((((2 * H_step + 1 : ℕ) : ℝ) ^ r)⁻¹ * x) ^ exp_c) ?_
      refine Finset.sum_congr rfl fun h_vec _ => congrArg (fun μ => (N : ℝ)⁻¹ * boxPowR μ _) ?_
      ext i; cases i using Fin.addCases with
      | left _ => simp
      | right _ => simp only [Fin.append_right]; rfl
    have hY_low2 :
        (4 * D₁ ^ exp_c * (3 : ℝ) ^ C_A * C_err * (2 * C_Mcut) ^ C_H * (48 * C_Lstep)) /
          ρ ^ (E_tot * (C_H + 1) + E_pet) ≤ (Y : ℝ) :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg (le_of_lt hρ_pos) _)).trans hY_thresh
    have hHs_pos : 1 ≤ H_s := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hbox_ge_cbox := cor38_finish_box (H_s := H_s) (E_tot := E_tot)
      hN_pos hL_le_N hHs_pos hsq_out hH_le_L rfl hClead_ne
      hD₁_ge1 hCmain hCerr hCMcut_ge4 hCLstep_ge16 hρ_pos M_cut H_step Y
      hMcut_ge1 (by omega) (by omega) hMcut_ge_r hMcut_le_r rfl hHstep_low hY_low2
      hSuppT_top.2.choose_spec.2.2 hcc_lhs
    refine ⟨H, hH_pos, hH_ge_bound, hH_le_L, ?_⟩
    have hρB_le2 : ρ ^ B ≤ ρ ^ (E_tot * (C_M + 1)) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (le_max_right _ _)
    calc c * ρ ^ B * (L : ℝ)
        ≤ c_box * ρ ^ (E_tot * (C_M + 1)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_right _ _) hρB_le2 (Real.rpow_nonneg (le_of_lt hρ_pos) B) (le_of_lt hc_box_pos))
            (le_of_lt hL_rpos)
      _ ≤ _ := hbox_ge_cbox

end Conjectures.Goldbach.Ogp07.Peluse
