import Mathlib

theorem Conjectures.Erdos.Ms19RowDefect : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ d k : ℕ, 2 ≤ d → 1 ≤ k →
    let q := d ^ k
    ∀ (u : Fin q → Fin k → Fin 2 → K) (a : Fin q → Fin k → Fin d),
    let M : Matrix (Fin q) (Fin q) K := fun r j =>
      ∏ i : Fin k, (u r i 0) ^ (a j i).val * (u r i 1) ^ (d-1-(a j i).val)
    M.det ≠ 0 →
    let J := fun w : NumberField.FinitePlace K =>
      ((d : ℝ)-1) * (∑ r, ∑ i, Real.log (max (w (u r i 0)) (w (u r i 1)))) -
        Real.log (w M.det)
    (∀ w, 0 ≤ J w) ∧ (Function.support J).Finite ∧
    (∑ᶠ w, J w) ≤ ((d : ℝ)-1) * (∑ r, ∑ i, Height.logHeight (u r i)) +
      (Module.finrank ℚ K : ℝ) * Real.log (q.factorial : ℝ)) := by
  classical
  intro K _ _ d k hd _ q u a M hdet J
  have hpair (r : Fin q) (i : Fin k) : u r i ≠ 0 := by
    intro h
    apply hdet
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro j
    change (∏ l : Fin k, (u r l 0) ^ (a j l).val *
      (u r l 1) ^ (d-1-(a j l).val)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases he : (a j i).val = 0
    · have hn : d - 1 - (a j i).val ≠ 0 := by omega
      simp only [h, Pi.zero_apply, zero_pow hn, mul_zero]
    · simp only [h, Pi.zero_apply, zero_pow he, zero_mul]
  let B (v : AbsoluteValue K ℝ) (r : Fin q) (i : Fin k) :=
    max (v (u r i 0)) (v (u r i 1))
  have hsup (v : AbsoluteValue K ℝ) (r : Fin q) (i : Fin k) :
      (⨆ b, v (u r i b)) = B v r i := by
    apply le_antisymm
    · apply ciSup_le
      rw [Fin.forall_fin_two]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    · unfold B
      exact max_le (Finite.le_ciSup_of_le (0 : Fin 2) le_rfl)
        (Finite.le_ciSup_of_le (1 : Fin 2) le_rfl)
  have hb (v : AbsoluteValue K ℝ) (r : Fin q) (i : Fin k) (b : Fin 2) :
      v (u r i b) ≤ B v r i := by
    rw [← hsup]
    exact Finite.le_ciSup_of_le b le_rfl
  have hp (v : AbsoluteValue K ℝ) (r : Fin q) (i : Fin k) : 0 < B v r i := by
    obtain ⟨b, h⟩ : ∃ b, u r i b ≠ 0 := Function.ne_iff.mp (hpair r i)
    exact (v.pos_iff.mpr h).trans_le (hb v r i b)
  let R (v : AbsoluteValue K ℝ) (r : Fin q) := ∏ i, B v r i ^ (d - 1)
  let P (v : AbsoluteValue K ℝ) := ∏ r, R v r
  have hr (v : AbsoluteValue K ℝ) (r : Fin q) : 0 < R v r :=
    Finset.prod_pos fun i _ => pow_pos (hp v r i) _
  have hpos (v : AbsoluteValue K ℝ) : 0 < P v :=
    Finset.prod_pos fun r _ => hr v r
  have hentry (v : AbsoluteValue K ℝ) (r j : Fin q) : v (M r j) ≤ R v r := by
    change v (∏ i : Fin k, (u r i 0) ^ (a j i).val *
      (u r i 1) ^ (d-1-(a j i).val)) ≤ ∏ i, B v r i ^ (d - 1)
    rw [v.map_prod]
    refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) ?_
    intro i _
    rw [v.map_mul, v.map_pow, v.map_pow]
    have he : (a j i).val + (d - 1 - (a j i).val) = d - 1 := by
      have := (a j i).isLt
      omega
    calc
      _ ≤ B v r i ^ (a j i).val * B v r i ^ (d - 1 - (a j i).val) :=
        mul_le_mul (pow_le_pow_left₀ (v.nonneg _) (hb v r i 0) _)
          (pow_le_pow_left₀ (v.nonneg _) (hb v r i 1) _)
          (pow_nonneg (v.nonneg _) _) (pow_nonneg (hp v r i).le _)
      _ = _ := by rw [← pow_add, he]
  have hterm (v : AbsoluteValue K ℝ) (σ : Equiv.Perm (Fin q)) :
      v (Equiv.Perm.sign σ • ∏ j, M (σ j) j) ≤ P v := by
    rw [v.map_units_int_smul, v.map_prod]
    calc
      _ ≤ ∏ j, R v (σ j) :=
        Finset.prod_le_prod₀ (fun j _ => v.nonneg _) (fun j _ => hentry v (σ j) j)
      _ = P v := Equiv.prod_comp σ (R v)
  have harch (v : NumberField.InfinitePlace K) :
      v M.det ≤ (q.factorial : ℝ) * P v.val := by
    change v.val M.det ≤ _
    rw [Matrix.det_apply]
    refine (v.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin q), P v.val :=
        Finset.sum_le_sum fun σ _ => hterm v.val σ
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  have hfin (w : NumberField.FinitePlace K) : w M.det ≤ P w.val := by
    have hu : IsNonarchimedean w.val := w.add_le
    change w.val M.det ≤ _
    rw [Matrix.det_apply]
    refine (hu.apply_sum_le_sup (g := fun σ : Equiv.Perm (Fin q) =>
      Equiv.Perm.sign σ • ∏ j, M (σ j) j) Finset.univ_nonempty).trans ?_
    exact Finset.sup'_le _ _ fun σ _ => hterm w.val σ
  let L (v : AbsoluteValue K ℝ) := ∑ r, ∑ i, Real.log (B v r i)
  have hlog (v : AbsoluteValue K ℝ) : Real.log (P v) = ((d : ℝ) - 1) * L v := by
    unfold P
    rw [Real.log_prod (s := Finset.univ) (fun r _ => (hr v r).ne')]
    unfold L
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold R
    rw [Real.log_prod (s := Finset.univ) (fun i _ => (pow_pos (hp v r i) (d - 1)).ne'),
      Finset.mul_sum]
    simp only [Real.log_pow, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hj (w : NumberField.FinitePlace K) :
      J w = ((d : ℝ) - 1) * L w.val - Real.log (w M.det) := rfl
  refine ⟨fun w => ?_, ?_⟩
  · rw [hj, sub_nonneg, ← hlog]
    exact Real.log_le_log (NumberField.FinitePlace.pos_iff.mpr hdet) (hfin w)
  have hfd : {w : NumberField.FinitePlace K | w M.det ≠ 1}.Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hdet
  have hfu : (⋃ r, ⋃ i, ⋃ b : {b : Fin 2 // u r i b ≠ 0},
      {w : NumberField.FinitePlace K | w (u r i b.val) ≠ 1}).Finite :=
    Set.finite_iUnion fun r => Set.finite_iUnion fun i =>
      Set.finite_iUnion fun b => NumberField.FinitePlace.hasFiniteMulSupport b.property
  let T := (hfd.union hfu).toFinset
  have hout (w : NumberField.FinitePlace K) (hw : w ∉ T) :
      w M.det = 1 ∧ ∀ r i, B w.val r i = 1 := by
    have ht := mt ((hfd.union hfu).mem_toFinset (a := w)).mpr hw
    constructor
    · by_contra h
      exact ht (Or.inl h)
    intro r i
    have hu (b : Fin 2) (h : u r i b ≠ 0) : w (u r i b) = 1 := by
      by_contra h'
      exact ht (Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
        ⟨i, Set.mem_iUnion.mpr ⟨⟨b, h⟩, h'⟩⟩⟩))
    apply le_antisymm
    · rw [← hsup]
      apply ciSup_le
      intro b
      change w (u r i b) ≤ 1
      by_cases h : u r i b = 0
      · simp [h]
      · exact (hu b h).le
    · obtain ⟨b, h⟩ : ∃ b, u r i b ≠ 0 := Function.ne_iff.mp (hpair r i)
      exact (hu b h).symm.le.trans (hb w.val r i b)
  have hjs : Function.support J ⊆ (T : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra h
    obtain ⟨h₁, h₂⟩ := hout w h
    change J w ≠ 0 at hw
    apply hw
    rw [hj, h₁]
    simp [L, h₂]
  refine ⟨T.finite_toSet.subset hjs, ?_⟩
  have hds : Function.mulSupport (fun w : NumberField.FinitePlace K => w M.det) ⊆
      (T : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra h
    exact hw (hout w h).1
  have hbs (r : Fin q) (i : Fin k) :
      Function.mulSupport (fun w : NumberField.FinitePlace K => B w.val r i) ⊆
        (T : Set (NumberField.FinitePlace K)) := by
    intro w hw
    by_contra h
    exact hw ((hout w h).2 r i)
  have hlogs (a : NumberField.InfinitePlace K → ℝ)
      (b : NumberField.FinitePlace K → ℝ) (ha : ∀ v, 0 < a v) (hb' : ∀ w, 0 < b w) :
      Real.log ((∏ v : NumberField.InfinitePlace K, a v ^ v.mult) * ∏ w ∈ T, b w) =
        (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (a v)) +
          ∑ w ∈ T, Real.log (b w) := by
    have ha' (v : NumberField.InfinitePlace K) : 0 < a v ^ v.mult := pow_pos (ha v) _
    rw [Real.log_mul (Finset.prod_pos (s := Finset.univ) (fun v _ => ha' v)).ne'
      (Finset.prod_pos (s := T) (fun w _ => hb' w)).ne',
      Real.log_prod (s := Finset.univ) (fun v _ => (ha' v).ne'),
      Real.log_prod (s := T) (fun w _ => (hb' w).ne')]
    simp only [Real.log_pow]
  have hpf := NumberField.prod_abs_eq_one hdet
  rw [finprod_eq_prod_of_mulSupport_subset _ hds] at hpf
  have hzero := hlogs (fun v => v M.det) (fun w => w M.det)
    (fun v => NumberField.InfinitePlace.pos_iff.mpr hdet)
    (fun w => NumberField.FinitePlace.pos_iff.mpr hdet)
  rw [hpf, Real.log_one] at hzero
  have hheight (r : Fin q) (i : Fin k) : Height.logHeight (u r i) =
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (B v.val r i)) +
        ∑ w ∈ T, Real.log (B w.val r i) := by
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (hpair r i)]
    simp only [NumberField.InfinitePlace.coe_apply, NumberField.FinitePlace.coe_apply, hsup]
    rw [finprod_eq_prod_of_mulSupport_subset _ (hbs r i)]
    exact hlogs (fun v => B v.val r i) (fun w => B w.val r i)
      (fun v => hp v.val r i) (fun w => hp w.val r i)
  have htotal : (∑ r, ∑ i, Height.logHeight (u r i)) =
      (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * L v.val) +
        ∑ w ∈ T, L w.val := by
    simp only [hheight, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm_cycle]
      simp only [L, Finset.mul_sum]
    · unfold L
      exact Finset.sum_comm_cycle
  have hfac : 0 < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hinf (v : NumberField.InfinitePlace K) :
      (v.mult : ℝ) * Real.log (v M.det) ≤
        ((d : ℝ) - 1) * ((v.mult : ℝ) * L v.val) +
        (v.mult : ℝ) * Real.log (q.factorial : ℝ) := by
    have hdv : 0 < v M.det := NumberField.InfinitePlace.pos_iff.mpr hdet
    have ht := Real.log_le_log hdv (harch v)
    rw [Real.log_mul hfac.ne' (hpos v.val).ne', hlog] at ht
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg v.mult)).trans_eq (by ring)
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hinf v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    NumberField.InfinitePlace.sum_mult_eq] at hall
  have hsum : (∑ w ∈ T, J w) =
      ((d : ℝ) - 1) * (∑ w ∈ T, L w.val) - ∑ w ∈ T, Real.log (w M.det) := by
    simp only [hj, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [finsum_eq_sum_of_support_subset _ hjs, hsum, htotal, mul_add]
  linarith only [hall, hzero]
