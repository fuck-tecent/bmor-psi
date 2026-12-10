import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.Base

namespace Polymath246
noncomputable section
open Finset BigOperators

/-! ### Helper lemmas for discrete_adjoint_identity -/

lemma blk4_Rminus_pos {R : ℕ} (hR : 2 ≤ R) : 1 ≤ Rminus R := by
  unfold Rminus
  have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  exact Nat.le_floor (Real.one_le_rpow h1 (by norm_num))

lemma blk4_Rplus_pos {R : ℕ} (hR : 2 ≤ R) : 1 ≤ Rplus R := by
  unfold Rplus
  have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  exact Nat.le_floor (Real.one_le_rpow h1 (by norm_num))

lemma blk4_sum_tOf_eq_log_prod {R : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → ℕ) (hu : ∀ i ∈ s, 1 ≤ u i) :
    (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) =
      Real.log ((∏ i ∈ s, u i : ℕ) : ℝ) / Real.log (R : ℝ) := by
  rw [← Finset.sum_div]
  congr 1
  push_cast
  rw [Real.log_prod]
  intro i hi
  exact_mod_cast (show u i ≠ 0 by have := hu i hi; omega)

lemma blk4_prod_le_Rminus_of_sum_tOf_lt {R : ℕ} (hR : 2 ≤ R) {m : Fin 50}
    {u : Fin 50 → ℕ} (hu : ∀ i : Fin 50, 1 ≤ u i)
    (hlt : (∑ j ∈ (Finset.univ : Finset (Fin 50)).erase m, tOf R u j) < (N_bin : ℝ) * delta_bin) :
    (∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, u j) ≤ Rminus R := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hsum : (∑ j ∈ (Finset.univ : Finset (Fin 50)).erase m, tOf R u j) =
      Real.log ((∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, u j : ℕ) : ℝ) / Real.log (R : ℝ) :=
    blk4_sum_tOf_eq_log_prod _ u (fun i _ => hu i)
  rw [hsum, div_lt_iff₀ hlogR_pos] at hlt
  have h24 : (N_bin : ℝ) * delta_bin = (24 : ℝ) / 25 := by
    unfold N_bin delta_bin; norm_num
  rw [h24, ← Real.log_rpow hR_pos] at hlt
  have hprod_pos : (0 : ℝ) < ((∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, u j : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ => hu j
  have hlt_real : ((∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, u j : ℕ) : ℝ) <
      (R : ℝ) ^ ((24 : ℝ) / 25) :=
    (Real.log_lt_log_iff hprod_pos (Real.rpow_pos_of_pos hR_pos _)).mp hlt
  exact Nat.le_floor hlt_real.le

lemma blk4_prod_le_Rplus_of_sum_tOf_lt {R : ℕ} (hR : 2 ≤ R)
    {u : Fin 50 → ℕ} (hu : ∀ i : Fin 50, 1 ≤ u i)
    (hlt : (∑ i : Fin 50, tOf R u i) < ((N_bin + m0_bin : ℕ) : ℝ) * delta_bin) :
    (∏ i : Fin 50, u i) ≤ Rplus R := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hsum : (∑ i : Fin 50, tOf R u i) =
      Real.log ((∏ i : Fin 50, u i : ℕ) : ℝ) / Real.log (R : ℝ) :=
    blk4_sum_tOf_eq_log_prod Finset.univ u (fun i _ => hu i)
  rw [hsum, div_lt_iff₀ hlogR_pos] at hlt
  have h26 : ((N_bin + m0_bin : ℕ) : ℝ) * delta_bin = (26 : ℝ) / 25 := by
    unfold N_bin m0_bin delta_bin; norm_num
  rw [h26, ← Real.log_rpow hR_pos] at hlt
  have hprod_pos : (0 : ℝ) < ((∏ i : Fin 50, u i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => hu i
  have hlt_real : ((∏ i : Fin 50, u i : ℕ) : ℝ) < (R : ℝ) ^ ((26 : ℝ) / 25) :=
    (Real.log_lt_log_iff hprod_pos (Real.rpow_pos_of_pos hR_pos _)).mp hlt
  exact Nat.le_floor hlt_real.le

lemma blk4_GStep_update (R : ℕ) (m : Fin 50) (a : Fin 50 → ℕ) (rm : ℕ) :
    GStep m (tOf R (Function.update a m rm)) = GStep m (tOf R a) := by
  unfold GStep
  have heq : ∀ j ∈ (Finset.univ : Finset (Fin 50)).erase m,
      tOf R (Function.update a m rm) j = tOf R a j := by
    intro j hj
    have hne : j ≠ m := (mem_erase.mp hj).1
    simp only [tOf, Function.update_of_ne hne]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl heq
  · exact Finset.prod_congr rfl fun j hj => by rw [heq j hj]

lemma blk4_prod_totient_update (m : Fin 50) (a : Fin 50 → ℕ) (ha_m : a m = 1) (rm : ℕ) :
    (∏ i : Fin 50, ((Function.update a m rm i).totient : ℝ)) =
      (∏ i : Fin 50, ((a i).totient : ℝ)) * (rm.totient : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ((Function.update a m rm i).totient : ℝ)) (mem_univ m)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ((a i).totient : ℝ)) (mem_univ m)]
  simp only [Function.update_self, ha_m, Nat.totient_one, Nat.cast_one, one_mul]
  have hrest : (∏ i ∈ (Finset.univ : Finset (Fin 50)).erase m, ((Function.update a m rm i).totient : ℝ)) =
      ∏ i ∈ (Finset.univ : Finset (Fin 50)).erase m, ((a i).totient : ℝ) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hrest, mul_comm]

lemma blk4_update_mem_TminusM {R W : ℕ} (hR : 2 ≤ R) {m : Fin 50}
    {u : Fin 50 → ℕ} (hu : u ∈ Tplus R W) (hG : GStep m (tOf R u) ≠ 0) :
    Function.update u m 1 ∈ TminusM R W m := by
  have hu_filt := mem_filter.mp hu
  have hu_box := TZPS.mem_SqfTupleBox_iff.mp hu_filt.1
  have hu_sqf_prod := hu_filt.2.1
  have hprod_eq : (∏ i : Fin 50, Function.update u m 1 i) =
      ∏ j ∈ (Finset.univ : Finset (Fin 50)).erase m, u j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Function.update u m 1 i) (mem_univ m)]
    simp only [Function.update_self, one_mul]
    exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  have hsum_lt : (∑ j ∈ (Finset.univ : Finset (Fin 50)).erase m, tOf R u j) < (N_bin : ℝ) * delta_bin := by
    by_contra hge
    have hh0 : hStep (∑ j ∈ (Finset.univ : Finset (Fin 50)).erase m, tOf R u j) = 0 := by
      unfold hStep
      simp only [hge, and_false, ↓reduceIte]
    apply hG
    unfold GStep
    rw [hh0, zero_mul]
  have hprod_le : (∏ i : Fin 50, Function.update u m 1 i) ≤ Rminus R := by
    rw [hprod_eq]
    exact blk4_prod_le_Rminus_of_sum_tOf_lt hR (fun i => (hu_box i).1) hsum_lt
  have hprod_dvd : (∏ i : Fin 50, Function.update u m 1 i) ∣ ∏ i : Fin 50, u i := by
    rw [hprod_eq]
    exact Finset.prod_dvd_prod_of_subset _ _ u (Finset.erase_subset m Finset.univ)
  have hsqf_a : Squarefree (∏ i : Fin 50, Function.update u m 1 i) :=
    TZPS.squarefree_of_dvd hu_sqf_prod hprod_dvd
  have hpos_a : ∀ i : Fin 50, 1 ≤ Function.update u m 1 i := by
    intro i
    by_cases hi : i = m
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact (hu_box i).1
  have hprod_pos : 0 < ∏ i : Fin 50, Function.update u m 1 i :=
    Finset.prod_pos fun i _ => hpos_a i
  unfold TminusM Tminus TZPS.TupleBox
  rw [mem_filter, mem_filter, TZPS.mem_SqfTupleBox_iff]
  refine ⟨⟨fun i => ?_, hsqf_a, hprod_le⟩, by simp⟩
  have hle_prod : Function.update u m 1 i ≤ ∏ k : Fin 50, Function.update u m 1 k :=
    Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ (mem_univ i))
  by_cases hi : i = m
  · subst hi
    simp only [Function.update_self]
    exact ⟨le_rfl, blk4_Rminus_pos hR, squarefree_one, Nat.coprime_one_left W⟩
  · rw [Function.update_of_ne hi]
    exact ⟨(hu_box i).1, (by rw [Function.update_of_ne hi] at hle_prod; exact hle_prod.trans hprod_le),
      (hu_box i).2.2.1, (hu_box i).2.2.2⟩

/-- Exact discrete adjoint identity summing cross terms over m in Fin 50 to D_sqf(yWeight). -/
theorem discrete_adjoint_identity {R W : ℕ} (hR : 2 ≤ R) (hW : 1 ≤ W) :
    (∑ m : Fin 50,
      ∑ a ∈ TminusM R W m,
        Yminus R W m (yWeight R W) a * GStep m (tOf R a) /
          (∏ i : Fin 50, ((a i).totient : ℝ))) =
    TZPS.D_sqf 50 (Rplus R) W (yWeight R W) := by
  have _ := hW
  have hper_m : ∀ m : Fin 50,
      (∑ a ∈ TminusM R W m,
        Yminus R W m (yWeight R W) a * GStep m (tOf R a) /
          (∏ i : Fin 50, ((a i).totient : ℝ))) =
      ∑ u ∈ Tplus R W,
        yWeight R W u * GStep m (tOf R u) / (∏ i : Fin 50, ((u i).totient : ℝ)) := by
    intro m
    let g : (Fin 50 → ℕ) → ℝ := fun u =>
      yWeight R W u * GStep m (tOf R u) / (∏ i : Fin 50, ((u i).totient : ℝ))
    let f : (Fin 50 → ℕ) × ℕ → (Fin 50 → ℕ) := fun p => Function.update p.1 m p.2
    have hexp : (∑ a ∈ TminusM R W m,
          Yminus R W m (yWeight R W) a * GStep m (tOf R a) /
            (∏ i : Fin 50, ((a i).totient : ℝ))) =
        ∑ p ∈ (TminusM R W m) ×ˢ (TZPS.CoordSqf (Rplus R) W), g (f p) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a m = 1 := (mem_filter.mp ha).2
      unfold Yminus
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun rm _ => ?_
      dsimp only [g, f]
      rw [blk4_GStep_update R m a rm, blk4_prod_totient_update m a ham rm]
      ring
    rw [hexp]
    have hinj : Set.InjOn f ↑((TminusM R W m) ×ˢ (TZPS.CoordSqf (Rplus R) W)) := by
      intro p1 hp1 p2 hp2 heq
      have h1m : p1.1 m = 1 := (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp hp1)).1).2
      have h2m : p2.1 m = 1 := (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp hp2)).1).2
      have hr : p1.2 = p2.2 := by
        have h := congrFun heq m
        simpa only [f, Function.update_self] using h
      have ha : p1.1 = p2.1 := by
        funext i
        by_cases hi : i = m
        · subst hi; rw [h1m, h2m]
        · have h := congrFun heq i
          simpa only [f, Function.update_of_ne hi] using h
      exact Prod.ext ha hr
    rw [← Finset.sum_image hinj]
    set S1 := ((TminusM R W m) ×ˢ (TZPS.CoordSqf (Rplus R) W)).image f
    have h1 : (∑ u ∈ S1, g u) = ∑ u ∈ S1 ∩ Tplus R W, g u := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun u hu1 hnot => ?_
      have hu_not_T : u ∉ Tplus R W := fun hT => hnot (mem_inter.mpr ⟨hu1, hT⟩)
      dsimp only [g]
      unfold yWeight
      simp [hu_not_T]
    have h2 : (∑ u ∈ Tplus R W, g u) = ∑ u ∈ S1 ∩ Tplus R W, g u := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun u huT hnot => ?_
      by_cases hG : GStep m (tOf R u) = 0
      · dsimp only [g]; rw [hG, mul_zero, zero_div]
      · exfalso
        apply hnot
        refine mem_inter.mpr ⟨?_, huT⟩
        refine mem_image.mpr ⟨(Function.update u m 1, u m), ?_, ?_⟩
        · refine mem_product.mpr ⟨blk4_update_mem_TminusM hR huT hG, ?_⟩
          exact TZPS.mem_CoordSqf_iff.mpr (TZPS.mem_SqfTupleBox_iff.mp (mem_filter.mp huT).1 m)
        · dsimp only [f]
          funext i
          by_cases hi : i = m
          · subst hi; simp
          · simp [Function.update_of_ne hi]
    rw [h1, h2]
  simp_rw [hper_m]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ Tplus R W,
      (∑ m : Fin 50, yWeight R W u * GStep m (tOf R u) / (∏ i : Fin 50, ((u i).totient : ℝ))) =
      (yWeight R W u) ^ 2 / (∏ i : Fin 50, ((u i).totient : ℝ)) := by
    intro u hu
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have hnum : yWeight R W u * (∑ m : Fin 50, GStep m (tOf R u)) = (yWeight R W u) ^ 2 := by
      unfold yWeight
      simp only [hu, ↓reduceIte]
      unfold FStep
      split_ifs <;> ring
    rw [hnum]
  rw [Finset.sum_congr rfl hinner]
  unfold TZPS.D_sqf
  have hsub : Tplus R W ⊆ (TZPS.SqfTupleBox 50 (Rplus R) W).filter (fun u => Squarefree (∏ i : Fin 50, u i)) := by
    intro u hu
    have h1 := mem_filter.mp hu
    exact mem_filter.mpr ⟨h1.1, h1.2.1⟩
  refine Finset.sum_subset hsub fun u _ hu_not => ?_
  unfold yWeight
  simp [hu_not]

/-! ### Helper lemmas for irwinHallCount_formula -/

lemma blk4_irwinHallCount_zero (Q t : ℕ) :
    irwinHallCount 0 Q t = if t = 0 then 1 else 0 := by
  unfold irwinHallCount
  have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.range Q) = {Fin.elim0} := by
    ext u
    simp only [Fintype.mem_piFinset, mem_singleton]
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _ i; exact Fin.elim0 i
  rw [hpi]
  split_ifs with ht
  · subst ht; simp [Finset.univ_eq_empty]
  · have : ({Fin.elim0} : Finset (Fin 0 → ℕ)).filter (fun u => (∑ i : Fin 0, u i) = t) = ∅ := by
      ext u; simp [Finset.univ_eq_empty, Ne.symm ht]
    rw [this, Finset.card_empty]

lemma blk4_irwinHallCount_succ (k Q t : ℕ) :
    irwinHallCount (k + 1) Q t =
      ∑ r ∈ (Finset.range Q).filter (fun r => r ≤ t), irwinHallCount k Q (t - r) := by
  unfold irwinHallCount
  set A := (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range Q)).filter (fun u => (∑ i : Fin (k + 1), u i) = t)
  set B := ((Finset.range Q).filter (fun r => r ≤ t)).sigma
    (fun r => (Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter (fun v => (∑ i : Fin k, v i) = t - r))
  have hcardB : B.card = ∑ r ∈ (Finset.range Q).filter (fun r => r ≤ t),
      ((Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter (fun v => (∑ i : Fin k, v i) = t - r)).card :=
    Finset.card_sigma _ _
  rw [← hcardB]
  refine Finset.card_bij (fun u _ => (⟨u (Fin.last k), Fin.init u⟩ : Σ _ : ℕ, Fin k → ℕ)) ?_ ?_ ?_
  · intro u hu
    have hu1 := mem_filter.mp hu
    have hpi := Fintype.mem_piFinset.mp hu1.1
    have hsum : (∑ i : Fin k, Fin.init u i) + u (Fin.last k) = t := by
      simpa [Fin.sum_univ_castSucc, Fin.init] using hu1.2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hpi (Fin.last k), by dsimp only; omega⟩,
      mem_filter.mpr ⟨?_, by dsimp only; omega⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact hpi i.castSucc
  · intro u1 _ u2 _ heq
    have hlast : u1 (Fin.last k) = u2 (Fin.last k) := congrArg Sigma.fst heq
    have hinit : Fin.init u1 = Fin.init u2 := eq_of_heq (Sigma.mk.inj heq).2
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hinit j
  · intro p hp
    obtain ⟨hr, hv⟩ := mem_sigma.mp hp
    have hr1 := mem_filter.mp hr
    have hv1 := mem_filter.mp hv
    have hvpi := Fintype.mem_piFinset.mp hv1.1
    refine ⟨Fin.snoc (α := fun _ => ℕ) p.2 p.1, ?_, ?_⟩
    · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hr1.1
        · simpa [Fin.snoc_castSucc] using hvpi j
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        have hinit_snoc : (∑ i : Fin k, Fin.snoc (α := fun _ => ℕ) p.2 p.1 i.castSucc) = ∑ i : Fin k, p.2 i :=
          Finset.sum_congr rfl fun j _ => by simp only [Fin.snoc_castSucc]
        rw [hinit_snoc, hv1.2]
        omega
    · refine Sigma.ext (by simp [Fin.snoc_last]) ?_
      apply heq_of_eq
      funext j
      simp [Fin.init, Fin.snoc_castSucc]

lemma blk4_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma blk4_coeff_geom_pow (k Q t : ℕ) :
    ((∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r) ^ k).coeff t =
      (irwinHallCount k Q t : ℝ) := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, blk4_irwinHallCount_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ r ∈ Finset.range (t + 1),
        ((∑ s ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ s) ^ k).coeff (t - r) *
          (∑ s ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ s).coeff r =
        if r < Q then (irwinHallCount k Q (t - r) : ℝ) else 0 := by
      intro r _
      rw [ih (t - r), blk4_coeff_sum]
      simp only [Polynomial.coeff_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hr : r ∈ Finset.range Q
      · simp [hr, mem_range.mp hr]
      · have hnr : ¬ r < Q := by simpa [mem_range] using hr
        simp [hr, hnr]
    have hre : (∑ x ∈ Finset.range (t + 1),
          ((∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r) ^ k).coeff (t - x) *
            (∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r).coeff x) =
        ∑ r ∈ Finset.range (t + 1), if r < Q then (irwinHallCount k Q (t - r) : ℝ) else 0 :=
      Finset.sum_congr rfl hterm
    have hflip : (∑ x ∈ Finset.range (t + 1),
          ((∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r) ^ k).coeff x *
            (∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r).coeff (t - x)) =
        ∑ x ∈ Finset.range (t + 1),
          ((∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r) ^ k).coeff (t - x) *
            (∑ r ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ r).coeff x := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxle : x ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have h1 : t + 1 - 1 - x = t - x := by omega
      have h2 : t - (t - x) = x := by omega
      rw [h1, h2]
    rw [hflip, hre, ← Finset.sum_filter, blk4_irwinHallCount_succ, Nat.cast_sum]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; simp only [mem_filter, mem_range]; omega

def blk4_negBinPoly (k N : ℕ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    Polynomial.C ((Nat.choose (n + k - 1) (k - 1) : ℕ) : ℝ) * (Polynomial.X : Polynomial ℝ) ^ n

lemma blk4_coeff_negBinPoly (k N d : ℕ) (hd : d ≤ N) :
    (blk4_negBinPoly k N).coeff d = ((Nat.choose (d + k - 1) (k - 1) : ℕ) : ℝ) := by
  unfold blk4_negBinPoly
  rw [blk4_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  have hmem : d ∈ Finset.range (N + 1) := mem_range.mpr (by omega)
  simp [hmem]

lemma blk4_coeff_mul_eq_of_coeff_eq {A B1 B2 : Polynomial ℝ} {N : ℕ}
    (hB : ∀ i ≤ N, B1.coeff i = B2.coeff i) :
    ∀ d ≤ N, (A * B1).coeff d = (A * B2).coeff d := by
  intro d hd
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hile : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [hB (d - i) (by omega)]

lemma blk4_coeff_one_sub_X_mul (p : Polynomial ℝ) (d : ℕ) :
    ((1 - Polynomial.X) * p).coeff d = p.coeff d - (if d = 0 then 0 else p.coeff (d - 1)) := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  rcases d with _ | d
  · simp
  · simp [Polynomial.coeff_X_mul]

lemma blk4_one_sub_X_pow_mul_negBinPoly (k N : ℕ) (hk : 1 ≤ k) :
    ∀ d ≤ N, (((1 - Polynomial.X) ^ k) * blk4_negBinPoly k N).coeff d = if d = 0 then 1 else 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · intro d hd
      rw [pow_one, blk4_coeff_one_sub_X_mul, blk4_coeff_negBinPoly 1 N d hd]
      rcases d with _ | d
      · simp
      · have hd' : d ≤ N := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [blk4_coeff_negBinPoly 1 N d hd']
        simp
    · have hstep : ∀ i ≤ N,
          ((1 - Polynomial.X) * blk4_negBinPoly (k + 2) N).coeff i = (blk4_negBinPoly (k + 1) N).coeff i := by
        intro i hi
        rw [blk4_coeff_one_sub_X_mul, blk4_coeff_negBinPoly (k + 2) N i hi,
            blk4_coeff_negBinPoly (k + 1) N i hi]
        rcases i with _ | i
        · simp
        · have hi' : i ≤ N := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [blk4_coeff_negBinPoly (k + 2) N i hi']
          have h1 : i + 1 + (k + 2) - 1 = (i + k + 1) + 1 := by omega
          have h2 : i + (k + 2) - 1 = i + k + 1 := by omega
          have h3 : i + 1 + (k + 1) - 1 = i + k + 1 := by omega
          have h4 : k + 2 - 1 = k + 1 := by omega
          rw [h1, h2, h3, h4, Nat.choose_succ_succ (i + k + 1) k]
          push_cast; ring
      intro d hd
      have hpow : (1 - Polynomial.X : Polynomial ℝ) ^ (k + 2) * blk4_negBinPoly (k + 2) N =
          (1 - Polynomial.X) ^ (k + 1) * ((1 - Polynomial.X) * blk4_negBinPoly (k + 2) N) := by ring
      rw [hpow, blk4_coeff_mul_eq_of_coeff_eq hstep d hd]
      exact ih (by omega) d hd

/-- Polynomial generating-function closed form for discrete Irwin-Hall counts. -/
theorem irwinHallCount_formula (k Q m r : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hr : r < Q) :
    (irwinHallCount k Q (m * Q + r) : ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ) := by
  have _ := hQ
  set t := m * Q + r
  set P : Polynomial ℝ := ∑ s ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ s
  set S : Polynomial ℝ := blk4_negBinPoly k t
  have hP1 : P * (1 - Polynomial.X) = 1 - Polynomial.X ^ Q := by
    have h := geom_sum_mul (Polynomial.X : Polynomial ℝ) Q
    have hneg : P * (1 - Polynomial.X) = -(P * (Polynomial.X - 1)) := by ring
    rw [hneg, show P = ∑ s ∈ Finset.range Q, (Polynomial.X : Polynomial ℝ) ^ s from rfl, h]
    ring
  have hPk : P ^ k * ((1 - Polynomial.X) ^ k * S) = (1 - Polynomial.X ^ Q) ^ k * S := by
    calc
      P ^ k * ((1 - Polynomial.X) ^ k * S) = (P ^ k * (1 - Polynomial.X) ^ k) * S := by rw [mul_assoc]
      _ = (P * (1 - Polynomial.X)) ^ k * S := by rw [← mul_pow]
      _ = (1 - Polynomial.X ^ Q) ^ k * S := by rw [hP1]
  have hL : (P ^ k * ((1 - Polynomial.X) ^ k * S)).coeff t = (irwinHallCount k Q t : ℝ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ x ∈ Finset.range (t + 1),
        (P ^ k).coeff x * ((1 - Polynomial.X) ^ k * S).coeff (t - x) =
        if x = t then (P ^ k).coeff t else 0 := by
      intro x hx
      have hxle : x ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hx)
      rw [blk4_one_sub_X_pow_mul_negBinPoly k t hk (t - x) (by omega)]
      by_cases hxt : x = t
      · subst hxt; simp
      · have hne : t - x ≠ 0 := by omega
        simp [hxt, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [mem_range, Nat.lt_succ_self, ↓reduceIte]
    exact blk4_coeff_geom_pow k Q t
  have hbinom : (1 - Polynomial.X ^ Q : Polynomial ℝ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ)) * (Polynomial.X : Polynomial ℝ) ^ (j * Q) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm Q j]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hR : ((1 - Polynomial.X ^ Q) ^ k * S).coeff t =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ) := by
    rw [hbinom, Finset.sum_mul, blk4_coeff_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (Polynomial.C (((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ)) * (Polynomial.X : Polynomial ℝ) ^ (j * Q) * S).coeff t =
        if j ≤ m then
          ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
            ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ)
        else 0 := by
      intro j _
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      have hiff : j * Q ≤ t ↔ j ≤ m := by
        constructor
        · intro hle
          by_contra hgt
          have h1 : (m + 1) * Q ≤ j * Q := Nat.mul_le_mul_right Q (by omega)
          have h2 : t < (m + 1) * Q := by dsimp only [t]; nlinarith
          omega
        · intro hle
          have h1 : j * Q ≤ m * Q := Nat.mul_le_mul_right Q hle
          dsimp only [t]; omega
      by_cases hjm : j ≤ m
      · have hle : j * Q ≤ t := hiff.mpr hjm
        have hsub : t - j * Q = (m - j) * Q + r := by
          dsimp only [t]
          have hmul : (m - j) * Q + j * Q = m * Q := by rw [← Nat.add_mul, Nat.sub_add_cancel hjm]
          omega
        simp only [hle, hjm, ↓reduceIte]
        rw [hsub, blk4_coeff_negBinPoly k t ((m - j) * Q + r) (by rw [← hsub]; omega)]
      · have hnot : ¬ j * Q ≤ t := fun h => hjm (hiff.mp h)
        simp [hnot, hjm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    let term : ℕ → ℝ := fun j =>
      ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
        ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ)
    have h1 : (∑ j ∈ (Finset.range (k + 1)).filter (fun j => j ≤ m), term j) =
        ∑ j ∈ Finset.range (min k m + 1), term j := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp only [mem_filter, mem_range]; omega
    have h2 : (∑ j ∈ Finset.range (m + 1), term j) =
        ∑ j ∈ Finset.range (min k m + 1), term j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      have hjgt : k < j := by simp only [mem_range] at hj hnot; omega
      dsimp only [term]
      rw [Nat.choose_eq_zero_of_lt hjgt]; simp
    rw [h1, h2]
  rw [← hL, hPk, hR]

/-! ### Helper lemmas for irwinHall_moment_limit -/

lemma blk4_faulhaber_bound (q Q : ℕ) (hQ : 1 ≤ Q) :
    |(1 / ((Q : ℝ) ^ (q + 1))) * (∑ r ∈ Finset.range Q, ((r : ℝ) ^ q)) -
      1 / (((q + 1 : ℕ) : ℝ))| ≤ 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hqp1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hstep : ∀ r : ℕ,
      ((q + 1 : ℕ) : ℝ) * (r : ℝ) ^ q ≤ ((r + 1 : ℕ) : ℝ) ^ (q + 1) - (r : ℝ) ^ (q + 1) ∧
      ((r + 1 : ℕ) : ℝ) ^ (q + 1) - (r : ℝ) ^ (q + 1) ≤ ((q + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ q := by
    intro r
    have hgs := geom_sum₂_mul ((r + 1 : ℕ) : ℝ) (r : ℝ) (q + 1)
    have hdiff1 : ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, mul_one] at hgs
    rw [← hgs]
    have hr_le : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    constructor
    · have hlo : (∑ _i ∈ Finset.range (q + 1), (r : ℝ) ^ q) ≤
          ∑ i ∈ Finset.range (q + 1), ((r + 1 : ℕ) : ℝ) ^ i * (r : ℝ) ^ (q + 1 - 1 - i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : i ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hpow : (r : ℝ) ^ i * (r : ℝ) ^ (q - i) = (r : ℝ) ^ q := by
          rw [← pow_add, Nat.add_sub_cancel' hile]
        have hsub : q + 1 - 1 - i = q - i := by omega
        rw [hsub, ← hpow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_nn hr_le i) (pow_nonneg hr_nn _)
      simpa [Finset.sum_const, nsmul_eq_mul] using hlo
    · have hhi : (∑ i ∈ Finset.range (q + 1), ((r + 1 : ℕ) : ℝ) ^ i * (r : ℝ) ^ (q + 1 - 1 - i)) ≤
          ∑ _i ∈ Finset.range (q + 1), ((r + 1 : ℕ) : ℝ) ^ q := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : i ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hpow : ((r + 1 : ℕ) : ℝ) ^ i * ((r + 1 : ℕ) : ℝ) ^ (q - i) = ((r + 1 : ℕ) : ℝ) ^ q := by
          rw [← pow_add, Nat.add_sub_cancel' hile]
        have hsub : q + 1 - 1 - i = q - i := by omega
        rw [hsub, ← hpow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_le (q - i)) (by positivity)
      simpa [Finset.sum_const, nsmul_eq_mul] using hhi
  have htel : (∑ r ∈ Finset.range Q, (((r + 1 : ℕ) : ℝ) ^ (q + 1) - (r : ℝ) ^ (q + 1))) = (Q : ℝ) ^ (q + 1) := by
    have h := Finset.sum_range_sub (fun r : ℕ => (r : ℝ) ^ (q + 1)) Q
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero q), sub_zero] at h
    exact h
  have hupper : ((q + 1 : ℕ) : ℝ) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ q) ≤ (Q : ℝ) ^ (q + 1) := by
    rw [Finset.mul_sum, ← htel]
    exact Finset.sum_le_sum fun r _ => (hstep r).1
  have hlower : (Q : ℝ) ^ (q + 1) ≤ ((q + 1 : ℕ) : ℝ) * ((∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + (Q : ℝ) ^ q) := by
    have h1 : (Q : ℝ) ^ (q + 1) ≤ ((q + 1 : ℕ) : ℝ) * (∑ r ∈ Finset.range Q, ((r + 1 : ℕ) : ℝ) ^ q) := by
      rw [← htel, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => (hstep r).2
    have hshift : (∑ r ∈ Finset.range Q, ((r + 1 : ℕ) : ℝ) ^ q) ≤ (∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + (Q : ℝ) ^ q := by
      have hsucc := Finset.sum_range_succ (fun r : ℕ => (r : ℝ) ^ q) Q
      have hsucc' := Finset.sum_range_succ' (fun r : ℕ => (r : ℝ) ^ q) Q
      simp only [Nat.cast_zero] at hsucc'
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      linarith only [hsucc, hsucc', h0]
    exact h1.trans (mul_le_mul_of_nonneg_left hshift hqp1_pos.le)
  have hQpow_pos : (0 : ℝ) < (Q : ℝ) ^ (q + 1) := pow_pos hQ_pos (q + 1)
  have hup2 : (1 / ((Q : ℝ) ^ (q + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ q) ≤ 1 / (((q + 1 : ℕ) : ℝ)) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hQpow_pos hqp1_pos, one_mul, mul_comm]
    exact hupper
  have hlo2 : 1 / (((q + 1 : ℕ) : ℝ)) - 1 / (Q : ℝ) ≤
      (1 / ((Q : ℝ) ^ (q + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ q) := by
    have hdiv : (Q : ℝ) ^ (q + 1) / (((q + 1 : ℕ) : ℝ) * (Q : ℝ) ^ (q + 1)) ≤
        ((∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + (Q : ℝ) ^ q) / (Q : ℝ) ^ (q + 1) := by
      rw [div_le_div_iff₀ (mul_pos hqp1_pos hQpow_pos) hQpow_pos]
      have hre : (Q : ℝ) ^ (q + 1) * (Q : ℝ) ^ (q + 1) ≤
          (((q + 1 : ℕ) : ℝ) * ((∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + (Q : ℝ) ^ q)) * (Q : ℝ) ^ (q + 1) :=
        mul_le_mul_of_nonneg_right hlower hQpow_pos.le
      linarith only [hre]
    have hleft : (Q : ℝ) ^ (q + 1) / (((q + 1 : ℕ) : ℝ) * (Q : ℝ) ^ (q + 1)) = 1 / (((q + 1 : ℕ) : ℝ)) := by
      field_simp [hQpow_pos.ne', hqp1_pos.ne']
    have hright : ((∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + (Q : ℝ) ^ q) / (Q : ℝ) ^ (q + 1) =
        (1 / ((Q : ℝ) ^ (q + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ q) + 1 / (Q : ℝ) := by
      rw [add_div, one_div_mul_eq_div, pow_succ]
      have hQq : (Q : ℝ) ^ q ≠ 0 := pow_ne_zero q hQ_pos.ne'
      congr 1
      field_simp [hQq, hQ_pos.ne']
    rw [hleft, hright] at hdiv
    linarith only [hdiv]
  rw [abs_le]
  constructor
  · linarith only [hlo2]
  · have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
    linarith only [hup2, this]

lemma blk4_factorial_mul_choose_eq_prod (x d : ℕ) :
    ((Nat.factorial d : ℕ) : ℝ) * ((Nat.choose (x + d) d : ℕ) : ℝ) =
      ∏ i ∈ Finset.range d, ((x : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
  have h1 : Nat.factorial d * Nat.choose (x + d) d = (x + d).descFactorial d :=
    (Nat.descFactorial_eq_factorial_mul_choose (x + d) d).symm
  rw [← Nat.cast_mul, h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hilt : i < d := mem_range.mp hi
  have hsub : x + d - (d - 1 - i) = x + (i + 1) := by omega
  rw [hsub, Nat.cast_add]

lemma blk4_rising_prod_sub_pow_bound (d a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 0 ≤ x → x ≤ ((a + 1 : ℕ) : ℝ) * (Q : ℝ) →
      |(∏ i ∈ Finset.range d, (x + ((i + 1 : ℕ) : ℝ))) - x ^ d| ≤ C * ((Q : ℝ) ^ d / (Q : ℝ)) := by
  induction d with
  | zero =>
    refine ⟨0, le_rfl, fun Q _ x _ _ => ?_⟩
    simp
  | succ d ih =>
    obtain ⟨Cd, hCd, hbd⟩ := ih
    refine ⟨Cd * ((a + d + 2 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ) ^ d * ((d + 1 : ℕ) : ℝ), by positivity, ?_⟩
    intro Q hQ x hx0 hx_le
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    rw [Finset.prod_range_succ, pow_succ]
    set P := ∏ i ∈ Finset.range d, (x + ((i + 1 : ℕ) : ℝ))
    have hsplit : P * (x + ((d + 1 : ℕ) : ℝ)) - x ^ d * x =
        (P - x ^ d) * (x + ((d + 1 : ℕ) : ℝ)) + x ^ d * ((d + 1 : ℕ) : ℝ) := by ring
    rw [hsplit]
    have htri := abs_add_le ((P - x ^ d) * (x + ((d + 1 : ℕ) : ℝ))) (x ^ d * ((d + 1 : ℕ) : ℝ))
    have hx_add_nn : 0 ≤ x + ((d + 1 : ℕ) : ℝ) := by positivity
    have hx_add_le : x + ((d + 1 : ℕ) : ℝ) ≤ ((a + d + 2 : ℕ) : ℝ) * (Q : ℝ) := by
      have h1 : ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (Q : ℝ) :=
        le_mul_of_one_le_right (by positivity) hQ1
      have hcast : ((a + d + 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, add_mul]
      linarith only [hx_le, h1]
    have hT1 : |(P - x ^ d) * (x + ((d + 1 : ℕ) : ℝ))| ≤
        (Cd * ((a + d + 2 : ℕ) : ℝ)) * ((Q : ℝ) ^ (d + 1) / (Q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hx_add_nn]
      have hm := mul_le_mul (hbd Q hQ x hx0 hx_le) hx_add_le hx_add_nn (by positivity)
      have hre : Cd * ((Q : ℝ) ^ d / (Q : ℝ)) * (((a + d + 2 : ℕ) : ℝ) * (Q : ℝ)) =
          (Cd * ((a + d + 2 : ℕ) : ℝ)) * ((Q : ℝ) ^ (d + 1) / (Q : ℝ)) := by
        rw [pow_succ]; field_simp [hQ_pos.ne']
      linarith only [hm, hre]
    have hT2 : |x ^ d * ((d + 1 : ℕ) : ℝ)| ≤
        (((a + 1 : ℕ) : ℝ) ^ d * ((d + 1 : ℕ) : ℝ)) * ((Q : ℝ) ^ (d + 1) / (Q : ℝ)) := by
      rw [abs_of_nonneg (by positivity)]
      have hxd : x ^ d ≤ ((a + 1 : ℕ) : ℝ) ^ d * (Q : ℝ) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hx0 hx_le d
      have hm := mul_le_mul_of_nonneg_right hxd (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ))
      have hre : ((a + 1 : ℕ) : ℝ) ^ d * (Q : ℝ) ^ d * ((d + 1 : ℕ) : ℝ) =
          (((a + 1 : ℕ) : ℝ) ^ d * ((d + 1 : ℕ) : ℝ)) * ((Q : ℝ) ^ (d + 1) / (Q : ℝ)) := by
        rw [pow_succ]; field_simp [hQ_pos.ne']
      linarith only [hm, hre]
    linarith only [htri, hT1, hT2]

lemma blk4_single_j_moment_limit (d p a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ (d + 1 + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ)) -
        (1 / ((Nat.factorial d : ℕ) : ℝ)) *
          ∑ s ∈ Finset.range (d + 1),
            ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ))| ≤
        C / (Q : ℝ) := by
  obtain ⟨C1, hC1, hrise⟩ := blk4_rising_prod_sub_pow_bound d a
  set C2 : ℝ := ∑ s ∈ Finset.range (d + 1), ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s))
  have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => by positivity
  have hfac_pos : (0 : ℝ) < ((Nat.factorial d : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
  refine ⟨(C1 + C2) / ((Nat.factorial d : ℕ) : ℝ), by positivity, fun Q hQ => ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  -- Step 1: compare choose(a*Q+r+d, d) with (a*Q+r)^d / d!
  have hstep1 : |(1 / ((Q : ℝ) ^ (d + 1 + p))) *
        (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ)) -
      (1 / ((Nat.factorial d : ℕ) : ℝ)) *
        ((1 / ((Q : ℝ) ^ (d + 1 + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d)))| ≤
      (C1 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) := by
    have hre : (1 / ((Q : ℝ) ^ (d + 1 + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ)) -
        (1 / ((Nat.factorial d : ℕ) : ℝ)) *
          ((1 / ((Q : ℝ) ^ (d + 1 + p))) *
            (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d))) =
        (1 / (((Nat.factorial d : ℕ) : ℝ) * (Q : ℝ) ^ (d + 1 + p))) *
          ∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) *
            (((Nat.factorial d : ℕ) : ℝ) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ) -
              (((a * Q + r : ℕ) : ℝ) ^ d)) := by
      rw [← mul_assoc]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      field_simp [hfac_pos.ne', (pow_pos hQ_pos (d + 1 + p)).ne']
    rw [hre, abs_mul, abs_of_pos (by positivity)]
    have hsum_bd : |∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) *
          (((Nat.factorial d : ℕ) : ℝ) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ) -
            (((a * Q + r : ℕ) : ℝ) ^ d))| ≤
        (Q : ℝ) * ((Q : ℝ) ^ p * (C1 * ((Q : ℝ) ^ d / (Q : ℝ)))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ r ∈ Finset.range Q,
          |((r : ℝ) ^ p) *
            (((Nat.factorial d : ℕ) : ℝ) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ) -
              (((a * Q + r : ℕ) : ℝ) ^ d))| ≤
          (Q : ℝ) ^ p * (C1 * ((Q : ℝ) ^ d / (Q : ℝ))) := by
        intro r hr
        have hr_lt : r < Q := mem_range.mp hr
        rw [abs_mul, abs_of_nonneg (by positivity), blk4_factorial_mul_choose_eq_prod]
        have hx_le : ((a * Q + r : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (Q : ℝ) := by
          push_cast
          have hrR : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
          linarith only [hrR]
        have hdiff := hrise Q hQ ((a * Q + r : ℕ) : ℝ) (Nat.cast_nonneg _) hx_le
        have hrp : (r : ℝ) ^ p ≤ (Q : ℝ) ^ p := pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hr_lt.le) p
        exact mul_le_mul hrp hdiff (abs_nonneg _) (by positivity)
      exact (Finset.sum_le_sum hpt).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hm := mul_le_mul_of_nonneg_left hsum_bd (by positivity : 0 ≤ 1 / (((Nat.factorial d : ℕ) : ℝ) * (Q : ℝ) ^ (d + 1 + p)))
    have hsimp : 1 / (((Nat.factorial d : ℕ) : ℝ) * (Q : ℝ) ^ (d + 1 + p)) *
        ((Q : ℝ) * ((Q : ℝ) ^ p * (C1 * ((Q : ℝ) ^ d / (Q : ℝ))))) =
        (C1 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) := by
      have hpow : (Q : ℝ) ^ (d + 1 + p) = (Q : ℝ) ^ d * (Q : ℝ) * (Q : ℝ) ^ p := by
        rw [pow_add, pow_add, pow_one]
      rw [hpow]
      field_simp [hfac_pos.ne', hQ_pos.ne', (pow_pos hQ_pos d).ne', (pow_pos hQ_pos p).ne']
    linarith only [hm, hsimp]
  -- Step 2: expand (a*Q+r)^d via binomial theorem and apply Faulhaber bound
  have hstep2 : |(1 / ((Q : ℝ) ^ (d + 1 + p))) *
        (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d)) -
      ∑ s ∈ Finset.range (d + 1),
        ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ))| ≤
      C2 / (Q : ℝ) := by
    have hexp : (1 / ((Q : ℝ) ^ (d + 1 + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d)) =
        ∑ s ∈ Finset.range (d + 1),
          ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) *
            ((1 / ((Q : ℝ) ^ (p + s + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ (p + s))) := by
      have hbin : ∀ r : ℕ, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d) =
          ∑ s ∈ Finset.range (d + 1),
            ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) * ((Q : ℝ) ^ (d - s)) * ((r : ℝ) ^ (p + s)) := by
        intro r
        have hcast : ((a * Q + r : ℕ) : ℝ) = (r : ℝ) + (a : ℝ) * (Q : ℝ) := by push_cast; ring
        rw [hcast, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, pow_add]; ring
      simp_rw [hbin]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [← Finset.mul_sum]
      have hpow : (Q : ℝ) ^ (d + 1 + p) = (Q : ℝ) ^ (d - s) * (Q : ℝ) ^ (p + s + 1) := by
        rw [← pow_add]
        congr 1; omega
      rw [hpow]
      field_simp [(pow_pos hQ_pos (d - s)).ne', (pow_pos hQ_pos (p + s + 1)).ne']
    rw [hexp, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ s ∈ Finset.range (d + 1),
        |((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) *
            ((1 / ((Q : ℝ) ^ (p + s + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ (p + s))) -
          ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ))| ≤
        (((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s))) * (1 / (Q : ℝ)) := by
      intro s _
      have hfac : ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) *
            ((1 / ((Q : ℝ) ^ (p + s + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ (p + s))) -
          ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ)) =
          (((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s))) *
            ((1 / ((Q : ℝ) ^ (p + s + 1))) * (∑ r ∈ Finset.range Q, (r : ℝ) ^ (p + s)) -
              1 / (((p + s + 1 : ℕ) : ℝ))) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (blk4_faulhaber_bound (p + s) Q hQ) (by positivity)
    exact (Finset.sum_le_sum hpt).trans (by rw [← Finset.sum_mul, mul_one_div])
  -- Combine Step 1 and Step 2
  have hstep2' : |(1 / ((Nat.factorial d : ℕ) : ℝ)) *
        ((1 / ((Q : ℝ) ^ (d + 1 + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d))) -
      (1 / ((Nat.factorial d : ℕ) : ℝ)) *
        ∑ s ∈ Finset.range (d + 1),
          ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ))| ≤
      (C2 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hm := mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 1 / ((Nat.factorial d : ℕ) : ℝ))
    have hre : (1 / ((Nat.factorial d : ℕ) : ℝ)) * (C2 / (Q : ℝ)) =
        (C2 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) := by ring
    linarith only [hm, hre]
  have htri := abs_sub_le
    ((1 / ((Q : ℝ) ^ (d + 1 + p))) * (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose (a * Q + r + d) d : ℕ) : ℝ)))
    ((1 / ((Nat.factorial d : ℕ) : ℝ)) * ((1 / ((Q : ℝ) ^ (d + 1 + p))) * (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (((a * Q + r : ℕ) : ℝ) ^ d))))
    ((1 / ((Nat.factorial d : ℕ) : ℝ)) * ∑ s ∈ Finset.range (d + 1), ((Nat.choose d s : ℕ) : ℝ) * ((a : ℝ) ^ (d - s)) / (((p + s + 1 : ℕ) : ℝ)))
  have hre : (C1 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) + (C2 / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) =
      ((C1 + C2) / ((Nat.factorial d : ℕ) : ℝ)) / (Q : ℝ) := by ring
  linarith only [htri, hstep1, hstep2', hre]

/-- Faulhaber moment asymptotic relating discrete Irwin-Hall sums to muBSpline. -/
theorem irwinHall_moment_limit (k p m : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ (k + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (irwinHallCount k Q (m * Q + r) : ℝ)) -
        muBSpline k p m| ≤ C / (Q : ℝ) := by
  have hex : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ Q : ℕ, 1 ≤ Q →
      |(1 / ((Q : ℝ) ^ (k + p))) *
          (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ)) -
        (1 / ((Nat.factorial (k - 1) : ℕ) : ℝ)) *
          ∑ s ∈ Finset.range k,
            ((Nat.choose (k - 1) s : ℕ) : ℝ) * (((m - j : ℕ) : ℝ) ^ (k - 1 - s)) / (((p + s + 1 : ℕ) : ℝ))| ≤
        Cj / (Q : ℝ) := by
    intro j
    obtain ⟨Cj, hCj, hbd⟩ := blk4_single_j_moment_limit (k - 1) p (m - j)
    refine ⟨Cj, hCj, fun Q hQ => ?_⟩
    have h1 : k - 1 + 1 = k := by omega
    have h3 : ∀ r : ℕ, (m - j) * Q + r + (k - 1) = (m - j) * Q + r + k - 1 := fun r => by omega
    have hbd' := hbd Q hQ
    rw [h1] at hbd'
    simp_rw [h3] at hbd'
    exact hbd'
  choose Cj hCj_nn hCj_bd using hex
  set Ctot : ℝ := (∑ j ∈ Finset.range (m + 1), ((Nat.choose k j : ℕ) : ℝ) * Cj j) + 1
  have hCtot_pos : 0 < Ctot := by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (m + 1), ((Nat.choose k j : ℕ) : ℝ) * Cj j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hCj_nn j)
    linarith only [hnn]
  refine ⟨Ctot, hCtot_pos, fun Q hQ => ?_⟩
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hlhs : (1 / ((Q : ℝ) ^ (k + p))) *
        (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * (irwinHallCount k Q (m * Q + r) : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((1 / ((Q : ℝ) ^ (k + p))) *
            (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ))) := by
    have hsub : ∀ r ∈ Finset.range Q,
        ((r : ℝ) ^ p) * (irwinHallCount k Q (m * Q + r) : ℝ) =
        ∑ j ∈ Finset.range (m + 1),
          ((r : ℝ) ^ p) * (((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
            ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ)) := by
      intro r hr
      rw [irwinHallCount_formula k Q m r hk hQ (mem_range.mp hr), Finset.mul_sum]
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hrhs : muBSpline k p m =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((1 / ((Nat.factorial (k - 1) : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range k,
              ((Nat.choose (k - 1) s : ℕ) : ℝ) * (((m - j : ℕ) : ℝ) ^ (k - 1 - s)) / (((p + s + 1 : ℕ) : ℝ))) := by
    unfold muBSpline
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ j ∈ Finset.range (m + 1),
      |((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((1 / ((Q : ℝ) ^ (k + p))) *
            (∑ r ∈ Finset.range Q, ((r : ℝ) ^ p) * ((Nat.choose ((m - j) * Q + r + k - 1) (k - 1) : ℕ) : ℝ))) -
        ((-1 : ℝ) ^ j) * ((Nat.choose k j : ℕ) : ℝ) *
          ((1 / ((Nat.factorial (k - 1) : ℕ) : ℝ)) *
            ∑ s ∈ Finset.range k,
              ((Nat.choose (k - 1) s : ℕ) : ℝ) * (((m - j : ℕ) : ℝ) ^ (k - 1 - s)) / (((p + s + 1 : ℕ) : ℝ)))| ≤
      (((Nat.choose k j : ℕ) : ℝ) * Cj j) / (Q : ℝ) := by
    intro j _
    rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hm := mul_le_mul_of_nonneg_left (hCj_bd j Q hQ) (Nat.cast_nonneg (Nat.choose k j))
    rwa [mul_div_assoc'] at hm
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_div] at hsum
  have hle : (∑ j ∈ Finset.range (m + 1), ((Nat.choose k j : ℕ) : ℝ) * Cj j) / (Q : ℝ) ≤ Ctot / (Q : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hQ_pos.le
    dsimp only [Ctot]; linarith
  exact hsum.trans hle

/-! ### Fine-bin Q-grid helpers, harmonic weights, and combinatorial counts -/

noncomputable def blk4_binWeight (Q R M W q : ℕ) : ℝ :=
  ∑ d ∈ (TZPS.CoordSqf M W).filter (fun d => qbin Q R d = q), (1 : ℝ) / (d.totient : ℝ)

lemma blk4_delta_bin_pos : (0 : ℝ) < delta_bin := by
  unfold delta_bin; norm_num

lemma blk4_qbin_iff {Q R d q : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hd : 1 ≤ d) :
    qbin Q R d = q ↔
      (R : ℝ) ^ ((q : ℝ) * delta_bin / (Q : ℝ)) ≤ (d : ℝ) ∧
      (d : ℝ) < (R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  have harg_nn : 0 ≤ (Q : ℝ) * Real.log (d : ℝ) / (delta_bin * Real.log (R : ℝ)) := by positivity
  unfold qbin
  rw [Nat.floor_eq_iff harg_nn]
  have h1 : (q : ℝ) ≤ (Q : ℝ) * Real.log (d : ℝ) / (delta_bin * Real.log (R : ℝ)) ↔
      (R : ℝ) ^ ((q : ℝ) * delta_bin / (Q : ℝ)) ≤ (d : ℝ) := by
    rw [le_div_iff₀ (mul_pos hdb_pos hlogR_pos)]
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hR_pos _) hd_pos, Real.log_rpow hR_pos]
    constructor
    · intro h
      have h' : ((q : ℝ) * delta_bin / (Q : ℝ)) * Real.log (R : ℝ) =
          (q : ℝ) * (delta_bin * Real.log (R : ℝ)) / (Q : ℝ) := by ring
      rw [h', div_le_iff₀ hQ_pos]; linarith only [h]
    · intro h
      have h' : ((q : ℝ) * delta_bin / (Q : ℝ)) * Real.log (R : ℝ) =
          (q : ℝ) * (delta_bin * Real.log (R : ℝ)) / (Q : ℝ) := by ring
      rw [h', div_le_iff₀ hQ_pos] at h; linarith only [h]
  have h2 : (Q : ℝ) * Real.log (d : ℝ) / (delta_bin * Real.log (R : ℝ)) < (q : ℝ) + 1 ↔
      (d : ℝ) < (R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ)) := by
    rw [div_lt_iff₀ (mul_pos hdb_pos hlogR_pos)]
    rw [← Real.log_lt_log_iff hd_pos (Real.rpow_pos_of_pos hR_pos _), Real.log_rpow hR_pos]
    have hq1 : (((q + 1 : ℕ) : ℝ)) = (q : ℝ) + 1 := by push_cast; ring
    rw [hq1]
    constructor
    · intro h
      have h' : (((q : ℝ) + 1) * delta_bin / (Q : ℝ)) * Real.log (R : ℝ) =
          ((q : ℝ) + 1) * (delta_bin * Real.log (R : ℝ)) / (Q : ℝ) := by ring
      rw [h', lt_div_iff₀ hQ_pos]; linarith only [h]
    · intro h
      have h' : (((q : ℝ) + 1) * delta_bin / (Q : ℝ)) * Real.log (R : ℝ) =
          ((q : ℝ) + 1) * (delta_bin * Real.log (R : ℝ)) / (Q : ℝ) := by ring
      rw [h', lt_div_iff₀ hQ_pos] at h; linarith only [h]
  exact ⟨fun ⟨ha, hb⟩ => ⟨h1.mp ha, h2.mp hb⟩, fun ⟨ha, hb⟩ => ⟨h1.mpr ha, h2.mpr hb⟩⟩

lemma blk4_tOf_bounds_of_qbin {Q R d q : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hq : qbin Q R d = q) :
    (q : ℝ) * delta_bin / (Q : ℝ) ≤ tOf R (fun _ : Fin 50 => d) 0 ∧
    tOf R (fun _ : Fin 50 => d) 0 < ((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  obtain ⟨hlo, hhi⟩ := (blk4_qbin_iff hQ hR hd).mp hq
  dsimp only [tOf]
  constructor
  · rw [le_div_iff₀ hlogR_pos, ← Real.log_rpow hR_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) hlo
  · rw [div_lt_iff₀ hlogR_pos, ← Real.log_rpow hR_pos]
    exact Real.log_lt_log hd_pos hhi

lemma blk4_log_div_bounds_of_qbin {Q R d q : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hq : qbin Q R d = q) :
    (q : ℝ) * delta_bin / (Q : ℝ) ≤ Real.log (d : ℝ) / Real.log (R : ℝ) ∧
    Real.log (d : ℝ) / Real.log (R : ℝ) < ((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ) :=
  blk4_tOf_bounds_of_qbin hQ hR hd hq

lemma blk4_gStep_of_qbin {Q R d q : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hq : qbin Q R d = q) (hq_lt : q < N_bin * Q) :
    gStep (Real.log (d : ℝ) / Real.log (R : ℝ)) = (gInt.getD (q / Q) 0 : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  obtain ⟨hlo, hhi⟩ := blk4_log_div_bounds_of_qbin hQ hR hd hq
  have ht_nn : 0 ≤ Real.log (d : ℝ) / Real.log (R : ℝ) :=
    le_trans (by positivity) hlo
  have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (N_bin : ℝ) * (Q : ℝ) := by
    exact_mod_cast (show q + 1 ≤ N_bin * Q by omega)
  have ht_lt : Real.log (d : ℝ) / Real.log (R : ℝ) < (N_bin : ℝ) * delta_bin := by
    refine lt_of_lt_of_le hhi ?_
    rw [div_le_iff₀ hQ_pos]
    have hre : (N_bin : ℝ) * delta_bin * (Q : ℝ) = ((N_bin : ℝ) * (Q : ℝ)) * delta_bin := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right hq1_le hdb_pos.le
  unfold gStep
  simp only [ht_nn, ht_lt, and_self, ↓reduceIte]
  have hfl : Nat.floor ((Real.log (d : ℝ) / Real.log (R : ℝ)) / delta_bin) = q / Q := by
    rw [Nat.floor_eq_iff (div_nonneg ht_nn hdb_pos.le)]
    have hdiv_lo : (q : ℝ) / (Q : ℝ) ≤ (Real.log (d : ℝ) / Real.log (R : ℝ)) / delta_bin := by
      rw [le_div_iff₀ hdb_pos]
      have hre : (q : ℝ) / (Q : ℝ) * delta_bin = (q : ℝ) * delta_bin / (Q : ℝ) := by ring
      linarith only [hlo, hre]
    have hdiv_hi : (Real.log (d : ℝ) / Real.log (R : ℝ)) / delta_bin < ((q + 1 : ℕ) : ℝ) / (Q : ℝ) := by
      rw [div_lt_iff₀ hdb_pos]
      have hre : ((q + 1 : ℕ) : ℝ) / (Q : ℝ) * delta_bin = ((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by ring
      linarith only [hhi, hre]
    have h1 : ((q / Q : ℕ) : ℝ) ≤ (q : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      exact_mod_cast Nat.div_mul_le_self q Q
    have h2 : ((q + 1 : ℕ) : ℝ) / (Q : ℝ) ≤ ((q / Q : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hQ_pos]
      have hlt : q < (q / Q + 1) * Q := by
        have := Nat.lt_div_mul_add (a := q) (by omega : 0 < Q)
        linarith
      have hle : q + 1 ≤ (q / Q + 1) * Q := by omega
      have hleR : ((q + 1 : ℕ) : ℝ) ≤ (((q / Q + 1) * Q : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hleR ⊢
      linarith only [hleR]
    exact ⟨h1.trans hdiv_lo, lt_of_lt_of_le hdiv_hi h2⟩
  rw [hfl]

lemma blk4_gStep_eq_zero_of_qbin_ge {Q R d : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hd : 1 ≤ d)
    (hge : N_bin * Q ≤ qbin Q R d) :
    gStep (Real.log (d : ℝ) / Real.log (R : ℝ)) = 0 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  obtain ⟨hlo, _⟩ := blk4_log_div_bounds_of_qbin hQ hR hd rfl
  have hgeR : (N_bin : ℝ) * (Q : ℝ) ≤ (qbin Q R d : ℝ) := by exact_mod_cast hge
  have ht_ge : (N_bin : ℝ) * delta_bin ≤ Real.log (d : ℝ) / Real.log (R : ℝ) := by
    have h1 : (N_bin : ℝ) * delta_bin ≤ (qbin Q R d : ℝ) * delta_bin / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have hre : (N_bin : ℝ) * delta_bin * (Q : ℝ) = ((N_bin : ℝ) * (Q : ℝ)) * delta_bin := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right hgeR hdb_pos.le
    exact h1.trans hlo
  unfold gStep
  have hnot : ¬ Real.log (d : ℝ) / Real.log (R : ℝ) < (N_bin : ℝ) * delta_bin := not_lt.mpr ht_ge
  simp only [hnot, and_false, ↓reduceIte]

lemma blk4_sum_log_bounds_of_qbin {ι : Type*} (s : Finset ι) {Q R : ℕ}
    (hQ : 1 ≤ Q) (hR : 2 ≤ R) (u : ι → ℕ) (hu : ∀ i ∈ s, 1 ≤ u i)
    (q : ι → ℕ) (hq : ∀ i ∈ s, qbin Q R (u i) = q i) :
    ((∑ i ∈ s, q i : ℕ) : ℝ) * delta_bin / (Q : ℝ) ≤
      ∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ) ∧
    (s.Nonempty →
      (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) <
        (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) * delta_bin / (Q : ℝ)) := by
  constructor
  · have hsum_lo : (∑ i ∈ s, (q i : ℝ) * delta_bin / (Q : ℝ)) ≤
        ∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ) :=
      Finset.sum_le_sum fun i hi => (blk4_log_div_bounds_of_qbin hQ hR (hu i hi) (hq i hi)).1
    have hre : (∑ i ∈ s, (q i : ℝ) * delta_bin / (Q : ℝ)) =
        ((∑ i ∈ s, q i : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_mul, Nat.cast_sum]
    linarith only [hsum_lo, hre]
  · intro hne
    have hsum_hi : (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) <
        ∑ i ∈ s, ((q i + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi => (blk4_log_div_bounds_of_qbin hQ hR (hu i hi) (hq i hi)).2
    have hre : (∑ i ∈ s, ((q i + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ)) =
        (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      congr 2
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [hsum_hi, hre]

lemma blk4_hStep_of_sum_qbin {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    {Q R n : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R) (hn : n < N_bin)
    (u : ι → ℕ) (hu : ∀ i ∈ s, 1 ≤ u i)
    (q : ι → ℕ) (hq : ∀ i ∈ s, qbin Q R (u i) = q i)
    (hlo : n * Q ≤ ∑ i ∈ s, q i) (hhi : (∑ i ∈ s, q i) + s.card ≤ (n + 1) * Q) :
    hStep (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) = (hPolyNat n : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  obtain ⟨hs_lo, hs_hi'⟩ := blk4_sum_log_bounds_of_qbin s hQ hR u hu q hq
  have hs_hi := hs_hi' hne
  have hs_nn : 0 ≤ ∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ) := le_trans (by positivity) hs_lo
  have hdiv_lo : (n : ℝ) ≤ (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) / delta_bin := by
    rw [le_div_iff₀ hdb_pos]
    have h1 : (n : ℝ) * delta_bin ≤ ((∑ i ∈ s, q i : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have hleR : (n : ℝ) * (Q : ℝ) ≤ ((∑ i ∈ s, q i : ℕ) : ℝ) := by exact_mod_cast hlo
      have hre : (n : ℝ) * delta_bin * (Q : ℝ) = ((n : ℝ) * (Q : ℝ)) * delta_bin := by ring
      rw [hre]; exact mul_le_mul_of_nonneg_right hleR hdb_pos.le
    exact h1.trans hs_lo
  have hdiv_hi : (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) / delta_bin < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hdb_pos]
    have h1 : (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) * delta_bin / (Q : ℝ) ≤ ((n : ℝ) + 1) * delta_bin := by
      rw [div_le_iff₀ hQ_pos]
      have hleR : (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * (Q : ℝ) := by
        have hcast : (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) ≤ (((n + 1) * Q : ℕ) : ℝ) := by exact_mod_cast hhi
        have hrhs : (((n + 1) * Q : ℕ) : ℝ) = ((n : ℝ) + 1) * (Q : ℝ) := by push_cast; ring
        linarith only [hcast, hrhs]
      have hre : ((n : ℝ) + 1) * delta_bin * (Q : ℝ) = (((n : ℝ) + 1) * (Q : ℝ)) * delta_bin := by ring
      rw [hre]; exact mul_le_mul_of_nonneg_right hleR hdb_pos.le
    exact lt_of_lt_of_le hs_hi h1
  have hs_lt : (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) < (N_bin : ℝ) * delta_bin := by
    have hn1 : (n : ℝ) + 1 ≤ (N_bin : ℝ) := by exact_mod_cast (show n + 1 ≤ N_bin by omega)
    have hlt := lt_of_lt_of_le hdiv_hi hn1
    rwa [div_lt_iff₀ hdb_pos] at hlt
  unfold hStep
  simp only [hs_nn, hs_lt, and_self, ↓reduceIte]
  have hfl : Nat.floor ((∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) / delta_bin) = n :=
    (Nat.floor_eq_iff (div_nonneg hs_nn hdb_pos.le)).mpr ⟨hdiv_lo, hdiv_hi⟩
  rw [hfl]

lemma blk4_hStep_eq_zero_of_sum_qbin_ge {ι : Type*} (s : Finset ι)
    {Q R : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R)
    (u : ι → ℕ) (hu : ∀ i ∈ s, 1 ≤ u i)
    (q : ι → ℕ) (hq : ∀ i ∈ s, qbin Q R (u i) = q i)
    (hge : N_bin * Q ≤ ∑ i ∈ s, q i) :
    hStep (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) = 0 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  obtain ⟨hs_lo, _⟩ := blk4_sum_log_bounds_of_qbin s hQ hR u hu q hq
  have hs_ge : (N_bin : ℝ) * delta_bin ≤ ∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ) := by
    have h1 : (N_bin : ℝ) * delta_bin ≤ ((∑ i ∈ s, q i : ℕ) : ℝ) * delta_bin / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have hleR : (N_bin : ℝ) * (Q : ℝ) ≤ ((∑ i ∈ s, q i : ℕ) : ℝ) := by exact_mod_cast hge
      have hre : (N_bin : ℝ) * delta_bin * (Q : ℝ) = ((N_bin : ℝ) * (Q : ℝ)) * delta_bin := by ring
      rw [hre]; exact mul_le_mul_of_nonneg_right hleR hdb_pos.le
    exact h1.trans hs_lo
  unfold hStep
  have hnot : ¬ (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) < (N_bin : ℝ) * delta_bin := not_lt.mpr hs_ge
  simp only [hnot, and_false, ↓reduceIte]

lemma blk4_sum_log_lt_of_sum_qbin_le {ι : Type*} (s : Finset ι) (hne : s.Nonempty)
    {Q R M : ℕ} (hQ : 1 ≤ Q) (hR : 2 ≤ R)
    (u : ι → ℕ) (hu : ∀ i ∈ s, 1 ≤ u i)
    (q : ι → ℕ) (hq : ∀ i ∈ s, qbin Q R (u i) = q i)
    (hhi : (∑ i ∈ s, q i) + s.card ≤ M * Q) :
    (∑ i ∈ s, Real.log (u i : ℝ) / Real.log (R : ℝ)) < (M : ℝ) * delta_bin := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  have hs_hi := (blk4_sum_log_bounds_of_qbin s hQ hR u hu q hq).2 hne
  refine lt_of_lt_of_le hs_hi ?_
  rw [div_le_iff₀ hQ_pos]
  have hleR : (((∑ i ∈ s, q i) + s.card : ℕ) : ℝ) ≤ (M : ℝ) * (Q : ℝ) := by exact_mod_cast hhi
  have hre : (M : ℝ) * delta_bin * (Q : ℝ) = ((M : ℝ) * (Q : ℝ)) * delta_bin := by ring
  rw [hre]; exact mul_le_mul_of_nonneg_right hleR hdb_pos.le

lemma blk4_sum_sub_eq_sdiff (S1 S2 : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ S1, f d) - (∑ d ∈ S2, f d) = (∑ d ∈ S1 \ S2, f d) - (∑ d ∈ S2 \ S1, f d) := by
  have hd1 : Disjoint (S1 ∩ S2) (S1 \ S2) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hu1 : (S1 ∩ S2) ∪ (S1 \ S2) = S1 := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h1 : (∑ d ∈ S1, f d) = (∑ d ∈ S1 ∩ S2, f d) + ∑ d ∈ S1 \ S2, f d := by
    rw [← Finset.sum_union hd1, hu1]
  have hd2 : Disjoint (S1 ∩ S2) (S2 \ S1) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hu2 : (S1 ∩ S2) ∪ (S2 \ S1) = S2 := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h2 : (∑ d ∈ S2, f d) = (∑ d ∈ S1 ∩ S2, f d) + ∑ d ∈ S2 \ S1, f d := by
    rw [← Finset.sum_union hd2, hu2]
  linarith only [h1, h2]

lemma blk4_binWeight_approx {W Q R M q : ℕ} {C_W : ℝ}
    (hW : 1 ≤ W) (hQ : 1 ≤ Q) (hR : 2 ≤ R)
    (hHarm : ∀ u : ℕ, 1 ≤ u → |TZPS.sqfHarmonic W u - ((W.totient : ℝ) / (W : ℝ)) * Real.log (u : ℝ)| ≤ C_W)
    (hM : Nat.floor ((R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ))) ≤ M) :
    |blk4_binWeight Q R M W q -
      ((W.totient : ℝ) / (W : ℝ)) * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)| ≤ 2 * C_W + 4 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  set A : ℝ := (R : ℝ) ^ ((q : ℝ) * delta_bin / (Q : ℝ))
  set B : ℝ := (R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ))
  have hA1 : 1 ≤ A := Real.one_le_rpow hR1 (by positivity)
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hR1 (by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hdb_pos.le) hQ_pos.le
    exact_mod_cast Nat.le_succ q)
  have hB1 : 1 ≤ B := hA1.trans hAB
  set uA := Nat.floor A
  set uB := Nat.floor B
  have huA1 : 1 ≤ uA := Nat.le_floor hA1
  have huAB : uA ≤ uB := Nat.floor_mono hAB
  have huB1 : 1 ≤ uB := huA1.trans huAB
  -- Express sqfHarmonic W uB - sqfHarmonic W uA as sum over Ioc uA uB
  set S1 := (TZPS.CoordSqf M W).filter (fun d => qbin Q R d = q)
  set S2 := (Finset.Ioc uA uB).filter (fun d => Squarefree d ∧ Nat.Coprime d W)
  have hdiff_harm : TZPS.sqfHarmonic W uB - TZPS.sqfHarmonic W uA =
      ∑ d ∈ S2, (1 : ℝ) / (d.totient : ℝ) := by
    unfold TZPS.sqfHarmonic
    have hunion : (Finset.Icc 1 uB).filter (fun d => Squarefree d ∧ Nat.Coprime d W) =
        (Finset.Icc 1 uA).filter (fun d => Squarefree d ∧ Nat.Coprime d W) ∪ S2 := by
      ext d; simp only [S2, mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hsq, hcop⟩
        by_cases hle : d ≤ uA
        · left; exact ⟨⟨h1, hle⟩, hsq, hcop⟩
        · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
      · rintro (⟨⟨h1, h2⟩, hsq, hcop⟩ | ⟨⟨h1, h2⟩, hsq, hcop⟩)
        · exact ⟨⟨h1, h2.trans huAB⟩, hsq, hcop⟩
        · exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
    have hdisj : Disjoint ((Finset.Icc 1 uA).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) S2 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have ha := (mem_Icc.mp (mem_filter.mp h1).1).2
      have hb := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]; ring
  -- Compare S1 and S2: symmetric difference is at most {uA} and {uB}
  have hS1_sdiff : S1 \ S2 ⊆ {uA} := by
    intro d hd
    have h1 := mem_filter.mp (mem_sdiff.mp hd).1
    have hnot2 := (mem_sdiff.mp hd).2
    have hd_props := TZPS.mem_CoordSqf_iff.mp h1.1
    obtain ⟨hdA, hdB⟩ := (blk4_qbin_iff hQ hR hd_props.1).mp h1.2
    have hd_le_uB : d ≤ uB := Nat.le_floor hdB.le
    have huA_le_d : uA ≤ d := by
      have hfloorA : (uA : ℝ) ≤ A := Nat.floor_le (by linarith only [hA1])
      exact_mod_cast hfloorA.trans hdA
    have hnot_gt : ¬ uA < d := fun hgt =>
      hnot2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hd_le_uB⟩, hd_props.2.2.1, hd_props.2.2.2⟩)
    exact mem_singleton.mpr (by omega)
  have hS2_sdiff : S2 \ S1 ⊆ {uB} := by
    intro d hd
    have h2 := mem_filter.mp (mem_sdiff.mp hd).1
    have hnot1 := (mem_sdiff.mp hd).2
    have hIoc := mem_Ioc.mp h2.1
    have hd1 : 1 ≤ d := by omega
    have hdM : d ≤ M := hIoc.2.trans hM
    have hd_coord : d ∈ TZPS.CoordSqf M W := TZPS.mem_CoordSqf_iff.mpr ⟨hd1, hdM, h2.2.1, h2.2.2⟩
    have hA_lt_d : A < (d : ℝ) := by
      have hlt := Nat.lt_floor_add_one A
      have hd_ge : ((uA + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show uA + 1 ≤ d by omega)
      push_cast at hd_ge
      linarith only [hlt, hd_ge]
    have hnot_lt_B : ¬ (d : ℝ) < B := fun hlt =>
      hnot1 (mem_filter.mpr ⟨hd_coord, (blk4_qbin_iff hQ hR hd1).mpr ⟨hA_lt_d.le, hlt⟩⟩)
    have hB_le_d : B ≤ (d : ℝ) := not_lt.mp hnot_lt_B
    have huB_le_d : uB ≤ d := by
      have hfl : (uB : ℝ) ≤ B := Nat.floor_le (by linarith only [hB1])
      exact_mod_cast hfl.trans hB_le_d
    exact mem_singleton.mpr (by omega)
  have hS1_S2_diff : |blk4_binWeight Q R M W q - (TZPS.sqfHarmonic W uB - TZPS.sqfHarmonic W uA)| ≤ 1 := by
    rw [hdiff_harm]
    unfold blk4_binWeight
    rw [blk4_sum_sub_eq_sdiff S1 S2 (fun d => (1 : ℝ) / (d.totient : ℝ))]
    have hb1 : 0 ≤ ∑ d ∈ S1 \ S2, (1 : ℝ) / (d.totient : ℝ) ∧
        (∑ d ∈ S1 \ S2, (1 : ℝ) / (d.totient : ℝ)) ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS1_sdiff fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_singleton, div_le_one (by exact_mod_cast Nat.totient_pos.mpr huA1)]
      exact_mod_cast Nat.totient_pos.mpr huA1
    have hb2 : 0 ≤ ∑ d ∈ S2 \ S1, (1 : ℝ) / (d.totient : ℝ) ∧
        (∑ d ∈ S2 \ S1, (1 : ℝ) / (d.totient : ℝ)) ≤ 1 := by
      refine ⟨Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hS2_sdiff fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_singleton, div_le_one (by exact_mod_cast Nat.totient_pos.mpr huB1)]
      exact_mod_cast Nat.totient_pos.mpr huB1
    rw [abs_le]
    constructor <;> linarith only [hb1.1, hb1.2, hb2.1, hb2.2]
  -- Compare sqfHarmonic W uB - sqfHarmonic W uA with cW * (log B - log A)
  have hlog_floor : ∀ x : ℝ, 1 ≤ x → |Real.log ((Nat.floor x : ℕ) : ℝ) - Real.log x| ≤ 1 := by
    intro x hx1
    have hfl1 : 1 ≤ Nat.floor x := Nat.le_floor hx1
    have hfl_le : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith only [hx1])
    have hx_le2 : x ≤ 2 * ((Nat.floor x : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one x
      have h1 : (1 : ℝ) ≤ ((Nat.floor x : ℕ) : ℝ) := by exact_mod_cast hfl1
      linarith only [hlt, h1]
    have hhi : Real.log ((Nat.floor x : ℕ) : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hfl1) hfl_le
    have hlo : Real.log x - 1 ≤ Real.log ((Nat.floor x : ℕ) : ℝ) := by
      have h2 := Real.log_le_log (by linarith only [hx1]) hx_le2
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (show Nat.floor x ≠ 0 by omega))] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
      linarith only [h2, hlog2]
    rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_nn : 0 ≤ cW := by positivity
  have hcW_le1 : cW ≤ 1 := by
    dsimp only [cW]; rw [div_le_one (by exact_mod_cast hW)]; exact_mod_cast Nat.totient_le W
  have hlogAB : Real.log B - Real.log A = (delta_bin / (Q : ℝ)) * Real.log (R : ℝ) := by
    dsimp only [A, B]
    rw [Real.log_rpow hR_pos, Real.log_rpow hR_pos]
    push_cast; ring
  have hHA := hHarm uA huA1
  have hHB := hHarm uB huB1
  have hfA := hlog_floor A hA1
  have hfB := hlog_floor B hB1
  have hcA : |cW * Real.log (uA : ℝ) - cW * Real.log A| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcW_nn]
    exact (mul_le_mul hcW_le1 hfA (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcB : |cW * Real.log (uB : ℝ) - cW * Real.log B| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcW_nn]
    exact (mul_le_mul hcW_le1 hfB (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hstep2 : |(TZPS.sqfHarmonic W uB - TZPS.sqfHarmonic W uA) -
      cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)| ≤ 2 * C_W + 2 := by
    have hre : (TZPS.sqfHarmonic W uB - TZPS.sqfHarmonic W uA) - cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ) =
        (TZPS.sqfHarmonic W uB - cW * Real.log (uB : ℝ)) + (cW * Real.log (uB : ℝ) - cW * Real.log B) -
        ((TZPS.sqfHarmonic W uA - cW * Real.log (uA : ℝ)) + (cW * Real.log (uA : ℝ) - cW * Real.log A)) := by
      have : cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ) = cW * Real.log B - cW * Real.log A := by
        rw [← mul_sub, hlogAB]; ring
      linarith only [this]
    rw [hre]
    have t1 := abs_sub ((TZPS.sqfHarmonic W uB - cW * Real.log (uB : ℝ)) + (cW * Real.log (uB : ℝ) - cW * Real.log B))
      ((TZPS.sqfHarmonic W uA - cW * Real.log (uA : ℝ)) + (cW * Real.log (uA : ℝ) - cW * Real.log A))
    have t2 := abs_add_le (TZPS.sqfHarmonic W uB - cW * Real.log (uB : ℝ)) (cW * Real.log (uB : ℝ) - cW * Real.log B)
    have t3 := abs_add_le (TZPS.sqfHarmonic W uA - cW * Real.log (uA : ℝ)) (cW * Real.log (uA : ℝ) - cW * Real.log A)
    linarith only [t1, t2, t3, hHA, hHB, hcA, hcB]
  have htri := abs_sub_le (blk4_binWeight Q R M W q) (TZPS.sqfHarmonic W uB - TZPS.sqfHarmonic W uA)
    (cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ))
  linarith only [htri, hS1_S2_diff, hstep2]

lemma blk4_exists_R0_binWeight {W Q : ℕ} {η0 : ℝ}
    (hW : 1 ≤ W) (hQ : 100 ≤ Q) (hη_pos : 0 < η0) :
    ∃ R0 : ℕ, 2 ≤ R0 ∧ ∀ R : ℕ, R0 ≤ R →
      (∀ q : ℕ, q < N_bin * Q →
        blk4_binWeight Q R (Rminus R) W q ≤
          (1 + η0) * (((W.totient : ℝ) / (W : ℝ)) * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ))) ∧
      (∀ q : ℕ, q < (N_bin + m0_bin) * Q →
        (1 - η0) * (((W.totient : ℝ) / (W : ℝ)) * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)) ≤
          blk4_binWeight Q R (Rplus R) W q) ∧
      TZPS.sqfHarmonic W (Rplus R) ≤ 2 * (((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) := by
  obtain ⟨C_W, hCW_pos, hHarm⟩ := TZPS.sqfHarmonic_approx hW
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by exact_mod_cast hW)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hdb_pos : 0 < delta_bin := blk4_delta_bin_pos
  set thr : ℝ := max ((2 * C_W + 4) / (η0 * cW * (delta_bin / (Q : ℝ)))) (2 * C_W / cW)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.exp thr)
  refine ⟨max N0 2, le_max_right _ _, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hlogR_gt : thr < Real.log (R : ℝ) :=
    (Real.lt_log_iff_exp_lt hR_pos).mpr (lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) hR))
  have herr_le : 2 * C_W + 4 ≤ η0 * (cW * (delta_bin / (Q : ℝ)) * Real.log (R : ℝ)) := by
    have h1 : (2 * C_W + 4) / (η0 * cW * (delta_bin / (Q : ℝ))) ≤ Real.log (R : ℝ) :=
      (le_max_left _ _).trans hlogR_gt.le
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hM : Nat.floor ((R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ))) ≤ Rminus R := by
      unfold Rminus
      refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
      have hq1 : ((q + 1 : ℕ) : ℝ) ≤ (N_bin : ℝ) * (Q : ℝ) := by exact_mod_cast (show q + 1 ≤ N_bin * Q by omega)
      have h24 : (N_bin : ℝ) * delta_bin = (24 : ℝ) / 25 := by unfold N_bin delta_bin; norm_num
      rw [div_le_iff₀ hQ_pos]
      have hm := mul_le_mul_of_nonneg_right hq1 hdb_pos.le
      have hre : (N_bin : ℝ) * (Q : ℝ) * delta_bin = ((N_bin : ℝ) * delta_bin) * (Q : ℝ) := by ring
      rw [hre, h24] at hm
      exact hm
    have hap := blk4_binWeight_approx hW (by omega) hR2 hHarm hM
    rw [abs_le] at hap
    linarith only [hap.2, herr_le]
  · intro q hq
    have hM : Nat.floor ((R : ℝ) ^ (((q + 1 : ℕ) : ℝ) * delta_bin / (Q : ℝ))) ≤ Rplus R := by
      unfold Rplus
      refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
      have hq1 : ((q + 1 : ℕ) : ℝ) ≤ ((N_bin + m0_bin : ℕ) : ℝ) * (Q : ℝ) := by
        exact_mod_cast (show q + 1 ≤ (N_bin + m0_bin) * Q by omega)
      have h26 : ((N_bin + m0_bin : ℕ) : ℝ) * delta_bin = (26 : ℝ) / 25 := by
        unfold N_bin m0_bin delta_bin; norm_num
      rw [div_le_iff₀ hQ_pos]
      have hm := mul_le_mul_of_nonneg_right hq1 hdb_pos.le
      have hre : ((N_bin + m0_bin : ℕ) : ℝ) * (Q : ℝ) * delta_bin =
          (((N_bin + m0_bin : ℕ) : ℝ) * delta_bin) * (Q : ℝ) := by ring
      rw [hre, h26] at hm
      exact hm
    have hap := blk4_binWeight_approx hW (by omega) hR2 hHarm hM
    rw [abs_le] at hap
    linarith only [hap.1, herr_le]
  · have hRp1 : 1 ≤ Rplus R := blk4_Rplus_pos hR2
    have hap := (abs_le.mp (hHarm (Rplus R) hRp1)).2
    have hRp_le : (Rplus R : ℝ) ≤ (R : ℝ) ^ ((26 : ℝ) / 25) :=
      Nat.floor_le (Real.rpow_nonneg hR_pos.le _)
    have hlogRp : Real.log (Rplus R : ℝ) ≤ (26 / 25 : ℝ) * Real.log (R : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hRp1) hRp_le
      rwa [Real.log_rpow hR_pos] at h1
    have hCW_le : C_W ≤ (1 / 2 : ℝ) * (cW * Real.log (R : ℝ)) := by
      have h1 : 2 * C_W / cW ≤ Real.log (R : ℝ) := (le_max_right _ _).trans hlogR_gt.le
      rw [div_le_iff₀ hcW_pos] at h1
      linarith only [h1]
    have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    have hcW_log : cW * Real.log (Rplus R : ℝ) ≤ (26 / 25 : ℝ) * (cW * Real.log (R : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogRp hcW_pos.le
      linarith only [this]
    have hL_pos : 0 < cW * Real.log (R : ℝ) := mul_pos hcW_pos hlogR_pos
    linarith only [hap, hcW_log, hCW_le, hL_pos]

lemma blk4_sum_g2Fn_eq_dConv (k s : ℕ) (hs : s < N_bin) :
    (∑ a ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range N_bin)).filter (fun a => (∑ i : Fin k, a i) = s),
      ∏ i : Fin k, (g2Fn (a i) : ℝ)) = (dConv k s : ℝ) := by
  induction k generalizing s with
  | zero =>
    have hpi : Fintype.piFinset (fun _ : Fin 0 => Finset.range N_bin) = {Fin.elim0} := by
      ext u; simp only [Fintype.mem_piFinset, mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [hpi]
    unfold dConv
    split_ifs with hs0
    · subst hs0; simp [Finset.univ_eq_empty]
    · have : ({Fin.elim0} : Finset (Fin 0 → ℕ)).filter (fun a => (∑ i : Fin 0, a i) = s) = ∅ := by
        ext u; simp [Finset.univ_eq_empty, Ne.symm hs0]
      rw [this, Finset.sum_empty, Nat.cast_zero]
  | succ k ih =>
    unfold dConv convSpec
    rw [Nat.cast_sum]
    set S := (Finset.range (s + 1)).sigma (fun i =>
      (Fintype.piFinset (fun _ : Fin k => Finset.range N_bin)).filter (fun v => (∑ j : Fin k, v j) = i))
    have hS_sum : (∑ p ∈ S, (∏ j : Fin k, (g2Fn (p.2 j) : ℝ)) * (g2Fn (s - p.1) : ℝ)) =
        ∑ i ∈ Finset.range (s + 1), ((dConv k i * g2Fn (s - i) : ℕ) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < N_bin := by have := mem_range.mp hi; omega
      dsimp only
      rw [← Finset.sum_mul, ih i hi_lt, Nat.cast_mul]
    rw [← hS_sum]
    refine Finset.sum_bij (fun a _ => (⟨∑ j : Fin k, Fin.init a j, Fin.init a⟩ : Σ _ : ℕ, Fin k → ℕ))
      ?_ ?_ ?_ ?_
    · intro a ha
      have ha1 := mem_filter.mp ha
      have hpi := Fintype.mem_piFinset.mp ha1.1
      have hsum : (∑ j : Fin k, Fin.init a j) + a (Fin.last k) = s := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using ha1.2
      refine mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega), mem_filter.mpr ⟨?_, rfl⟩⟩
      exact Fintype.mem_piFinset.mpr fun j => hpi j.castSucc
    · intro a1 ha1 a2 ha2 heq
      have h1 := (mem_filter.mp ha1).2
      have h2 := (mem_filter.mp ha2).2
      have hinit : Fin.init a1 = Fin.init a2 := eq_of_heq (Sigma.mk.inj heq).2
      have hsum1 : (∑ j : Fin k, Fin.init a1 j) + a1 (Fin.last k) = s := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using h1
      have hsum2 : (∑ j : Fin k, Fin.init a2 j) + a2 (Fin.last k) = s := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using h2
      have hlast : a1 (Fin.last k) = a2 (Fin.last k) := by rw [hinit] at hsum1; omega
      funext j
      refine Fin.lastCases hlast (fun i => congrFun hinit i) j
    · intro p hp
      obtain ⟨hi, hv⟩ := mem_sigma.mp hp
      have hilt : p.1 ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hv1 := mem_filter.mp hv
      have hvpi := Fintype.mem_piFinset.mp hv1.1
      refine ⟨Fin.snoc (α := fun _ => ℕ) p.2 (s - p.1), ?_, ?_⟩
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [Fin.snoc_last, mem_range]; omega
          · simpa [Fin.snoc_castSucc] using hvpi i
        · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
          have hinit_snoc : (∑ i : Fin k, Fin.snoc (α := fun _ => ℕ) p.2 (s - p.1) i.castSucc) = ∑ i : Fin k, p.2 i :=
            Finset.sum_congr rfl fun i _ => by simp only [Fin.snoc_castSucc]
          rw [hinit_snoc, hv1.2]; omega
      · have hinit_eq : Fin.init (Fin.snoc (α := fun _ => ℕ) p.2 (s - p.1)) = p.2 := by
          funext i; simp [Fin.init, Fin.snoc_castSucc]
        refine Sigma.ext (by dsimp only; rw [hinit_eq, hv1.2]) ?_
        exact heq_of_eq hinit_eq
    · intro a ha
      have hsum : (∑ j : Fin k, Fin.init a j) + a (Fin.last k) = s := by
        simpa [Fin.sum_univ_castSucc, Fin.init] using (mem_filter.mp ha).2
      have hlast : a (Fin.last k) = s - ∑ j : Fin k, Fin.init a j := by omega
      rw [Fin.prod_univ_castSucc, hlast]
      rfl

lemma blk4_card_mod_tail_1d (Q b S : ℕ) (hQ : 1 ≤ Q) (hb : b ≤ Q) :
    ((Finset.range Q).filter (fun x => Q - b ≤ (S + x) % Q)).card = b := by
  have hcard_Ico : (Finset.Ico (Q - b) Q).card = b := by
    rw [Nat.card_Ico]; omega
  refine Eq.trans ?_ hcard_Ico
  refine Finset.card_bij (fun x _ => (S + x) % Q) ?_ ?_ ?_
  · intro x hx
    have h1 := mem_filter.mp hx
    exact mem_Ico.mpr ⟨h1.2, Nat.mod_lt _ (by omega)⟩
  · intro x1 hx1 x2 hx2 heq
    have hx1_lt : x1 < Q := mem_range.mp (mem_filter.mp hx1).1
    have hx2_lt : x2 < Q := mem_range.mp (mem_filter.mp hx2).1
    have hmod : (S % Q + x1) % Q = (S % Q + x2) % Q := by
      have h1 : (S + x1) % Q = (S % Q + x1) % Q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hx1_lt]
      have h2 : (S + x2) % Q = (S % Q + x2) % Q := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hx2_lt]
      rw [← h1, ← h2]; exact heq
    set rS := S % Q
    have hSlt : rS < Q := Nat.mod_lt S (by omega)
    by_cases h1 : rS + x1 < Q <;> by_cases h2 : rS + x2 < Q
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have h2m : (rS + x2) % Q = rS + x2 - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2m] at hmod; omega
    · have h1m : (rS + x1) % Q = rS + x1 - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1m, Nat.mod_eq_of_lt h2] at hmod; omega
    · have h1m : (rS + x1) % Q = rS + x1 - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2m : (rS + x2) % Q = rS + x2 - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1m, h2m] at hmod; omega
  · intro y hy
    have hy1 := mem_Ico.mp hy
    set x := (y + Q - S % Q) % Q
    have hSlt : S % Q < Q := Nat.mod_lt S (by omega)
    have hmod_eq : (S + x) % Q = y := by
      have h1 : (S + x) % Q = (S % Q + (y + Q - S % Q)) % Q := by
        dsimp only [x]
        rw [Nat.add_mod S ((y + Q - S % Q) % Q) Q, Nat.mod_mod,
            Nat.add_mod (S % Q) (y + Q - S % Q) Q, Nat.mod_mod]
      have h2 : S % Q + (y + Q - S % Q) = y + Q := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy1.2]
    refine ⟨x, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), by rw [hmod_eq]; exact hy1.1⟩, hmod_eq⟩

lemma blk4_card_mod_tail (k Q b : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hb : b ≤ Q) :
    ((Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter
      (fun r => Q - b ≤ (∑ i : Fin k, r i) % Q)).card = b * Q ^ (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set B := (Fintype.piFinset (fun _ : Fin k' => Finset.range Q)).sigma
    (fun v => (Finset.range Q).filter (fun x => Q - b ≤ ((∑ i : Fin k', v i) + x) % Q))
  have hcardB : B.card = b * Q ^ k' := by
    rw [Finset.card_sigma]
    have hpt : ∀ v ∈ Fintype.piFinset (fun _ : Fin k' => Finset.range Q),
        ((Finset.range Q).filter (fun x => Q - b ≤ ((∑ i : Fin k', v i) + x) % Q)).card = b :=
      fun v _ => blk4_card_mod_tail_1d Q b (∑ i : Fin k', v i) hQ hb
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Fintype.card_piFinset_const, Finset.card_range,
        smul_eq_mul, mul_comm]
  rw [Nat.succ_sub_one, ← hcardB]
  refine Finset.card_bij (fun r _ => (⟨Fin.init r, r (Fin.last k')⟩ : Σ _ : Fin k' → ℕ, ℕ)) ?_ ?_ ?_
  · intro r hr
    have hr1 := mem_filter.mp hr
    have hpi := Fintype.mem_piFinset.mp hr1.1
    refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun j => hpi j.castSucc,
      mem_filter.mpr ⟨hpi (Fin.last k'), ?_⟩⟩
    simpa [Fin.sum_univ_castSucc, Fin.init] using hr1.2
  · intro r1 _ r2 _ heq
    have hinit : Fin.init r1 = Fin.init r2 := congrArg Sigma.fst heq
    have hlast : r1 (Fin.last k') = r2 (Fin.last k') := eq_of_heq (Sigma.mk.inj heq).2
    funext i
    exact Fin.lastCases hlast (fun j => congrFun hinit j) i
  · intro p hp
    obtain ⟨hv, hx⟩ := mem_sigma.mp hp
    have hvpi := Fintype.mem_piFinset.mp hv
    have hx1 := mem_filter.mp hx
    refine ⟨Fin.snoc (α := fun _ => ℕ) p.1 p.2, ?_, ?_⟩
    · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hx1.1
        · simpa [Fin.snoc_castSucc] using hvpi j
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        have hinit_snoc : (∑ j : Fin k', Fin.snoc (α := fun _ => ℕ) p.1 p.2 j.castSucc) = ∑ j : Fin k', p.1 j :=
          Finset.sum_congr rfl fun j _ => by simp only [Fin.snoc_castSucc]
        rw [hinit_snoc]; exact hx1.2
    · have hinit_eq : Fin.init (Fin.snoc (α := fun _ => ℕ) p.1 p.2) = p.1 := by
        funext j; simp [Fin.init, Fin.snoc_castSucc]
      refine Sigma.ext hinit_eq (heq_of_eq (by simp [Fin.snoc_last]))

lemma blk4_sum_irwinHallCount_tail_le (k Q b m : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (hb : b ≤ Q) :
    (∑ r ∈ Finset.Ico (Q - b) Q, (irwinHallCount k Q (m * Q + r) : ℝ)) ≤
      (b : ℝ) * (Q : ℝ) ^ (k - 1) := by
  have hsub : ((Finset.Ico (Q - b) Q).sigma (fun r =>
        (Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter (fun u => (∑ i : Fin k, u i) = m * Q + r))).image
        (fun p => p.2) ⊆
      (Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter (fun u => Q - b ≤ (∑ i : Fin k, u i) % Q) := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hr, hu'⟩ := mem_sigma.mp hp
    have hrI := mem_Ico.mp hr
    have hu1 := mem_filter.mp hu'
    refine mem_filter.mpr ⟨hu1.1, ?_⟩
    rw [hu1.2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrI.2]
    exact hrI.1
  have hinj : Set.InjOn (fun p : Σ _ : ℕ, Fin k → ℕ => p.2)
      ↑((Finset.Ico (Q - b) Q).sigma (fun r =>
        (Fintype.piFinset (fun _ : Fin k => Finset.range Q)).filter (fun u => (∑ i : Fin k, u i) = m * Q + r))) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    obtain ⟨hr1, hu1⟩ := mem_sigma.mp (Finset.mem_coe.mp hp1)
    obtain ⟨hr2, hu2⟩ := mem_sigma.mp (Finset.mem_coe.mp hp2)
    have hs1 := (mem_filter.mp hu1).2
    have hs2 := (mem_filter.mp hu2).2
    rw [heq] at hs1
    have hfst : p1.1 = p2.1 := by omega
    exact Sigma.ext hfst (heq_of_eq heq)
  have hcard : (∑ r ∈ Finset.Ico (Q - b) Q, irwinHallCount k Q (m * Q + r)) ≤ b * Q ^ (k - 1) := by
    unfold irwinHallCount
    rw [← Finset.card_sigma, ← Finset.card_image_of_injOn hinj, ← blk4_card_mod_tail k Q b hk hQ hb]
    exact Finset.card_le_card hsub
  exact_mod_cast hcard

lemma blk4_sum_irwinHallCount_le_pow (k Q m : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) :
    (∑ r ∈ Finset.range Q, (irwinHallCount k Q (m * Q + r) : ℝ)) ≤ (Q : ℝ) ^ k := by
  have h1 := blk4_sum_irwinHallCount_tail_le k Q Q m hk hQ le_rfl
  simp only [Nat.sub_self, Nat.Ico_zero_eq_range] at h1
  have hpow : (Q : ℝ) * (Q : ℝ) ^ (k - 1) = (Q : ℝ) ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  linarith only [h1, hpow]

lemma blk4_sum_QBox_bij (k Q : ℕ) (hQ : 1 ≤ Q)
    (f : (Fin k → ℕ) × (Fin k → ℕ) → ℝ) :
    (∑ q ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (N_bin * Q)),
      f (fun j => q j / Q, fun j => q j % Q)) =
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range N_bin)) ×ˢ
          (Fintype.piFinset (fun _ : Fin k => Finset.range Q)), f p := by
  refine Finset.sum_bij (fun q _ => (fun j => q j / Q, fun j => q j % Q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    have hq1 := Fintype.mem_piFinset.mp hq
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mpr fun j => ?_⟩
    · exact mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact mem_range.mp (hq1 j)))
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro q1 _ q2 _ heq
    funext j
    have hd : q1 j / Q = q2 j / Q := congrFun (congrArg Prod.fst heq) j
    have hm : q1 j % Q = q2 j % Q := congrFun (congrArg Prod.snd heq) j
    have h1 := Nat.div_add_mod (q1 j) Q
    have h2 := Nat.div_add_mod (q2 j) Q
    rw [← h1, ← h2, hd, hm]
  · intro p hp
    obtain ⟨ha, hr⟩ := mem_product.mp hp
    have ha1 := Fintype.mem_piFinset.mp ha
    have hr1 := Fintype.mem_piFinset.mp hr
    refine ⟨fun j => p.1 j * Q + p.2 j, Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · have haj : p.1 j < N_bin := mem_range.mp (ha1 j)
      have hrj : p.2 j < Q := mem_range.mp (hr1 j)
      exact mem_range.mpr (by nlinarith)
    · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · have hrj : p.2 j < Q := mem_range.mp (hr1 j)
        dsimp only
        rw [mul_comm (p.1 j) Q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrj, add_zero]
      · have hrj : p.2 j < Q := mem_range.mp (hr1 j)
        dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrj]

lemma blk4_sum_ABox_RBox_general (k Q : ℕ) (hk : 1 ≤ k) (hQ : 1 ≤ Q) (w : ℕ → ℕ → ℝ) :
    (∑ p ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range N_bin)) ×ˢ
           (Fintype.piFinset (fun _ : Fin k => Finset.range Q)),
      if (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q < N_bin then
        w ((∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q) ((∑ j : Fin k, p.2 j) % Q) *
          ∏ j : Fin k, (g2Fn (p.1 j) : ℝ)
      else 0) =
    ∑ n ∈ Finset.range N_bin,
      ∑ mu ∈ Finset.range k,
        if mu ≤ n then
          (dConv k (n - mu) : ℝ) *
            ∑ r0 ∈ Finset.range Q, w n r0 * (irwinHallCount k Q (mu * Q + r0) : ℝ)
        else 0 := by
  have _ := hk
  set ABox := Fintype.piFinset (fun _ : Fin k => Finset.range N_bin)
  set RBox := Fintype.piFinset (fun _ : Fin k => Finset.range Q)
  rw [← Finset.sum_filter]
  have hmaps_n : ∀ p ∈ (ABox ×ˢ RBox).filter (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q < N_bin),
      (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q ∈ Finset.range N_bin := fun p hp =>
    mem_range.mpr (mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_n]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n < N_bin := mem_range.mp hn
  have hmaps_mu : ∀ p ∈ ((ABox ×ˢ RBox).filter (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q < N_bin)).filter
      (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q = n),
      (∑ j : Fin k, p.2 j) / Q ∈ Finset.range k := by
    intro p hp
    have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have hsum_lt : (∑ j : Fin k, p.2 j) < k * Q := by
      have hle : (∑ j : Fin k, p.2 j) ≤ ∑ _j : Fin k, (Q - 1) :=
        Finset.sum_le_sum fun j _ => by have := mem_range.mp (Fintype.mem_piFinset.mp hr j); omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have hmul : k * (Q - 1) + k = k * Q := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hQ]
      omega
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsum_lt))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_mu]
  refine Finset.sum_congr rfl fun mu _ => ?_
  by_cases hmu : mu ≤ n
  · simp only [hmu, ↓reduceIte]
    have hfib_eq : (((ABox ×ˢ RBox).filter (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q < N_bin)).filter
        (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q = n)).filter
        (fun p => (∑ j : Fin k, p.2 j) / Q = mu) =
        (ABox.filter (fun a => (∑ j : Fin k, a j) = n - mu)) ×ˢ
          (RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu)) := by
      ext p; simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨⟨ha, hr⟩, _⟩, hn_eq⟩, hmu_eq⟩
        exact ⟨⟨ha, by omega⟩, ⟨hr, hmu_eq⟩⟩
      · rintro ⟨⟨ha, ha_eq⟩, ⟨hr, hmu_eq⟩⟩
        exact ⟨⟨⟨⟨ha, hr⟩, by omega⟩, by omega⟩, hmu_eq⟩
    rw [hfib_eq, Finset.sum_product]
    have hterm_eq : ∀ a ∈ ABox.filter (fun a => (∑ j : Fin k, a j) = n - mu),
        ∀ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu),
        w ((∑ j : Fin k, a j) + (∑ j : Fin k, r j) / Q) ((∑ j : Fin k, r j) % Q) *
          ∏ j : Fin k, (g2Fn (a j) : ℝ) =
        (∏ j : Fin k, (g2Fn (a j) : ℝ)) * w n ((∑ j : Fin k, r j) % Q) := by
      intro a ha r hr
      have ha' := (mem_filter.mp ha).2
      have hr' := (mem_filter.mp hr).2
      have hne : (∑ j : Fin k, a j) + (∑ j : Fin k, r j) / Q = n := by omega
      rw [hne, mul_comm]
    have hstep1 := Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun r hr => hterm_eq a ha r hr
    rw [hstep1]
    have hfac : (∑ a ∈ ABox.filter (fun a => (∑ j : Fin k, a j) = n - mu),
          ∑ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu),
            (∏ j : Fin k, (g2Fn (a j) : ℝ)) * w n ((∑ j : Fin k, r j) % Q)) =
        (dConv k (n - mu) : ℝ) *
          ∑ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu), w n ((∑ j : Fin k, r j) % Q) := by
      have h1 : ∀ a ∈ ABox.filter (fun a => (∑ j : Fin k, a j) = n - mu),
          (∑ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu),
            (∏ j : Fin k, (g2Fn (a j) : ℝ)) * w n ((∑ j : Fin k, r j) % Q)) =
          (∏ j : Fin k, (g2Fn (a j) : ℝ)) *
            ∑ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu), w n ((∑ j : Fin k, r j) % Q) :=
        fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, blk4_sum_g2Fn_eq_dConv k (n - mu) (by omega)]
    rw [hfac]
    congr 1
    have hmaps_r0 : ∀ r ∈ RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu),
        (∑ j : Fin k, r j) % Q ∈ Finset.range Q := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_r0]
    refine Finset.sum_congr rfl fun r0 hr0 => ?_
    have hr0lt : r0 < Q := mem_range.mp hr0
    have hpt : ∀ r ∈ (RBox.filter (fun r => (∑ j : Fin k, r j) / Q = mu)).filter (fun r => (∑ j : Fin k, r j) % Q = r0),
        w n ((∑ j : Fin k, r j) % Q) = w n r0 := fun r hr => by rw [(mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    unfold irwinHallCount
    congr 2
    ext r; simp only [RBox, mem_filter]
    constructor
    · rintro ⟨⟨hr, hdiv⟩, hmod⟩
      have hdm := Nat.div_add_mod (∑ j : Fin k, r j) Q
      exact ⟨hr, by rw [hdiv, hmod] at hdm; linarith⟩
    · rintro ⟨hr, heq⟩
      refine ⟨⟨hr, ?_⟩, ?_⟩
      · rw [heq, mul_comm mu Q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr0lt, add_zero]
      · rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr0lt]
  · simp only [hmu, ↓reduceIte]
    have hemp : (((ABox ×ˢ RBox).filter (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q < N_bin)).filter
        (fun p => (∑ j : Fin k, p.1 j) + (∑ j : Fin k, p.2 j) / Q = n)).filter
        (fun p => (∑ j : Fin k, p.2 j) / Q = mu) = ∅ := by
      ext p; simp only [mem_filter, notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]


end
end Polymath246
