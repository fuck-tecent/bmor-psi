import Conjectures.Erdos.P82.Part024

section SourceMartonPureMulti
section MartonFile39
open Filter Function MeasureTheory Measure ProbabilityTheory
variable {Ω Ω' Ω'' Ω''' S T : Type} {G : Type}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
  [mΩ'' : MeasurableSpace Ω''] {μ'' : Measure Ω''}
  [mΩ''' : MeasurableSpace Ω'''] {μ''' : Measure Ω'''}
  [hG : MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Countable G]
  [Countable S] [MeasurableSpace S]
  [Countable T] [MeasurableSpace T]
variable {X : Ω → G} {Y : Ω' → G} {Z : Ω'' → G}
section multiDistance
open Filter Function MeasureTheory Measure ProbabilityTheory
variable {G : Type} [hG : MeasurableSpace G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def multiDist {m : ℕ} {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    (X : ∀ i, Ω i → G) : ℝ :=
  (ProbabilityTheory.entropy (fun x ↦ ∑ i, x i) (.pi (fun i ↦ (hΩ i).volume.map (X i)))) - (m:ℝ)⁻¹ * ∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_copy {m : ℕ} {Ω : Fin m → Type} {Ω' : Fin m → Type}
    (hΩ : ∀ i, MeasureSpace (Ω i)) (hΩ' : ∀ i, MeasureSpace (Ω' i))
    (X : ∀ i, Ω i → G) (X' : ∀ i, (Ω' i) → G)
    (hident : ∀ i, IdentDistrib (X i) (X' i)) :
    (multiDist hΩ X) = (multiDist hΩ' X') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  simp_rw [multiDist, IdentDistrib.entropy_congr (hident _), (hident _).map_eq]
variable [MeasurableSingletonClass G] [Countable G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MeasureTheory.Measure.map_of_pi {ι : Type} [Fintype ι]
    {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, α i → β i} (hf : ∀ i, Measurable (f i)) :
  map (fun x i => f i (x i)) (.pi μ) =
    Measure.pi (fun i => map (f i) (μ i)) := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
    have _inst2 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
    symm; apply pi_eq; intro E hE
    rw [map_apply (by fun_prop) (.univ_pi hE)]
    have : (fun x i ↦ f i (x i)) ⁻¹' Set.univ.pi E = Set.univ.pi (fun i ↦ (f i)⁻¹' (E i)) := by
      aesop
    simp only [this, pi_pi_set, Set.mem_univ, Finset.filter_true]
    congr! with i _
    rw [map_apply (by fun_prop) (hE i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_indep {m : ℕ} {Ω : Type} (hΩ : MeasureSpace Ω) [IsProbabilityMeasure hΩ.volume]
    {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X) :
    (multiDist (fun _ ↦ hΩ) X) = (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) - (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / m := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  simp only [multiDist, entropy, inv_mul_eq_div, sub_left_inj]
  congr 1
  rw [iIndepFun_iff_map_fun_eq_pi_map (by fun_prop)] at h_indep
  rw [← h_indep, Measure.map_map] <;> try fun_prop
  congr!
  ext ω
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_nonneg_of_indep [Finite G] {m : ℕ} {Ω : Type} (hΩ : MeasureSpace Ω)
    [IsProbabilityMeasure hΩ.volume] (X : Fin m → Ω → G) (hX : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X ℙ) :
    0 ≤ (multiDist (fun _ ↦ hΩ) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.finsum.{0,0,0}
  have _inst2 := @FiniteRange.ofConst.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst4 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  rw [multiDist_indep hΩ hX h_indep]
  have : IsProbabilityMeasure (ℙ : Measure Ω) := h_indep.isProbabilityMeasure
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, div_zero, sub_zero,
      ge_iff_le]
    erw [entropy_const]
  norm_num
  calc
    (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / m ≤ (∑ i : Fin m, (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume))) / m:= by
      gcongr with i
      convert max_entropy_le_entropy_sum (Finset.mem_univ i) hX h_indep
    _ = (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_nonneg [Finite G] {m : ℕ} {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    (hprob : ∀ i, IsProbabilityMeasure (ℙ : Measure (Ω i))) (X : ∀ i, Ω i → G)
    (hX : ∀ i, Measurable (X i)) :
    0 ≤ (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst2 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  obtain ⟨A, _, μA, Y, _, h_indep, hY⟩ := independent_copies' X hX (fun i => ℙ)
  convert multiDist_nonneg_of_indep ⟨μA⟩ Y (fun i => (hY i).1) h_indep using 1
  apply multiDist_copy
  exact fun i => (hY i).2.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_of_perm {m : ℕ} {Ω : Fin m → Type}
    (hΩ : ∀ i, MeasureSpace (Ω i)) (hΩprob : ∀ i, IsProbabilityMeasure (hΩ i).volume)
    (X : ∀ i, Ω i → G) (φ : Equiv.Perm (Fin m)) :
    (multiDist (fun i ↦ hΩ (φ i)) (fun i ↦ X (φ i))) = (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.finsum.{0,0,0}
  have _inst4 := @FiniteRange.ofConst.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst6 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  simp only [multiDist]
  refine congrArg₂ (fun a b : ℝ => a - (m : ℝ)⁻¹ * b) ?_ ?_
  · apply IdentDistrib.entropy_congr
    refine {
      aemeasurable_fst := by fun_prop
      aemeasurable_snd := by fun_prop
      map_eq := ?_
    }
    let sum := fun x : Fin m → G ↦ ∑ i, x i
    let perm := MeasurableEquiv.piCongrLeft (fun _ ↦ G) φ
    have perm_apply : ∀ (i : Fin m) (x : Fin m → G), perm x i = x (φ.symm i) := by
          intro i x
          simp only [perm]
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
          simp only [eq_rec_constant]
    have invar : sum ∘ perm = sum := by
      ext x
      rw [comp_apply]
      convert Finset.sum_bijective φ.symm φ.symm.bijective ?_ ?_
      · simp only [Finset.mem_univ, implies_true]
      intro i _
      rw [perm_apply i x]
    calc
      _ = Measure.map (sum ∘ perm) (.pi fun i ↦ .map (X (φ i)) ℙ) := by rw [invar]
      _ = Measure.map sum (.map perm (.pi fun i ↦ .map (X (φ i)) ℙ)) := by
        rw [Measure.map_map]
        · apply Finset.measurable_sum
          intro i _
          exact measurable_pi_apply i
        refine .of_eval ?_
        intro i
        have : (fun x : Fin m → G ↦ perm x i) = (fun x : Fin m → G ↦ x (φ.symm i)) := by
          ext x
          exact perm_apply i x
        rw [this]
        exact measurable_pi_apply ((Equiv.symm φ) i)
      _ = _ := by
        congr
        exact (MeasureTheory.measurePreserving_piCongrLeft (fun i ↦ .map (X i) ℙ) φ).map_eq
  convert Finset.sum_bijective φ (Equiv.bijective φ) ?_ ?_
  · simp only [Finset.mem_univ, implies_true]
  simp only [Finset.mem_univ, imp_self, implies_true]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev offDiag_sum {m : ℕ} (f : Fin m → Fin m → ℝ) := ∑ j, ∑ k, (if j = k then (0:ℝ) else f j k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_left {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    offDiag_sum (fun j _ ↦ f j) = (m - 1) * ∑ j, f j := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @FiniteRange.ofConst.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [Finset.mul_sum]
  congr! with j hj
  simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, zero_add,
    mul_eq_mul_right_iff]
  left
  have : Finset.filter (fun x ↦ ¬j = x)  Finset.univ = Finset.univ.erase j := by aesop
  rw [this, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin]
  convert Nat.cast_sub hm
  simp only [Nat.cast_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_right {m : ℕ} (hm : m ≥ 1) (f : Fin m → ℝ) :
    offDiag_sum (fun _ k ↦ f k) = (m - 1) * ∑ j, f j := by
  rw [← offDiag_sum_left hm f]
  convert Finset.sum_comm using 3 with j hj k hk
  aesop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_const {m : ℕ} (hm : m ≥ 1) (c : ℝ) :
    offDiag_sum (m:=m) (fun _ _ ↦ c) = m * (m - 1) * c := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @FiniteRange.ofConst.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  rw [offDiag_sum_left hm (fun j => c)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_add {m : ℕ} (f g : Fin m → Fin m → ℝ) :
    offDiag_sum (fun j k ↦ f j k + g j k) = offDiag_sum f + offDiag_sum g := by
  convert Finset.sum_add_distrib with j _
  convert Finset.sum_add_distrib using 2 with k _
  by_cases h: j = k
  all_goals simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_sub {m : ℕ} (f g : Fin m → Fin m → ℝ) :
    offDiag_sum (fun j k ↦ f j k - g j k) = offDiag_sum f - offDiag_sum g := by
  convert Finset.sum_sub_distrib .. with j _
  convert Finset.sum_sub_distrib .. using 2 with k _
  by_cases h: j = k
  all_goals simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_div {m : ℕ} (f : Fin m → Fin m → ℝ) (c : ℝ) :
    offDiag_sum (fun j k ↦ f j k / c) = offDiag_sum f / c := by
  convert (Finset.sum_div _ _ _).symm with j _
  convert (Finset.sum_div _ _ _).symm using 2 with k _
  by_cases h: j = k
  all_goals simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_mul_sum {m : ℕ} (f : Fin m → Fin m → ℝ) (c : ℝ) :
    offDiag_sum (fun j k ↦ c * f j k) = c * offDiag_sum f := by
  convert (Finset.mul_sum _ _ _).symm with j _
  convert (Finset.mul_sum _ _ _).symm using 2 with k _
  by_cases h: j = k
  all_goals simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma offDiag_sum_le {m : ℕ} (f g : Fin m → Fin m → ℝ) (h : ∀ j k, j ≠ k → f j k ≤ g j k) :
    offDiag_sum f ≤ offDiag_sum g := by
  apply Finset.sum_le_sum; intro j _
  apply Finset.sum_le_sum; intro k _
  by_cases hjk : j = k
  · simp [hjk]
  simp [hjk, h j k hjk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_I_indep {m : ℕ} (hm : m ≥ 1) {Ω : Type} (hΩ : MeasureSpace Ω)
    [IsProbabilityMeasure (hΩ.volume)] (X : Fin m → Ω → G) (h_indep : iIndepFun X)
    (hmes : ∀ j, Measurable (X j)) (hfin : ∀ j, FiniteRange (X j)) :
    ∑ j, ∑ k, (if j = k then (0:ℝ) else (rdist (X j) (-X k) (MeasureTheory.volume) (MeasureTheory.volume))) ≤ m * (m - 1) * (multiDist (fun _ ↦ hΩ) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @FiniteRange.neg.{0,0}
  have _inst5 := @FiniteRange.finsum.{0,0,0}
  have _inst6 := @FiniteRange.ofConst.{0,0}
  have _inst7 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have claim1 {j k : Fin m} (h: j ≠ k) : (ProbabilityTheory.entropy (X j + X k) (MeasureTheory.volume)) ≤ (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) := by
    set S := ∑ i ∈ {j,k}ᶜ, X i
    have : ∑ i, X i = X j + X k + S := by
      rw [←Finset.sum_compl_add_sum {j,k} _, add_comm]
      congr
      simp [h]
    rw [this]
    have _jk := FiniteRange.add (X j) (X k)
    apply (le_max_left _ _).trans (max_entropy_le_entropy_add _ _ _)
    · exact Measurable.add (hmes j) (hmes k)
    · have : ∀ i ∈ ({j,k}: Finset (Fin m))ᶜ, Measurable (X i) := by
        intro i _; exact hmes i
      convert Finset.measurable_sum _ this with ω
      simp only [Finset.sum_apply,S]
    set s : Fin 2 → Finset (Fin m) := ![{j,k}, {j,k}ᶜ]
    set γ : Fin 2 → Type := fun _ ↦ G
    set ϕ : (j:Fin 2) → (({ x // x ∈ s j } → G) → γ j) := fun _ x ↦ ∑ i, x i
    have hϕ: ∀ a : Fin 2, Measurable (ϕ a) := by
      intro _
      convert Finset.measurable_sum _ _ with ω
      · simp [γ]
        infer_instance
      measurability
    have h_disjoint: Set.univ.PairwiseDisjoint s := by
      simp [Set.PairwiseDisjoint, Set.Pairwise, Fin.forall_fin_two, Function.onFun, s]
    have hneq : (0:Fin 2) ≠ (1:Fin 2) := by norm_num
    replace h_indep := (h_indep.finsets_comp s h_disjoint hmes ϕ hϕ).indepFun hneq
    simp [s,ϕ] at h_indep
    convert h_indep with ω ω
    · calc
        _ = ∑ i ∈ {j,k}, X i ω := by simp [Finset.sum_pair h]
        _ = _ := by
          convert (Finset.sum_attach _ _).symm
          simp
    simp only [Finset.sum_apply,S]
    exact (Finset.sum_attach _ _).symm
  have claim2 (j k : Fin m) (h: j ≠ k) : (rdist (X j) (-X k) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) - ((ProbabilityTheory.entropy (X j) (MeasureTheory.volume)) + (ProbabilityTheory.entropy (X k) (MeasureTheory.volume))) / 2 := by
    rw [IndepFun.rdist_eq _ (hmes j) _]
    · simp only [sub_neg_eq_add, tsub_le_iff_right, entropy_neg (hmes k)]
      convert claim1 h using 1
      ring
    · exact (h_indep.indepFun h).neg_right
    exact (hmes k).neg
  calc
    _ ≤ offDiag_sum (fun j k ↦ ((ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) - ((ProbabilityTheory.entropy (X j) (MeasureTheory.volume)) + (ProbabilityTheory.entropy (X k) (MeasureTheory.volume))) / 2)) := offDiag_sum_le _ _ claim2
    _ = m * (m - 1) * (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) - ((m - 1) * ∑ j, (ProbabilityTheory.entropy (X j) (MeasureTheory.volume)) + (m - 1) * ∑ j, (ProbabilityTheory.entropy (X j) (MeasureTheory.volume))) / 2 := by
      rw [offDiag_sum_sub, offDiag_sum_div, offDiag_sum_add, offDiag_sum_const hm,
        offDiag_sum_left hm, offDiag_sum_right hm]
    _ = m * (m - 1) * (multiDist (fun _ ↦ hΩ) X) := by
      rw [multiDist_indep hΩ hmes h_indep, mul_sub ((m:ℝ) * (m - 1 : ℝ)) _ _]
      congr
      field_simp
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_I {m : ℕ} (hm : m ≥ 1) {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    {X : ∀ i, Ω i → G} (hmes : ∀ j, Measurable (X j))
    (hprob : ∀ j, IsProbabilityMeasure (hΩ j).volume) (hfin : ∀ j, FiniteRange (X j)) :
    ∑ j, ∑ k, (if j = k then (0:ℝ) else (rdist (X j) (-X k) (MeasureTheory.volume) (MeasureTheory.volume))) ≤ m * (m - 1) * (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @FiniteRange.sub.{0,0}
  have _inst4 := @FiniteRange.neg.{0,0}
  have _inst5 := @FiniteRange.finsum.{0,0,0}
  have _inst6 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  obtain ⟨Ω', mΩ', μ', X', hμ', h_indep, hX'⟩
    := independent_copies'_finiteRange X hmes (fun i => ℙ)
  convert multidist_ruzsa_I_indep hm ⟨μ'⟩ X' h_indep (fun i ↦ (hX' i).1) (fun i ↦ (hX' i).2.2)
    using 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hjk : j = k
    · simp only [hjk, ite_true]
    simp only [hjk, ite_false]
    exact (hX' j).2.1.symm.rdist_congr <| (hX' k).2.1.symm.comp measurable_neg
  apply congrArg (fun r : ℝ => (m : ℝ) * ((m : ℝ) - 1) * r)
  apply multiDist_copy
  intro i
  exact (hX' i).2.1.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_II {m : ℕ} (hm : m ≥ 2) {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    (hprob : ∀ i, IsProbabilityMeasure (hΩ i).volume) (X : ∀ i, Ω i → G)
    (hmes : ∀ i, Measurable (X i)) (hfin : ∀ i, FiniteRange (X i)) :
    ∑ j, (rdist (X j) (X j) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * m * (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @FiniteRange.sub.{0,0}
  have _inst3 := @FiniteRange.neg.{0,0}
  have _inst4 := @FiniteRange.finsum.{0,0,0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have claim (j k: Fin m) (hjk: j ≠ k) : (rdist (X j) (X j) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * (rdist (X j) (- X k) (MeasureTheory.volume) (MeasureTheory.volume)) := calc
    _ ≤ (rdist (X j) (- X k) (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist (-X k) (X j) (MeasureTheory.volume) (MeasureTheory.volume)) := rdist_triangle (hmes j) (hmes k).neg (hmes j)
    _ = (rdist (X j) (- X k) (MeasureTheory.volume) (MeasureTheory.volume)) + (rdist (X j) (-X k) (MeasureTheory.volume) (MeasureTheory.volume)) := by congr 1; apply rdist_symm
    _ = 2 * (rdist (X j) (- X k) (MeasureTheory.volume) (MeasureTheory.volume)) := by ring
  replace claim := offDiag_sum_le _ _ claim
  have hm' : m ≥ 1 := by linarith
  have claim2 : offDiag_sum (fun j k ↦ (rdist (X j) (- X k) (MeasureTheory.volume) (MeasureTheory.volume))) ≤ m * (m - 1) * (multiDist hΩ X) :=
    multidist_ruzsa_I hm' _ hmes hprob hfin
  rw [offDiag_sum_left hm', offDiag_mul_sum] at claim
  have : (m:ℝ) - 1 > 0 := by
    have : (m:ℝ) ≥ 2 := by simp [hm]
    linarith
  calc
    _ = (m - 1 : ℝ)⁻¹ * (m - 1) * ∑ j, (rdist (X j) (X j) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      field_simp [this]
    _ ≤ (m - 1 : ℝ)⁻¹ * 2 * offDiag_sum fun j k ↦ (rdist (X j) (-X k) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      rw [mul_assoc, mul_assoc]
      gcongr
    _ ≤ (m - 1 : ℝ)⁻¹ * 2 * (m * (m - 1) * (multiDist hΩ X)) := by gcongr
    _ = 2 * m * (multiDist hΩ X) := by field_simp [this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_III' {m : ℕ} (hm : m ≥ 2) {Ω : Type} {hΩ : MeasureSpace Ω}
    {X : Fin (m + 1) → Ω → G} (hmes : ∀ i, Measurable (X i))
    (hident : ∀ j k, IdentDistrib (X j) (X k)) (hindep : iIndepFun X)
    (hfin : ∀ i, FiniteRange (X i)) [IsProbabilityMeasure (ℙ : Measure Ω)] (i₀ : Fin m) :
    (multiDist (fun _ ↦ hΩ) (Fin.init X)) ≤ m * (rdist (X i₀.castSucc) (X i₀.castSucc) (MeasureTheory.volume) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst4 := @FiniteRange.sub.{0,0}
  have _inst5 := @FiniteRange.neg.{0,0}
  have _inst6 := @FiniteRange.finsum.{0,0,0}
  have _inst7 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  set m' : Fin (m + 1) := Fin.last _
  set X₀ := X m'
  set S := ∑ i : Fin m, X i.castSucc
  have hent (i : Fin (m + 1)) : (ProbabilityTheory.entropy (X i) (MeasureTheory.volume)) = (ProbabilityTheory.entropy X₀ (MeasureTheory.volume)) := (hident _ _).entropy_congr
  have hind' (i : Fin m) : IndepFun (X i.castSucc) X₀ ℙ := hindep.indepFun <| by simp [m']
  have hind_S : IndepFun S X₀ ℙ := by
    set s : Finset (Fin (m + 1)) := .Iio m'
    set s' : Finset (Fin (m + 1)) := {m'}
    have h_disjoint : Disjoint s s' := by aesop
    have hm': m' ∈ s' := Finset.mem_singleton.mpr rfl
    let φ (x : s → G) : G := ∑ i, x i
    let φ' (x : s' → G) : G := x ⟨m', hm'⟩
    have hφ : Measurable φ := by fun_prop
    have hφ' : Measurable φ' := by fun_prop
    convert hindep.finsets_comp' h_disjoint hmes hφ hφ' with ω
    simp only [Finset.sum_apply, Finset.univ_eq_attach, s.sum_attach (X · ω), S, φ]
    exact Fin.sum_univ_castSucc' (X · ω)
  have hmes_S : Measurable S := by fun_prop
  calc
    _ = (ProbabilityTheory.entropy S (MeasureTheory.volume)) - (∑ i : Fin m, (ProbabilityTheory.entropy (X i.castSucc) (MeasureTheory.volume)))/m :=
       multiDist_indep _ (X := Fin.init X) (by simp [Fin.init]; fun_prop) <|
         (hindep.precomp <| Fin.castSucc_injective m:)
    _ ≤ (ProbabilityTheory.entropy (-X₀ + S) (MeasureTheory.volume)) - (∑ i : Fin m, (ProbabilityTheory.entropy (X i.castSucc) (MeasureTheory.volume)))/m := by
      gcongr
      rw [neg_add_eq_sub]
      exact (le_max_left _ _).trans (max_entropy_le_entropy_sub hmes_S (hmes _) hind_S)
    _ = ((ProbabilityTheory.entropy (-X₀ + S) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (-X₀) (MeasureTheory.volume))) - (∑ i : Fin m, (ProbabilityTheory.entropy (X i.castSucc) (MeasureTheory.volume)))/m + (ProbabilityTheory.entropy (-X₀) (MeasureTheory.volume)) := by abel
    _ ≤ ∑ i : Fin m, ((ProbabilityTheory.entropy (-X₀ + X i.castSucc) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (-X₀) (MeasureTheory.volume)))
        - (∑ i : Fin m, (ProbabilityTheory.entropy (X i.castSucc) (MeasureTheory.volume))) / m + (ProbabilityTheory.entropy (-X₀) (MeasureTheory.volume)) := by
      gcongr
      set Y : Fin (m + 1) → Ω → G := fun i ↦ if (i = m') then - X₀ else X i
      have hYfin (i : Fin (m + 1)) : FiniteRange (Y i) := by
        by_cases h : i = m' <;> simp [Y, h]
        all_goals infer_instance
      have hYfin (i : Fin (m + 1)) : Measurable (Y i) := by
        by_cases h : i = m' <;> simp [Y, h]
        · exact (hmes _).neg
        · exact hmes i
      have : (ProbabilityTheory.entropy (Y m' + ∑ i < m', Y i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (Y m') (MeasureTheory.volume)) ≤ ∑ i < m', ((ProbabilityTheory.entropy (Y m' + Y i) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (Y m') (MeasureTheory.volume))) := by
        apply kvm_ineq_I Finset.notMem_Iio_self hYfin _
        set f : Fin (m + 1) → G → G := fun i g ↦ if i = m' then -g else g
        convert iIndepFun.comp hindep f _ with i
        · ext ω
          by_cases h : i = m' <;> simp [f, h, Y, X₀]
        intro i
        by_cases h : i = m' <;> simp [f, h]
        all_goals measurability
      convert! this using 1
      · congr
        · simp [Y, X₀]
        · convert Fin.sum_univ_castSucc' Y using 2 with i _
          have : i.castSucc ≠ m' := by simp [m']
          simp [Y, this]
        simp [Y,X₀]
      rw [← Fin.sum_univ_castSucc' _]
      congr; ext i
      have : i.castSucc ≠ m' := by simp [m']
      congr
      all_goals simp [Y,this,X₀]
    _ = ∑ i : Fin m, (rdist (X i.castSucc) X₀ (MeasureTheory.volume) (MeasureTheory.volume)) - (∑ i : Fin m, (ProbabilityTheory.entropy X₀ (MeasureTheory.volume)))/m + (ProbabilityTheory.entropy (-X₀) (MeasureTheory.volume)) := by
      congr 2
      · apply Finset.sum_congr rfl
        intro i _
        rw [(hind' i).rdist_eq (hmes _) (hmes _), hent, entropy_neg (hmes _), neg_add_eq_sub]
        linarith
      congr 1; apply Finset.sum_congr rfl
      intro i _; exact hent _
    _ = ∑ i : Fin m, (rdist (X i.castSucc) X₀ (MeasureTheory.volume) (MeasureTheory.volume)) := by simp [X₀, entropy_neg (hmes _)]; field_simp; ring
    _ = ∑ i : Fin m, (rdist (X i₀.castSucc) (X i₀.castSucc) (MeasureTheory.volume) (MeasureTheory.volume)) := by
      congr; ext i
      exact (hident _ _).rdist_congr (hident _ _)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_III {m : ℕ} (hm : m ≥ 2) {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    (X : ∀ i, Ω i → G) (hident : ∀ j k, IdentDistrib (X j) (X k)) (hmes : ∀ i, Measurable (X i))
    (hprob : ∀ i, IsProbabilityMeasure (hΩ i).volume) (hfin : ∀ i, FiniteRange (X i)) (i₀ : Fin m) :
    (multiDist hΩ X) ≤ m * (rdist (X i₀) (X i₀) (MeasureTheory.volume) (MeasureTheory.volume)) := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst2 := @FiniteRange.ofConst.{0,0}
    have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
    have hmnon: NeZero m := by rw [neZero_iff]; linarith
    obtain ⟨Ω', mΩ', μ', X', hμ', h_indep, hX'⟩
      := independent_copies'_finiteRange (fun (i : Fin (m + 1)) ↦ X 0) (fun _ ↦ hmes 0) (fun i => ℙ)
    let hΩ' : MeasureSpace Ω' := ⟨μ'⟩
    have hident' (j k : Fin (m + 1)) : IdentDistrib (X' j) (X' k) :=
      (hX' j).2.1.trans (hX' k).2.1.symm
    have hfin' (j : Fin (m + 1)) : FiniteRange (X' j) := (hX' j).2.2
    have hmes' (j : Fin (m + 1)) : Measurable (X' j) := (hX' j).1
    convert multidist_ruzsa_III' hm hmes' hident' h_indep hfin' i₀ using 1
    · apply multiDist_copy
      intro i
      exact (hident i 0).trans (hX' _).2.1.symm
    congr 1
    apply IdentDistrib.rdist_congr
    all_goals exact (hident i₀ 0).trans (hX' _).2.1.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_ruzsa_IV {m : ℕ} (hm : m ≥ 2) {Ω : Type} [MeasureSpace Ω] (X : Fin m → Ω → G)
    (h_indep : iIndepFun X) (hmes : ∀ i, Measurable (X i)) [IsProbabilityMeasure (ℙ : Measure Ω)]
    (hfin : ∀ i, FiniteRange (X i)) :
    (rdist (∑ i, X i) (- ∑ i, X i) (MeasureTheory.volume) (MeasureTheory.volume)) ≤ 2 * (multiDist (fun _ ↦ inferInstance) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofPair.{0,0,0}
  have _inst2 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst3 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst5 := @FiniteRange.sub.{0,0}
  have _inst6 := @FiniteRange.neg.{0,0}
  have _inst7 := @FiniteRange.finsum.{0,0,0}
  have _inst8 := @FiniteRange.ofConst.{0,0}
  have _inst9 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst10 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  set mS₂ : Fin 2 × Fin m → MeasurableSpace G := fun _ ↦ inferInstance
  set mΩ₂ : (i : Fin 2 × Fin m) → MeasurableSpace Ω := fun _ ↦ inferInstance
  obtain ⟨Ω', hΩ', μ', X', hprob', h_indep', hX'⟩ :=
    independent_copies'_finiteRange (mS := mS₂) (mΩ := mΩ₂) (fun i ↦ (X i.2)) (fun i ↦ hmes i.2)
      (fun _ ↦ volume)
  have hX'meas i := (hX' i).1
  let hΩ' : MeasureSpace Ω' := ⟨μ'⟩
  set W₀ := ∑ i, X' (0, i)
  set W₁ := ∑ i, X' (1, i)
  have hW_ident (a: Fin 2) : IdentDistrib (∑ i, X' (a, i)) (∑ i, X i) := by
    have : IdentDistrib (fun ω i ↦ X' (a, i) ω) (fun ω i ↦ X i ω) := by
      refine IdentDistrib.iprodMk ?_ hprob' inferInstance ?_ h_indep
      · intro i; exact (hX' (a,i)).2.1
      exact h_indep'.precomp (Prod.mk_right_injective a)
    convert IdentDistrib.comp this (u := fun x ↦ ∑ i, x i) (by measurability)
    all_goals ext ω; simp
  have hW₀_ident : IdentDistrib W₀ (∑ i, X i) := hW_ident 0
  have hW₁_ident : IdentDistrib W₁ (∑ i, X i) := hW_ident 1
  have hW₀_mes : Measurable W₀ := by fun_prop
  have hW₁_mes : Measurable W₁ := by fun_prop
  have hW₀W₁ : (ProbabilityTheory.entropy W₁ (MeasureTheory.volume)) = (ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) := (hW₁_ident.trans hW₀_ident.symm).entropy_congr
  have hfin' (i : Fin 2 × Fin m) : FiniteRange (X' i) := (hX' i).2.2
  have hmes' (i : Fin 2 × Fin m) : Measurable (X' i) := (hX' i).1
  have claim (a b : Fin m) (hab : a ≠ b) : (ProbabilityTheory.entropy (W₀ + W₁) (MeasureTheory.volume)) ≤ 3 * (ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X a) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X b) (MeasureTheory.volume)) := by
    set W₀' := ∑ i ∈ Finset.univ.erase a, X' (0, i)
    set W₁' := ∑ i ∈ Finset.univ.erase b, X' (1, i)
    have hW₀' : W₀ = W₀' + X' (0, a) := (Finset.sum_erase_add _ _ (Finset.mem_univ a)).symm
    have hW₁' : W₁ = X' (1, b) + W₁' := by
      rw [add_comm]
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ b)).symm
    have hW₀'_mes : Measurable W₀' := by fun_prop
    have hW₁'_mes : Measurable W₁' := by fun_prop
    have h1a : (ProbabilityTheory.entropy (W₀' + X' (0,a)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) := by rw [hW₀']
    have h1b : (ProbabilityTheory.entropy (W₀ + W₁) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (W₀' + X' (0, a) + W₁) (MeasureTheory.volume)) := by rw [hW₀']
    have h1c : (ProbabilityTheory.entropy (X' (1, b) + W₁') (MeasureTheory.volume)) = (ProbabilityTheory.entropy W₁ (MeasureTheory.volume)) := by rw [hW₁']
    have h1d : (ProbabilityTheory.entropy (X' (0, a) + W₁) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X' (0, a) + X' (1, b) + W₁') (MeasureTheory.volume)) := by rw [hW₁', add_assoc]
    have h2a : (ProbabilityTheory.entropy (X' (0,a)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X a) (MeasureTheory.volume)) := by apply IdentDistrib.entropy_congr (hX' (0,a)).2.1
    have h2b : (ProbabilityTheory.entropy (X' (1, b)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X b) (MeasureTheory.volume)) := by apply IdentDistrib.entropy_congr (hX' (1, b)).2.1
    have h2c : (ProbabilityTheory.entropy (X' (0, a) + X' (1, b)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X a + X b) (MeasureTheory.volume)) := by
      apply IdentDistrib.entropy_congr
      apply (hX' (0,a)).2.1.add (hX' (1, b)).2.1
      · apply h_indep'.indepFun; simp
      apply h_indep.indepFun; simp [hab]
    have h2d: (ProbabilityTheory.entropy (X' (0, a) + X' (0, b)) (MeasureTheory.volume)) = (ProbabilityTheory.entropy (X a + X b) (MeasureTheory.volume)) := by
      apply IdentDistrib.entropy_congr
      apply (hX' (0,a)).2.1.add (hX' (0, b)).2.1
      · apply h_indep'.indepFun; simp [hab]
      apply h_indep.indepFun; simp [hab]
    have h3: (ProbabilityTheory.entropy (X a + X b) (MeasureTheory.volume)) ≤ (ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) := by
      set W := ∑ i ∈ {a, b}ᶜ, X' (0, i)
      have : W₀ = X' (0, a) + X' (0, b) + W := by
        rw [add_comm]
        convert (Finset.sum_compl_add_sum {a, b} (fun a ↦ X' (0,a))).symm using 2
        simp [hab]
      rw [this, ←h2d]
      have _fr := FiniteRange.add (X' (0,a)) (X' (0,b))
      apply (le_max_left _ _).trans (max_entropy_le_entropy_add _ _ _)
      · fun_prop
      · fun_prop
      set S : Finset (Fin 2 × Fin m) := {(0,a), (0, b)}
      set ι : Fin m ↪ Fin 2 × Fin m := Function.Embedding.sectR (0:Fin 2) (Fin m)
      set S' : Finset (Fin 2 × Fin m) := Finset.map ι {a, b}ᶜ
      have hab' : ((0:Fin 2),a) ≠ (0, b) := by simp [hab]
      have h_disjoint : Disjoint S S' := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h; simp [S,S',ι] at h ⊢; tauto
      set φ : (S → G) → G := fun x ↦ ∑ i, x i
      set φ' : (S' → G) → G := fun x ↦ ∑ i, x i
      have hφ : Measurable φ := by
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      have hφ' : Measurable φ' := by
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      convert! iIndepFun.finsets_comp' h_disjoint h_indep' hmes' hφ hφ' using 1
      · ext ω
        simp only [Fin.isValue, Pi.add_apply, Finset.univ_eq_attach, φ]
        rw [Finset.sum_attach S (fun i ↦ X' i ω), Finset.sum_pair hab']
      ext ω
      simp only [Finset.sum_apply, Finset.univ_eq_attach, W, φ']
      rw [Finset.sum_attach S' (fun i ↦ X' i ω)]
      simp only [S', Finset.sum_map]
      congr
    have h4a : (ProbabilityTheory.entropy (W₀' + X' (0, a) + W₁) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (W₀' + X' (0, a)) (MeasureTheory.volume)) ≤ (ProbabilityTheory.entropy (X' (0, a) + W₁) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (0,a)) (MeasureTheory.volume)) := by
      apply kaimanovich_vershik _ hW₀'_mes (hmes' (0,a)) hW₁_mes
      set S : Fin 3 → Finset (Fin 2 × Fin m) :=
        fun i ↦ match i with
        | 0 => Finset.map (Function.Embedding.sectR (0:Fin 2) (Fin m)) (Finset.univ.erase a)
        | 1 => {(0,a)}
        | 2 => Finset.map (Function.Embedding.sectR (1:Fin 2) (Fin m)) Finset.univ
      have h_disjoint01 : Disjoint (S 0) (S 1) := by
        rw [Finset.disjoint_iff_ne]
        intro (i, b) hb (j, c) hc
        simp only [Fin.isValue, Finset.map_erase, Embedding.sectR_apply, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, not_and, Finset.mem_map, Finset.mem_univ, true_and, exists_eq_right,
          Finset.mem_singleton, S] at hb hc ⊢
        intro _
        have := hb.1 (hb.2.symm)
        rwa [hc.2]
      have h_disjoint02 : Disjoint (S 0) (S 2) := by
        rw [Finset.disjoint_iff_ne]
        intro (i, b) hb (j, c) hc
        simp [S] at hb hc ⊢
        simp [←hb.2, ←hc]
      have h_disjoint12 : Disjoint (S 1) (S 2) := by
        rw [Finset.disjoint_iff_ne]
        intro (i, b) hb (j, c) hc
        simp [S] at hb hc ⊢
        simp [hb.1, ←hc]
      have h_disjoint : Set.PairwiseDisjoint Set.univ S := by
        rw [Set.PairwiseDisjoint, Set.Pairwise]
        simp_rw [Fin.forall_fin_three]
        simp [h_disjoint01, h_disjoint01.symm, h_disjoint02, h_disjoint02.symm, h_disjoint12,
          h_disjoint12.symm]
      set φ : (j:Fin 3) → ((i:S j) → G) → G := fun j x ↦ ∑ i, x i
      have hφ (j:Fin 3) : Measurable (φ j) := by
        simp only [Finset.univ_eq_attach, φ]
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      convert! iIndepFun.finsets_comp S h_disjoint h_indep' hmes' φ hφ using 1
      ext j ω
      fin_cases j <;> simp [φ, Finset.sum_attach _ (fun i ↦ X' i ω), S, W₁, W₀']
    have h4b :
        (ProbabilityTheory.entropy (X' (0, a) + X' (1, b) + W₁') (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (0, a) + X' (1, b)) (MeasureTheory.volume))
          ≤ (ProbabilityTheory.entropy (X' (1, b) + W₁') (MeasureTheory.volume)) - (ProbabilityTheory.entropy (X' (1, b)) (MeasureTheory.volume)) := by
      apply kaimanovich_vershik _ (hmes' (0,a)) (hmes' (1, b)) hW₁'_mes
      set S : Fin 3 → Finset (Fin 2 × Fin m) :=
        fun i ↦ match i with
        | 0 => {(0,a)}
        | 1 => {(1, b)}
        | 2 => Finset.map (Function.Embedding.sectR (1:Fin 2) (Fin m)) (Finset.univ.erase b)
      have h_disjoint01 : Disjoint (S 0) (S 1) := by
        rw [Finset.disjoint_iff_ne]
        intro (i, b) hb (j, c) hc
        simp [S] at hb hc ⊢
        simp [hb.1, hc.1]
      have h_disjoint02 : Disjoint (S 0) (S 2) := by
        rw [Finset.disjoint_iff_ne]
        intro (i, b) hb (j, c) hc
        simp [S] at hb hc ⊢
        simp [hb.1, ←hc.2]
      have h_disjoint12 : Disjoint (S 1) (S 2) := by
        rw [Finset.disjoint_iff_ne]
        intro (i,d) hd (j, c) hc
        simp only [Fin.isValue, Finset.map_erase, Embedding.sectR_apply, Finset.mem_singleton,
          Prod.mk.injEq, Finset.mem_erase, ne_eq, not_and, Finset.mem_map, Finset.mem_univ,
          true_and, exists_eq_right, S] at hd hc ⊢
        intro _
        replace hc := hc.1 hc.2.symm
        contrapose! hc
        rw [←hc, hd.2]
      have h_disjoint : Set.PairwiseDisjoint Set.univ S := by
        rw [Set.PairwiseDisjoint, Set.Pairwise]
        simp_rw [Fin.forall_fin_three]
        simp [h_disjoint01, h_disjoint01.symm, h_disjoint02, h_disjoint02.symm, h_disjoint12,
          h_disjoint12.symm]
      set φ : (j:Fin 3) → ((i:S j) → G) → G := fun j x ↦ ∑ i, x i
      have hφ (j:Fin 3) : Measurable (φ j) := by
        simp only [Finset.univ_eq_attach, φ]
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      convert! iIndepFun.finsets_comp S h_disjoint h_indep' hmes' φ hφ using 1
      ext j ω
      fin_cases j <;> simp [φ, Finset.sum_attach _ (fun i ↦ X' i ω), S, W₁']
    linarith
  replace claim := offDiag_sum_le _ _ claim
  have hm' : m ≥ 1 := by linarith
  rw [offDiag_sum_sub, offDiag_sum_sub, offDiag_mul_sum, offDiag_sum_const hm',
    offDiag_sum_const hm', offDiag_sum_left hm', offDiag_sum_right hm'] at claim
  have claim2 : m * (m - 1) * (ProbabilityTheory.entropy (W₀+W₁) (MeasureTheory.volume)) - m*(m - 1)*(ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) ≤
    2 * m*(m - 1)*(ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) - 2 * (m - 1) * ∑ j, (ProbabilityTheory.entropy (X j) (MeasureTheory.volume)) := by linarith
  have hpos : (m:ℝ) * (m - 1) > 0 := by
    have : (0 : ℝ) < m - 1 := by simp; linarith
    positivity
  apply le_of_mul_le_mul_left _ hpos
  convert! claim2 using 1
  · rw [← mul_sub_left_distrib]; congr
    have hW₁_ident' : IdentDistrib (-W₁) (-∑ i, X i) := hW₁_ident.comp (u := (-·)) (by fun_prop)
    rw [IdentDistrib.rdist_congr hW₀_ident.symm hW₁_ident'.symm, IndepFun.rdist_eq _ hW₀_mes _]
    · simp only [sub_neg_eq_add]
      rw [entropy_neg hW₁_mes]
      linarith
    · set S : Finset (Fin 2 × Fin m) := .map (.sectR (0:Fin 2) (Fin m)) .univ
      set S' : Finset (Fin 2 × Fin m) := .map (.sectR (1:Fin 2) (Fin m)) .univ
      have h_disjoint : Disjoint S S' := by
        rw [Finset.disjoint_iff_ne]
        intro (i,a) ha (j, b) hb
        simp [S,S'] at ha hb ⊢
        simp [← ha, ←hb]
      set φ : (S → G) → G := fun x ↦ ∑ i, x i
      set φ' : (S' → G) → G := fun x ↦ - ∑ i, x i
      have hφ : Measurable φ := by
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      have hφ' : Measurable φ' := by
        apply Measurable.neg
        apply Finset.measurable_sum
        intro i _; exact measurable_pi_apply i
      convert! iIndepFun.finsets_comp' h_disjoint h_indep' hmes' hφ hφ' using 1
      · ext ω
        simp only [Finset.sum_apply, Finset.univ_eq_attach, W₀, φ]
        rw [Finset.sum_attach S (fun i ↦ X' i ω)]
        simp [S]
      ext ω
      simp only [Finset.univ_eq_attach, W₁, φ']
      rw [Finset.sum_attach S' (fun i ↦ X' i ω)]
      simp [S']
    exact Measurable.neg hW₁_mes
  rw [multiDist_indep _ hmes h_indep]
  have : (ProbabilityTheory.entropy (∑ i, X i) (MeasureTheory.volume)) = (ProbabilityTheory.entropy W₀ (MeasureTheory.volume)) := by
    apply IdentDistrib.entropy_congr
    exact hW₀_ident.symm
  rw [this]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multidist_eq_zero [Finite G] {m : ℕ} (hm : m ≥ 2) {Ω : Fin m → Type}
    (hΩ : ∀ i, MeasureSpace (Ω i)) (hprob : ∀ i, IsProbabilityMeasure (hΩ i).volume)
    (X : ∀ i, Ω i → G) (hvanish : (multiDist hΩ X) = 0) (hmes : ∀ i, Measurable (X i))
    (hfin : ∀ i, FiniteRange (X i)) (i) :
    ∃ (H : AddSubgroup G) (U : Ω i → G), Measurable U ∧ IsUniform H U ∧ (rdist (X i) U (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.sub.{0,0}
  have _inst2 := @FiniteRange.finsum.{0,0,0}
  have _inst3 := @FiniteRange.ofConst.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have vanish : ∑ j, (rdist (X j) (X j) (MeasureTheory.volume) (MeasureTheory.volume)) = 0 := by
    apply le_antisymm
    · have := multidist_ruzsa_II hm hΩ hprob X hmes hfin
      simpa [hvanish] using this
    apply Finset.sum_nonneg
    intro j _; exact rdist_nonneg (hmes j) (hmes j)
  rw [Finset.sum_eq_zero_iff_of_nonneg ?_] at vanish
  swap
  · intro j _; exact rdist_nonneg (hmes j) (hmes j)
  replace vanish :=
    exists_isUniform_of_rdist_eq_zero (hmes i) (hmes i) <| vanish i <| Finset.mem_univ i
  obtain ⟨H, U, U_mes, U_unif, hdist, hdist'⟩ := vanish
  exact ⟨H, U, U_mes, U_unif, hdist⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable
def condMultiDist {m : ℕ} {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i)) {S : Type} [Fintype S]
    (X : ∀ i, Ω i → G) (Y : ∀ i, Ω i → S) : ℝ :=
  ∑ ω : Fin m → S,
    (∏ i, volume.real (Y i ⁻¹' {ω i})) * (multiDist (fun i ↦ ⟨cond (hΩ i).volume (Y i ⁻¹' {ω i})⟩) X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem condMultiDist_of_inj {G : Type} [hG : MeasurableSpace G] [AddCommGroup G] {m : ℕ}
    {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i)) {S : Type} [Fintype S] {T : Type}
    [Fintype T] (X : ∀ i, Ω i → G) (Y : ∀ i, Ω i → S) {f : S → T} (hf : Injective f) :
    (condMultiDist hΩ X (fun i ↦ f ∘ (Y i))) = (condMultiDist hΩ X (fun i ↦ Y i)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofCompLeft.{0,0,0}
  have _inst2 := @FiniteRange.ofCompRight.{0,0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  set e : (Fin m → S) → (Fin m → T) := fun y ↦ f ∘ y
  convert! (Fintype.sum_of_injective e (Injective.comp_left hf) ?_ ?_ _ _).symm
  · intro z hz
    convert zero_mul ?_
    rw [Finset.prod_eq_zero_iff]
    simp only [Set.mem_range, not_exists, e] at hz
    contrapose! hz
    have : ∀ i, ∃ yi, f yi = z i := by
      intro i
      replace hz := hz i (Finset.mem_univ i)
      contrapose! hz
      have : f ∘ Y i ⁻¹' {z i} = ∅ := by aesop
      simp [this]
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice this
    use y
    aesop
  intro s
  have hp (i : Fin m) : (f ∘ Y i) ⁻¹' {e s i} = Y i ⁻¹' {s i} := by
    ext x
    simp [e, hf.eq_iff]
  simp only [hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem condMultiDist_of_const {G : Type} [hG : MeasurableSpace G] [AddCommGroup G] {m : ℕ}
    {Ω : Fin m → Type} [hΩ : ∀ i, MeasureSpace (Ω i)] [∀ i, IsProbabilityMeasure (hΩ i).volume]
    {S : Type} [Fintype S] (c : Fin m → S) (X : ∀ i, Ω i → G) :
    (condMultiDist hΩ X (fun i ↦ fun _ ↦ c i)) = (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @FiniteRange.ofConst.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  dsimp [condMultiDist]
  rw [Finset.sum_eq_single c]
  · have : ∀ i, (fun _:Ω i ↦ c i) ⁻¹' {c i} = Set.univ := by
      intros; simp only [Set.mem_singleton_iff, Set.preimage_const_of_mem]
    simp [this]
  · intro y _ hy
    convert zero_mul _
    contrapose! hy
    rw [Finset.prod_ne_zero_iff] at hy
    ext i
    replace hy := hy i (Finset.mem_univ i)
    contrapose! hy
    have : (fun _:Ω i ↦ c i) ⁻¹' {y i} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact id (Ne.symm hy)
    simp [this]
  simp only [Finset.mem_univ, not_true_eq_false, false_implies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem condMultiDist_nonneg [Finite G] {m : ℕ} {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    (hprob : ∀ i, IsProbabilityMeasure (ℙ : Measure (Ω i))) {S : Type} [Fintype S]
    (X : ∀ i, Ω i → G) (Y : ∀ i, Ω i → S) (hX : ∀ i, Measurable (X i)) : 0 ≤ (condMultiDist hΩ X Y) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst2 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  dsimp [condMultiDist]
  apply Finset.sum_nonneg
  intro y _
  by_cases h: ∀ i : Fin m, ℙ (Y i ⁻¹' {y i}) ≠ 0
  · apply mul_nonneg
    · apply Finset.prod_nonneg
      intros
      exact ENNReal.toReal_nonneg
    exact multiDist_nonneg (fun i => ⟨ℙ[|Y i ⁻¹' {y i}]⟩)
      (fun i => cond_isProbabilityMeasure (h i)) X hX
  simp only [ne_eq, not_forall, Decidable.not_not] at h
  obtain ⟨i, hi⟩ := h
  apply le_of_eq
  symm
  convert zero_mul ?_
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [Measure.real, hi, ENNReal.toReal_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Finset.prod_mul {α β : Type} [Fintype α] [DecidableEq α] [CommMonoid β] (f : α → β)
    (c : β) (i₀ : α) : (∏ i, f i) * c = ∏ i, if i = i₀ then f i * c else f i := calc
  _ = (∏ i, f i) * (∏ i, if i = i₀ then c else 1) := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst1 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
    congr
    simp only [prod_ite_eq', mem_univ, ↓reduceIte]
  _ = _ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = i₀
    · simp [h]
    simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mes_of_comap {Ω S G : Type} [hG : MeasurableSpace G] [hS : MeasurableSpace S]
    {X : Ω → G} {Y : Ω → S} {s : Set S} (hs : MeasurableSet s) :
    MeasurableSet[(hG.prod hS).comap fun ω ↦ (X ω, Y ω)] (Y ⁻¹' s) :=
  ⟨.univ ×ˢ s, MeasurableSet.univ.prod hs, by ext; simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ident_of_cond_of_indep
    {G : Type} [hG : MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    {m : ℕ} {Ω : Type} [hΩ : MeasureSpace Ω]
    {S : Type} [Finite S] [hS : MeasurableSpace S] [MeasurableSingletonClass S]
    {X : Fin m → Ω → G} (hX : (i : Fin m) → Measurable (X i))
    {Y : Fin m → Ω → S} (hY : (i : Fin m) → Measurable (Y i))
    (h_indep : iIndepFun (fun i ↦ (Proof82Pair (X i) (Y i))))
    (y : Fin m → S) (i : Fin m) (hy : ∀ i, ℙ (Y i ⁻¹' {y i}) ≠ 0) :
    IdentDistrib (X i) (X i) (cond ℙ (Y i ⁻¹' {y i})) (cond ℙ (⋂ i, Y i ⁻¹' {y i})) where
  aemeasurable_fst := (hX i).aemeasurable
  aemeasurable_snd := (hX i).aemeasurable
  map_eq := by
    have _inst0 := @FiniteRange.ofFinite.{0,0}
    have _inst5 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
    ext s hs
    rw [Measure.map_apply (hX i) hs, Measure.map_apply (hX i) hs]
    let s' : Finset (Fin m) := {i}
    let f' := fun _ : Fin m ↦ X i ⁻¹' s
    have hf' : ∀ i' ∈ s', MeasurableSet[hG.comap (X i')] (f' i') := by
      simpa [s'] using MeasurableSet.preimage hs (comap_measurable (X i))
    have h := cond_iInter hY h_indep hf' (fun _ _ ↦ hy _) fun _ ↦ .singleton _
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton,
      s'] at h
    exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prob_nonzero_of_prod_prob_nonzero {m : ℕ}
    {Ω : Type} [hΩ : MeasureSpace Ω]
    {S : Type} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : Fin m → Ω → S} {y : Fin m → S} (hf : ∏ i, (ℙ (Y i ⁻¹' {y i})).toReal ≠ 0) :
    ∀ i, ℙ (Y i ⁻¹' {y i}) ≠ 0 := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  simp only [ne_eq, Finset.prod_ne_zero_iff, Finset.mem_univ, ENNReal.toReal_eq_zero_iff, not_or,
    forall_const, forall_and] at hf
  exact hf.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMultiDist_eq {m : ℕ}
    {Ω : Type} [hΩ : MeasureSpace Ω]
    {S : Type} [Fintype S] [hS : MeasurableSpace S] [MeasurableSingletonClass S]
    {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i))
    {Y : Fin m → Ω → S} (hY : ∀ i, Measurable (Y i))
    (h_indep : iIndepFun (fun i ↦ (Proof82Pair (X i) (Y i)))) :
    (condMultiDist (fun _ ↦ hΩ) X Y) =
      (ProbabilityTheory.condEntropy (fun ω ↦ ∑ i, X i ω) (fun ω ↦ (fun i ↦ Y i ω)) (MeasureTheory.volume)) - (∑ i, (ProbabilityTheory.condEntropy (X i) (Y i) (MeasureTheory.volume)))/m := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have : IsProbabilityMeasure (ℙ : Measure Ω) := h_indep.isProbabilityMeasure
  let E := fun i (yi:S) ↦ Y i ⁻¹' {yi}
  let E' := fun (y : Fin m → S) ↦ ⋂ i, E i (y i)
  let f := fun (y : Fin m → S) ↦ ∏ i, Measure.real ℙ (E i (y i))
  have f_eq (y : Fin m → S) : f y = (ℙ (E' y)).toReal := calc
     _ = (∏ i, (ℙ (E i (y i)))).toReal := by rw [ENNReal.toReal_prod]; rfl
     _ = (ℙ (⋂ i, (E i (y i)))).toReal := by
      congr
      exact (iIndepFun.meas_iInter h_indep fun _ ↦ mes_of_comap (.singleton _)).symm
  calc
    _ = ∑ y, (f y) * (multiDist (fun i ↦ ⟨cond ℙ (E i (y i))⟩) X) := by rfl
    _ = ∑ y, (f y) * ((ProbabilityTheory.entropy (∑ i, X i) (cond ℙ (E' y))) - (∑ i, (ProbabilityTheory.entropy (X i) (cond ℙ (E' y)))) / m) := by
      congr with y
      by_cases hf : f y = 0
      · simp only [hf, zero_mul]
      congr 1
      rw [multiDist_copy (fun i ↦ ⟨cond ℙ (E i (y i))⟩)
        (fun _ ↦ ⟨cond ℙ (E' y)⟩) X X
        (fun i ↦ ident_of_cond_of_indep hX hY h_indep y i (prob_nonzero_of_prod_prob_nonzero hf))]
      have : IsProbabilityMeasure ℙ[|E' y] := by
        apply cond_isProbabilityMeasure
        rw [f_eq y, ENNReal.toReal_eq_zero_iff] at hf
        simpa using hf
      exact multiDist_indep _ hX <|
        h_indep.cond hY (prob_nonzero_of_prod_prob_nonzero hf) fun _ ↦ .singleton _
    _ = ∑ y, (f y) * (ProbabilityTheory.entropy (∑ i, X i) (cond ℙ (E' y))) - (∑ i, ∑ y, (f y) * (ProbabilityTheory.entropy (X i) (cond ℙ (E' y))))/m := by
      rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
      congr with y
      rw [← Finset.mul_sum, mul_div_assoc, ← mul_sub]
    _ = _ := by
      congr
      · rw [condEntropy_eq_sum_fintype]
        · congr with y; congr
          · calc
              _ = (ℙ (⋂ i, (E i (y i)))).toReal := f_eq y
              _ = _ := by
                congr; ext x
                simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, E,
                  Iff.symm funext_iff]
          · exact Finset.sum_fn Finset.univ fun c ↦ X c
          ext x
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, E']
          exact Iff.symm funext_iff
        fun_prop
      ext i
      calc
        _ = ∑ y, f y * (ProbabilityTheory.entropy (X i) (cond ℙ (E i (y i)))) := by
          congr with y
          by_cases hf : f y = 0
          · simp only [hf, zero_mul]
          congr 1; apply IdentDistrib.entropy_congr
          exact (ident_of_cond_of_indep hX hY h_indep y i
            (prob_nonzero_of_prod_prob_nonzero hf)).symm
        _ = ∑ y ∈ Fintype.piFinset (fun _ ↦ Finset.univ), ∏ i', (ℙ (E i' (y i'))).toReal
                * (if i'=i then (ProbabilityTheory.entropy (X i) (cond ℙ (E i (y i')))) else 1) := by
          simp only [Fintype.piFinset_univ]
          congr with y; rw [Finset.prod_mul_distrib]
          congr; rw [Fintype.prod_ite_eq']
        _ = _ := by
          convert (Finset.prod_univ_sum (fun _ ↦ Finset.univ)
            (fun (i' : Fin m) (s : S) ↦ (ℙ (E i' s)).toReal *
              if i' = i then (ProbabilityTheory.entropy (X i) (ℙ[|E i s])) else 1)).symm
          calc
            _ = ∏ i', if i' = i then (ProbabilityTheory.condEntropy (X i') (Y i') (MeasureTheory.volume)) else 1 := by
              simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            _ = _ := by
              congr with i'; by_cases h : i' = i
              · simp only [h, ↓reduceIte, E]
                rw [condEntropy_eq_sum_fintype _ _ _ (hY i)]
                rfl
              · simp only [h, ↓reduceIte, mul_one, E, ← measureReal_def]
                rw [sum_measureReal_preimage_singleton]
                · simp
                · intro i _
                  exact hY _ (measurableSet_singleton i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma condMultiDist_eq' {m : ℕ} {Ω : Type} [hΩ : MeasureSpace Ω]
    {S : Type} [Fintype S] [hS : MeasurableSpace S] [MeasurableSingletonClass S]
    {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i)) {Y : Fin m → Ω → S}
    (hY : ∀ i, Measurable (Y i))
    (h_indep : iIndepFun (fun i ↦ (Proof82Pair (X i) (Y i)))) :
    (condMultiDist (fun _ ↦ hΩ) X Y) =
      ∑ y : Fin m → S, (ℙ (⋂ i, (Y i) ⁻¹' {y i})).toReal
        * (multiDist (fun _ ↦ ⟨cond ℙ (⋂ i, Y i ⁻¹' {y i})⟩) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst3 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst4 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  rw [condMultiDist]
  apply Finset.sum_congr rfl
  intro y _
  rw [iIndepFun.meas_iInter h_indep fun _ ↦ mes_of_comap <| .singleton _, ENNReal.toReal_prod]
  by_cases hf : ∏ i : Fin m, (ℙ (Y i ⁻¹' {y i})).toReal = 0
  · simp [Measure.real, hf]
  apply congrArg (fun r : ℝ => (∏ i : Fin m, (ℙ (Y i ⁻¹' {y i})).toReal) * r)
  apply multiDist_copy
  intro _
  apply ident_of_cond_of_indep hX hY h_indep
  exact prob_nonzero_of_prod_prob_nonzero hf
end multiDistance
section multiDistance_chainRule
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma multiDist_chainRule {G H : Type} [hG : MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup G] [Finite G] [hH : MeasurableSpace H]
    [MeasurableSingletonClass H] [AddCommGroup H]
    [Fintype H] (π : G →+ H) {m : ℕ} {Ω : Type} (hΩ : MeasureSpace Ω)
    {X : Fin m → Ω → G} (hmes : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X) :
    (multiDist (fun _ ↦ hΩ) X) = (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ π ∘ X i))
      + (multiDist (fun _ ↦ hΩ) (fun i ↦ π ∘ X i))
      + (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω ↦ (fun i ↦ π (X i ω))) (π ∘ (∑ i, X i)) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst8 := @pfr_prob0_prod.{0,0}
  have _inst9 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst10 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have : IsProbabilityMeasure (ℙ : Measure Ω) := h_indep.isProbabilityMeasure
  set S := ∑ i, X i
  set piX := fun ω ↦ (fun i ↦ π (X i ω))
  set avg_HX := (∑ i, (ProbabilityTheory.entropy (X i) (MeasureTheory.volume))) / m
  set avg_HpiX := (∑ i, (ProbabilityTheory.entropy (π ∘ X i) (MeasureTheory.volume)))/m
  set avg_HXpiX := (∑ i, (ProbabilityTheory.condEntropy (X i) (π ∘ X i) (MeasureTheory.volume)))/m
  have hSmes : Measurable S := by fun_prop
  have hpiXmes : Measurable piX := by
    rw [measurable_pi_iff]
    intro i
    exact Measurable.comp .of_discrete (hmes i)
  have eq1 : (ProbabilityTheory.condMutualInfo S piX (π ∘ S) (MeasureTheory.volume)) = (ProbabilityTheory.condEntropy S (π ∘ S) (MeasureTheory.volume)) + (ProbabilityTheory.condEntropy piX (π ∘ S) (MeasureTheory.volume)) - (ProbabilityTheory.condEntropy ((Proof82Pair (S) (piX))) (π ∘ S) (MeasureTheory.volume)) := by
    rw [condMutualInfo_eq hSmes hpiXmes (Measurable.comp .of_discrete hSmes)]
  have eq1a : (ProbabilityTheory.condEntropy S (π ∘ S) (MeasureTheory.volume)) = (ProbabilityTheory.entropy S (MeasureTheory.volume)) - (ProbabilityTheory.entropy (π ∘ S) (MeasureTheory.volume)) :=
    condEntropy_comp_self hSmes .of_discrete
  have eq1b : (ProbabilityTheory.condEntropy piX (π ∘ S) (MeasureTheory.volume)) = (ProbabilityTheory.entropy piX (MeasureTheory.volume)) - (ProbabilityTheory.entropy (π ∘ S) (MeasureTheory.volume)) := by
    set g := fun (y : Fin m → H) ↦ ∑ i, y i
    have : π ∘ S = g ∘ piX := by
      ext x
      simp only [comp_apply, Finset.sum_apply, Proof82MapSum, S, g, piX]
    rw [this]
    exact condEntropy_comp_self hpiXmes .of_discrete
  have eq1c : (ProbabilityTheory.condEntropy ((Proof82Pair (S) (piX))) (π ∘ S) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (S) (piX))) (MeasureTheory.volume)) - (ProbabilityTheory.entropy (π ∘ S) (MeasureTheory.volume)) := by
    set g := fun (x : G × (Fin m → H)) ↦ π x.1
    have : π ∘ S = g ∘ (Proof82Pair (S) (piX)) := by
      ext x
      simp only [comp_apply, Finset.sum_apply, Proof82MapSum, S, g, piX]
    rw [this]
    apply condEntropy_comp_self (Measurable.prodMk hSmes hpiXmes) .of_discrete
  have eq2 : (ProbabilityTheory.entropy ((Proof82Pair (S) (piX))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy piX (MeasureTheory.volume)) + (ProbabilityTheory.condEntropy S piX (MeasureTheory.volume)) := chain_rule _ hSmes hpiXmes
  have eq3 : (multiDist (fun _ ↦ hΩ) X) = (ProbabilityTheory.entropy S (MeasureTheory.volume)) - avg_HX := multiDist_indep _ hmes h_indep
  have eq4 : (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ π ∘ X i)) = (ProbabilityTheory.condEntropy S piX (MeasureTheory.volume)) - avg_HXpiX := by
    dsimp [S, piX]
    convert! condMultiDist_eq (S := H) hmes _ _
    · exact Fintype.sum_apply _ _
    · intro i
      exact Measurable.comp .of_discrete (hmes i)
    set g : G → G × H := fun x ↦ ⟨x, π x⟩
    change iIndepFun (fun i ↦ g ∘ X i) ℙ
    exact h_indep.comp _ fun _ ↦ .of_discrete
  have eq5 : (multiDist (fun _ ↦ hΩ) (fun i ↦ π ∘ X i)) = (ProbabilityTheory.entropy (π ∘ S) (MeasureTheory.volume)) - avg_HpiX := by
    convert multiDist_indep _ (X := fun i ↦ π ∘ X i) (by fun_prop) _
    · ext _
      simp only [comp_apply, Finset.sum_apply, Proof82MapSum, S]
    apply iIndepFun.comp h_indep
    exact fun _ ↦ .of_discrete
  have eq6 : avg_HX = avg_HpiX + avg_HXpiX := by
    dsimp [avg_HX, avg_HpiX, avg_HXpiX]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr with i
    rw [condEntropy_comp_self (hmes i) .of_discrete]
    abel
  linarith only [eq1, eq1a, eq1b, eq1c, eq2, eq3, eq4, eq5, eq6]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cond_multiDist_chainRule {G H : Type} [hG : MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup G] [Finite G]
    [hH : MeasurableSpace H] [MeasurableSingletonClass H] [AddCommGroup H]
    [Fintype H] (π : G →+ H)
    {S : Type} [Fintype S] [hS : MeasurableSpace S] [MeasurableSingletonClass S]
    {m : ℕ} {Ω : Type} [hΩ : MeasureSpace Ω]
    {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i))
    {Y : Fin m → Ω → S} (hY : ∀ i, Measurable (Y i))
    (h_indep : iIndepFun (fun i ↦ (Proof82Pair (X i) (Y i)))) :
    (condMultiDist (fun _ ↦ hΩ) X Y) = (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ (Proof82Pair (π ∘ X i) (Y i))))
      + (condMultiDist (fun _ ↦ hΩ) (fun i ↦ π ∘ X i) Y)
      + (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω ↦ (fun i ↦ π (X i ω))) ((Proof82Pair (π ∘ (∑ i, X i)) (fun ω ↦ (fun i ↦ Y i ω)))) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_prod.{0,0}
  have _inst7 := @pfr_prob0_prod.{0,0}
  have _inst8 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst9 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have : IsProbabilityMeasure (ℙ : Measure Ω) := h_indep.isProbabilityMeasure
  set E' := fun (y : Fin m → S) ↦ ⋂ i, Y i ⁻¹' {y i}
  set f := fun (y : Fin m → S) ↦ (ℙ (E' y)).toReal
  set hΩc : (Fin m → S) → MeasureSpace Ω := fun y ↦ ⟨cond ℙ (E' y)⟩
  calc
    _ = ∑ y, (f y) * (multiDist (fun _ ↦ hΩc y) X) := condMultiDist_eq' hX hY h_indep
    _ = ∑ y, (f y) * (condMultiDist (fun _ ↦ hΩc y) X (fun i ↦ π ∘ X i))
        + ∑ y, (f y) * (multiDist (fun _ ↦ hΩc y) (fun i ↦ π ∘ X i))
        + ∑ y, (f y) * (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω ↦ (fun i ↦ π (X i ω))) (π ∘ (∑ i, X i)) ((hΩc y).volume)) := by
      simp_rw [← Finset.sum_add_distrib, ← left_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hf : f y = 0
      · simp only [hf, zero_mul]
      apply congrArg (fun r : ℝ => f y * r)
      convert multiDist_chainRule π (hΩc y) hX _
      refine h_indep.cond hY ?_ fun _ ↦ .singleton _
      apply prob_nonzero_of_prod_prob_nonzero
      have hprod : (∏ i : Fin m, (ℙ (Y i ⁻¹' {y i})).toReal) = f y := by
        rw [← ENNReal.toReal_prod]
        exact congrArg ENNReal.toReal
          (iIndepFun.meas_iInter h_indep fun _ ↦ mes_of_comap <| .singleton _).symm
      rwa [hprod]
    _ = _ := by
      have hmes : Measurable (π ∘ ∑ i : Fin m, X i) := by
        have hsum : Measurable (fun ω : Ω => ∑ i : Fin m, X i ω) :=
          Finset.measurable_sum (f := X) Finset.univ (fun i _ => hX i)
        have hpi : Measurable (π : G → H) := Measurable.of_discrete
        simpa only [Function.comp_def, Finset.sum_apply] using hpi.comp hsum
      have hpi_indep : iIndepFun (fun i ↦ (Proof82Pair (π ∘ X i) (Y i))) ℙ := by
        set g : G × S → H × S := fun p ↦ ⟨π p.1, p.2⟩
        exact iIndepFun.comp h_indep (fun _ ↦ g) (by fun_prop)
      have hpi_indep' : iIndepFun (fun i ↦ (Proof82Pair (X i) ((Proof82Pair (π ∘ X i) (Y i))))) ℙ := by
        set g : G × S → G × (H × S) := fun p ↦ ⟨p.1, ⟨π p.1, p.2⟩⟩
        exact iIndepFun.comp h_indep (fun _ ↦ g) (by fun_prop)
      have hey_mes y : MeasurableSet (E' y) := by
        apply MeasurableSet.iInter
        intro i
        exact MeasurableSet.preimage (.singleton (y i)) (hY i)
      refine congrArg₂ (fun a b : ℝ => a + b)
        (congrArg₂ (fun a b : ℝ => a + b) ?_ ?_) ?_
      · rw [condMultiDist_eq' hX _ hpi_indep']
        · rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm, Fintype.sum_prod_type,
            Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          by_cases pey : ℙ (E' y) = 0
          · simp only [pey, ENNReal.toReal_zero, zero_mul, f]
            apply (Finset.sum_eq_zero _).symm
            intro s _
            convert zero_mul _
            convert ENNReal.toReal_zero
            apply measure_mono_null _ pey
            intro ω hω
            simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Set.mem_iInter,
              Set.mem_preimage, Proof82Pair_eq, comp_apply, Set.mem_singleton_iff, Prod.mk.injEq,
              E'] at hω ⊢
            intro i
            exact (hω i).2
          rw [condMultiDist_eq' (hΩ := hΩc y) hX, Finset.mul_sum]
          · apply Finset.sum_congr rfl
            intro s _
            dsimp [f, E', Equiv.arrowProdEquivProdArrow]
            rw [← mul_assoc, ← ENNReal.toReal_mul]
            congr 2
            · rw [mul_comm]
              convert! cond_mul_eq_inter (hey_mes y) ?_ _
              · rw [← Set.iInter_inter_distrib]
                apply Set.iInter_congr
                intro i
                ext ω
                simp [and_comm]
              infer_instance
            funext _
            congr 1
            unfold hΩc
            dsimp [E']
            rw [cond_cond_eq_cond_inter (hey_mes y), ← Set.iInter_inter_distrib]
            · congr 1
              apply Set.iInter_congr
              intro i
              ext ω
              simp [and_comm]
            apply MeasurableSet.iInter
            intro i
            apply MeasurableSet.preimage (.singleton _)
            exact Measurable.comp .of_discrete (hX i)
          · intro i
            exact Measurable.comp .of_discrete (hX i)
          set g : G → G × H := fun x ↦ ⟨x, π x⟩
          refine iIndepFun.comp ?_ (fun _ ↦ g) fun _ ↦ .of_discrete
          · refine h_indep.cond hY ?_ fun _ ↦ .singleton _
            rw [iIndepFun.meas_iInter h_indep fun _ ↦ mes_of_comap <| .singleton _] at pey
            contrapose! pey
            obtain ⟨i, hi⟩ := pey
            exact Finset.prod_eq_zero (Finset.mem_univ i) hi
        intro i
        exact Measurable.prodMk (.comp .of_discrete (hX i)) (hY i)
      · rw [condMultiDist_eq' _ hY hpi_indep]
        intro i
        apply Measurable.comp .of_discrete (hX i)
      rw [condMutualInfo_eq_sum', Fintype.sum_prod_type, Finset.sum_comm]
      · apply Finset.sum_congr rfl
        intro y _
        by_cases pey : ℙ (E' y) = 0
        · simp only [pey, ENNReal.toReal_zero, zero_mul, f]
          apply (Finset.sum_eq_zero _).symm
          intro s _
          convert zero_mul _
          simp only [ne_eq, measure_ne_top, not_false_eq_true, measureReal_eq_zero_iff]
          apply measure_mono_null _ pey
          intro ω hω
          simp only [Set.mem_preimage, Proof82Pair_eq, comp_apply, Finset.sum_apply, Proof82MapSum,
            Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_iInter, E'] at hω ⊢
          rw [← hω.2]
          simp only [implies_true]
        have : IsProbabilityMeasure (hΩc y).volume := cond_isProbabilityMeasure pey
        rw [condMutualInfo_eq_sum' hmes, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [f, E']
        rw [← mul_assoc, measureReal_def, ← ENNReal.toReal_mul]
        congr 2
        · rw [mul_comm]
          convert! cond_mul_eq_inter (hey_mes y) ?_ _
          · ext ω
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, comp_apply,
              Finset.sum_apply, Proof82MapSum, Set.mem_inter_iff, Set.mem_iInter, E']
            rw [and_comm]
            apply and_congr_left
            intro _
            exact funext_iff
          infer_instance
        unfold hΩc
        dsimp [E']
        rw [cond_cond_eq_cond_inter (hey_mes y)]
        · congr
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
            comp_apply, Finset.sum_apply, Proof82MapSum, Prod.mk.injEq, E']
          rw [and_comm]
          apply and_congr_right
          intro _
          exact Iff.symm funext_iff
        exact MeasurableSet.preimage (.singleton x) hmes
      fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma iter_multiDist_chainRule {m : ℕ}
    {G : Fin (m + 1) → Type}
    [hG : ∀ i, MeasurableSpace (G i)] [hGs : ∀ i, MeasurableSingletonClass (G i)]
    [∀ i, AddCommGroup (G i)] [hGcount : ∀ i, Fintype (G i)]
    {φ : ∀ i : Fin m, G (i.succ) →+ G i.castSucc} {π : ∀ d, G ⊤ →+ G d}
    (hcomp: ∀ i : Fin m, π i.castSucc = (φ i) ∘ (π i.succ))
    {Ω : Type} [hΩ : MeasureSpace Ω] {X : Fin m → Ω → G ⊤}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X) (n : Fin (m + 1)) :
    (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ (π 0) ∘ X i)) = (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ (π n) ∘ X i))
      + ∑ d ∈ Finset.Iio n, ((condMultiDist (fun _ ↦ hΩ) (fun i ↦ (π (d+1)) ∘ X i) (fun i ↦ (π d) ∘ X i))
      + (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω ↦ (fun i ↦ (π (d+1)) (X i ω))) ((Proof82Pair ((π (d+1)) ∘ ∑ i, X i) (fun ω ↦ (fun i ↦ (π d) (X i ω))))) (MeasureTheory.volume))) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  set S := ∑ i, X i
  set motive := fun n:Fin (m + 1) ↦ (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ (π 0) ∘ X i))
    = (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ (π n) ∘ X i))
      + ∑ d ∈ Finset.Iio n, ((condMultiDist (fun _ ↦ hΩ) (fun i ↦ (π (d+1)) ∘ X i) (fun i ↦ (π d) ∘ X i))
      + (ProbabilityTheory.condMutualInfo S (fun ω ↦ (fun i ↦ (π (d+1)) (X i ω))) ((Proof82Pair ((π (d+1)) ∘ S) (fun ω ↦ (fun i ↦ (π d) (X i ω))))) (MeasureTheory.volume)))
  have zero : motive 0 := by
    have : (Finset.Iio 0 : Finset (Fin (m + 1))) = ∅ := rfl
    simp [motive, this]
  have succ : (n : Fin m) → motive n.castSucc → motive n.succ := by
    intro n hn
    dsimp [motive] at hn ⊢
    have h2 : n.castSucc ∈ Finset.Iio n.succ := by simp [Fin.castSucc_lt_succ_iff]
    rw [hn, ← Finset.add_sum_erase _ _ h2, Fin.Iio_succ_eq_Iic_castSucc, Finset.Iic_erase,
      ← add_assoc, ← add_assoc, Fin.coeSucc_eq_succ]
    congr 1
    convert! cond_multiDist_chainRule (Y := fun i ↦ π n.castSucc ∘ X i) (π n.succ) hX ?_ ?_
    · set g : G n.succ → G n.succ × G n.castSucc := fun x ↦ ⟨x, ⇑(φ n) x⟩
      convert (condMultiDist_of_inj (f := g) (fun _ ↦ hΩ) X (fun i ↦ ⇑(π n.succ) ∘ X i) _).symm
        using 3 with i
      · ext ω
        · dsimp [g, Proof82Pair]
        rw [hcomp n]
        simp [g]
      simp [Injective, g]
    · intro _
      exact Measurable.comp .of_discrete (hX _)
    set g : G ⊤ → G ⊤ × G n.castSucc := fun x ↦ ⟨x, π n.castSucc x⟩
    convert! h_indep.comp (fun _ ↦ g) _
    intro _
    exact .of_discrete
  exact Fin.induction zero succ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma iter_multiDist_chainRule' {m : ℕ} (hm : m > 0)
    {G : Fin (m + 1) → Type} [hG : ∀ i, MeasurableSpace (G i)]
    [hGs : ∀ i, MeasurableSingletonClass (G i)] [hGa : ∀ i, AddCommGroup (G i)]
    [hGcount : ∀ i, Fintype (G i)] {φ : ∀ i : Fin m, G (i.succ) →+ G i.castSucc}
    {π : ∀ d, G ⊤ →+ G d} (hπ0 : π 0 = 0) (hcomp : ∀ i : Fin m, π i.castSucc = φ i ∘ π i.succ)
    {Ω : Type} [hΩ : MeasureSpace Ω] {X : Fin m → Ω → G ⊤}
    (hX : ∀ i, Measurable (X i)) (h_indep : iIndepFun X) :
    (multiDist (fun _ ↦ hΩ) X) ≥
      ∑ d : Fin m, (condMultiDist (fun _ ↦ hΩ) (fun i ↦ π d.succ ∘ X i) (fun i ↦ π d.castSucc ∘ X i))
      + (ProbabilityTheory.condMutualInfo (∑ i : Fin m, X i) (fun ω i ↦ π 1 (X i ω)) (π 1 ∘ ∑ i : Fin m, X i) (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst7 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst8 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  have : IsProbabilityMeasure (ℙ : Measure Ω) := h_indep.isProbabilityMeasure
  calc
  _ = (condMultiDist (fun _x ↦ hΩ) X (fun i ↦ π 0 ∘ X i)) := by
    rw [hπ0]
    exact (condMultiDist_of_const (fun _ ↦ (0: G 0)) X).symm
  _ = (condMultiDist (fun _ ↦ hΩ) X (fun i ↦ π ⊤ ∘ X i)) +
    ∑ d ∈ .Iio (.last m),
      ((condMultiDist (fun _ ↦ hΩ) (fun i ↦ π (d + 1) ∘ X i) (fun i ↦ π d ∘ X i)) +
        (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω i ↦ π (d + 1) (X i ω)) ((Proof82Pair (π (d + 1) ∘ ∑ i, X i) (fun ω i ↦ (π d) (X i ω)))) (MeasureTheory.volume))) :=
    iter_multiDist_chainRule hcomp hX h_indep (.last m : Fin (m + 1))
  _ ≥ ∑ d ∈ .Iio (.last m),
      ((condMultiDist (fun _ ↦ hΩ) (fun i ↦ π (d + 1) ∘ X i) (fun i ↦ π d ∘ X i)) +
        (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω i ↦ π (d + 1) (X i ω)) ((Proof82Pair (π (d + 1) ∘ ∑ i, X i) (fun ω i ↦ (π d) (X i ω)))) (MeasureTheory.volume))) := by
      apply le_add_of_nonneg_left (condMultiDist_nonneg _ (fun _ => this) X _ hX)
  _ = ∑ d : Fin m,
      ((condMultiDist (fun _ ↦ hΩ) (fun i ↦ π d.succ ∘ X i) (fun i ↦ π d.castSucc ∘ X i)) +
        (ProbabilityTheory.condMutualInfo (∑ i : Fin m, X i) (fun ω i ↦ π d.succ (X i ω)) ((Proof82Pair (π d.succ ∘ ∑ i : Fin m, X i) (fun ω i ↦ π d.castSucc (X i ω)))) (MeasureTheory.volume))) := by
      rw [← Fin.sum_univ_castSucc']
      congr!
      any_goals rw [Fin.coeSucc_eq_succ]
  _ ≥ _ := by
      rw [Finset.sum_add_distrib]
      gcongr
      have : NeZero m := ⟨hm.ne'⟩
      let f (i : Fin m) :=
        (ProbabilityTheory.condMutualInfo (∑ i', X i') (fun ω i' ↦ π i.succ (X i' ω)) ((Proof82Pair (π i.succ ∘ ∑ i', X i') (fun ω i' ↦ π i.castSucc (X i' ω)))) (MeasureTheory.volume))
      have hf i : 0 ≤ f i := condMutualInfo_nonneg (by fun_prop) (by fun_prop)
      let F (x : G 1) : G 1 × (Fin m → G 0) := (x, fun _ ↦ 0)
      calc
        (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω i ↦ π 1 (X i ω)) (π 1 ∘ ∑ i, X i) (MeasureTheory.volume))
          = (ProbabilityTheory.condMutualInfo (∑ i, X i) (fun ω i ↦ π 1 (X i ω)) (F ∘ π 1 ∘ ∑ i, X i) (MeasureTheory.volume)) := by
          have hF : Injective F := fun x y ↦ congr_arg Prod.fst
          exact (condMutualInfo_of_inj (by fun_prop) (by fun_prop) (by fun_prop) _ hF).symm
        _ = f 0 := ?_
        _ ≤ ∑ j, f j := Finset.single_le_sum (f := f) (fun _ _ ↦ hf _) (Finset.mem_univ _)
      simp only [Fin.castSucc_zero, hπ0, F, f]
      rw [← Fin.succ_zero_eq_one']
      congr 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiDist_of_hom' {G G' : Type} [MeasurableSpace G] [MeasurableSingletonClass G]
    [AddCommGroup G] [Finite G] [MeasurableSpace G'] [MeasurableSingletonClass G']
    [AddCommGroup G'] [Finite G'] {ι : G →+ G'} (hι : Function.Injective ⇑ι) {m : ℕ}
    {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    [∀ i, IsProbabilityMeasure (ℙ : Measure (Ω i))] {X : ∀ i, Ω i → G} (hX : ∀ i, Measurable (X i))
    (a : Fin m → G') : (multiDist hΩ (fun i ω ↦ ι (X i ω) + a i)) = (multiDist hΩ X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst5 := @ProbabilityTheory.finiteSupport_of_finiteRange.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst7 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  unfold multiDist
  congr 1
  · unfold entropy
    set sum_G : (Fin m → G) → G := fun x ↦ ∑ i, x i
    set sum_G' : (Fin m → G') → G' := fun x ↦ ∑ i, x i
    let ι' : G → G' := fun x ↦ ι x + ∑ i, a i
    have hι' : Function.Injective ι' := by simpa [ι', Injective]
    convert measureEntropy_map_of_injective _ ι' _ hι' <;> try fun_prop
    rw [Measure.map_map] <;> try fun_prop
    have : ι' ∘ sum_G = sum_G' ∘ (fun x i ↦ ι (x i) + a i) := by
      ext x; simp [ι', sum_G, sum_G', Finset.sum_add_distrib]
    rw [this, ←Measure.map_map] <;> try fun_prop
    congr
    convert (Measure.map_of_pi (f := fun i x ↦ ι x + a i) _ _).symm with i
    · rw [Measure.map_map] <;> try fun_prop
      congr
    · exact inferInstance
    intro i; fun_prop
  congr 2; ext i
  apply entropy_comp_of_injective _ (hX i) (fun x ↦ ι x + a i) _
  intro x y hxy
  exact hι (add_right_cancel hxy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiDist_of_hom {G G' : Type}
    [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Finite G]
    [MeasurableSpace G'] [MeasurableSingletonClass G'] [AddCommGroup G'] [Finite G']
    {ι : G →+ G'} (hι : Function.Injective ⇑ι)
    {Ω : Type} (hΩ : MeasureSpace Ω) [IsProbabilityMeasure (ℙ : Measure Ω)]
    {m : ℕ} {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i)) :
    (multiDist (fun _ ↦ hΩ) (fun i ω ↦ ι (X i ω))) = (multiDist (fun _ ↦ hΩ) X) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst2 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst3 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  cases nonempty_fintype G
  cases nonempty_fintype G'
  convert multiDist_of_hom' hι (fun _ ↦ hΩ) hX (fun _ ↦ 0); simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiDist_congr {G : Type} [MeasurableSpace G] [AddCommGroup G]
    {m : ℕ} {Ω : Fin m → Type} (hΩ : ∀ i, MeasureSpace (Ω i))
    {X X' : ∀ i, Ω i → G} (hae : ∀ i, X i =ᵐ[ℙ] X' i) : (multiDist hΩ X) = (multiDist hΩ X') := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst1 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  unfold multiDist
  congr 3 <;> ext1 i
  · apply MeasureTheory.Measure.map_congr (hae i)
  apply entropy_congr (hae i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem condMultiDist_of_hom {G G' S : Type} [Fintype S]
    [MeasurableSpace G] [MeasurableSingletonClass G] [AddCommGroup G] [Finite G]
    [MeasurableSpace G'] [MeasurableSingletonClass G'] [AddCommGroup G'] [Finite G']
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {ι : G →+ G'} (hι : Function.Injective ⇑ι)
    {Ω : Type} (hΩ : MeasureSpace Ω) [IsProbabilityMeasure (ℙ : Measure Ω)]
    {m : ℕ} {X : Fin m → Ω → G} (hX : ∀ i, Measurable (X i))
    {Y : Fin m → Ω → S} (hY : ∀ i, Measurable (Y i)) (a : Fin m → S → G') :
    (condMultiDist (fun _ ↦ hΩ) (fun i ω ↦ ι (X i ω) + a i (Y i ω)) Y) = (condMultiDist (fun _ ↦ hΩ) X Y) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst4 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have _inst5 := @MeasureTheory.Measure.pfr_pi_probability.{0,0}
  cases nonempty_fintype G
  cases nonempty_fintype G'
  unfold condMultiDist
  apply Finset.sum_congr rfl; intro y _
  by_cases h : ∀ i, ℙ ( Y i ⁻¹' {y i}) ≠ 0
  · congr 1; calc
      _ =  (multiDist (fun i ↦ ⟨ℙ[|Y i ⁻¹' {y i}]⟩) (fun i ω ↦ ι (X i ω) + a i (y i)))  := by
        apply multiDist_congr
        intro i
        apply Filter.Eventually.mono (p := fun ω ↦ ω ∈ Y i ⁻¹' {y i})
        · apply ae_cond_mem; measurability
        intro ω hω
        change Y i ω = y i at hω
        simp only [hω]
      _ = _ := by
        convert multiDist_of_hom' hι (fun i ↦ ⟨ℙ[|Y i ⁻¹' {y i}]⟩) hX _
        intro i; exact cond_isProbabilityMeasure (h i)
  simp only [ne_eq, not_forall, Decidable.not_not, mul_eq_mul_left_iff] at h ⊢; right
  obtain ⟨i, hi⟩ := h; apply Finset.prod_eq_zero (i:= i) <;> simp [hi, Measure.real]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cond_entropy_indep {Ω : Type} [hΩ : MeasureSpace Ω] {S T U : Type}
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Finite T]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Finite U]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsZeroOrProbabilityMeasure hΩ.volume] (hindep : IndepFun ((Proof82Pair (X) (Y))) Z) :
    (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) (MeasureTheory.volume)) = (ProbabilityTheory.condEntropy X Y (MeasureTheory.volume)) := by
  have _inst0 := @FiniteRange.ofFinite.{0,0}
  have _inst6 := @ProbabilityTheory.finiteSupport_of_fintype.{0}
  have h1 : (ProbabilityTheory.condEntropy X ((Proof82Pair (Y) (Z))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) (MeasureTheory.volume)) - (ProbabilityTheory.entropy ((Proof82Pair (Y) (Z))) (MeasureTheory.volume)) :=
    chain_rule'' _ (by fun_prop) (by fun_prop)
  have h2 : (ProbabilityTheory.condEntropy X Y (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) (MeasureTheory.volume)) - (ProbabilityTheory.entropy Y (MeasureTheory.volume)) := chain_rule'' _ (by fun_prop) (by fun_prop)
  have h3 : (ProbabilityTheory.entropy ((Proof82Pair (X) ((Proof82Pair (Y) (Z))))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X) (Y))) (Z))) (MeasureTheory.volume)) :=
    entropy_of_comp_eq_of_comp _ (by fun_prop) (by fun_prop)
    (fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩) (by rfl) (by rfl)
  have h4 : (ProbabilityTheory.entropy ((Proof82Pair ((Proof82Pair (X) (Y))) (Z))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy ((Proof82Pair (X) (Y))) (MeasureTheory.volume)) + (ProbabilityTheory.entropy Z (MeasureTheory.volume)) :=
    hindep.entropy_pair_eq_add (by fun_prop) (by fun_prop)
  have h5 : (ProbabilityTheory.entropy ((Proof82Pair (Y) (Z))) (MeasureTheory.volume)) = (ProbabilityTheory.entropy Y (MeasureTheory.volume)) + (ProbabilityTheory.entropy Z (MeasureTheory.volume)) := by
    apply IndepFun.entropy_pair_eq_add <;> try fun_prop
    exact IndepFun.comp (φ := fun x ↦ x.2) (ψ := id) hindep (by fun_prop) (by fun_prop)
  linarith
end multiDistance_chainRule
end MartonFile39
end SourceMartonPureMulti
