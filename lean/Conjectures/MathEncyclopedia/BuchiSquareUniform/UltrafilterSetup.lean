import Conjectures.MathEncyclopedia.BuchiSquareUniform.CaseDimOne
import Conjectures.MathEncyclopedia.BuchiSquareUniform.CaseDimTwo
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Geometry_Ultrafield_BoundedHeight
import Conjectures.EmberEdisonNumberTheory.OaiVojtaConstantJetEncoding.Transcendence_Arith_AlgHeight_Int
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Construction
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Unbounded_Transfer_LimitingCount
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Geometry_Slope_TangentSlopeBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Foliation_SlopeTransfer
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_Slope_TensorSlopeBound
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_InvariantTheory_TensorCertificate
import Conjectures.EmberEdisonNumberTheory.OaiVojtaValuativeDomination.Geometry_LogDifferential_Isometry
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc.Compatible_Vojta_Unbounded_Switch_RationalJacobianBound
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms.Unbounded_LinearForms_Bounds

noncomputable section

open Filter MeasureTheory Module Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded

namespace BuchiSquareUniform

private lemma countable_adjoin_range_fin {U : Type} [Field U] [CharZero U] {M : ℕ}
    (Y : Fin M → U) : Countable (IntermediateField.adjoin ℚ (Set.range Y)) := by
  let S : Subfield U :=
    { carrier := {z : U | ∃ p q : MvPolynomial (Fin M) ℚ,
        z = MvPolynomial.aeval Y p / MvPolynomial.aeval Y q}
      zero_mem' := ⟨0, 1, by simp⟩
      one_mem' := ⟨1, 1, by simp⟩, add_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        by_cases hq₁ : MvPolynomial.aeval Y q₁ = 0
        · refine ⟨p₂, q₂, ?_⟩; simp [hq₁]
        by_cases hq₂ : MvPolynomial.aeval Y q₂ = 0
        · refine ⟨p₁, q₁, ?_⟩; simp [hq₂]
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_⟩
        simp only [map_add, map_mul]
        field_simp [hq₁, hq₂]
      neg_mem' := by
        rintro _ ⟨p, q, rfl⟩
        exact ⟨-p, q, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, rfl⟩ ⟨p₂, q₂, rfl⟩
        exact ⟨p₁ * p₂, q₁ * q₂, by simp [div_mul_div_comm]⟩
      inv_mem' := by
        rintro _ ⟨p, q, rfl⟩
        exact ⟨q, p, by simp [inv_div]⟩ }
  have hsub : (IntermediateField.adjoin ℚ (Set.range Y) : Set U) ⊆ S := by
    let F : IntermediateField ℚ U :=
      { S with
        algebraMap_mem' := fun r => ⟨MvPolynomial.C r, 1, by simp⟩ }
    have hle : IntermediateField.adjoin ℚ (Set.range Y) ≤ F := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨n, rfl⟩
      exact ⟨MvPolynomial.X n, 1, by simp⟩
    exact hle
  let f : MvPolynomial (Fin M) ℚ × MvPolynomial (Fin M) ℚ → U :=
    fun pq => MvPolynomial.aeval Y pq.1 / MvPolynomial.aeval Y pq.2
  have hrange : (IntermediateField.adjoin ℚ (Set.range Y) : Set U) ⊆ Set.range f := by
    intro z hz
    obtain ⟨p, q, rfl⟩ := hsub hz
    exact ⟨(p, q), rfl⟩
  have hcount_range : Set.Countable (Set.range f) := Set.countable_range f
  exact (hcount_range.mono hrange).to_subtype

private lemma negligibleFieldCost_rat {u : Ultrafilter ℕ} {H : ℕ → ℝ}
    (hlim : Tendsto H u atTop) :
    NegligibleFieldCost u H (fun _ : ℕ => ℚ) := by
  refine ⟨fun _ => 1, fun _ => zero_lt_one, fun C => ?_⟩
  exact hlim.eventually (eventually_ge_atTop (C 1 * cost 1 ℚ))

private lemma eventually_finite_of_isAlgebraic_mk {u : Ultrafilter ℕ} (z : ℕ → ℤ)
    (halg : IsAlgebraic ℚ (Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun i => (z i : ℚ)))) :
    ∃ s : Finset ℤ, ∀ᶠ i in u, z i ∈ s := by
  classical
  obtain ⟨p, hp0, hpeval⟩ := halg
  have hmk : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun i => p.eval (z i : ℚ)) = 0 := by
    have hsum : ∀ x : Ultrafield u (fun _ => ℚ),
        Polynomial.aeval x p =
          ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : Ultrafield u (fun _ => ℚ)) * x ^ k := by
      intro x
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def, eq_ratCast]
    have hsumQ : ∀ x : ℚ,
        p.eval x = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * x ^ k := by
      intro x
      rw [Polynomial.eval_eq_sum_range]
    have hcomp : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun i => p.eval (z i : ℚ)) =
        Polynomial.aeval (Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun i => (z i : ℚ))) p := by
      rw [hsum]
      simp_rw [hsumQ]
      rw [show (fun i => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (z i : ℚ) ^ k) =
          ∑ k ∈ Finset.range (p.natDegree + 1), (fun i => p.coeff k * (z i : ℚ) ^ k) by
        funext i; simp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (fun i => p.coeff k * (z i : ℚ) ^ k) =
          (fun _ => p.coeff k) * (fun i => (z i : ℚ)) ^ k by funext i; simp]
      rw [map_mul, map_pow]
      congr 1
      change Ultrafield.mk (u := u) (algebraMap ℚ (ℕ → ℚ) (p.coeff k)) = _
      rw [← RingHom.comp_apply]
      have hrat : (Ultrafield.mk (u := u) (F := fun _ => ℚ)).comp (algebraMap ℚ (ℕ → ℚ)) =
          algebraMap ℚ (Ultrafield u (fun _ => ℚ)) := Subsingleton.elim _ _
      rw [hrat]
      rfl
    rw [hcomp, hpeval]
  have hev : ∀ᶠ i in u, p.eval (z i : ℚ) = 0 := Ultrafield.mk_eq_zero.mp hmk
  let R : Finset ℚ := p.roots.toFinset
  let s : Finset ℤ := R.image Rat.num
  refine ⟨s, hev.mono fun i hi => ?_⟩
  have hmem : (z i : ℚ) ∈ R := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hi
  refine Finset.mem_image.mpr ⟨(z i : ℚ), hmem, ?_⟩
  simp

private lemma isAlgebraic_sqrt_mem_acl {K : Type} [Field K] [CharZero K]
    (L : IntermediateField ℚ K) {y r : K} (hr : r ∈ L) (hy : y ^ 2 = r) :
    y ∈ L.acl := by
  rw [IntermediateField.mem_acl]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun q : Polynomial L => q.coeff 2) h0
    simp at hcoeff
  · simp [hy]

private lemma exists_mem_of_finset_biUnion_mem {α ι : Type*} (u : Ultrafilter α)
    (s : Finset ι) (f : ι → Set α) (hs : (⋃ i ∈ s, f i) ∈ (u : Filter α)) :
    ∃ i ∈ s, f i ∈ (u : Filter α) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hs
    exact absurd hs (Filter.empty_notMem (u : Filter α))
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hs
    rcases (Ultrafilter.union_mem_iff (f := u)).mp hs with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hfi⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

theorem buchi_set_finite :
    Set.Finite {p : ℤ × ℤ | p.2 ≠ 0 ∧ ∀ n ∈ Finset.range 26, IsSquare ((p.1 + (n : ℤ)) ^ 2 + p.2)} := by
  classical
  by_contra hinf
  have hSinf : Set.Infinite {p : ℤ × ℤ | p.2 ≠ 0 ∧
      ∀ n ∈ Finset.range 26, IsSquare ((p.1 + (n : ℤ)) ^ 2 + p.2)} := hinf
  let emb := hSinf.natEmbedding
  let seq : ℕ → ℤ × ℤ := fun i => (emb i).val
  have hseq_inj : Function.Injective seq := fun i j h => emb.injective (Subtype.ext h)
  have hseq_mem : ∀ i, (seq i).2 ≠ 0 ∧
      ∀ n ∈ Finset.range 26, IsSquare (((seq i).1 + (n : ℤ)) ^ 2 + (seq i).2) :=
    fun i => (emb i).prop
  let x : ℕ → ℤ := fun i => (seq i).1
  let a : ℕ → ℤ := fun i => (seq i).2
  have ha_ne : ∀ i, a i ≠ 0 := fun i => (hseq_mem i).1
  have hsq : ∀ (i : ℕ) (n : Fin 26), ∃ t : ℤ, (x i + (n.val : ℤ)) ^ 2 + a i = t ^ 2 := by
    intro i n
    obtain ⟨t, ht⟩ := (hseq_mem i).2 n.val (Finset.mem_range.mpr n.isLt)
    exact ⟨t, by simpa [sq] using ht⟩
  choose y hy_eq using hsq
  have hy01_inj : Function.Injective (fun i : ℕ => (y i 0, y i 1)) := by
    intro i j heq
    have h0 : y i 0 = y j 0 := congrArg Prod.fst heq
    have h1 : y i 1 = y j 1 := congrArg Prod.snd heq
    have hi0 := hy_eq i 0; have hi1 := hy_eq i 1
    have hj0 := hy_eq j 0; have hj1 := hy_eq j 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at hi0 hi1 hj0 hj1
    have hxi : 2 * x i + 1 = y i 1 ^ 2 - y i 0 ^ 2 := by linear_combination hi1 - hi0
    have hxj : 2 * x j + 1 = y j 1 ^ 2 - y j 0 ^ 2 := by linear_combination hj1 - hj0
    rw [h0, h1] at hxi
    have hx_eq : x i = x j := by omega
    have ha_eq : a i = a j := by rw [hx_eq, h0] at hi0; linarith
    exact hseq_inj (Prod.ext hx_eq ha_eq)
  let u : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  have hu_le : (u : Filter ℕ) ≤ Filter.cofinite := Ultrafilter.of_le Filter.cofinite
  let H : ℕ → ℝ := fun i =>
    Finset.univ.sup' Finset.univ_nonempty (fun n : Fin 26 => height (y i n : ℚ))
  have hH_ge : ∀ (i : ℕ) (n : Fin 26), height (y i n : ℚ) ≤ H i := fun i n =>
    Finset.le_sup' (fun n : Fin 26 => height (y i n : ℚ)) (Finset.mem_univ n)
  have hH_tendsto : Tendsto H u atTop := by
    refine Tendsto.mono_left ?_ hu_le
    rw [tendsto_atTop]
    intro B
    rw [Filter.eventually_cofinite]
    have hsub : {i : ℕ | ¬ B ≤ H i} ⊆
        {i : ℕ | (y i 0).natAbs ≤ Nat.ceil (Real.exp B) ∧
                 (y i 1).natAbs ≤ Nat.ceil (Real.exp B)} := by
      intro i hi
      simp only [Set.mem_ofPred_eq, not_le] at hi ⊢
      have hbd : ∀ n : Fin 26, (y i n).natAbs ≤ Nat.ceil (Real.exp B) := by
        intro n
        have h1 : height (y i n : ℚ) < B := lt_of_le_of_lt (hH_ge i n) hi
        rw [height_intCast ℚ (y i n)] at h1
        have h2 : max 1 ‖y i n‖ < Real.exp B :=
          (Real.log_lt_iff_lt_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp h1
        have hnorm : ‖y i n‖ = ((y i n).natAbs : ℝ) := by
          rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h3 : ((y i n).natAbs : ℝ) ≤ (Nat.ceil (Real.exp B) : ℝ) :=
          (lt_of_le_of_lt (hnorm ▸ le_max_right 1 _) h2).le.trans (Nat.le_ceil (Real.exp B))
        exact Nat.cast_le.mp h3
      exact ⟨hbd 0, hbd 1⟩
    refine Set.Finite.subset ?_ hsub
    let N := Nat.ceil (Real.exp B)
    let box : Set (ℤ × ℤ) :=
      (Set.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Set.Icc (-(N : ℤ)) (N : ℤ))
    have hbox_fin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    refine Set.Finite.of_finite_image (hbox_fin.subset ?_) hy01_inj.injOn
    rintro _ ⟨i, ⟨h0, h1⟩, rfl⟩
    dsimp only [box]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  let U := Ultrafield u (fun _ : ℕ => ℚ)
  let YU : Fin 26 → U := fun n => Ultrafield.mk (u := u) (fun i => (y i n : ℚ))
  let K : IntermediateField ℚ U := IntermediateField.adjoin ℚ (Set.range YU)
  have : Countable K := countable_adjoin_range_fin YU
  let φ : K →+* U := K.val.toRingHom
  let Y : Fin 26 → K := fun n => ⟨YU n, IntermediateField.subset_adjoin ℚ _ ⟨n, rfl⟩⟩
  let X : K := (Y 1 ^ 2 - Y 0 ^ 2 - 1) / 2
  let A : K := Y 0 ^ 2 - X ^ 2
  have hval_X : K.val X = Ultrafield.mk (u := u) (fun i => (x i : ℚ)) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : U) ≠ 0)
    have h2X : 2 * K.val X = (YU 1) ^ 2 - (YU 0) ^ 2 - 1 := by
      change 2 * (((YU 1) ^ 2 - (YU 0) ^ 2 - 1) / 2) = _
      ring
    rw [h2X]
    have h2 : (2 : U) = Ultrafield.mk (u := u) (fun _ => (2 : ℚ)) := by
      rw [← map_ofNat (Ultrafield.mk (u := u) (F := fun _ => ℚ)) 2]; rfl
    have h1 : (1 : U) = Ultrafield.mk (u := u) (fun _ => (1 : ℚ)) := by
      rw [← map_one (Ultrafield.mk (u := u) (F := fun _ => ℚ))]; rfl
    rw [h2, h1, ← map_pow, ← map_pow, ← map_sub, ← map_sub, ← map_mul]
    apply Ultrafield.mk_eq_mk.mpr
    refine Eventually.of_forall fun i => ?_
    have hi0 := hy_eq i 0; have hi1 := hy_eq i 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at hi0 hi1
    have hq0 : ((x i : ℚ)) ^ 2 + (a i : ℚ) = ((y i 0 : ℚ)) ^ 2 := by exact_mod_cast hi0
    have hq1 : ((x i : ℚ) + 1) ^ 2 + (a i : ℚ) = ((y i 1 : ℚ)) ^ 2 := by exact_mod_cast hi1
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    linarith
  have hval_A : K.val A = Ultrafield.mk (u := u) (fun i => (a i : ℚ)) := by
    change (YU 0) ^ 2 - (K.val X) ^ 2 = _
    rw [hval_X, ← map_pow, ← map_pow, ← map_sub]
    apply Ultrafield.mk_eq_mk.mpr
    refine Eventually.of_forall fun i => ?_
    have hi0 := hy_eq i 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hi0
    have hq0 : ((x i : ℚ)) ^ 2 + (a i : ℚ) = ((y i 0 : ℚ)) ^ 2 := by exact_mod_cast hi0
    simp only [Pi.sub_apply, Pi.pow_apply]
    linarith
  have hY_eq : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A := by
    intro n
    apply K.val.injective
    change K.val (Y n) ^ 2 = (K.val X + (n.val : U)) ^ 2 + K.val A
    rw [hval_X, hval_A]
    change (YU n) ^ 2 = _
    have hn : (n.val : U) = Ultrafield.mk (u := u) (fun _ => (n.val : ℚ)) := by
      rw [← map_natCast (Ultrafield.mk (u := u) (F := fun _ => ℚ)) n.val]; rfl
    rw [hn, ← map_pow, ← map_add, ← map_pow, ← map_add]
    apply Ultrafield.mk_eq_mk.mpr
    refine Eventually.of_forall fun i => ?_
    have hin := hy_eq i n
    have hqn : ((x i : ℚ) + (n.val : ℚ)) ^ 2 + (a i : ℚ) = ((y i n : ℚ)) ^ 2 := by
      exact_mod_cast hin
    simp only [Pi.add_apply, Pi.pow_apply]
    exact hqn.symm
  have hA0 : A ≠ 0 := by
    intro h0
    have h1 : K.val A = 0 := by rw [h0, map_zero]
    rw [hval_A, Ultrafield.mk_eq_zero] at h1
    obtain ⟨i, hi⟩ := h1.exists
    exact ha_ne i (by exact_mod_cast hi)
  have hK_top : IntermediateField.adjoin ℚ (Set.range Y) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : K ≤ (IntermediateField.adjoin ℚ (Set.range Y)).map K.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨n, rfl⟩
      exact ⟨Y n, IntermediateField.subset_adjoin ℚ _ ⟨n, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle z.prop
    have : w = z := Subtype.ext hwz
    rwa [← this]
  have hacl_XA : (IntermediateField.adjoin ℚ ({X, A} : Set K)).acl = ⊤ := by
    rw [eq_top_iff, ← hK_top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    refine isAlgebraic_sqrt_mem_acl (IntermediateField.adjoin ℚ ({X, A} : Set K)) ?_ (hY_eq n)
    have hXm : X ∈ IntermediateField.adjoin ℚ ({X, A} : Set K) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert X _)
    have hAm : A ∈ IntermediateField.adjoin ℚ ({X, A} : Set K) :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem X (Set.mem_singleton A))
    exact add_mem (pow_mem (add_mem hXm (natCast_mem _ n.val)) 2) hAm
  by_cases h0 : IsAlgebraic ℚ X ∧ IsAlgebraic ℚ A
  · -- Case d = 0: X and A both algebraic over ℚ
    have hacl_bot : (⊥ : IntermediateField ℚ K).acl = ⊤ := by
      rw [eq_top_iff, ← hacl_XA, IntermediateField.acl_le_acl, IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · rw [IntermediateField.acl_bot]; exact mem_algebraicClosure_iff.mpr h0.1
      · rw [IntermediateField.acl_bot]; exact mem_algebraicClosure_iff.mpr h0.2
    have hYalg : ∀ n : Fin 26, IsAlgebraic ℚ (YU n) := by
      intro n
      have hmem : Y n ∈ (⊥ : IntermediateField ℚ K).acl := by rw [hacl_bot]; trivial
      rw [IntermediateField.acl_bot, mem_algebraicClosure_iff] at hmem
      obtain ⟨p, hp0, hp⟩ := hmem
      refine ⟨p, hp0, ?_⟩
      change Polynomial.aeval (K.val (Y n)) p = 0
      rw [Polynomial.aeval_algHom_apply, hp, map_zero]
    obtain ⟨s0, hs0⟩ := eventually_finite_of_isAlgebraic_mk (fun i => y i 0) (hYalg 0)
    obtain ⟨s1, hs1⟩ := eventually_finite_of_isAlgebraic_mk (fun i => y i 1) (hYalg 1)
    have hev : ∀ᶠ i in u, (y i 0, y i 1) ∈ (s0 ×ˢ s1 : Finset (ℤ × ℤ)) := by
      filter_upwards [hs0, hs1] with i h0' h1'
      exact Finset.mem_product.mpr ⟨h0', h1'⟩
    have hfin_set : {i : ℕ | (y i 0, y i 1) ∈ (s0 ×ˢ s1 : Finset (ℤ × ℤ))}.Finite :=
      Set.Finite.of_finite_image ((s0 ×ˢ s1).finite_toSet.subset (by rintro _ ⟨i, hi, rfl⟩; exact hi))
        hy01_inj.injOn
    have hcompl : {i : ℕ | (y i 0, y i 1) ∈ (s0 ×ˢ s1 : Finset (ℤ × ℤ))}ᶜ ∈ (u : Filter ℕ) :=
      hu_le (Filter.mem_cofinite.mpr (by simpa using hfin_set))
    have hempty := Filter.inter_mem hev hcompl
    rw [Set.inter_compl_self] at hempty
    exact Filter.empty_notMem (u : Filter ℕ) hempty
  · -- Shared ArithmeticLimit + TangentBound setup for d = 1 and d = 2
    have hbd : ∀ z : K, ∃ C : ℝ, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i := by
      let B0 : Subfield U := Ultrafield.bddHeight hH_tendsto
      let B : IntermediateField ℚ U :=
        { B0 with
          algebraMap_mem' := fun q => by
            rw [eq_ratCast, Rat.cast_def]
            exact div_mem (intCast_mem B0 q.num) (natCast_mem B0 q.den) }
      have hle : K ≤ B := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨n, rfl⟩
        exact (Ultrafield.mk_mem_bddHeight (h := hH_tendsto)).mpr
          ⟨1, Eventually.of_forall fun i => by simpa using hH_ge i n⟩
      intro z
      exact (Ultrafield.mem_bddHeight (h := hH_tendsto)).mp (hle z.prop)
    obtain ⟨ℓ⟩ := ArithmeticLimit.construct H φ hH_tendsto hbd
    let G := ArithmeticLimit.restrict ℓ.G (RingHom.id K)
    have hinBase : Transfer.InBase (fun _ : ℕ => ℚ) φ (RingHom.id K) :=
      fun z => ⟨(φ z).rep, by simp⟩
    let τ := Transfer.stepLimit (fun _ : ℕ => ℚ) ℓ (RingHom.id K)
    have hsteps : G.Steps τ := hinBase.steps ℓ
    have hrjb : RationalJacobianBound :=
      rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound
    have hlogjac : G.LogJac ℚ τ :=
      hinBase.logJac ℓ hrjb hH_tendsto (negligibleFieldCost_rat hH_tendsto) hbd
    have htb_thm : TangentBound :=
      tangentBound_of_transfer dlogIsometry
        (foliationTransfer (slopeInequality InvariantTheory.tensorPrinciple))
    have hrat_le : ∀ᵐ v ∂G.μ, ∀ q : ℚ, G.abs v (algebraMap ℚ K q) ≤ 1 := by
      filter_upwards [G.ae_rat] with v hrat q
      exact abs_rat_le_one G hrat q
    have hex_n₀ : ∃ n₀ : Fin 26, ∀ᶠ i in u, height (y i n₀ : ℚ) = H i := by
      have hall : ∀ i : ℕ, ∃ n : Fin 26, height (y i n : ℚ) = H i := fun i =>
        let ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun n : Fin 26 => height (y i n : ℚ))
        ⟨n, hn.symm⟩
      have hunion : (⋃ n ∈ (Finset.univ : Finset (Fin 26)), {i : ℕ | height (y i n : ℚ) = H i}) =
          Set.univ := by
        ext i; simp [hall i]
      have hmem : (⋃ n ∈ (Finset.univ : Finset (Fin 26)), {i : ℕ | height (y i n : ℚ) = H i}) ∈
          (u : Filter ℕ) := by
        rw [hunion]; exact Filter.univ_mem
      obtain ⟨n₀, _, hn₀⟩ := exists_mem_of_finset_biUnion_mem u Finset.univ _ hmem
      exact ⟨n₀, hn₀⟩
    obtain ⟨n₀, hn₀⟩ := hex_n₀
    have hpos : 0 < heightG G (Y n₀) := by
      have hYn₀ : Ultrafield.mk (u := u) (fun i => (y i n₀ : ℚ)) = φ (Y n₀) := rfl
      obtain ⟨g, _, hg_lim, hg_int⟩ := ℓ.integral (ℓ.ctrl hYn₀).abs
      have hgeq : ∀ v, g v = |Real.log (G.abs v (Y n₀))| := fun v =>
        tendsto_nhds_unique (hg_lim v) ((ℓ.val_lim v hYn₀).abs.congr fun z => by
          rw [abs_div, abs_of_pos (ℓ.scl_pos z)])
      have hlim2 : Tendsto (fun i => (∑ᶠ w : Place ℚ, w.weight * |Real.log (w.abv (y i n₀ : ℚ))|) / H i)
          u (𝓝 (2 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hn₀, hH_tendsto.eventually (eventually_gt_atTop 0)] with i hi hHi
        rw [ArithmeticLimit.abs_log_sum (y i n₀ : ℚ), hi, mul_div_cancel_right₀ _ hHi.ne']
      have hint2 : ∫ v, |Real.log (G.abs v (Y n₀))| ∂G.μ = 2 := by
        have hEq := tendsto_nhds_unique hg_int hlim2
        change ∫ v, |Real.log (G.abs v (Y n₀))| ∂ℓ.G.μ = 2
        simpa only [hgeq] using hEq
      have hht1 : heightG G (Y n₀) = 1 := by
        unfold heightG logPos
        rw [integral_div, integral_add (G.integrable _).abs (G.integrable _), G.prod_eq, add_zero, hint2]
        norm_num
      linarith
    by_cases hXalg : IsAlgebraic ℚ X
    · -- Case d = 1, X algebraic, A transcendental
      have hAalg : ¬ IsAlgebraic ℚ A := fun hA => h0 ⟨hXalg, hA⟩
      have htbA : IsTranscendenceBasis ℚ ![A] := by
        rw [IntermediateField.tb_iff]
        refine ⟨?_, ?_⟩
        · rw [algebraicIndependent_singleton_iff (0 : Fin 1)]
          exact hAalg
        · rw [eq_top_iff, ← hacl_XA, IntermediateField.acl_le_acl, IntermediateField.adjoin_le_iff]
          rintro z (rfl | rfl)
          · have hXbot : X ∈ (⊥ : IntermediateField ℚ K).acl := by
              rw [IntermediateField.acl_bot, mem_algebraicClosure_iff]; exact hXalg
            exact IntermediateField.acl_mono bot_le hXbot
          · exact IntermediateField.le_acl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
      have : FiniteDimensional K (Derivation ℚ K K) :=
        Module.Finite.of_basis (derivationBasisOfTranscendenceBasis htbA)
      obtain ⟨m, hm, hmin, hv⟩ := htb_thm K ℓ.V ℚ G τ hrat_le hsteps hlogjac
      exact contradiction_dimOne_X_alg hm hmin (hv.mono fun _ h => h.2) hY_eq hXalg htbA hpos
    · by_cases hAXalg : IsAlgebraic (IntermediateField.adjoin ℚ ({X} : Set K)) A
      · -- Case d = 1, X transcendental, A algebraic over ℚ(X)
        have htbX : IsTranscendenceBasis ℚ ![X] := by
          rw [IntermediateField.tb_iff]
          refine ⟨?_, ?_⟩
          · rw [algebraicIndependent_singleton_iff (0 : Fin 1)]
            exact hXalg
          · rw [eq_top_iff, ← hacl_XA, IntermediateField.acl_le_acl, IntermediateField.adjoin_le_iff]
            rintro z (rfl | rfl)
            · exact IntermediateField.le_acl _ (IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩)
            · have hr : Set.range (![X] : Fin 1 → K) = {X} := by ext z; simp
              rw [hr]
              exact IntermediateField.mem_acl.mpr hAXalg
        have : FiniteDimensional K (Derivation ℚ K K) :=
          Module.Finite.of_basis (derivationBasisOfTranscendenceBasis htbX)
        obtain ⟨m, hm, hmin, hv⟩ := htb_thm K ℓ.V ℚ G τ hrat_le hsteps hlogjac
        exact contradiction_dimOne_X_transc hm hmin (hv.mono fun _ h => h.2) hY_eq hA0 htbX hpos
      · -- Case d = 2, X and A algebraically independent over ℚ
        have htbXA : IsTranscendenceBasis ℚ ![X, A] := by
          rw [IntermediateField.tb_iff]
          refine ⟨?_, ?_⟩
          · have haiX : AlgebraicIndependent ℚ (![X] : Fin 1 → K) := by
              rw [algebraicIndependent_singleton_iff (0 : Fin 1)]; exact hXalg
            have haiA : AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range (![X] : Fin 1 → K)))
                (![A] : Fin 1 → K) := by
              rw [algebraicIndependent_singleton_iff (0 : Fin 1)]
              have hr : Set.range (![X] : Fin 1 → K) = {X} := by ext z; simp
              rw [hr]; exact hAXalg
            have hsum := IntermediateField.ai_sum_iff.mpr ⟨haiX, haiA⟩
            let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
              { toFun := Sum.elim (fun _ => 0) (fun _ => 1)
                invFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
                left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
                right_inv := by intro i; fin_cases i <;> rfl }
            refine (algebraicIndependent_equiv' e ?_).mp hsum
            ext x
            rcases x with (i | i) <;> fin_cases i <;> rfl
          · have hr : Set.range (![X, A] : Fin 2 → K) = {X, A} := by
              ext z
              simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨i, rfl⟩; fin_cases i <;> simp
              · rintro (rfl | rfl)
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
            rw [hr]
            exact hacl_XA
        have : FiniteDimensional K (Derivation ℚ K K) :=
          Module.Finite.of_basis (derivationBasisOfTranscendenceBasis htbXA)
        obtain ⟨m, hm, hmin, hv⟩ := htb_thm K ℓ.V ℚ G τ hrat_le hsteps hlogjac
        exact contradiction_dimTwo hm hmin (hv.mono fun _ h => h.2) hY_eq htbXA hpos

end BuchiSquareUniform
