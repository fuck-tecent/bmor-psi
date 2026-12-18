import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part030

open IntermediateField
open MvPolynomial

namespace Port322
section Source503
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {ι κ : Type*}
section
variable {α β γ : Type*} {x : ι → α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_map (hx : (Set.range x).Finite) (f : α → β) :
    (Set.range (fun i ↦ f (x i))).Finite := by
  rw [← Function.comp_def, Set.range_comp]
  exact hx.image _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_map_iff {f : α → β} (hf : Function.Injective f) :
    (Set.range (fun i ↦ f (x i))).Finite ↔ (Set.range x).Finite := by
  refine ⟨fun h ↦ ?_, fun hx ↦ finiteRange_map hx _⟩
  rw [← Function.comp_def, Set.range_comp] at h
  exact h.of_finite_image hf.injOn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_comp (hx : (Set.range x).Finite) (f : κ → ι) :
    (Set.range (fun i ↦ x (f i))).Finite :=
  hx.subset (Set.range_comp_subset_range _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_option (hx : (Set.range x).Finite) (a : α) :
    (Set.range (fun i ↦ Option.elim i a x)).Finite := by
  rw [Option.range_elim]
  exact hx.insert _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_sumElim {y : κ → α} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    (Set.range (Sum.elim x y)).Finite := by
  rw [Set.Sum.elim_range]
  exact hx.union hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_map₂ {y : ι → β} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite)
    (f : α → β → γ) :
    (Set.range (fun i ↦ f (x i) (y i))).Finite := by
  refine (hx.image2 f hy).subset ?_
  rintro _ ⟨i, rfl⟩
  exact Set.mem_image2_of_mem (Set.mem_range_self _) (Set.mem_range_self _)
end
open IntermediateField
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jointField (x : ι → K) : IntermediateField ℚ K := adjoin ℚ (Set.range x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_eq (x : ι → K) : jointDegree x = Module.finrank ℚ (jointField x) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mem_jointField (x : ι → K) (i : ι) : x i ∈ jointField x :=
  subset_adjoin ℚ _ ⟨i, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointField_le {F : IntermediateField ℚ K} :
    jointField x ≤ F ↔ ∀ i, x i ∈ F :=
  adjoin_le_iff.trans Set.range_subset_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointField_mono (h : Set.range x ⊆ Set.range y) :
    jointField x ≤ jointField y :=
  adjoin.mono ℚ _ _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jointRep (x : ι → K) (i : ι) : jointField x := ⟨x i, mem_jointField x i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_jointRep (x : ι → K) (i : ι) : (jointRep x i : K) = x i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finiteRange_jointRep (h : (Set.range x).Finite) :
    (Set.range (jointRep x)).Finite :=
  (finiteRange_map_iff Subtype.val_injective).mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointField_sumElim (x : ι → K) (y : κ → K) :
    jointField (Sum.elim x y) = jointField x ⊔ jointField y := by
  rw [jointField, Set.Sum.elim_range, adjoin_union]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_sumElim_le (x : ι → K) (y : κ → K) :
    jointDegree (Sum.elim x y) ≤ jointDegree x * jointDegree y := by
  rw [jointDegree_eq, jointField_sumElim]
  exact finrank_sup_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointField_map (f : K →ₐ[ℚ] L) (x : ι → K) :
    jointField (fun i ↦ f (x i)) = (jointField x).map f := by
  rw [jointField, ← Function.comp_def, Set.range_comp]
  exact (adjoin_map ℚ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (x : ι → K) :
    jointDegree (fun i ↦ f (x i)) = jointDegree x := by
  let g := (RingHomClass.toRingHom f).toRatAlgHom
  change jointDegree (fun i ↦ g (x i)) = _
  rw [jointDegree_eq, jointField_map]
  exact ((jointField x).equivMap g).toLinearEquiv.finrank_eq.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_pos_iff : 0 < jointDegree x ↔ NumberField (jointField x) := by
  rw [jointDegree_eq]
  refine ⟨fun h ↦ ?_, fun _ ↦ Module.finrank_pos⟩
  exact @NumberField.mk _ _ _ (Module.finite_of_finrank_pos h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_one_iff : jointDegree x = 1 ↔ ∀ i, x i ∈ (⊥ : IntermediateField ℚ K) :=
  finrank_adjoin_eq_one_iff.trans Set.range_subset_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_rat (x : ι → ℚ) : jointDegree x = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ ℚ).algebraMap_mem (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_ratCast (x : ι → ℚ) : jointDegree (fun i ↦ (x i : K)) = 1 :=
  jointDegree_one_iff.mpr fun i ↦ (⊥ : IntermediateField ℚ K).algebraMap_mem (x i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_zero : jointDegree (0 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ zero_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_one : jointDegree (1 : ι → K) = 1 :=
  jointDegree_one_iff.mpr fun _ ↦ one_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_pos_iff_of_finite (hx : (Set.range x).Finite) :
    0 < jointDegree x ↔ ∀ i, IsAlgebraic ℚ (x i) := by
  rw [jointDegree_pos_iff]
  refine ⟨fun _ i ↦ ?_, fun h ↦ ?_⟩
  · exact (Algebra.IsAlgebraic.isAlgebraic (jointRep x i)).algHom (jointField x).val
  · have := hx.to_subtype
    exact @NumberField.mk _ _ _ <| finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (h i).isIntegral
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_le_of_mem (F : IntermediateField ℚ K) [NumberField F]
    (h : ∀ i, x i ∈ F) :
    jointDegree x ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right (jointField_le.mpr h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_le [NumberField K] (x : ι → K) :
    jointDegree x ≤ Module.finrank ℚ K := by
  rw [jointDegree_eq, ← finrank_top' (E := K)]
  exact finrank_le_of_le_right le_top
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_mono_of_pos (hy : 0 < jointDegree y) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  have := jointDegree_pos_iff.mp hy
  jointDegree_le_of_mem (jointField y) h
variable [Algebra.IsAlgebraic ℚ K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_pos (hx : (Set.range x).Finite) : 0 < jointDegree x :=
  (jointDegree_pos_iff_of_finite hx).mpr fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma numberField_jointField (hx : (Set.range x).Finite) : NumberField (jointField x) :=
  jointDegree_pos_iff.mp (jointDegree_pos hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_mono (hy : (Set.range y).Finite) (h : ∀ i, x i ∈ jointField y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono_of_pos (jointDegree_pos hy) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_le_of_subset (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    jointDegree x ≤ jointDegree y :=
  jointDegree_mono hy (jointField_le.mp (jointField_mono h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jointDegree_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    jointDegree (fun i ↦ x (f i)) ≤ jointDegree x :=
  jointDegree_mono hx fun i ↦ mem_jointField x (f i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma minpoly_degree_le_jointDegree (hx : (Set.range x).Finite) (i : ι) :
    (minpoly ℚ (x i)).natDegree ≤ jointDegree x := by
  rw [← jointDegree_const (ι := Unit)]
  exact jointDegree_comp_le hx (fun _ ↦ i)
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source503
section Source519
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma adjoin_intCast (x : ι → ℤ) :
    Erdos322Aux.rootAlias09 ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, Erdos322Aux.rootAlias02]
  rintro _ ⟨j, rfl⟩
  exact Erdos322Aux.rootAlias06 _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, Erdos322Aux.rootAlias05]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := Erdos322Aux.rootAlias09 ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dite_eq_left ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source519
end Port322
namespace Port322
section Source084
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)
end OAI.NumberTheory.ABC.Polar
end
end Source084
section Source085
section
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pure [Zero M] (d : ℕ) (v : Finset I → M) : Prop :=
  ∀ s, s.card ≠ d → v s = 0
variable [DecidableEq I] [AddCommGroup M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lower (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def raise (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lower_apply (i : I) (v : Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma raise_apply (i : I) (v : Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lower_comm (i k : I) (v : Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he : i = k
  · subst k; rfl
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, hi, hk, he, Ne.symm he, Finset.insert_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lower_raise_comm {i k : I} (h : i ≠ k) (v : Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, raise_apply, hi, hk, h, h.symm, Finset.mem_erase,
      Finset.erase_insert_of_ne h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma commutator (i : I) (v : Finset I → M) (s : Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  by_cases hi : i ∈ s
  · simp [lower_apply, raise_apply, hi, Finset.insert_erase hi]
  · simp [lower_apply, raise_apply, hi, Finset.erase_insert hi]
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def down (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def up (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
variable (A : I → J → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_apply (j : J) (v : Finset I → M) :
    down A j v = ∑ i, A i j • lower i v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma up_apply (j : J) (v : Finset I → M) :
    up A j v = ∑ i, A i j • raise i v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    down A j v s = ∑ i, A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply, Finset.sum_apply, lower_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma up_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    up A j v s = ∑ i, A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply, Finset.sum_apply, raise_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_down {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply, apply_ite f]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_up {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_congr (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply, down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_zero (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h, map_zero, Pi.zero_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pure_down {d : ℕ} (j : J) {v : Finset I → M} (h : Pure (d + 1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pure_up {d : ℕ} (j : J) {v : Finset I → M} (h : Pure d v) :
    Pure (d + 1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega), smul_zero]
  · exact smul_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_comm (j l : J) (v : Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm, smul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_raise (j : J) (i : I) (v : Finset I → M) (s : Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [down_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub, commutator]
  · intro k _ hk
    rw [lower_raise_comm hk, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma down_up (j l : J) (v : Finset I → M) (s : Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i, A i l • A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [up_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, down_raise]
end OAI.NumberTheory.ABC.Polar.Cube
end
end Source085
section Source086
namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype
variable {I J : Type*} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem raise_adjoint (i : I) (v w : Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct, raise_apply, lower_apply, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    (add_zero), zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
variable (A : I → J → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem up_adjoint (j : J) (v w : Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply, down_apply, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, raise_adjoint]
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Q_zero (s : Finset I) : Q A s 0 = 0 := by simp [Q]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sum_Q (y : J → Finset I → ℝ) :
    ∑ s, Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l, y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply, down_up]
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem laplacian (y : J → Finset I → ℝ)
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) =
      (∑ s, Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l, down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub, up_adjoint, hc j l, sub_add_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem Q_pos [Nonempty I] (h : Moments A) (s : Finset I)
    (hs : 100 * s.card ≤ card I) (v : J → ℝ) (hv : v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j, v j ^ 2
  let x i := ∑ j, (A i j : ℝ) * v j
  have hb : 0 < b := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hsum :
      (10 * b * ∑ i, x i ^ 2) - (∑ i, x i ^ 4) -
        (∑ i, if i ∈ s then 100 * b ^ 2 else (0 : ℝ)) ≤
      10 * b * Q A s v := by
    change _ ≤ 10 * b * ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • x i ^ 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul, one_smul]
      linear_combination sq_nonneg (10 * b - x i ^ 2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i ^ 2)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, show (∑ i, x i ^ 2) = card I * b from h.second v] at hsum
  have hcard : 100 * (s.card : ℝ) ≤ card I := by exact_mod_cast hs
  have h4 : (∑ i, x i ^ 4) ≤ 3 * (card I : ℝ) * b ^ 2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hp : 0 < 6 * (card I : ℝ) * b ^ 2 := by positivity
  linear_combination hsum + h4 + b ^ 2 * hcard + hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic [Nonempty I] (h : Moments A) {d : ℕ} (hd : 100 * d ≤ card I)
    (y : J → Finset I → ℝ) (hy : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j))
    (hz : ∀ j, down A j (∑ l, up A l (y l)) = 0) : y = 0 := by
  let z (s : Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs : z s ≠ 0) : 0 < Q A s (z s) := by
    have hs' : s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs : z s = 0
    · rw [hs, Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos : 0 < ∑ t, Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s, Finset.mem_univ s, pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
end OAI.NumberTheory.ABC.Polar.Cube
end Source086
section Source087
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) := {
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  , add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l] }
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pure_divergence {d : ℕ} {y : J → Finset I → M} (hy : ∀ j, Pure d (y j)) :
    Pure (d + 1) (divergence A y) := by
  intro s hs
  change (∑ l, up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma map_divergence {N : Type*} [AddCommGroup N] (f : M →+ N)
    (y : J → Finset I → M) (s : Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence, Finset.sum_apply, map_up]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp
variable [Module ℚ M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma closed_lap {d : ℕ} (y : J → Finset I → M) (hy : y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1), fun j l ↦ down_comm A j l _⟩
variable [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma injective_lap (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hy : y ∈ closed A d) (hz : lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let f : M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx : x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down, hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv : divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem potential [FiniteDimensional ℚ M] (h : Moments A)
    {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hp : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∃ v, Pure (d + 1) v ∧ ∀ j, down A j v = y j := by
  let S := closed (M := M) A d
  let T : S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨y, hp, hc⟩
  exact ⟨divergence A x.val, pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩
end OAI.NumberTheory.ABC.Polar.Cube
end Source087
section Source088
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Solves {K : Type*} [CommRing K] (A : I → J → ℤ) (D : ℕ)
    (w : Finset I → MvPolynomial J K) : Prop where
  homog (s : Finset I) : (w s).IsHomogeneous s.card
  equation (j : J) (s : Finset I) (hs : s.card < D) : down A j w s = X j * w s
variable [Nonempty I] [Fintype J] {A : I → J → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem nextLayer (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    {w : Finset I → MvPolynomial J ℚ} (hw : Solves A d w) :
    ∃ v : Finset I → MvPolynomial J ℚ,
      (∀ s, (v s).IsHomogeneous (d + 1)) ∧
      (∀ j s, s.card = d → down A j v s = X j * w s) := by
  let H := homogeneousSubmodule J ℚ (d + 1)
  have : FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s : Finset I) := if s.card = d then X j * w s else 0
  have hu j s : (u j s).IsHomogeneous (d + 1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j : J) (s : Finset I) : H := ⟨u j s, hu j s⟩
  have hyp (j : J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (ite_eq_right hs)
  have hy (j l : J) (s : Finset I) (hs : s.card + 1 = d) :
      H.subtype (down A j (y l) s) = X l * (X j * w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ ite_eq_left (ht.trans hs)
  have hyc (j l : J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs : s.card + 1 = d
    · apply H.subtype_injective
      rw [hy j l s hs, hy l j s hs, mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v, _, hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s), fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down, hv]
  exact ite_eq_left hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recurrence_rat (h : Moments A) (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∃ w : Finset I → MvPolynomial J ℚ, Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0, ⟨?_, by simp⟩, ite_eq_left rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd : 100 * d ≤ Fintype.card I := by omega
    obtain ⟨w, hw, hw0⟩ := ih hd
    obtain ⟨v, hvh, hv⟩ := nextLayer h hd hw
    let r (s : Finset I) := if s.card = d + 1 then v s else w s
    refine ⟨r, ⟨?_, ?_⟩, by simp [r, hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from ite_eq_right (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ ite_eq_right (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ ite_eq_left (by omega)
end OAI.NumberTheory.ABC.Polar.Cube
end Source088
section Source089
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}
section
variable {K L : Type*} [CommRing K] [CommRing L] {w : Finset I → MvPolynomial J K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Solves.scale (hw : Solves A D w) (a : K) :
    Solves A D (fun s ↦ C a * w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Solves.reduce (hw : Solves A D w) (f : K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down, hw.equation j s hs, Erdos322Aux.rootAlias29, map_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Solves.reflect {f : K →+* L} (hf : Function.Injective f)
    (hw : Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down, hw.equation j s hs, Erdos322Aux.rootAlias29, map_X]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  letI : Algebra (MvPolynomial J ℤ) (MvPolynomial J ℚ) := MvPolynomial.algebraMvPolynomial
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recurrence_mod [Nonempty I] [Fintype J] (h : Moments A)
    (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w : Finset I → MvPolynomial J (ZMod p), Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w, hw, hw0⟩ := recurrence_rat h D hD
  obtain ⟨d, hd, v, heq⟩ := clear w
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv : Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0 : v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0, mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_, (hv.reduce (algebraMap ℤ (ZMod p))).scale (d : ZMod p)⁻¹, ?_⟩
  rw [hv0, map_C, ← Erdos322Aux.rootAlias29]
  change C ((d : ZMod p)⁻¹ * (d : ZMod p)) = _
  simp [hdp]
end OAI.NumberTheory.ABC.Polar.Cube
end Source089
section Source090
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
noncomputable section
variable {I J K : Type*} [Fintype I] [CommRing K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def val (w : Finset I → MvPolynomial J K) (m : I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i, m i ≤ 1 then w m.support else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def extend (w : Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)
section Basis
variable (w : Finset I → MvPolynomial J K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend_monomial (m : I →₀ ℕ) (a : K) :
    extend w (monomial m a) = a • val w m := by
  have he : monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, extend, Module.Basis.constr_basis]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend_one : extend w 1 = w ∅ := by
  rw [show (1 : MvPolynomial I K) = monomial 0 1 from rfl, extend_monomial]
  simp [val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend_kill (i : I) (g : MvPolynomial I K) :
    extend w (X i ^ 2 * g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h : ¬ ∀ j, (m + Finsupp.single i 2 : I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single, extend_monomial, val, ite_eq_right h, smul_zero]
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem val_succ (i : I) (m : I →₀ ℕ) :
    val w (m + Finsupp.single i 1) = if ∀ k, m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h : (∀ k, (m + Finsupp.single i 1 : I →₀ ℕ) k ≤ 1) ↔ (∀ k, m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply, Finsupp.mem_support_iff, not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h, hi⟩ k
      by_cases hik : i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply, hik] using h k
  simp only [val, h, ite_and]
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
  simp
end Basis
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem card_eq {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1 : ℕ)) m := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h : m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h, one_smul]
variable [DecidableEq I] {A : I → J → ℤ} {D : ℕ} {w : Finset I → MvPolynomial J K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend_homog (hw : Solves A D w) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem val_equation (hw : Solves A D w) (j : J) (m : I →₀ ℕ)
    (hm : Finsupp.weight (fun _ ↦ (1 : ℕ)) m < D) :
    ∑ i, A i j • val w (m + Finsupp.single i 1) = X j * val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i, m i ≤ 1
  · simp only [ite_eq_left hs]
    rw [← down_apply_apply, hw.equation j _ (by rwa [card_eq hs])]
  · simp only [ite_eq_right hs, smul_zero, mul_zero, Finset.sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem extend_intertwines (hw : Solves A D w)
    (j : J) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd : 1 + d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j : K)) j * g) = X j * extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial m a hm =>
    rw [linForm, Finset.sum_mul, map_sum]
    rw [extend_monomial, mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Int.cast_smul_eq_zsmul, smul_comm a,
      mul_comm, ← pow_one (X i : MvPolynomial I K), ← monomial_add_single,
      extend_monomial]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem square (hw : Solves A D w) (hw0 : w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j : K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩
end
end OAI.NumberTheory.ABC.Polar.Cube
end Source090
section Source091
namespace OAI.NumberTheory.ABC.Polar
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sum_pow_mem {T R : Type*} [CommSemiring R] (I : Ideal R)
    (x : T → R) (hx : ∀ t, x t ^ 2 ∈ I) (s : Finset T) :
    (∑ t ∈ s, x t) ^ (s.card + 1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def annihilator {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    (L : R →+ S) : Ideal R := {
  carrier := {x | ∀ y, L (x * y) = 0}
  zero_mem' y := by rw [zero_mul, map_zero]
  , add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, map_add, hx, hx', add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc, hx] }
open MvPolynomial
variable {T I J K : Type*} [Fintype T] [Fintype I] [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem foldRetraction (A : I → J → K) {D q : ℕ}
    (r : LineRetraction (fun i : T × I ↦ A i.2) D 2)
    (hq : q = Fintype.card T + 1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i : I) : MvPolynomial (T × I) K := ∑ t, X (t, i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t, i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [Erdos322Aux.rootAlias30, r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he : aeval Y (linForm A j) = linForm (fun i : T × I ↦ A i.2) j := by
      simp only [linForm, map_sum, map_smul, aeval_X, Y, Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j * g)) = _
    rw [map_mul (aeval Y), he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i ^ q * g)) = 0
    rw [map_mul (aeval Y), map_pow, aeval_X, hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t, i)) (fun t ↦ r.kill (t, i)) Finset.univ
    exact hmem _
end OAI.NumberTheory.ABC.Polar
end Source091
section Source092
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
section Inverse
variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma polar_aux {f : I → ℝ} {g : I → ℝ} {v w : J → ℝ} {c : ℝ}
    (hfg : ∑ i, (f i + g i) ^ 2 = c * ∑ j, (v j + w j) ^ 2)
    (hf : ∑ i, f i ^ 2 = c * ∑ j, v j ^ 2)
    (hg : ∑ i, g i ^ 2 = c * ∑ j, w j ^ 2) :
    ∑ i, f i * g i = c * ∑ j, v j * w j := by
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg / 2 - hf / 2 - hg / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mixed (h : Moments A) (v w : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) * (∑ j, (A i j : ℝ) * w j) =
    (card I : ℝ) * ∑ j, v j * w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add, Finset.sum_add_distrib] using h.second (fun j ↦ v j + w j)
variable [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma orthogonal (h : Moments A) (j l : J) :
    ∑ i, A i j * A i l = (card I : ℤ) * if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma inverse [Nonempty I] (h : Moments A) (p : ℕ) [Fact p.Prime] (hp : card I < p) :
    ∃ b : J → I → ZMod p, ∀ j l,
      ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0 := by
  have hi : (card I : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I : ZMod p)⁻¹ * A i j, fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod p)) (orthogonal h j l)
end Inverse
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lineRetraction : LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I * q / 10000
  let T := Fin (q - 1)
  have : Nonempty T := ⟨⟨0, by omega⟩⟩
  have ht : q = card T + 1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD : 100 * D ≤ card (T × I) := by
    rw [card_prod]
    have hq' : q ≤ card T * 2 := by omega
    have hb : card I * q ≤ card T * card I * 2 :=
      calc
        _ ≤ card I * (card T * 2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w, hw, hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht
end OAI.NumberTheory.ABC.Polar
end Source092
section Source093
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter Fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polar : PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  let _wn := @W.ringData.{0}
  classical
  filter_upwards [lineRetraction hA hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b, hb'⟩, ⟨r⟩⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hdiv : D / p ^ (s - 1) ≤ card I * q / 10000 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
           _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩
end OAI.NumberTheory.ABC.Polar
end
end Source093
end Port322
namespace Port322
section Source126
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Spec : Prop :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)
end OAI.NumberTheory.ABC.Transport.Hermite
end
end Source126
section Source127
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def strip (s X : ℝ) : ℝ := exp (-X / (16*s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Scheduled (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ, PathBudgets s a L j σ h ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ
end OAI.NumberTheory.ABC.Transport.Expansion
end
end
end Source127
section Source128
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log sqrt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def overhead (s L : ℝ) : ℝ := exp (L / (128*s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L
namespace Large
variable {s R L : ℝ} (H : Large s R L)
include H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma leakage {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      (add_le_add) (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp; ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
end Large
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩
end OAI.NumberTheory.ABC.Transport.Expansion
end
end Source128
section Source129
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)
section Word
variable {C : Type} [AddCommMonoid C] [Preorder C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes : BoxTheorems)
variable {s : ℕ} {R : (letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; Routing (G s ℤ) C)}
variable {J : Type} [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Lines (R : (letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; Routing (G s ℤ) C)) (node : J → ℤ) (X : ℝ)
    (h : C) (ℓ : ℝ) : Prop where
  small (j : J) : |(node j : ℝ)| ≤ exp (X/4)
  ride (i : Fin s) (x : G s ℤ) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X)) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    R.ride (fun j => x * simple i (node j))
      (fun j => x * simple i t * simple i (node j)) h ℓ
variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; ∀ g, y g = x g * simple i t)
    (hx : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; letI := @Box.enum; ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; letI := @Box.enum; ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @Box.enum
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)
  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out
include boxes
variable {Y : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @Box.enum
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @Box.enum
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd
end Word
section Path
variable (boxes : BoxTheorems) (lines : Hermite.Spec)
variable {s : ℕ} (hs : 1000 ≤ s) {a : ℝ} (apos : 0 < a) (amax : a ≤ 1 / 4)
include boxes lines hs apos amax
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma step {X Y σ h ℓ : ℝ}
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h ℓ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @Box.enum
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle P (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
          (q * h) ℓ D := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  have room : ∀ᶠ q : ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ) * (Fintype.card (Box s X) * exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega : 2 ≤ s) apos amax budget.pos budget.small, room]
    with q hermite hq
  intro P hP
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := hermite P hP
  have : Nonempty (Fin m) := ⟨⟨0, mp⟩⟩
  have : Nonempty (Fin ν) := ⟨⟨0, νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_, Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have νb : (ν : ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y) * (Fintype.card (Box s X) * (exp (X/4) * q)) := by
        gcongr
      _ ≤ (q : ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc, sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma path {L : ℝ} {σ h ℓ : ℕ → ℝ} (j : ℕ)
    (budget : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @Box.enum
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^(1+2*j) ∧
        Shuttle P (fun g : Box s L => g.val) (fun u : Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, ℓ i) D := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  induction j with
  | zero =>
    rw [show level (s : ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero, pow_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_, hq, Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s : ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)), last] with q pre post
    intro P hP
    obtain ⟨_, size₁, ride₁⟩ := pre P hP
    obtain ⟨_, size₂, ride₂⟩ := post P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
    refine ⟨_, ?_, Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact Nat.mul_le_mul size₁ size₂
end Path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_geometry_hermite (boxes : BoxTheorems) (lines : Hermite.Spec) :
    Spec := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _box := @Box.enum
  let _inh := @Box.inh
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ, h, ℓ, pointwise, height, leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1 + 2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_, size, ride⟩ := path_q P hP
  refine ⟨_, size, Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)
end OAI.NumberTheory.ABC.Transport.Expansion
end Source129
section Source130
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hermite
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x : ι → K} {m : ι → ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false
variable (x m) (N : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]
variable {x m N} [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, Polynomial.C (a r) * Polynomial.X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p : K[X] => p.coeff r.val) h
  simpa [finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_injective.eq_iff] using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩
end OAI.NumberTheory.Transcendence.Hermite
end
end
end Source130
section Source131
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot (m ν : ℕ) := Fin m × Fin ν
variable {R : Type*} [CommRing R] {m ν : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (Polynomial.X - Polynomial.C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (Polynomial.X - Polynomial.C (k.val : R)) ^ ν
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl
variable {K : Type*} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← Polynomial.coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, Polynomial.map_X, Erdos322Aux.rootAlias31, map_natCast φ, Polynomial.map_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((Polynomial.X - Polynomial.C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (Polynomial.X - Polynomial.C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right i.2.isLt.not_ge]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      taylor_coeff_zero, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]
end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end Source131
section Source132
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
variable {m ν : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((Polynomial.X - Polynomial.C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    (add_mul), coeff_add, Polynomial.coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [Polynomial.coeff_X_mul] using hp d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((Polynomial.X - Polynomial.C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (Polynomial.X - Polynomial.C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, Polynomial.coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)
end OAI.NumberTheory.ABC.Transport.Hermite
end Source132
section Source133
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
open Module (finrank)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z
namespace Line
variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]
variable (m : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl
omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨Polynomial.X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (Polynomial.X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, Polynomial.coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (Polynomial.X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (ite_eq_right h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj
end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end Source133
section Source134
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q : ℕ} {a σ : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  let _fv := P.finV
  let _fb := P.finB
  let _db := P.decB
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem established : Spec := by
  let _group := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s : ℝ)^3))] with q hq
  intro P str
  obtain ⟨m, ν, hm, hν, hcard, fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m, ν, hm, hν, hcard, fit.many, fun i g t => ⟨⟨_, fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
    using fit.good P str i (g * simple i t) (-t)
end OAI.NumberTheory.ABC.Transport.Hermite
end Source134
end Port322

