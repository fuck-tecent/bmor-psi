import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SeparatedMassIntervals
import Mathlib.Data.List.Perm.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternWeightedMatchedRanges
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAmplitudeNext
import Mathlib.Data.List.OfFn
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSelectedPrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternHalfLogGoodIdealIntegral
import Mathlib.Data.List.FinRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGrowthBridge
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailPairDeletion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRestoredEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SeparatedPrimeBands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

theorem exists_three_prime_bands {C : ℝ} (hMertens : MertensEstimate C)
    (α β c : ℝ) (hα : 0 < α) (hαβ : α < β) (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ L : ℝ in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      c * L ≤ weightedIntervalMass P (fun p => Real.log (Real.log p))
        (fun p => (p : ℝ)⁻¹) (α * L) (β * L) →
      ∃ i j k : Fin q, i.val + 1 < j.val ∧ j.val + 1 < k.val ∧
        ∀ t ∈ ({i, j, k} : Finset (Fin q)),
          c * L / (2 * q) ≤
            weightedIntervalMass P (fun p => Real.log (Real.log p))
              (fun p => (p : ℝ)⁻¹)
              (α * L + (t.val : ℝ) * ((β - α) * L / q))
              (α * L + ((t.val : ℝ) + 1) * ((β - α) * L / q)) := by
  let A := Real.exp 1 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨q, hq⟩ := exists_nat_gt (20 * A * (β - α) / c)
  have hqposR : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hqpos : 0 < q := by exact_mod_cast hqposR
  have hqbound : 20 * A * (β - α) ≤ c * q := by
    have h := (div_lt_iff₀ hc).mp hq
    nlinarith only [h]
  refine ⟨q, hqpos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (max C 0 / α), eventually_ge_atTop (20 * A / c)] with L hL hLa hLA
  intro P hP hmass
  have ha : max C 0 ≤ α * L := by
    have h := (div_le_iff₀ hα).mp hLa
    nlinarith only [h]
  have hlength : 0 < (β - α) * L := mul_pos (sub_pos.mpr hαβ) hL
  have hroot : c * L ≤
      weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹)
        (α * L + (β - α) * L) -
      weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹) (α * L) := by
    rw [weightedCDF_sub _ _ _ _ _ (by nlinarith)]
    rw [show α * L + (β - α) * L = β * L by ring]
    exact hmass
  have hsize : 10 * (A * (((β - α) * L) / q + 1)) ≤ c * L := by
    have h1 := mul_le_mul_of_nonneg_right hqbound hL.le
    have h2 := (div_le_iff₀ hc).mp hLA
    apply (mul_le_mul_iff_left₀ hqposR).mp
    have he : 10 * (A * (((β - α) * L) / q + 1)) * q =
        10 * A * (β - α) * L + 10 * A * q := by field_simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right h2 hqposR.le]
  obtain ⟨i, j, k, hij, hjk, hm⟩ := three_separated_mass_intervals
    (weightedCDF P (fun p => Real.log (Real.log p)) (fun p => (p : ℝ)⁻¹))
    q hqpos (α * L) ((β - α) * L) (c * L) A hlength hA hroot
    (by
      intro u v hu huv _
      rw [weightedCDF_sub _ _ _ u v huv]
      exact prime_loglog_interval_mass_upper hMertens P hP u v (ha.trans hu) huv) hsize
  refine ⟨i, j, k, hij, hjk, ?_⟩
  intro t ht
  have h := hm t ht
  rw [weightedCDF_sub _ _ _ _ _ (by
    have hq0 : 0 < ((β - α) * L) / q := div_pos hlength hqposR
    nlinarith)] at h
  exact h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialCellSchedule.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

def scheduledSmallLength : List ℕ → ℕ
  | [] => 6
  | _ :: cs => 4 + scheduledSmallLength cs

def scheduledSmallCell (top : ℕ) : (cs : List ℕ) → Fin (scheduledSmallLength cs) → ℕ
  | [] => fun _ => top
  | c :: cs => Fin.append (fun _ : Fin 4 => c) (scheduledSmallCell top cs)

def scheduledSmallCellList (top : ℕ) (cs : List ℕ) : List ℕ :=
  cs.flatMap (fun c => List.replicate 4 c) ++ List.replicate 6 top

theorem scheduledSmallLength_eq (cs : List ℕ) :
    scheduledSmallLength cs = 6 + 4 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [scheduledSmallLength, List.length_cons, ih]; omega

theorem initialSmallCellList_schedule_perm (top : ℕ) (cs : List ℕ) :
    (initialSmallCellList top cs ++ initialSmallCellList top cs).Perm
      (scheduledSmallCellList top cs) := by
  let T := List.replicate 3 top
  let U := cs.flatMap (fun c => [c, c])
  have hswap : ((T ++ U) ++ (T ++ U)).Perm ((T ++ T) ++ (U ++ U)) := by
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := U) (l₂ := T)).append_right U).append_left T
  have hflat : (U ++ U).Perm (cs.flatMap (fun c => List.replicate 4 c)) := by
    simpa only [U, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append] using List.flatMap_append_perm cs (fun c => [c, c]) (fun c => [c, c])
  have htop : T ++ T = List.replicate 6 top := by
    dsimp only [T]
    rfl
  exact (hswap.trans ((List.Perm.refl _).append hflat)).trans
    (by simpa only [htop, scheduledSmallCellList] using
      (List.perm_append_comm (l₁ := List.replicate 6 top)
        (l₂ := cs.flatMap (fun c => List.replicate 4 c))))

noncomputable def scheduledRegularPrimeSets (cell : ℕ → Finset ℕ) (bulk : Finset ℕ)
    (top : ℕ) (cs : List ℕ) (n m : ℕ) :
    MovingRegularSlot n (scheduledSmallLength cs) m → Finset ℕ :=
  fun i => Sum.elim (fun j => cell (scheduledSmallCell top cs j)) (fun _ => bulk) i.2

theorem scheduledRegularPrimeSets_restore (cell : ℕ → Finset ℕ) (bulk : Finset ℕ)
    (top c : ℕ) (cs : List ℕ) (n m : ℕ) :
    scheduledRegularPrimeSets cell bulk top (c :: cs) n m =
      movingRestoredPrimeSets n (scheduledSmallLength cs) m (cell c)
        (scheduledRegularPrimeSets cell bulk top cs n m) := by
  funext i
  rcases i with ⟨j, i | i⟩
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simp only [scheduledRegularPrimeSets, scheduledSmallCell, movingRestoredPrimeSets,
        movingReverseTemplate, Equiv.coe_fn_symm_mk, Sum.elim_inl,
        Fin.addCases_left]
      exact congrArg cell (Fin.append_left _ _ t)
    · simp only [scheduledRegularPrimeSets, scheduledSmallCell, movingRestoredPrimeSets,
        movingReverseTemplate, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
        Fin.addCases_right]
      exact congrArg cell (Fin.append_right _ _ t)
  · rfl

theorem scheduledRegularPrimeSets_doubled (cell : ℕ → Finset ℕ) (bulk : Finset ℕ)
    (top : ℕ) (cs : List ℕ) (n m : ℕ) (P : Finset ℕ) :
    movingTemplateDoubledPrior n (scheduledSmallLength cs) m
      (fun i => primeSubsetPrior P (scheduledRegularPrimeSets cell bulk top cs n m i)) =
    (fun i => primeSubsetPrior P
      (scheduledRegularPrimeSets cell bulk top cs (n + 1) m i)) := rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialCellScheduleEquiv.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

theorem scheduledSmallCell_ofFn (top : ℕ) (cs : List ℕ) :
    List.ofFn (scheduledSmallCell top cs) = scheduledSmallCellList top cs := by
  induction cs with
  | nil => exact List.ofFn_const 6 top
  | cons c cs ih =>
    change List.ofFn (Fin.append (fun _ : Fin 4 => c) (scheduledSmallCell top cs)) = _
    rw [List.ofFn_fin_append, List.ofFn_const, ih]
    rfl

theorem ofFn_perm_index_equiv {n m : ℕ} (f : Fin n → ℕ) (g : Fin m → ℕ)
    (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ e : Fin n ≃ Fin m, ∀ i, g (e i) = f i := by
  let E : Fin (List.ofFn f).length ≃ Fin (List.ofFn g).length :=
    ⟨h.idxBij, h.symm.idxBij, fun _ => h.idxBij_symm_idxBij,
      fun _ => h.idxBij_idxBij_symm⟩
  let e := ((finCongr (List.length_ofFn (f := f)).symm).trans E).trans
    (finCongr (List.length_ofFn (f := g)))
  refine ⟨e, ?_⟩
  intro i
  have hi := h.getElem_idxBij_eq_getElem ((finCongr (List.length_ofFn (f := f)).symm) i)
  simp only [List.getElem_ofFn] at hi
  convert hi using 1 <;> congr 1

theorem initialCellSchedule_index_equiv (top : ℕ) (cs : List ℕ) :
    let cells := initialSmallCellList top cs
    ∃ e : Fin (cells.length + cells.length) ≃ Fin (scheduledSmallLength cs),
      ∀ i, scheduledSmallCell top cs (e i) = Fin.append cells.get cells.get i := by
  intro cells
  apply ofFn_perm_index_equiv
  rw [List.ofFn_fin_append]
  simp only [List.ofFn_get, scheduledSmallCell_ofFn]
  exact initialSmallCellList_schedule_perm top cs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingNorm.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem initialHalfBulkWeight_bounds {P : Type*} (value : P → ℕ)
    (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (bulk : Fin (b + b) → P) :
    0 ≤ initialHalfBulkWeight value b d cb cd sl sr bulk ∧
      initialHalfBulkWeight value b d cb cd sl sr bulk ≤ 1 := by
  exact initialMovingRealWeight_bounds value b d 0 cb cd sl sr
    (fun j => Sum.elim Fin.elim0 bulk j.2)

theorem initialHalfBulkProduct_bounds {P : Type*} (value : P → ℕ)
    (b d : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (n : ℕ)
    (slot : TreeLeafIndex n × Fin (b + b) → P) :
    0 ≤ initialHalfBulkProduct value b d cb cd sl sr n slot ∧
      initialHalfBulkProduct value b d cb cd sl sr n slot ≤ 1 := by
  induction n with
  | zero => exact initialHalfBulkWeight_bounds value b d cb cd sl sr _
  | succ n ih =>
    obtain ⟨hl, hl1⟩ := ih (fun j => slot (.inl j.1, j.2))
    obtain ⟨hr, hr1⟩ := ih (fun j => slot (.inr j.1, j.2))
    exact ⟨mul_nonneg hl hr, (mul_le_mul hl1 hr1 hr zero_le_one).trans_eq (one_mul 1)⟩

theorem movingTemplateCoefficient_original_initial_norm_le {P J : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (y : MovingRegularSlot n a (b + b) → P) (hlen : a + 4 * n = r + r) (XL XR : ℕ) :
    ‖movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n a (b + b) s y XL XR‖ ≤
    ‖movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi)
        φ G n a (b + b) s y XL XR‖ := by
  unfold movingTemplateCoefficient
  rw [bulkSlotLeaves_map]
  rw [movingFrequencyCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s
    (treeLeafMap (List.map y) n (movingTemplateSmall n a (b + b)))
    (y ∘ movingTemplateBulk n a (b + b))
    (movingLeafLengthEq_map y n _ a (bulkSlotLeaves_length_eq n a _)) hlen XL XR,
    norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (initialHalfBulkProduct_bounds value b d cb cd sl sr n _).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (initialHalfBulkProduct_bounds value b d cb cd sl sr n _).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingSmallPermutation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

def movingSmallSlotEquiv (n m : ℕ) {r r' : ℕ} (e : Fin r ≃ Fin r') :
    MovingRegularSlot n r m ≃ MovingRegularSlot n r' m :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _))

theorem movingTemplateCoefficient_original_initial_halves {P I : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (n a : ℕ) (s : ℤ)
    (y : MovingRegularSlot n a (b + b) → P) (hlen : a + 4 * n = r + r) (XL XR : ℕ) :
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G n a (b + b) s y XL XR =
    (initialHalfBulkProduct value b d cb cd sl sr n (y ∘ movingTemplateBulk n a (b + b)) : ℂ) *
      movingTemplateCoefficient value outside μ childBound pivotBound V
        (movingOriginalLeaf value q (fun _ s => if s = 0 then 0 else 1) g Dq S ψ X lo hi)
        φ G n a (b + b) s y XL XR := by
  unfold movingTemplateCoefficient
  rw [bulkSlotLeaves_map]
  exact movingFrequencyCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G n a s _ _
    (movingLeafLengthEq_map y n _ a (bulkSlotLeaves_length_eq n a _)) hlen XL XR

theorem movingTemplateCoefficient_zero_small_perm {P I : Type} [Fintype P]
    (value : P → ℕ) (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (f : ℤ → ℂ) (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ)
    (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (r m : ℕ) (s : ℤ)
    (e : Equiv.Perm (Fin r)) (y : MovingRegularSlot 0 r m → P) (XL XR : ℕ) :
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G 0 r m s
      (y ∘ movingSmallSlotEquiv 0 m e) XL XR =
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (fun _ => f) g Dq S ψ X lo hi) φ G 0 r m s y XL XR := by
  unfold movingTemplateCoefficient
  simp only [movingTemplateSmall, bulkSlotLeaves, treeLeafTupleEquiv, treeLeafMap,
    Equiv.coe_fn_symm_mk, movingTemplateBulk, movingSmallSlotEquiv, Function.comp_def,
    Equiv.prodCongr_apply, List.map_ofFn]
  apply movingFrequencyCoefficient_zero_small_perm
  change (List.ofFn ((fun i => y ((), Sum.inl i)) ∘ e)).Perm
    (List.ofFn (fun i => y ((), Sum.inl i)))
  exact e.ofFn_comp_perm _

theorem movingTemplateCoefficient_initial_zero_small_perm {P I : Type} [Fintype P]
    (value : P → ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (s : ℤ)
    (e : Equiv.Perm (Fin (r + r))) (y : MovingRegularSlot 0 (r + r) (b + b) → P)
    (XL XR : ℕ) :
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 (r + r) (b + b) s
      (y ∘ movingSmallSlotEquiv 0 (b + b) e) XL XR =
    movingTemplateCoefficient value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 (r + r) (b + b) s y XL XR := by
  rw [movingTemplateCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G 0 (r + r) s _ (by omega),
    movingTemplateCoefficient_original_initial_halves value b d r cb cd sl sr fallback
    q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G 0 (r + r) s _ (by omega)]
  rw [movingTemplateCoefficient_zero_small_perm value q _ g Dq S ψ X lo hi outside μ
    childBound pivotBound V φ G (r + r) (b + b) s e y XL XR]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialScheduledPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def scheduledRegularPrior {A : Type} (cell : ℕ → A → ℝ)
    (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ) :
    MovingRegularSlot n (scheduledSmallLength cs) m → A → ℝ :=
  fun i => Sum.elim (fun j => cell (scheduledSmallCell top cs j)) (fun _ => bulk) i.2

theorem initialMovingRegularPrior_cell_reindex {A : Type}
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (b : ℕ) :
    let cells := initialSmallCellList top cs
    ∃ e : Fin (cells.length + cells.length) ≃ Fin (scheduledSmallLength cs),
      initialMovingRegularPrior b cells.length (fun _ => bulk) (fun i => cell (cells.get i)) =
        fun i => scheduledRegularPrior cell bulk top cs 0 (b + b)
          (movingSmallSlotEquiv 0 (b + b) e i) := by
  intro cells
  obtain ⟨e, he⟩ := initialCellSchedule_index_equiv top cs
  refine ⟨e, ?_⟩
  funext i
  rcases i with ⟨j, i | i⟩
  · change Fin.append (fun i => cell (cells.get i)) (fun i => cell (cells.get i)) i =
      cell (scheduledSmallCell top cs (e i))
    rw [he]
    change Fin.append (fun i => cell (cells.get i)) (fun i => cell (cells.get i)) i =
      cell (Fin.append cells.get cells.get i)
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
  · change Fin.append (fun _ : Fin b => bulk) (fun _ : Fin b => bulk) i = bulk
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]

theorem scheduledRegularPrior_prime (cell : ℕ → Finset ℕ) (bulk P : Finset ℕ)
    (top : ℕ) (cs : List ℕ) (n m : ℕ) :
    scheduledRegularPrior (fun j => primeSubsetPrior P (cell j))
      (primeSubsetPrior P bulk) top cs n m =
      fun i => primeSubsetPrior P (scheduledRegularPrimeSets cell bulk top cs n m i) := by
  funext i
  rcases i with ⟨j, i | i⟩ <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalTwoTailContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem eventual_original_two_tail_contradiction (hBonami : PublishedBonamiBound)
    (P₀ : PublishedProgressionInput) (H : PublishedRealZeroInput P₀)
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (C₀ : ℝ) (hMertens : MertensLowerBound C₀)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      ∀ _hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (L X : ℝ),
      X = Real.exp L → T ^ (3 / 2 : ℝ) ≤ L → L ≤ 2 * T ^ 2 → L₀ ≤ L →
      1 ≤ X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 10 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      X ≤ Real.exp (((k - 10 : ℕ) : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) → (Z : ℝ) ^ k ≤ Real.exp (2 * L) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      ∀ (U : Finset ℤ), (∀ n ∈ U, -X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 0) →
      a * Real.sqrt X / T ^ 6 ≤ (U.card : ℝ) →
      ∀ δ : ℕ → ℝ, (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
      (∀ p ∈ P, (U.card : ℝ) * c ≤ ∑ n ∈ U, orientedQuadraticValue δ t n p) →
      (∀ x ∈ S, ∀ y ∈ U, (x - y).natAbs.Prime ∧
        Real.exp (9 * L / 10) < ((x - y).natAbs : ℝ)) → False := by
  obtain ⟨η, L₀, hη, hηU, hL₀, hno⟩ := common_center_biased_populations_impossible
    P₀ H hSiegel sieve C hC C₀ hMertens a c ha hc
  refine ⟨η, L₀, hη, hηU, hL₀, ?_⟩
  filter_upwards [hno, eventual_original_tail_commonCenter hBonami cψ a c C B hcψ ha hc
    hC hB ψ hreal hψ0 hψ1 hsupp hCψ, eventual_commonCenter_denominator η hη,
    eventually_ge_atTop (3 : ℝ)] with T hnoT hcenter hdenom hT
  intro Q P hQ hP hodd D L X hXeq hTL hLU hL hX hBX S hS hsize hD hSD ε t hε hbias
    k l N Z hk heven hksize hkL hkU hK hK3 hKU hlarge hQprod hQ2 hpop hPU hXU
    hcop hPZ hmin hZ hZU hZL hl hlL hlU hN1 hN hscale U hU hUsize δ hδ hUbias hcross
  obtain ⟨b, hb, n, hn, h, m, hm, hmcut, hred, hhn, hbig, hrel, ht⟩ := hcenter Q P hQ hP
    hodd D X hX hBX S hS hsize hD hSD ε t hε hbias k l N Z hk heven hksize hkL hkU
    hK hK3 hKU hlarge hQprod hQ2 hpop hPU hXU hcop hPZ hmin hZ hZU hl hlL hlU hN1 hN hscale
  let R := matchingPrimes P b t n
  have hRP : R ⊆ P := Finset.filter_subset _ _
  have hRprime : ∀ p ∈ R, p.Prime := fun p hp => hP p (hRP hp)
  have hRpos : 0 < R.card := by exact_mod_cast (Real.exp_pos _).trans_le hbig
  have hPpos : 0 < (P.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hRpos (Finset.card_le_card hRP))
  have hmprime : ∀ p ∈ R, m < p := by
    intro p hp
    apply lt_of_le_of_lt hmcut
    exact commonCenter_denominator_lt_primes T ⌈Real.exp (13 * T / 100)⌉₊ p hT
      (commonCenter_original_cutoffs T X k (by linarith) hX hXU).2.1 (hmin p (hRP hp))
  have hnabs : |n| ≤ (⌈X * Real.exp (13 * T / 100)⌉₊ : ℕ) := by
    have hn' := Finset.mem_Ico.mp hn
    apply abs_le.mpr
    constructor <;> omega
  have hhabs : |h| ≤ (⌈X * Real.exp (13 * T / 100)⌉₊ : ℕ) := hhn.trans hnabs
  have hexpZ : Real.exp T ≤ (Z : ℝ) := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hRpos
    exact (hmin p (hRP hp)).trans (by exact_mod_cast hPZ p (hRP hp))
  have hLgeT : T ≤ L := by
    have hp : T ≤ T ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith)
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    exact hp.trans hTL
  have hLpos : 0 < L := by linarith
  have hsqrt : Real.sqrt X = Real.exp (L / 2) := by
    rw [hXeq]
    have he : Real.exp L = (Real.exp (L / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  have hsizeTransfer : a * Real.exp (L / 2) / L ^ 6 ≤ a * Real.sqrt X / T ^ 6 := by
    rw [hsqrt]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by linarith) hLgeT 6)
  apply hnoT L P.card R k Z (Z ^ k) m h ε δ t S U hTL hLU hL (by omega) hkU
    hPpos hpop hrel hbig hZU hZ (one_le_pow₀ hZ) le_rfl hZL hRprime
    (fun p hp => hodd p (hRP hp)) (fun p hp => hPZ p (hRP hp))
    (fun p hp => hε p (hRP hp)) (fun p hp => hδ p (hRP hp))
    (fun p hp => (Real.le_log_iff_exp_le (by exact_mod_cast (hRprime p hp).pos)).mpr (hmin p (hRP hp)))
    hmprime ht hm ((by exact_mod_cast hmcut : (m : ℝ) ≤ ⌈Real.exp (13 * T / 100)⌉₊).trans (hdenom L hTL)) hred
    _ _ (fun p hp => hbias p (hRP hp)) (fun p hp => hUbias p (hRP hp))
    _ _ _ (hsizeTransfer.trans hsize) (hsizeTransfer.trans hUsize)
  · intro x hx
    apply commonCenter_endpoint_power_bound T X k Z m h x hT hX hk hXU hmcut hhabs
    · rw [abs_of_nonneg (hS x hx).1]; exact (hS x hx).2
    · exact hexpZ
  · intro x hx
    apply commonCenter_endpoint_power_bound T X k Z m h x hT hX hk hXU hmcut hhabs
    · rw [abs_of_nonpos (hU x hx).2]; linarith [(hU x hx).1]
    · exact hexpZ
  · intro x hx y hy
    rw [Int.cast_sub, hXeq] at *
    apply abs_le.mpr
    constructor <;> linarith [(hS x hx).1, (hS x hx).2, (hS y hy).1, (hS y hy).2]
  · intro x hx y hy
    rw [Int.cast_sub, hXeq] at *
    apply abs_le.mpr
    constructor <;> linarith [(hU x hx).1, (hU x hx).2, (hU y hy).1, (hU y hy).2]
  · intro x hx y hy
    refine ⟨(hcross x hx y hy).1, ?_⟩
    have hcut : (kernelSplitCutoff η L : ℝ) ≤ Real.exp (9 * L / 10) := by
      apply (Nat.floor_le (Real.exp_nonneg _)).trans
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hη.le hLpos.le]
    exact_mod_cast hcut.trans_lt (hcross x hx y hy).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicTwoTailContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem eventual_dyadic_two_tail_contradiction (hBonami : PublishedBonamiBound)
    (P₀ : PublishedProgressionInput) (H : PublishedRealZeroInput P₀)
    (hSiegel : PublishedSiegelBound) (sieve : PublishedQuadraticLargeSieve)
    (C₀ : ℝ) (hMertens : MertensLowerBound C₀)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∃ L₀ : ℝ, ∀ᶠ V : ℝ in atTop, ∀ L : ℝ, L₀ ≤ L →
      V ^ (8 / 5 : ℝ) / 2 ≤ L → L ≤ (9 / 5 : ℝ) * V ^ (8 / 5 : ℝ) →
      ∀ (z : ℕ) (Q P : Finset ℕ), 2 ≤ z → Real.log (z : ℝ) = V →
      (∀ p ∈ Q, p.Prime ∧ 1000000 ≤ p) →
      (∀ p ∈ P, p.Prime ∧ Odd p) →
      (∀ p ∈ P, z ≤ p ∧ p < 2 * z) → (z : ℝ) ≤ C * V * P.card →
      V ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ V ^ (9999999 / 10000000 : ℝ) →
      2 ≤ Q.toList.prod → (Q.toList.prod : ℝ) ≤ Real.exp (V / 50) →
      (∀ p ∈ Q, ∀ q ∈ P, p < q) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (S U : Finset ℤ),
      (∀ x ∈ S, 0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.exp L) →
      (∀ y ∈ U, -Real.exp L ≤ (y : ℝ) ∧ (y : ℝ) ≤ 0) →
      a * Real.exp (L / 2) / L ^ 3 ≤ (S.card : ℝ) →
      a * Real.exp (L / 2) / L ^ 3 ≤ (U.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε δ : ℕ → ℝ) (t : ℕ → ℤ),
      (∀ p ∈ P, ε p = 1 ∨ ε p = -1) → (∀ p ∈ P, δ p = 1 ∨ δ p = -1) →
      (∀ p ∈ P, S.card * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      (∀ p ∈ P, U.card * c ≤ ∑ n ∈ U, orientedQuadraticValue δ t n p) →
      (∀ x ∈ S, ∀ y ∈ U, (x - y).natAbs.Prime ∧
        Real.exp (9 * L / 10) < ((x - y).natAbs : ℝ)) → False := by
  obtain ⟨η, L₀, _, _, _, hno⟩ := eventual_original_two_tail_contradiction
    hBonami P₀ H hSiegel sieve C₀ hMertens cψ (a / 8) c C B hcψ (by positivity) hc
    hC hB ψ hreal hψ0 hψ1 hsupp hCψ
  refine ⟨L₀, ?_⟩
  filter_upwards [hno, eventual_original_local_scales,
    eventual_originalMomentOrder_population C (by linarith),
    eventually_ge_atTop (max 2 (25 * B ^ 2 / 12))] with V hnoV hlocal hpopulation hV
  intro L hL hLlo hLhi z Q P hz hlog hQ hP hrange hpop hKlo hK3 hKhi hQ2 hQprod
    hsep D S U hS hU hSsize hUsize hD hSD ε δ t hε hδ hSbias hUbias hcross
  have hV2 : 2 ≤ V := (le_max_left _ _).trans hV
  have hVp : 0 < V := by linarith
  obtain ⟨hVL, hLV, h13, hklo, hkhi, hklog, hl, hllo, hlhi⟩ := hlocal L hLlo hLhi
  have hLp : 0 < L := by linarith
  have hBexp : B ^ 2 ≤ Real.exp (12 * V / 25) := by
    have hv := (le_max_right _ _).trans hV
    linarith [Real.add_one_le_exp (12 * V / 25)]
  have hzpos : 0 < z := by omega
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hqr : ∀ p ∈ Q, p.Prime := fun p hp => (hQ p hp).1
  have hrange' : ∀ p ∈ P, z ≤ p ∧ p ≤ 2 * z := fun p hp =>
    ⟨(hrange p hp).1, (hrange p hp).2.le⟩
  have hprod := original_prime_product_scale P z L V hzpos hVp hlog hLp.le hpr hrange' hklog
  have hQpos : (0 : ℝ) < Q.toList.prod := by exact_mod_cast (show 0 < Q.toList.prod by omega)
  have hsqrt : Real.sqrt (Real.exp L) = Real.exp (L / 2) := by
    have he : Real.exp L = (Real.exp (L / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    rw [he, Real.sqrt_sq (Real.exp_nonneg _)]
  have hsize (W : Finset ℤ) (hW : a * Real.exp (L / 2) / L ^ 3 ≤ (W.card : ℝ)) :
      (a / 8) * Real.sqrt (Real.exp L) / V ^ 6 ≤ (W.card : ℝ) := by
    rw [hsqrt]
    exact (local_tail_size_transfer a L V ha.le hLp hLV).trans hW
  have hZ := doubled_prime_endpoint_le_exp z hzpos
  rw [hlog] at hZ
  have hcardz : (P.card : ℝ) ≤ z := by exact_mod_cast dyadic_block_card_le P z hrange
  have hz2 : (z : ℝ) ≤ (2 * z : ℕ) := by exact_mod_cast (show z ≤ 2 * z by omega)
  have hPcard : (P.card : ℝ) ≤ Real.exp (V + 1) := hcardz.trans (hz2.trans hZ)
  have hexpz : Real.exp V = (z : ℝ) := by
    rw [← hlog, Real.exp_log (by exact_mod_cast hzpos)]
  have hpop' : Real.exp V ≤ C * V * P.card := by rw [hexpz]; exact hpop
  have hmin : ∀ p ∈ P, Real.exp V ≤ (p : ℝ) := by
    intro p hp
    rw [← hlog, Real.exp_log (by exact_mod_cast hzpos)]
    exact_mod_cast (hrange p hp).1
  have hX : Real.exp L ≤ Real.exp (((originalMomentOrder L V - 10 : ℕ) : ℝ) * V) :=
    Real.exp_le_exp.mpr (originalMomentOrder_scale L V hLp.le hVp).2.1
  exact hnoV Q P hqr hpr (fun p hp => (hP p hp).2) D L (Real.exp L) rfl hVL hLV hL
    (Real.one_le_exp hLp.le) (original_tail_weight_cutoff L V B _ hVp h13 hQpos hQprod hBexp)
    S hS (hsize S hSsize) hD hSD ε t hε hSbias
    (originalMomentOrder L V) (originalHolderOrder V) (originalFrequencyCutoff V) (2 * z)
    (originalMomentOrder_scale L V hLp.le hVp).1 (originalMomentOrder_even L V)
    (hpopulation L P.card hLlo hLhi hpop')
    hklo hkhi hKlo hK3 hKhi (fun p hp => (hQ p hp).2) hQprod hQ2
    hpop'
    hPcard hX (separated_prime_products_coprime Q P hqr hpr hsep _)
    (fun p hp => (hrange p hp).2.le) hmin (by omega) hZ
    (original_upper_endpoint_power z L V hzpos hVp hlog hLp.le hklog h13)
    hl hllo hlhi (originalFrequencyCutoff_bounds V hV2).1 (originalFrequencyCutoff_bounds V hV2).2
    (fun M hM => ⟨originalFrequencyCutoff_covers V B _ _ (by positivity) (by positivity)
      (hprod M hM).2 hQprod hBexp, (hprod M hM).1,
      (hprod M hM).2.trans (Real.exp_le_exp.mpr (by linarith))⟩)
    U hU (hsize U hUsize) δ hδ hUbias hcross

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmallEndpointBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

 theorem sqrt_log_prefix_bound (C T : ℝ) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (lo : ℕ) (hlo : 1 ≤ lo) (hupper : (lo : ℝ) ≤ Real.exp (9 * T / 10)) :
    C * Real.sqrt (lo : ℝ) * Real.log (lo : ℝ) ^ 2 ≤ C * Real.exp (9 * T / 20) * T ^ 2 := by
  have hlo1 : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hlop : (0 : ℝ) < lo := by linarith
  have hlog0 := Real.log_nonneg hlo1
  have hlog : Real.log (lo : ℝ) ≤ T := by
    have hh := Real.log_le_log hlop hupper
    rw [Real.log_exp] at hh
    linarith
  have hsqrt : Real.sqrt (lo : ℝ) ≤ Real.exp (9 * T / 20) := by
    have hh := Real.sqrt_le_sqrt hupper
    have he : Real.exp (9 * T / 10) = Real.exp (9 * T / 20) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rwa [he, Real.sqrt_sq (Real.exp_nonneg _)] at hh
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC)
    (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)

 theorem endpoint_count_product_bound (C T a b u v : ℝ) (hC : 0 ≤ C)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (haU : a ≤ C * Real.exp (9 * T / 20) * T ^ 2)
    (hbU : b ≤ C * Real.exp (9 * T / 20) * T ^ 2)
    (huU : u ≤ C * Real.exp (T / 2) * T ^ 2)
    (hvU : v ≤ C * Real.exp (T / 2) * T ^ 2) :
    a * v + u * b ≤ 2 * C ^ 2 * Real.exp (19 * T / 20) * T ^ 4 := by
  have h₁ := mul_le_mul haU hvU hv (by positivity)
  have h₂ := mul_le_mul huU hbU hb (by positivity)
  calc
    _ ≤ (C * Real.exp (9 * T / 20) * T ^ 2) * (C * Real.exp (T / 2) * T ^ 2) +
        (C * Real.exp (T / 2) * T ^ 2) * (C * Real.exp (9 * T / 20) * T ^ 2) :=
      (add_le_add) h₁ h₂
    _ = 2 * C ^ 2 * (Real.exp (9 * T / 20) * Real.exp (T / 2)) * T ^ 4 := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

 theorem eventual_small_endpoint_error (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      2 * C ^ 2 * Real.exp ((24 / 25 : ℝ) * Real.exp L) * Real.exp (5 * L) ≤
        Real.exp (Real.exp L) * Real.exp (-D * L) := by
  have hs := ((isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 by norm_num)).const_mul_left
    (25 * |D + 6|)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hs, Real.tendsto_exp_atTop.eventually_ge_atTop (2 * C ^ 2),
    eventually_ge_atTop (0 : ℝ)] with L hsmall hC hL
  have hl : 25 * |D + 6| * L ≤ Real.exp L := by
    simpa only [pow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 25 * |D + 6| * L), abs_of_pos (Real.exp_pos _)] using hsmall
  calc
    _ ≤ Real.exp L * Real.exp ((24 / 25 : ℝ) * Real.exp L) * Real.exp (5 * L) := by
      gcongr
    _ = Real.exp ((24 / 25 : ℝ) * Real.exp L + 6 * L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.exp L - D * L) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right (le_abs_self (D + 6)) hL
      linarith
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ActualSmallEndpointBudget.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

 theorem EventuallyPrimeSumset.small_endpoint_budget (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
      ∀ M : ℝ, 0 ≤ M → M ≤ Real.exp (Real.exp L / 100) →
      Real.log X * M *
        (((summandPrefix A (summandTailCutoff (Real.exp L))).card : ℝ) *
            (summandPrefix B X).card +
          ((summandPrefix A X).card : ℝ) *
            (summandPrefix B (summandTailCutoff (Real.exp L))).card) ≤
        (X : ℝ) * Real.exp (-D * L) := by
  obtain ⟨a, C, _, hC, N₀, hcounts⟩ := hsize A B hA hB h
  let K := max N₀ 2
  filter_upwards [eventual_small_endpoint_error C D,
    Real.tendsto_exp_atTop.eventually_ge_atTop (2 * ((K : ℝ) + 2)),
    eventually_ge_atTop (1 : ℝ)] with L herror hbig hL
  intro X hX M hM hMupper
  let T := Real.exp L
  let lo := summandTailCutoff T
  have hT : 1 ≤ T := Real.one_le_exp (by linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hKexp : (K : ℝ) ≤ Real.exp (9 * T / 10) := by
    have he := Real.add_one_le_exp (9 * T / 10)
    change 2 * ((K : ℝ) + 2) ≤ T at hbig
    linarith
  have hKlo : K ≤ lo := Nat.le_floor hKexp
  have hloUpper : (lo : ℝ) ≤ Real.exp (9 * T / 10) := Nat.floor_le (Real.exp_nonneg _)
  have hloX : lo ≤ X := by
    have he : Real.exp (9 * T / 10) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith)
    have hh := hloUpper.trans he
    change (X : ℝ) = Real.exp T at hX
    rw [← hX] at hh
    exact_mod_cast hh
  have hNlo : N₀ ≤ lo := (le_max_left _ _).trans hKlo
  have h2lo : 2 ≤ lo := (le_max_right _ _).trans hKlo
  have hcntlo := hcounts lo hNlo h2lo
  have hcntX := hcounts X (hNlo.trans hloX) (h2lo.trans hloX)
  have hsqrtX : Real.sqrt (X : ℝ) = Real.exp (T / 2) := by
    rw [hX]
    change Real.sqrt (Real.exp T) = _
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hlogX : Real.log X = T := by rw [hX, Real.log_exp]
  have hfullA : ((summandPrefix A X).card : ℝ) ≤ C * Real.exp (T / 2) * T ^ 2 := by
    simpa only [hsqrtX, hlogX] using hcntX.2.1
  have hfullB : ((summandPrefix B X).card : ℝ) ≤ C * Real.exp (T / 2) * T ^ 2 := by
    simpa only [hsqrtX, hlogX] using hcntX.2.2.2
  have hsmallA := hcntlo.2.1.trans (sqrt_log_prefix_bound C T hC.le hT lo (by omega) hloUpper)
  have hsmallB := hcntlo.2.2.2.trans (sqrt_log_prefix_bound C T hC.le hT lo (by omega) hloUpper)
  have hcard := endpoint_count_product_bound C T
    (summandPrefix A lo).card (summandPrefix B lo).card
    (summandPrefix A X).card (summandPrefix B X).card hC.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hsmallA hsmallB hfullA hfullB
  change M ≤ Real.exp (T / 100) at hMupper
  rw [hlogX]
  calc
    _ ≤ T * Real.exp (T / 100) * (2 * C ^ 2 * Real.exp (19 * T / 20) * T ^ 4) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hMupper (by positivity)
      · exact hcard
      · positivity
      · positivity
    _ = 2 * C ^ 2 * Real.exp ((24 / 25 : ℝ) * T) * Real.exp (5 * L) := by
      have hpow : T ^ 5 = Real.exp (5 * L) := by
        dsimp [T]
        rw [← Real.exp_nat_mul]
        norm_num
      have he : Real.exp (T / 100) * Real.exp (19 * T / 20) =
          Real.exp ((24 / 25 : ℝ) * T) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = 2 * C ^ 2 * (Real.exp (T / 100) * Real.exp (19 * T / 20)) * T ^ 5 := by ring
        _ = _ := by rw [he, hpow]
    _ ≤ _ := by simpa only [hX] using herror

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAmplitudePermutation.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem finite_prior_reindex_invariant {V A : Type*} [Fintype V] [Fintype A]
    (e : Equiv.Perm V) (ν : V → A → ℝ) (F : (V → A) → ℂ)
    (hF : ∀ x, F (x ∘ e.symm) = F x) :
    (∑ x : V → A, ((∏ i, ν (e i) (x i) : ℝ) : ℂ) * F x) =
      ∑ x : V → A, ((∏ i, ν i (x i) : ℝ) : ℂ) * F x := by
  have he := finite_prior_reindex e ν F
  simpa only [hF] using he

theorem movingTaggedTransform_small_perm {A : Type} (value : A → ℕ)
    (hvalue : ∀ a, value a ≠ 0) (r m : ℕ) (e : Equiv.Perm (Fin r))
    (y : MovingRegularSlot 0 r m → A) (XL XR : ℕ) (hXL : XL ≠ 0) (hXR : XR ≠ 0)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) (D : ℕ) (s : ℤ) :
    movingTaggedTransform
      (Sum.elim (fun a : Bool => if a then XL else XR)
        (value ∘ (y ∘ movingSmallSlotEquiv 0 m e)))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s =
    movingTaggedTransform
      (Sum.elim (fun a : Bool => if a then XL else XR) (value ∘ y))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s := by
  let E := Equiv.sumCongr (Equiv.refl Bool) (movingSmallSlotEquiv 0 m e)
  let p : Bool ⊕ MovingRegularSlot 0 r m → ℕ :=
    Sum.elim (fun a : Bool => if a then XL else XR) (value ∘ y)
  have hp : ∀ i, p i ≠ 0 := by
    intro i
    rcases i with a | i
    · cases a <;> assumption
    · exact hvalue _
  have hpull : p ∘ E = Sum.elim (fun a : Bool => if a then XL else XR)
      (value ∘ (y ∘ movingSmallSlotEquiv 0 m e)) := by
    funext i
    cases i <;> rfl
  have hflag : (Sum.elim (fun _ : Bool => true)
      (fun _ : MovingRegularSlot 0 r m => false)) ∘ E =
      Sum.elim (fun _ => true) (fun _ => false) := by
    funext i
    cases i <;> rfl
  have he := movingTaggedTransform_equiv E p hp
    (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable D s
  rw [hpull, hflag] at he
  exact he

theorem movingTemplatePrimeAmplitude_small_perm {A : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ a, value a ≠ 0)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (F : MovingSlotState A → ℤ → ℂ) (φ : ℝ → ℝ) (G : ℕ → ℝ) (r m : ℕ)
    (Pg : Finset ℕ) (hPg : ∀ p ∈ Pg, p ≠ 0) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot 0 r m → A → ℝ) (e : Equiv.Perm (Fin r))
    (hC : ∀ s y XL XR,
      movingTemplateCoefficient value outside μ childBound pivotBound V F φ G 0 r m s
        (y ∘ movingSmallSlotEquiv 0 m e.symm) XL XR =
      movingTemplateCoefficient value outside μ childBound pivotBound V F φ G 0 r m s
        y XL XR)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G 0 r m Pg ρ
      (fun i => ν (movingSmallSlotEquiv 0 m e i)) greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G 0 r m Pg ρ
      ν greg ggiant favorable := by
  unfold movingTemplatePrimeAmplitude
  apply Finset.sum_congr rfl
  intro XL _
  apply congrArg (fun z : ℂ => (ρ XL : ℂ) * z)
  apply Finset.sum_congr rfl
  intro XR _
  apply congrArg (fun z : ℂ => (ρ XR : ℂ) * z)
  apply Finset.sum_congr rfl
  intro s _
  let term := fun y : MovingRegularSlot 0 r m → A =>
    movingTemplateCoefficient value outside μ childBound pivotBound V F φ G 0 r m s.val
      y XL XR * movingTaggedTransform
      (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (value ∘ y))
      (Sum.elim (fun _ => true) (fun _ => false)) greg ggiant favorable outside.prod s.val
  have hterm : ∀ y, term (y ∘ (movingSmallSlotEquiv 0 m e).symm) = term y := by
    intro y
    change term (y ∘ movingSmallSlotEquiv 0 m e.symm) = term y
    dsimp only [term]
    rw [hC]
    rw [movingTaggedTransform_small_perm value hvalue r m e.symm y XL XR
      (hPg _ XL.property) (hPg _ XR.property)]
  have he := finite_prior_reindex_invariant (movingSmallSlotEquiv 0 m e) ν term hterm
  simpa only [term, finite_univ_canonical] using he

theorem movingTemplatePrimeAmplitude_initial_small_permutation {A J : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ a, value a ≠ 0)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → A) (fallback : A)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Pg : Finset ℕ) (hPg : ∀ p ∈ Pg, p ≠ 0) (ρ : Pg → ℝ)
    (ν : MovingRegularSlot 0 (r + r) (b + b) → A → ℝ)
    (e : Equiv.Perm (Fin (r + r)))
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 (r + r) (b + b) Pg ρ
      (fun i => ν (movingSmallSlotEquiv 0 (b + b) e i)) greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 (r + r) (b + b) Pg ρ ν greg ggiant favorable := by
  exact movingTemplatePrimeAmplitude_small_perm value hvalue outside μ childBound pivotBound V
    _ φ G (r + r) (b + b) Pg hPg ρ ν e
    (fun s y XL XR => movingTemplateCoefficient_initial_zero_small_perm value b d r cb cd
      sl sr fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G s
      e.symm y XL XR) greg ggiant favorable

theorem movingTemplatePrimeAmplitude_initial_small_equiv {A J : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ a, value a ≠ 0)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → A) (fallback : A)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Pg : Finset ℕ) (hPg : ∀ p ∈ Pg, p ≠ 0) (ρ : Pg → ℝ)
    (rnew : ℕ) (ν : MovingRegularSlot 0 rnew (b + b) → A → ℝ)
    (e : Fin (r + r) ≃ Fin rnew)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 (r + r) (b + b) Pg ρ
      (fun i => ν (movingSmallSlotEquiv 0 (b + b) e i)) greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V
      (movingOriginalLeaf value q (initialMovingDataCutoff value b d r cb cd sl sr fallback)
        g Dq S ψ X lo hi) φ G 0 rnew (b + b) Pg ρ ν greg ggiant favorable := by
  have hr : r + r = rnew := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst rnew
  exact movingTemplatePrimeAmplitude_initial_small_permutation value hvalue b d r cb cd
    sl sr fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G Pg hPg ρ ν e
    greg ggiant favorable

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialScheduledAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingTemplatePrimeAmplitude_initial_schedule {A J : Type} [Fintype A]
    (value : A → ℕ) (hvalue : ∀ a, value a ≠ 0)
    (b d top : ℕ) (cs : List ℕ) (cb cd : ℝ) (sl sr : Fin d → A) (fallback : A)
    (q : J → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (outside : List ℕ) (μ : ℕ → A → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (Pg : Finset ℕ) (hPg : ∀ p ∈ Pg, p ≠ 0) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) :
    let cells := initialSmallCellList top cs
    let F := movingOriginalLeaf value q
      (initialMovingDataCutoff value b d cells.length cb cd sl sr fallback) g Dq S ψ X lo hi
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G
      0 (cells.length + cells.length) (b + b) Pg ρ
      (initialMovingRegularPrior b cells.length (fun _ => bulk) (fun i => cell (cells.get i)))
      greg ggiant favorable =
    movingTemplatePrimeAmplitude value outside μ childBound pivotBound V F φ G
      0 (scheduledSmallLength cs) (b + b) Pg ρ
      (scheduledRegularPrior cell bulk top cs 0 (b + b)) greg ggiant favorable := by
  intro cells F
  obtain ⟨e, he⟩ := initialMovingRegularPrior_cell_reindex cell bulk top cs b
  rw [he]
  exact movingTemplatePrimeAmplitude_initial_small_equiv value hvalue b d cells.length cb cd
    sl sr fallback q g Dq S ψ X lo hi outside μ childBound pivotBound V φ G Pg hPg ρ
    (scheduledSmallLength cs) (scheduledRegularPrior cell bulk top cs 0 (b + b)) e
    greg ggiant favorable

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem initial_moving_kernel (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, p.Prime) (b d r : ℕ) (cb cd : ℝ)
    (sl sr : Fin d → P) (hdistinct : Function.Injective (Fin.append sl sr))
    (fallback XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P)
    (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (hXL : V 0 < (XL : ℕ)) (hXR : V 0 < (XR : ℕ))
    (hwindow : initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y ≠ 0 →
      ((∏ i, ((initialMovingTuple b d r sl sr XL XR y i : P) : ℕ) : ℕ) : ℝ) / X ∈
        Set.Icc lo hi) :
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append sl sr i).property)
        (hP _ (Fin.append sl sr j).property)).mpr (fun h => hij (hdistinct (Subtype.ext h)))
    let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
    let F := movingOriginalLeaf (fun p : P => (p : ℕ)) q
      (initialMovingDataCutoff (fun p : P => (p : ℕ)) b d r cb cd sl sr fallback)
      (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) Finset.univ
      (𝓕 ψ) (X / (∏ i, q i : ℕ)) lo hi
    initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y *
      (if Function.Injective (initialMovingTuple b d r sl sr XL XR y) then
        primeTupleFourierCoefficient P
          (Fin.append (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p))
            (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p)))
          ψ X (V 0) (initialMovingTuple b d r sl sr XL XR y) else 0) =
    ∑ s ∈ transferFrequencyRange (V 0),
      movingTemplateCoefficient (fun p : P => (p : ℕ)) (List.ofFn q) μ childBound pivotBound V
        F φ G 0 (r + r) (b + b) s y XL XR *
      movingTaggedTransform
        (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
        (Sum.elim (fun _ => true) (fun _ => false))
        (normalizedResidueFamily S) (normalizedResidueFamily S) fav (∏ i, q i) s := by
  intro q hc inst F
  have : ∀ i, Fact (q i).Prime := inst
  let W := initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y
  let M := (XL : ℕ) * (XR : ℕ) * ∏ i, (y i : ℕ)
  let T := fun s : ℤ => movingTaggedTransform
    (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
    (Sum.elim (fun _ => true) (fun _ => false))
    (normalizedResidueFamily S) (normalizedResidueFamily S) fav (∏ i, q i) s
  have hwin : W ≠ 0 → (M : ℝ) / (X / (∏ i, q i : ℕ)) ∈ Set.Icc lo hi := by
    intro hw
    have hh := hwindow hw
    rw [initialMovingTuple_scale] at hh
    exact hh
  have hpoint (s : ℤ) (hs : s ∈ transferFrequencyRange (V 0)) :
      movingTemplateCoefficient (fun p : P => (p : ℕ)) (List.ofFn q) μ childBound pivotBound V
        F φ G 0 (r + r) (b + b) s y XL XR * T s =
      W * (if Function.Injective (initialMovingTuple b d r sl sr XL XR y) then
        normalizedFourierProfile (fun t => 𝓕 ψ t) s ((M : ℝ) / (X / (∏ i, q i : ℕ))) *
          (∏ i, spectatorHistoryLeaf (fun _ : Unit => M) (normalizedResidueFamily S (q i))
            (initialSpectatorCofactor q hc i) () s) * T s else 0) := by
    by_cases hs0 : s = 0
    · subst s
      have ht : T 0 = 0 := initial_moving_tagged_zero P b r S fav XL XR y _
      rw [ht]
      split_ifs <;> simp only [mul_zero]
    · have hsV := (mem_transferFrequencyRange (V 0) s).mp hs
      rw [movingTemplateCoefficient_initial_supported P hP b d r sl sr μ childBound pivotBound V
        F φ G XL XR y s hs0 (hsV.trans_lt hXL) (hsV.trans_lt hXR)]
      have hv := initialMovingLeaf_value P b d r cb cd sl sr fallback XL XR y s hs0
        q (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) ψ
        (X / (∏ i, q i : ℕ)) lo hi hwin
      change F (initialMovingState P b r XL XR y s) s = _ at hv
      rw [hv]
      split_ifs <;> ring
  by_cases hx : Function.Injective (initialMovingTuple b d r sl sr XL XR y)
  · simp only [hx, ite_true]
    rw [initial_moving_coefficient P hP b d r S fav sl sr hdistinct XL XR y ψ X (V 0)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simpa only [hx, ite_true] using (hpoint s hs).symm
  · simp only [hx, ite_false, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro s hs
    simpa only [hx, ite_false, mul_zero] using hpoint s hs

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem initial_frozen_moving_amplitude (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)]
    (hP : ∀ p ∈ P, p.Prime) (b d r : ℕ) (cb cd : ℝ)
    (sl sr : Fin d → P) (hdistinct : Function.Injective (Fin.append sl sr)) (fallback : P)
    (μg : P → ℝ) (μb : Fin b → P → ℝ) (μc : Fin r → P → ℝ)
    (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (hlarge : ∀ p : P, μg p ≠ 0 → V 0 < (p : ℕ))
    (hwindow : ∀ (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P),
      μg XL ≠ 0 → μg XR ≠ 0 →
      (∏ i, initialMovingRegularPrior b r μb μc i (y i)) ≠ 0 →
      initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y ≠ 0 →
      ((∏ i, ((initialMovingTuple b d r sl sr XL XR y i : P) : ℕ) : ℕ) : ℝ) / X ∈
        Set.Icc lo hi) :
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append sl sr i).property)
        (hP _ (Fin.append sl sr j).property)).mpr (fun h => hij (hdistinct (Subtype.ext h)))
    let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
    let F := movingOriginalLeaf (fun p : P => (p : ℕ)) q
      (initialMovingDataCutoff (fun p : P => (p : ℕ)) b d r cb cd sl sr fallback)
      (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) Finset.univ
      (𝓕 ψ) (X / (∏ i, q i : ℕ)) lo hi
    initialFrozenAmplitude P b d r μg μb μc
      (Fin.append (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + r)) P (fun p => S p) (fun p => fav p)))
      ψ X (V 0)
      (doubledHalfWeight (fun x : Fin (b + (d + r) + 1) → P =>
        (initialHalfCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd (Fin.tail x) : ℂ))) sl sr =
    movingTemplatePrimeAmplitude (fun p : P => (p : ℕ)) (List.ofFn q) μ childBound pivotBound V
      F φ G 0 (r + r) (b + b) P μg (initialMovingRegularPrior b r μb μc)
      (normalizedResidueFamily S) (normalizedResidueFamily S) fav := by
  intro q hc inst F
  have : ∀ i, Fact (q i).Prime := inst
  rw [initialFrozenAmplitude_moving]
  unfold movingTemplatePrimeAmplitude
  apply Finset.sum_congr rfl
  intro XL _
  by_cases hXL : μg XL = 0
  · simp only [hXL, Complex.ofReal_zero, zero_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro XR _
  by_cases hXR : μg XR = 0
  · simp only [hXR, Complex.ofReal_zero, zero_mul]
  congr 1
  have hsum := Finset.sum_coe_sort (transferFrequencyRange (V 0)) (fun s : ℤ =>
    ∑ y : MovingRegularSlot 0 (r + r) (b + b) → P,
      ((∏ i, initialMovingRegularPrior b r μb μc i (y i) : ℝ) : ℂ) *
        (movingTemplateCoefficient (fun p : P => (p : ℕ)) (List.ofFn q)
          μ childBound pivotBound V F φ G 0 (r + r) (b + b) s y XL XR *
          movingTaggedTransform
            (Sum.elim (fun a : Bool => if a then (XL : ℕ) else (XR : ℕ)) (fun i => (y i : ℕ)))
            (Sum.elim (fun _ => true) (fun _ => false))
            (normalizedResidueFamily S) (normalizedResidueFamily S) fav (List.ofFn q).prod s))
  simp only [finite_univ_canonical, Function.comp_def] at hsum ⊢
  rw [hsum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : (∏ i, initialMovingRegularPrior b r μb μc i (y i)) = 0
  · simp only [finite_univ_canonical] at hy
    simp only [hy, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  rw [← Finset.mul_sum]
  congr 1
  rw [initialMovingTuple_cutoff]
  simpa only [List.prod_ofFn, Function.comp_def] using
    initial_moving_kernel P hP b d r cb cd sl sr hdistinct fallback XL XR y S fav ψ X lo hi
      μ childBound pivotBound V φ G (hlarge XL hXL) (hlarge XR hXR) (hwindow XL XR y hXL hXR hy)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingPrior.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialHalfAssemble_prior {P : Type*} (b d r : ℕ)
    (μg : P → ℝ) (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ) :
    initialHalfAssemble b d r μd (Sum.elim (fun _ : Unit => μg) (Sum.elim μb μc)) =
      Fin.cons μg (Fin.append μb (Fin.append μd μc)) := by
  funext j
  obtain ⟨i, rfl⟩ := (initialSpectatorSlotEquiv b d r).surjective j
  rcases i with i | (u | (i | i)) <;>
    simp [initialHalfAssemble, initialSpectatorSlotEquiv]

theorem initial_full_prior_reindex {P : Type*} (b d r : ℕ)
    (μg : P → ℝ) (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (i : Fin (d + d) ⊕ (Bool ⊕ MovingRegularSlot 0 (r + r) (b + b))) :
    let ν : Fin (b + (d + r) + 1) → P → ℝ := Fin.cons μg (Fin.append μb (Fin.append μd μc))
    Fin.append ν ν (initialCompleteIndexEquiv b d r i) =
      Sum.elim (Fin.append μd μd)
        (Sum.elim (fun _ : Bool => μg) (initialMovingRegularPrior b r μb μc)) i := by
  intro ν
  let ρ := Sum.elim (fun _ : Unit => μg) (Sum.elim μb μc)
  have h := initialCompleteIndexEquiv_assemble b d r μd μd ρ ρ
  rw [initialHalfAssemble_prior] at h
  have hr : Sum.elim ρ ρ ∘ (initialRetainedIndexEquiv b r).symm =
      Sum.elim (fun _ : Bool => μg) (initialMovingRegularPrior b r μb μc) := by
    funext j
    have hh := initial_retained_prior b r μg μb μc ((initialRetainedIndexEquiv b r).symm j)
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  rw [hr] at h
  exact congrFun h i

theorem initialMovingTuple_prior_nonzero {P : Type*} [Fintype P] (b d r : ℕ)
    (μg : P → ℝ) (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (sl sr : Fin d → P) (hs : ∀ i, μd i (sl i) ≠ 0) (ht : ∀ i, μd i (sr i) ≠ 0)
    (XL XR : P) (hXL : μg XL ≠ 0) (hXR : μg XR ≠ 0)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P)
    (hy : (∏ i, initialMovingRegularPrior b r μb μc i (y i)) ≠ 0) :
    let ν : Fin (b + (d + r) + 1) → P → ℝ := Fin.cons μg (Fin.append μb (Fin.append μd μc))
    productPrior (Fin.append ν ν) (initialMovingTuple b d r sl sr XL XR y) ≠ 0 := by
  intro ν
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  obtain ⟨j, rfl⟩ := (initialCompleteIndexEquiv b d r).surjective i
  rw [initial_full_prior_reindex]
  have hx := congrFun (initialMovingTuple_reindex b d r sl sr XL XR y) j
  change initialMovingTuple b d r sl sr XL XR y (initialCompleteIndexEquiv b d r j) = _ at hx
  rw [hx]
  rcases j with j | (a | j)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [Sum.elim_inl, Fin.append_left] using hs k
    · simpa only [Sum.elim_inl, Fin.append_right] using ht k
  · cases a <;> assumption
  · exact (Finset.prod_ne_zero_iff.mp hy) j (Finset.mem_univ _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BalancedHalfInitialStatistic.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem balanced_half_initial_statistic
    (P : Finset ℕ) [∀ q : P, NeZero (q : ℕ)] (hP : ∀ q ∈ P, q.Prime)
    (S : (q : P) → Finset (ZMod (q : ℕ))) (favorable : P → Bool)
    (b d r m : ℕ) (Tb Td : ℝ)
    (μ₀ : P → ℝ) (μb : Fin b → P → ℝ) (μd : Fin d → P → ℝ) (μc : Fin r → P → ℝ)
    (hμb : ∀ i q, 0 ≤ μb i q) (hμd : ∀ i q, 0 ≤ μd i q) (hμc : ∀ i q, 0 ≤ μc i q)
    (hm : 1 ≤ m) (hb : b ≤ m) (hd : d ≤ m) (hTb : Tb ≤ m) (hTd : Td ≤ m)
    (hlogb : ∀ i (q : P), μb i q ≠ 0 → Real.log (q : ℝ) ≤ Real.exp Tb)
    (hlogd : ∀ i (q : P), μd i q ≠ 0 → Real.log (q : ℝ) ≤ Real.exp Td)
    (hmb : ∀ i, (1 / 2 : ℝ) ≤ ∑ q, if (1 / 3 : ℝ) ≤ residueDensity (S q) ∧
      residueDensity (S q) ≤ 2 / 3 then μb i q else 0)
    (hmd : ∀ i, (1 / 2 : ℝ) ≤ ∑ q, if (1 / 3 : ℝ) ≤ residueDensity (S q) ∧
      residueDensity (S q) ≤ 2 / 3 then μd i q else 0)
    (hmc : ∀ i, ∑ q, μc i q = 1)
    (hgc : ∀ i q, μc i q ≠ 0 → (1 / 3 : ℝ) ≤ residueDensity (S q) ∧ residueDensity (S q) ≤ 2 / 3)
    (E : Finset ℤ) (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hendpoint : ∀ a ∈ E, ∀ q : P, (a : ZMod (q : ℕ)) ∈ S q)
    (hmean : (E.card : ℝ) * δ ≤ ∑ a ∈ E,
      (∑ q : P, (μ₀ q : ℂ) * primePhysicalTest (S q) true (favorable q)
        (a : ZMod (q : ℕ))).re)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X)
    (hψ : ∀ x, 0 ≤ (ψ x).re) (hcE : ∀ a ∈ E, c ≤ (ψ ((a : ℝ) / X)).re) :
    ∃ cb ∈ Finset.Icc (0 : ℤ) ⌈(b : ℝ) * Real.exp Tb⌉₊,
    ∃ cd ∈ Finset.Icc (0 : ℤ) ⌈(d : ℝ) * Real.exp Td⌉₊,
      let n := b + (d + r)
      let μ := Fin.append μb (Fin.append μd μc)
      let w := fun x : Fin n → P =>
        initialLogSumWeight (fun q : P => (q : ℕ)) cb (fun i => x (i.castAdd (d + r))) *
        initialLogSumWeight (fun q : P => (q : ℕ)) cd (fun i => x ((i.castAdd r).natAdd b))
      let ν := Fin.cons μ₀ μ
      let F : Fin (n + 1) → (q : P) → ZMod (q : ℕ) → ℂ := primeHalfTests P S favorable
      let W := fun y : Fin (n + 1) → P => (w (Fin.tail y) : ℂ)
      (E.card : ℝ) * (c * (Real.exp (-(2 * (Real.log 2 + 2)) * m) *
        (1 / 2 : ℝ) ^ n * δ) ^ 2) ≤
        ‖∑ x : Fin ((n + 1) + (n + 1)) → P,
          (productPrior (Fin.append ν ν) x : ℂ) * doubledHalfWeight W x *
            physicalTupleSum P x (Fin.append F F) ψ X‖ := by
  let good := fun q : P => (1 / 3 : ℝ) ≤ residueDensity (S q) ∧ residueDensity (S q) ≤ 2 / 3
  have hif (ν : P → ℝ) : (∑ q, @ite ℝ (good q) (Classical.propDecidable (good q)) (ν q) 0) =
      ∑ q, if (1 / 3 : ℝ) ≤ residueDensity (S q) ∧ residueDensity (S q) ≤ 2 / 3 then ν q else 0 := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hh : good q
    · have hh' : (1 / 3 : ℝ) ≤ residueDensity (S q) ∧ residueDensity (S q) ≤ 2 / 3 := hh
      simp only [hh, hh', true_and, ite_true]
    · have hh' : ¬ ((1 / 3 : ℝ) ≤ residueDensity (S q) ∧ residueDensity (S q) ≤ 2 / 3) := hh
      simp only [hh, hh', ite_false]
  have hmb' (i : Fin b) : (1 / 2 : ℝ) ≤ ∑ q, @ite ℝ (good q) (Classical.propDecidable (good q)) (μb i q) 0 :=
    (hmb i).trans_eq (hif (μb i)).symm
  have hmd' (i : Fin d) : (1 / 2 : ℝ) ≤ ∑ q, @ite ℝ (good q) (Classical.propDecidable (good q)) (μd i q) 0 :=
    (hmd i).trans_eq (hif (μd i)).symm
  obtain ⟨cb, hcb, cd, hcd, hmass⟩ := exists_initial_balanced_cell_weights P hP b d r m Tb Td
    μb μd μc (fun _ => good) (fun _ => good) (fun _ => good)
    hm hb hd hTb hTd hlogb hlogd
    hmb' hmd' hmc hgc
  refine ⟨cb, hcb, cd, hcd, ?_⟩
  dsimp only
  let μ := Fin.append μb (Fin.append μd μc)
  let w := fun x : Fin (b + (d + r)) → P =>
    initialLogSumWeight (fun q : P => (q : ℕ)) cb (fun i => x (i.castAdd (d + r))) *
    initialLogSumWeight (fun q : P => (q : ℕ)) cd (fun i => x ((i.castAdd r).natAdd b))
  have hμ (i : Fin (b + (d + r))) (q : P) : 0 ≤ μ i q := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [μ, Fin.append_left] using hμb j q
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simpa only [μ, Fin.append_right, Fin.append_left] using hμd k q
      · simpa only [μ, Fin.append_right] using hμc k q
  have hgood : Fin.append (fun _ : Fin b => good)
      (Fin.append (fun _ : Fin d => good) (fun _ : Fin r => good)) =
      (fun _ : Fin (b + (d + r)) => good) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp
  rw [hgood] at hmass
  apply primeHalfTests_statistic_lower P hP S favorable μ₀ μ w hμ
    (fun x => mul_nonneg (initialLogSumWeight_nonneg _ _ _) (initialLogSumWeight_nonneg _ _ _))
    E (balancedTupleSet (b + (d + r)) (fun _ => good))
    (Real.exp (-(2 * (Real.log 2 + 2)) * m)) δ c (Real.exp_nonneg _) hδ hc
    ?_ ?_ hendpoint hmean ψ X hX hψ hcE
  · simpa only [μ, w, mul_assoc] using hmass
  · intro x hx i
    have hh : ∀ i, good (x i) := by
      simpa only [balancedTupleSet, Finset.mem_filter, Finset.mem_univ, true_and] using hx
    exact hh i

end Ostmann

end OAI

end
