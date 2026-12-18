import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/OmittedCoordinate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem polynomial_eval_insertNth_independent {A R : Type*} [CommRing R] {n : ℕ}
    (value : A → R) (P : MvPolynomial (Fin (n + 1)) ℤ) (i : Fin (n + 1))
    (hi : i ∉ P.vars) (x : Fin n → A) (a b : A) :
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (fun j => value ((i.insertNth a x : Fin (n + 1) → A) j)) P =
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (fun j => value ((i.insertNth b x : Fin (n + 1) → A) j)) P := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro j hj _
  have hji : j ≠ i := by
    intro heq
    exact hi (heq ▸ hj)
  have hjrange : j ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact hji
  obtain ⟨q, rfl⟩ := hjrange
  simp only [Fin.insertNth_apply_succAbove]

theorem integerTestValue_insertNth_independent {A : Type*} {n : ℕ}
    (value : A → ℤ) (P : MvPolynomial (Fin (n + 1)) ℤ) (i : Fin (n + 1))
    (hi : i ∉ P.vars) (x : Fin n → A) (a b : A) :
    integerTestValue value P (i.insertNth a x) = integerTestValue value P (i.insertNth b x) :=
  polynomial_eval_insertNth_independent value P i hi x a b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ComponentFactorial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem component_factorial_le (a m : ℕ) :
    (a * m).factorial ≤ m.factorial ^ a * a ^ (a * m) := by
  classical
  let s : Finset (Fin a) := Finset.univ
  let f : Fin a → ℕ := fun _ => m
  have hmem : f ∈ Finset.piAntidiag s (a * m) := by
    simp [Finset.mem_piAntidiag, s, f]
  have hsum : a ^ (a * m) =
      ∑ k ∈ s.piAntidiag (a * m), Nat.multinomial s k := by
    simpa [s] using
      (Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) s (fun _ => (1 : ℕ)) (a * m))
  have hb := Finset.single_le_sum (fun k (_ : k ∈ Finset.piAntidiag s (a * m)) =>
    Nat.zero_le (Nat.multinomial s k)) hmem
  rw [← hsum] at hb
  have hs := Nat.multinomial_spec s f
  simp only [s, f, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, smul_eq_mul] at hs
  rw [← hs]
  exact Nat.mul_le_mul_left _ hb

theorem component_log_cost (a r : ℝ) (ha : 1 ≤ a) (har : a ≤ r) :
    a * Real.log a ≤ (a - 1) * (Real.log r + 1) := by
  have ha0 : 0 < a := by linarith
  have hlog : Real.log a ≤ Real.log r := Real.log_le_log ha0 har
  have hlog' : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  have hm := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ha)
  nlinarith


theorem component_entropy_bound {I : Type*} [Fintype I]
    (a : I → ℕ) (r : ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = r) :
    (∑ i, (a i : ℝ) * Real.log (a i)) ≤
      ((r : ℝ) - Fintype.card I) * (Real.log r + 1) := by
  have hle (i : I) : a i ≤ r := by
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hcost (i : I) := component_log_cost (a i) r
    (by exact_mod_cast ha i) (by exact_mod_cast hle i)
  calc
    _ ≤ ∑ i, ((a i : ℝ) - 1) * (Real.log r + 1) := Finset.sum_le_sum fun i _ => hcost i
    _ = ((∑ i, (a i : ℝ)) - Fintype.card I) * (Real.log r + 1) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    _ = _ := by rw [← Nat.cast_sum, hsum]


theorem component_factorial_product_bound {I : Type*} [Fintype I]
    (a : I → ℕ) (r m : ℕ) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = r) :
    (∏ i, ((a i * m).factorial : ℝ)) ≤
      (m.factorial : ℝ) ^ r *
        Real.exp ((m : ℝ) * ((r : ℝ) - Fintype.card I) * (Real.log r + 1)) := by
  classical
  have hp (i : I) : (a i : ℝ) ^ (a i * m) =
      Real.exp ((m : ℝ) * ((a i : ℝ) * Real.log (a i))) := by
    have hi : 0 < (a i : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (ha i)
    rw [show (m : ℝ) * ((a i : ℝ) * Real.log (a i)) =
      ((a i * m : ℕ) : ℝ) * Real.log (a i) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hi]
  calc
    _ ≤ ∏ i, (m.factorial : ℝ) ^ a i * (a i : ℝ) ^ (a i * m) := by
      exact_mod_cast (Finset.prod_le_prod (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
        component_factorial_le (a i) m))
    _ = (m.factorial : ℝ) ^ r * Real.exp ((m : ℝ) * ∑ i, (a i : ℝ) * Real.log (a i)) := by
      simp_rw [hp]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum,
        ← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (component_entropy_bound a r ha hsum) (show 0 ≤ (m : ℝ) by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/BadPartitionCounts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev BadPartitionPair (r t : ℕ) :=
  {fg : (Fin r → Fin t) × (Fin r → Fin t) //
    Function.Surjective fg.1 ∧ Function.Surjective fg.2 ∧
    (∀ c, Fintype.card {l : Fin r // fg.1 l = c} =
      Fintype.card {l : Fin r // fg.2 l = c}) ∧ 4 * (r - t) ≤ r}

abbrev BadPartitionWitness (r : ℕ) := Σ t : Fin (r + 1), BadPartitionPair r t

abbrev BadPartitionWitness.Matching {r : ℕ} (w : BadPartitionWitness r) (m : ℕ) :=
  PartitionMatching (fun x : Fin r × Fin m => w.2.1.1 x.1)
    (fun x : Fin r × Fin m => w.2.1.2 x.1)

theorem card_badPartitionPair_le (r t : ℕ) :
    Fintype.card (BadPartitionPair r t) ≤ t ^ (2 * r) := by
  calc
    _ ≤ Fintype.card ((Fin r → Fin t) × (Fin r → Fin t)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = _ := by simp [Fintype.card_prod, pow_mul, pow_two, mul_pow]

theorem card_badPartitionWitness_le (r : ℕ) :
    Fintype.card (BadPartitionWitness r) ≤ (r + 1) * r ^ (2 * r) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ t : Fin (r + 1), r ^ (2 * r) := by
      apply Finset.sum_le_sum
      intro t _
      exact (card_badPartitionPair_le r t).trans
        (Nat.pow_le_pow_left (Nat.le_of_lt_succ t.isLt) _)
    _ = _ := by simp

noncomputable def badPartitionCost (r m : ℕ) : ℝ :=
  (m.factorial : ℝ) ^ r * Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4)

theorem badPartitionCost_nonneg (r m : ℕ) : 0 ≤ badPartitionCost r m := by
  unfold badPartitionCost
  positivity

theorem badPartition_matching_bound {r : ℕ} (hr : 1 ≤ r)
    (w : BadPartitionWitness r) (m : ℕ) :
    (Fintype.card (w.Matching m) : ℝ) ≤ badPartitionCost r m := by
  let a : Fin w.1 → ℕ := fun c => Fintype.card {l : Fin r // w.2.1.1 l = c}
  have ha (c : Fin w.1) : 1 ≤ a c := by
    obtain ⟨l, hl⟩ := w.2.2.1 c
    exact Fintype.card_pos_iff.mpr ⟨⟨l, hl⟩⟩
  have hs : ∑ c, a c = r := by
    simpa only [Fintype.card_fin] using sum_card_partition w.2.1.1
  have hc : (Fintype.card (w.Matching m) : ℝ) ≤
      ∏ c, ((a c * m).factorial : ℝ) := by
    have hbal := fun c => w.2.2.2.2.1 c
    have h := card_slotMatching_le w.2.1.1 w.2.1.2 m
      (fun c => by simpa only [Fintype.card_eq_nat_card] using hbal c)
    have hnat : Fintype.card (w.Matching m) ≤ ∏ c, (a c * m).factorial := by
      simpa only [a, Fintype.card_eq_nat_card] using h
    exact_mod_cast hnat
  have ht : (w.1 : ℕ) ≤ r := Nat.le_of_lt_succ w.1.isLt
  have hd : 4 * ((r : ℝ) - (w.1 : ℕ)) ≤ r := by
    have h := w.2.2.2.2.2
    have h' : (4 : ℝ) * ((r - (w.1 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast h
    simpa only [Nat.cast_sub ht] using h'
  have hl : 0 ≤ Real.log (r : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast hr)
    linarith
  apply hc.trans
  apply (component_factorial_product_bound a r m ha hs).trans
  unfold badPartitionCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  simp only [Fintype.card_fin]
  have hh := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (show (0 : ℝ) ≤ m by positivity) hl)
  nlinarith


theorem badPartition_total_bound {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (Fintype.card (Σ w : BadPartitionWitness r, w.Matching m) : ℝ) ≤
      ((r + 1) * r ^ (2 * r) : ℕ) * badPartitionCost r m := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _w : BadPartitionWitness r, badPartitionCost r m :=
      Finset.sum_le_sum fun w _ => badPartition_matching_bound hr w m
    _ = (Fintype.card (BadPartitionWitness r) : ℝ) * badPartitionCost r m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_badPartitionWitness_le r) (badPartitionCost_nonneg r m)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/BadArrangementCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def BadBulkArrangement {r m : ℕ} (e : Equiv.Perm (Fin r × Fin m)) : Prop :=
  3 * r < 4 * Fintype.card (arrangementGraph m e).ConnectedComponent

theorem badBulkArrangement_witness {r m : ℕ} (hm : 0 < m)
    (e : Equiv.Perm (Fin r × Fin m)) (he : BadBulkArrangement e) :
    ∃ w : BadPartitionWitness r,
      ∀ x : Fin r × Fin m, w.2.1.2 (e x).1 = w.2.1.1 x.1 := by
  let C := (arrangementGraph m e).ConnectedComponent
  let t := Fintype.card C
  let E : C ≃ Fin t := Fintype.equivFin C
  let f : Fin r → Fin t := E ∘ arrangementLeft e
  let g : Fin r → Fin t := E ∘ arrangementRight e
  have ht : t ≤ r := by
    simpa only [Fintype.card_fin] using arrangement_component_count_le hm e
  have hf : Function.Surjective f := E.surjective.comp (arrangementLeft_surjective hm e)
  have hg : Function.Surjective g := E.surjective.comp (arrangementRight_surjective hm e)
  have hb (c : Fin t) : Fintype.card {l : Fin r // f l = c} =
      Fintype.card {l : Fin r // g l = c} := by
    have hleft : {l : Fin r // f l = c} ≃
        {l : Fin r // arrangementLeft e l = E.symm c} :=
      Equiv.subtypeEquivRight (fun _ => E.eq_symm_apply.symm)
    have hright : {l : Fin r // g l = c} ≃
        {l : Fin r // arrangementRight e l = E.symm c} :=
      Equiv.subtypeEquivRight (fun _ => E.eq_symm_apply.symm)
    rw [Fintype.card_congr hleft, Fintype.card_congr hright]
    exact arrangement_component_balance hm e _
  have hd : 4 * (r - t) ≤ r := by
    change 3 * r < 4 * t at he
    omega
  refine ⟨⟨⟨t, Nat.lt_succ_of_le ht⟩, ⟨(f, g), hf, hg, hb, hd⟩⟩, ?_⟩
  intro x
  exact congrArg E (arrangement_components_match e x)

theorem card_badBulkArrangement_le {r m : ℕ} (hm : 0 < m) :
    Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} ≤
      Fintype.card (Σ w : BadPartitionWitness r, w.Matching m) := by
  choose w hw using fun e : {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} =>
    badBulkArrangement_witness hm e.1 e.2
  let f : {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} →
      Σ w : BadPartitionWitness r, w.Matching m := fun e => ⟨w e, ⟨e.1, hw e⟩⟩
  apply Fintype.card_le_of_injective f
  intro e e' h
  apply Subtype.ext
  exact congrArg (fun z : Σ w : BadPartitionWitness r, w.Matching m => z.2.1) h


theorem badBulkArrangement_count_bound {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) :
    (Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} : ℝ) ≤
      ((r + 1) * r ^ (2 * r) : ℕ) * (m.factorial : ℝ) ^ r *
        Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4) := by
  have hc : (Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} : ℝ) ≤
      Fintype.card (Σ w : BadPartitionWitness r, w.Matching m) := by
    exact_mod_cast card_badBulkArrangement_le hm
  apply hc.trans
  simpa only [badPartitionCost, mul_assoc] using badPartition_total_bound hr m

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/BadArrangementFraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem badBulkArrangement_fraction_bound {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} : ℝ) /
        ((r * m).factorial : ℝ) ≤
      ((r + 1) * r ^ (2 * r) : ℕ) *
        Real.exp ((r : ℝ) * m * (-(3 / 4 : ℝ) * Real.log r + 5 / 4)) := by
  let C : ℝ := ((r + 1) * r ^ (2 * r) : ℕ)
  let q : ℝ := (m : ℝ) * r * (Real.log r + 1) / 4
  have hc := badBulkArrangement_count_bound hr (show 0 < m by omega)
  change (Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} : ℝ) ≤
    C * (m.factorial : ℝ) ^ r * Real.exp q at hc
  calc
    _ ≤ C * (m.factorial : ℝ) ^ r * Real.exp q / ((r * m).factorial : ℝ) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = (C * Real.exp q) * ((m.factorial : ℝ) ^ r / ((r * m).factorial : ℝ)) := by ring
    _ ≤ (C * Real.exp q) * Real.exp ((r : ℝ) * m * (1 - Real.log r)) :=
      mul_le_mul_of_nonneg_left (block_factorial_ratio hr hm) (by dsimp [C]; positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [q]
      ring


theorem card_bulkPerm (r m : ℕ) :
    Fintype.card (Equiv.Perm (Fin r × Fin m)) = (r * m).factorial := by
  rw [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PairPopulationFibers.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def filteredPairFiberEquiv {A B C D : Type*} (f : A → C) (g : B → D)
    (R : C → D → Prop) :
    {z : A × B // R (f z.1) (g z.2)} ≃
      Σ q : {z : C × D // R z.1 z.2},
        {x : A // f x = q.1.1} × {y : B // g y = q.1.2} where
  toFun z := ⟨⟨(f z.1.1, g z.1.2), z.2⟩, ⟨z.1.1, rfl⟩, ⟨z.1.2, rfl⟩⟩
  invFun z := ⟨(z.2.1.1, z.2.2.1), by rw [z.2.1.2, z.2.2.2]; exact z.1.2⟩
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨⟨c, d⟩, h⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    dsimp only at hx hy
    subst c d
    rfl

theorem filteredPair_card {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C) (g : B → D) (R : C → D → Prop) :
    Fintype.card {z : A × B // R (f z.1) (g z.2)} =
      ∑ q : {z : C × D // R z.1 z.2},
        Fintype.card {x : A // f x = q.1.1} * Fintype.card {y : B // g y = q.1.2} := by
  rw [Fintype.card_congr (filteredPairFiberEquiv f g R), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  exact Fintype.card_prod _ _

theorem filteredPair_card_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C) (g : B → D) (R : C → D → Prop) (K H : ℝ)
    (hK : 0 ≤ K)
    (hlabels : (Fintype.card {z : C × D // R z.1 z.2} : ℝ) ≤ H)
    (hpop : ∀ q : {z : C × D // R z.1 z.2},
      (Fintype.card {x : A // f x = q.1.1} : ℝ) *
        Fintype.card {y : B // g y = q.1.2} ≤ K) :
    (Fintype.card {z : A × B // R (f z.1) (g z.2)} : ℝ) ≤ H * K := by
  rw [filteredPair_card f g R, Nat.cast_sum]
  calc
    _ ≤ ∑ _q : {z : C × D // R z.1 z.2}, K := by
      apply Finset.sum_le_sum
      intro q _
      simpa only [Nat.cast_mul] using hpop q
    _ = (Fintype.card {z : C × D // R z.1 z.2} : ℝ) * K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlabels hK


theorem exists_large_pair_fiber {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → C) (g : B → D) (R : C → D → Prop) (K : ℝ) (hK : 0 ≤ K)
    (hlarge : (Fintype.card {z : C × D // R z.1 z.2} : ℝ) * K <
      (Fintype.card {z : A × B // R (f z.1) (g z.2)} : ℝ)) :
    ∃ q : {z : C × D // R z.1 z.2}, K <
      (Fintype.card {x : A // f x = q.1.1} : ℝ) * Fintype.card {y : B // g y = q.1.2} := by
  by_contra! hn
  have hb := filteredPair_card_le f g R K _ hK le_rfl hn
  exact (not_lt_of_ge hb) hlarge

def finsetFiberEquiv {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (f : A → B) (b : B) :
    {x : S // f x = b} ≃ {x : A // x ∈ S.filter (fun x => f x = b)} where
  toFun x := ⟨x.1, Finset.mem_filter.mpr ⟨x.1.property, x.2⟩⟩
  invFun x := ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finset_fiber_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → B) (b : B) :
    Fintype.card {x : S // f x = b} = (S.filter fun x => f x = b).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (finsetFiberEquiv S f b)

end Ostmann

end OAI

end
