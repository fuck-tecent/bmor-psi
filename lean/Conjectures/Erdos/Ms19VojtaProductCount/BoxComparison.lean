import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound.Geometry_JetCounting_TypicalMonomials
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Monomial Costs

section

section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}

lemma cost_eq_pow (hr : 0 ≤ r) :
    cost k S r = Submodule.span k (insert 1 (S : Set R)) ^ ⌊r⌋₊ := ite_eq_left hr

lemma cost_eq_bot (hr : r < 0) : cost k S r = ⊥ :=
  ite_eq_right (not_le.mpr hr)

instance : Module.Finite k (cost k S r) := by
  apply Module.Finite.iff_fg.mpr
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr]
    exact (Submodule.fg_span (S.finite_toSet.insert _)).pow _
  · rw [cost_eq_bot hr]; exact Submodule.fg_bot

lemma cost_zero : cost k S 0 = 1 := by
  rw [cost_eq_pow le_rfl, Nat.floor_zero, pow_zero]

lemma cost_one : cost k S 1 = Submodule.span k (insert 1 (S : Set R)) := by
  rw [cost_eq_pow zero_le_one, Nat.floor_one, pow_one]

lemma cost_mono (h : r ≤ s) : cost k S r ≤ cost k S s := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr, cost_eq_pow (hr.trans h)]
    refine pow_le_pow_right' ?_ (Nat.floor_mono h)
    exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [cost_eq_bot hr]
    exact bot_le

lemma cost_mono_gens (h : S ⊆ S') : cost k S r ≤ cost k S' r := by
  unfold cost
  split
  · exact pow_le_pow_left' (Submodule.span_mono (Set.insert_subset_insert h)) _
  · exact le_rfl

lemma gen_mem_cost (hx : x ∈ S) : x ∈ cost k S 1 := by
  rw [cost_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)

lemma one_le_cost (hr : 0 ≤ r) : 1 ≤ cost k S r := by
  rw [← cost_zero]
  exact cost_mono hr

lemma one_mem_cost (hr : 0 ≤ r) : (1 : R) ∈ cost k S r :=
  Submodule.one_le.mp (one_le_cost hr)

lemma algebraMap_mem_cost (hr : 0 ≤ r) (a : k) :
    algebraMap k R a ∈ cost k S r :=
  one_le_cost hr (Submodule.algebraMap_mem _)

lemma cost_mul_le : cost k S r * cost k S s ≤ cost k S (r + s) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr, Submodule.bot_mul]; exact bot_le
  rcases lt_or_ge s 0 with hs | hs
  · rw [cost_eq_bot hs, Submodule.mul_bot]; exact bot_le
  rw [cost_eq_pow hr, cost_eq_pow hs, ← pow_add, cost_eq_pow (add_nonneg hr hs)]
  refine pow_le_pow_right' ?_ (Nat.le_floor ?_)
  · exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le hr) (Nat.floor_le hs)

lemma mul_mem_cost (hx : x ∈ cost k S r) (hy : y ∈ cost k S s) :
    x * y ∈ cost k S (r + s) :=
  cost_mul_le (Submodule.mul_mem_mul hx hy)

lemma pow_mem_cost (hx : x ∈ cost k S r) (n : ℕ) : x ^ n ∈ cost k S (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_cost le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_cost ih hx

lemma prod_mem_cost {ι : Type*} {t : Finset ι} {w : ι → ℝ} {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ cost k S (w i)) : ∏ i ∈ t, f i ∈ cost k S (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_cost le_rfl
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cost (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end

-- Box Comparison

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

def pencil (x : R) : Submodule k R := Submodule.span k {1, x}

def box (S : Finset R) (n : ℕ) : Submodule k R := (∏ x ∈ S, pencil k x) ^ n

variable {k}

variable {S : Finset R} {m n : ℕ}

lemma one_le_pencil (x : R) : 1 ≤ pencil k x :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

lemma one_le_prod_pencil : 1 ≤ ∏ x ∈ S, pencil k x :=
  Finset.one_le_prod fun _ _ => one_le_pencil _

lemma one_le_box : 1 ≤ box k S n :=
  one_le_pow_of_one_le' one_le_prod_pencil _

lemma box_mono (h : m ≤ n) : box k S m ≤ box k S n :=
  pow_le_pow_right' one_le_prod_pencil h

lemma box_mul : box k S m * box k S n = box k S (m + n) :=
  (pow_add _ _ _).symm

lemma cost_le_box (r : ℝ) : cost k S r ≤ box k S ⌊r⌋₊ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr]; exact bot_le
  rw [cost_eq_pow hr]
  apply pow_le_pow_left'
  rw [Submodule.span_le]
  rintro x (rfl | hx)
  · exact Submodule.one_le.mp one_le_prod_pencil
  · have le : pencil k x ≤ ∏ y ∈ S, pencil k y :=
      Finset.single_le_prod (fun _ _ => one_le_pencil _) hx
    exact le (Submodule.subset_span (by simp))

lemma box_le_cost : box k S n ≤ cost k S (S.card * (n : ℝ)) := by
  rw [cost_eq_pow (by positivity), ← Nat.cast_mul, Nat.floor_natCast, pow_mul]
  apply pow_le_pow_left'
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  intro x hx
  apply Submodule.span_mono
  exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr hx)

instance : Module.Finite k (box k S n) :=
  Submodule.finiteDimensional_of_le box_le_cost

lemma pencil_fg (x : R) : (pencil k x).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

lemma pencil_mul (x : R) (V : Submodule k R) :
    pencil k x * V = V ⊔ V.map (LinearMap.mulLeft k x) := by
  rw [pencil, Submodule.span_insert, ← Submodule.one_eq_span, Submodule.sup_mul,
    one_mul, Submodule.span_singleton_mul]
  rfl

lemma concavity {U V : Submodule k R} [Module.Finite k V] (f : R →ₗ[k] R)
    (h : U ≤ V) (hf : U.map f ≤ V) :
    finrank k ↥(V ⊔ V.map f) + finrank k U ≤ 2 * finrank k V := by
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let C := Q ⊓ V
  have h1 : U ⊔ C = V := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have h2 : U ⊓ C = ⊥ := (hQ.disjoint.mono_right inf_le_left).eq_bot
  have h3 : V ⊔ V.map f = V ⊔ C.map f := by
    nth_rw 2 [← h1]
    rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hf]
  rw [h3]
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_right)
  have h4 : finrank k V = finrank k U + finrank k C := by
    have e := U.finrank_sup_add_finrank_inf_eq C
    rw [h1, h2] at e
    simpa using e
  have h5 := V.finrank_sup_add_finrank_inf_eq (C.map f)
  have h6 := Submodule.finrank_map_le f C
  omega

lemma concave_ratio (a : ℕ → ℝ) (hz : a 1 ≤ 2 * a 0)
    (ha : ∀ i : ℕ, a (i+2) + a i ≤ 2 * a (i+1)) (hmn : m ≤ n) :
    a n ≤ ((n+1 : ℝ)/(m+1 : ℝ)) * a m := by
  have step (i : ℕ) : a (i+1) * (i+1) ≤ a i * ((i+1) + 1) := by
    induction i with
    | zero => push_cast; linear_combination hz
    | succ i ih =>
      push_cast
      linear_combination ((i : ℝ) + 2) * ha i + ih
  have anti : Antitone (fun i : ℕ => a i / (i+1 : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact step _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (a m)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (anti hmn)

lemma pencil_ratio (x : R) (V : Submodule k R) (hV : V.FG) (hmn : m ≤ n) :
    (finrank k ↥(pencil k x ^ n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) * finrank k ↥(pencil k x ^ m * V) := by
  let W := fun i => pencil k x ^ i * V
  let f := LinearMap.mulLeft k x
  have (i : ℕ) : Module.Finite k (W i) :=
    Module.Finite.iff_fg.mpr (((pencil_fg x).pow _).mul hV)
  have succ (i : ℕ) : W (i+1) = W i ⊔ (W i).map f := by
    unfold W
    rw [pow_succ', mul_assoc, pencil_mul]
  refine concave_ratio (fun i => finrank k (W i)) ?_ ?_ hmn
  · rw [succ 0]
    have e := concavity (V := W 0) f (U := ⊥) bot_le (by simp)
    exact_mod_cast (Nat.le_add_right _ _).trans e
  · intro i
    rw [succ (i+1)]
    have w : W i ⊔ (W i).map f ≤ W (i+1) := (succ _).ge
    exact_mod_cast concavity f (sup_le_iff.mp w).1 (sup_le_iff.mp w).2

lemma box_ratio_mul (hmn : m ≤ n) (V : Submodule k R) (hV : V.FG) :
    (finrank k ↥(box k S n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k ↥(box k S m * V) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    unfold box
    rw [Finset.prod_empty, one_pow, one_pow, Finset.card_empty, pow_zero, one_mul, one_mul]
  | @insert x S hx ih =>
    have e (i : ℕ) :
        box k (insert x S) i * V = pencil k x ^ i * (box k S i * V) := by
      unfold box
      rw [Finset.prod_insert hx, mul_pow, mul_assoc]
    rw [e, e, Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have h : (box k S n).FG := Module.Finite.iff_fg.mp inferInstance
    apply (pencil_ratio x _ (h.mul hV) hmn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm (pencil _ _ ^ _) (box k S n),
      mul_left_comm (pencil _ _ ^ _) (box k S m)]
    exact ih _ (((pencil_fg x).pow m).mul hV)

lemma box_ratio (hmn : m ≤ n) :
    (finrank k (box k S n) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k (box k S m) := by
  have h : (1 : Submodule k R).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span (Set.finite_singleton _)
  have e := box_ratio_mul (S := S) hmn _ h
  rw [mul_one, mul_one] at e
  exact e

lemma box_mono_gens {S' : Finset R} (h : S' ⊆ S) : box k S' n ≤ box k S n := by
  apply pow_le_pow_left'
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ _ => one_le_pencil _)

lemma cost_le_box_nat : cost k S n ≤ box k S n := by
  apply le_trans (cost_le_box _)
  rw [Nat.floor_natCast]

lemma box_compare {L : ℕ} (hS : S.card ≤ L)
    {S' : Finset R} (hS' : S'.card ≤ L)
    (hc : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ))) :
    finrank k (box k S n) ≤ (L + 1) ^ (2*L + 1) * finrank k (box k S' n) := by
  obtain ⟨c, hcl, hc⟩ := hc
  let r := (L + 1) * n
  have hr : n ≤ (L + 1) * r := by
    unfold r; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : box k S n ≤ cost k S r := by
    apply le_trans box_le_cost
    apply cost_mono
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right n (hS.trans (Nat.le_succ _)))
  apply le_trans (Submodule.finrank_mono h1)
  apply le_trans (hc r)
  rw [pow_succ', mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Submodule.finrank_mono cost_le_box_nat)
  apply le_trans (Submodule.finrank_mono (box_mono (Nat.mul_le_mul_right _ hcl)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans (box_ratio hr)
  gcongr
  rw [pow_mul]
  have hl : 1 ≤ ((L : ℝ) + 1)^2 := one_le_pow₀ (by simp)
  apply le_trans _ (pow_le_pow_right₀ hl hS')
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold r; push_cast
  linear_combination hl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end
