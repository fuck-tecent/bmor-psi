import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairPopulationFibers
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Mathlib.Data.Finset.Option
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseProductCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteIntervalPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical


theorem finite_convex_set_interval (s : Finset ℕ)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ z, x ≤ z → z ≤ y → z ∈ s) :
    ∃ a : ℕ, s = Finset.Ico a (a + s.card) := by
  by_cases hs : s.Nonempty
  · have he : s = Finset.Icc (s.min' hs) (s.max' hs) := by
      ext z
      constructor
      · intro hz
        exact Finset.mem_Icc.mpr ⟨s.min'_le z hz, s.le_max' z hz⟩
      · intro hz
        obtain ⟨hx, hy⟩ := Finset.mem_Icc.mp hz
        exact hc _ (s.min'_mem hs) _ (s.max'_mem hs) z hx hy
    have hcard : s.card = s.max' hs + 1 - s.min' hs := by
      conv_lhs => rw [he]
      exact Nat.card_Icc _ _
    refine ⟨s.min' hs, ?_⟩
    ext z
    conv_lhs => rw [he]
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    have hmm := s.min'_le_max' hs
    omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨0, by simp [he]⟩


theorem exists_finite_interval_partition {I : Type*} (N : ℕ) (code : ℕ → I)
    (hc : ∀ x y z, x < N → y < N → x ≤ z → z ≤ y →
      code x = code y → code z = code x) :
    ∃ (a K : I → ℕ) (e : Fin N ≃ Σ i, Fin (K i)),
      (∀ i (j : Fin (K i)), (e.symm ⟨i, j⟩).val = a i + j.val) ∧
      (∀ i (j : Fin (K i)), code (a i + j.val) = i) := by
  let fiber (i : I) : Finset ℕ := (Finset.range N).filter (fun n => code n = i)
  have hi (i : I) : ∃ a : ℕ, fiber i = Finset.Ico a (a + (fiber i).card) := by
    apply finite_convex_set_interval
    intro x hx y hy z hxz hzy
    obtain ⟨hxN, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyN, hyi⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt hzy (Finset.mem_range.mp hyN)), ?_⟩
    exact (hc x y z (Finset.mem_range.mp hxN) (Finset.mem_range.mp hyN)
      hxz hzy (hxi.trans hyi.symm)).trans hxi
  choose a ha using hi
  let K : I → ℕ := fun i => (fiber i).card
  have hm (i : I) (n : ℕ) : n < N ∧ code n = i ↔ a i ≤ n ∧ n < a i + K i := by
    simpa only [fiber, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] using
      Iff.of_eq (congrArg (fun s : Finset ℕ => n ∈ s) (ha i))
  have hstart (n : Fin N) : a (code n.val) ≤ n.val :=
    ((hm (code n.val) n.val).mp ⟨n.isLt, rfl⟩).1
  let e : Fin N ≃ Σ i, Fin (K i) := {
    toFun := fun n => ⟨code n.val, ⟨n.val - a (code n.val), by
      have h := ((hm (code n.val) n.val).mp ⟨n.isLt, rfl⟩).2
      have ha := hstart n
      omega⟩⟩
    invFun := fun z => ⟨a z.1 + z.2.val, ((hm z.1 _).mpr ⟨by omega, by omega⟩).1⟩
    left_inv := by
      intro n
      apply Fin.ext
      exact Nat.add_sub_of_le (hstart n)
    right_inv := by
      rintro ⟨i, j⟩
      have hci : code (a i + j.val) = i :=
        ((hm i _).mpr ⟨by omega, by omega⟩).2
      apply Sigma.ext hci
      apply (Fin.heq_ext_iff (congrArg K hci)).mpr
      simp only [hci, Nat.add_sub_cancel_left]
  }
  refine ⟨a, K, e, ?_, ?_⟩
  · intro i j
    rfl
  · intro i j
    exact ((hm i _).mpr ⟨by omega, by omega⟩).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ArrangementProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def bulkBlockProduct {L G : Type*} [CommMonoid G] {m : ℕ}
    (x : L × Fin m → G) (l : L) : G := ∏ j, x (l, j)

theorem component_block_product {L C G : Type*} [Fintype L] [CommMonoid G]
    (component : L → C) (m : ℕ) (x : L × Fin m → G) (c : C) :
    (∏ l : {l : L // component l = c}, bulkBlockProduct x l.1) =
      ∏ s : {s : L × Fin m // component s.1 = c}, x s.1 := by
  have h := (slotFiberEquiv component m c).prod_comp (fun lj => x (lj.1.1, lj.2))
  simpa only [slotFiberEquiv, Equiv.coe_fn_mk, Fintype.prod_prod_type,
    bulkBlockProduct] using h.symm


theorem arrangement_partition_products {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (x : L × Fin m → G) :
    partitionProduct (arrangementLeft e) (bulkBlockProduct x) =
      partitionProduct (arrangementRight e) (bulkBlockProduct (x ∘ e.symm)) := by
  funext c
  change (∏ l : {l : L // arrangementLeft e l = c}, bulkBlockProduct x l.1) =
    ∏ l : {l : L // arrangementRight e l = c}, bulkBlockProduct (x ∘ e.symm) l.1
  rw [component_block_product, component_block_product]
  exact ((arrangementMatching e).restrict c).symm.prod_comp
    (fun s : {s : L × Fin m // arrangementLeft e s.1 = c} => x s.1) |>.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ArrangementBoundary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def arrangementBoundary {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) : (L × Fin m → G) →* (L ⊕ L → G) where
  toFun x := Sum.elim (bulkBlockProduct x) (fun l => (bulkBlockProduct (x ∘ e.symm) l)⁻¹)
  map_one' := by ext v; cases v <;> simp [bulkBlockProduct]
  map_mul' x y := by
    ext v
    cases v <;> simp [bulkBlockProduct, Pi.mul_apply, Function.comp_apply, Finset.prod_mul_distrib, mul_comm]

theorem bulkBlockProduct_mulSingle {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (s : L × Fin m) (g : G) (l : L) :
    bulkBlockProduct (Pi.mulSingle s g) l = if l = s.1 then g else 1 := by
  rcases s with ⟨a, i⟩
  by_cases h : l = a
  · subst l
    simp [bulkBlockProduct, Pi.mulSingle_apply, Prod.mk.injEq]
  · simp [bulkBlockProduct, Prod.mk.injEq, h]

theorem arrangementBoundary_mulSingle {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (s : L × Fin m) (g : G) :
    arrangementBoundary e (Pi.mulSingle s g) =
      Pi.mulSingle (Sum.inl s.1) g / Pi.mulSingle (Sum.inr (e s).1) g := by
  have he : (Pi.mulSingle s g) ∘ e.symm = Pi.mulSingle (e s) g := by
    funext t
    simp only [Function.comp_apply, Pi.mulSingle_apply, Equiv.symm_apply_eq]
  ext v
  cases v with
  | inl l =>
    simp [arrangementBoundary, bulkBlockProduct_mulSingle, Pi.mulSingle_apply]
  | inr l =>
    simp [arrangementBoundary, he, bulkBlockProduct_mulSingle, Pi.mulSingle_apply]

theorem arrangementBoundary_transfer_adj {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (u v : L ⊕ L)
    (h : (arrangementGraph m e).Adj u v) (g : G) :
    Pi.mulSingle u g / Pi.mulSingle v g ∈ (arrangementBoundary (G := G) e).range := by
  cases u with
  | inl a =>
    cases v with
    | inl b => exact False.elim h
    | inr b =>
      obtain ⟨i, j, hij⟩ := h
      refine ⟨Pi.mulSingle (a, i) g, ?_⟩
      simp only [arrangementBoundary_mulSingle, hij]
  | inr b =>
    cases v with
    | inr a => exact False.elim h
    | inl a =>
      obtain ⟨i, j, hij⟩ := h
      have hf : Pi.mulSingle (Sum.inl a) g / Pi.mulSingle (Sum.inr b) g ∈
          (arrangementBoundary (G := G) e).range := by
        refine ⟨Pi.mulSingle (a, i) g, ?_⟩
        simp only [arrangementBoundary_mulSingle, hij]
      simpa only [inv_div] using (arrangementBoundary (G := G) e).range.inv_mem hf

theorem arrangementBoundary_transfer_reachable {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (u v : L ⊕ L)
    (h : (arrangementGraph m e).Reachable u v) (g : G) :
    Pi.mulSingle u g / Pi.mulSingle v g ∈ (arrangementBoundary (G := G) e).range := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have ha := arrangementBoundary_transfer_adj (G := G) e a b hab g
    have hm := (arrangementBoundary (G := G) e).range.mul_mem ha ih
    simpa only [div_mul_div_cancel] using hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ArrangementProductImage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem arrangementBoundary_range_of_balanced {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) (f : L ⊕ L → G)
    (hf : ∀ c : (arrangementGraph m e).ConnectedComponent,
      (∏ v : {v : L ⊕ L // (arrangementGraph m e).connectedComponentMk v = c}, f v.val) = 1) :
    f ∈ (arrangementBoundary e).range := by
  let component := (arrangementGraph m e).connectedComponentMk
  choose root hroot using arrangementLeft_surjective hm e
  let vertex : (arrangementGraph m e).ConnectedComponent → L ⊕ L := fun c => Sum.inl (root c)
  have hv (c) : component (vertex c) = c := hroot c
  have hmem (v : L ⊕ L) : Pi.mulSingle (M := fun _ : L ⊕ L => G) v (f v) / Pi.mulSingle (M := fun _ : L ⊕ L => G) (vertex (component v)) (f v) ∈
      (arrangementBoundary e).range := by
    apply arrangementBoundary_transfer_reachable
    exact SimpleGraph.ConnectedComponent.exact (hv (component v)).symm
  have hden : (∏ v : L ⊕ L, Pi.mulSingle (M := fun _ : L ⊕ L => G) (vertex (component v)) (f v)) = 1 := by
    rw [← Fintype.prod_fiberwise component (fun v => Pi.mulSingle (M := fun _ : L ⊕ L => G) (vertex (component v)) (f v))]
    apply Finset.prod_eq_one
    intro c _
    calc
      _ = (MonoidHom.mulSingle (fun _ : L ⊕ L => G) (vertex c))
          (∏ v : {v : L ⊕ L // component v = c}, f v.val) := by
        rw [map_prod]
        apply Finset.prod_congr rfl
        intro v _
        simp only [MonoidHom.mulSingle_apply, v.property]
      _ = 1 := by rw [hf c]; exact map_one _
  have hnum : (∏ v : L ⊕ L, Pi.mulSingle v (f v)) = f := by
    ext v
    change (Pi.evalMonoidHom (fun _ : L ⊕ L => G) v) (∏ w, Pi.mulSingle w (f w)) = _
    rw [map_prod]
    exact Fintype.prod_pi_mulSingle v f
  have hall := (arrangementBoundary (G := G) e).range.prod_mem (fun v (_ : v ∈ Finset.univ) => hmem v)
  simpa only [Finset.prod_div_distrib, hnum, hden, div_one] using hall

noncomputable def arrangementComponentVertexEquiv {L : Type*} {m : ℕ}
    (e : Equiv.Perm (L × Fin m)) (c : (arrangementGraph m e).ConnectedComponent) :
    {v : L ⊕ L // (arrangementGraph m e).connectedComponentMk v = c} ≃
      ({l : L // arrangementLeft e l = c} ⊕ {l : L // arrangementRight e l = c}) where
  toFun v := match v with
    | ⟨.inl l, h⟩ => .inl ⟨l, h⟩
    | ⟨.inr l, h⟩ => .inr ⟨l, h⟩
  invFun v := match v with
    | .inl ⟨l, h⟩ => ⟨.inl l, h⟩
    | .inr ⟨l, h⟩ => ⟨.inr l, h⟩
  left_inv v := by rcases v with ⟨v, h⟩; cases v <;> rfl
  right_inv v := by cases v <;> rfl

theorem arrangement_component_signed_product {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (e : Equiv.Perm (L × Fin m)) (a b : L → G)
    (c : (arrangementGraph m e).ConnectedComponent) :
    (∏ v : {v : L ⊕ L // (arrangementGraph m e).connectedComponentMk v = c},
      Sum.elim a (fun l => (b l)⁻¹) v.val) =
      partitionProduct (arrangementLeft e) a c / partitionProduct (arrangementRight e) b c := by
  rw [← (arrangementComponentVertexEquiv e c).symm.prod_comp]
  rw [Fintype.prod_sum_type]
  simp only [arrangementComponentVertexEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
    div_eq_mul_inv, ← Finset.prod_inv_distrib, partitionProduct]

theorem arrangement_leaf_products_surjective {L G : Type*} [Fintype L] [CommGroup G]
    {m : ℕ} (hm : 0 < m) (e : Equiv.Perm (L × Fin m)) (a b : L → G)
    (hab : partitionProduct (arrangementLeft e) a = partitionProduct (arrangementRight e) b) :
    ∃ x : L × Fin m → G, bulkBlockProduct x = a ∧ bulkBlockProduct (x ∘ e.symm) = b := by
  have hf := arrangementBoundary_range_of_balanced hm e (Sum.elim a (fun l => (b l)⁻¹))
    (fun c => by rw [arrangement_component_signed_product, congrFun hab c]; exact div_self' _)
  obtain ⟨x, hx⟩ := hf
  refine ⟨x, ?_, ?_⟩
  · funext l
    exact congrFun hx (.inl l)
  · funext l
    have h := congrFun hx (.inr l)
    exact inv_injective h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/StablePrimeSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def stableBiasPrimes (P : Finset ℕ) (S T : ℕ → Finset ℕ)
    (μ ν : ℕ → ℕ → ℝ) (δ : ℝ) : Finset ℕ :=
  P.filter fun p => (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) ≤ δ ^ 2 / 64

theorem stableBiasPrimes_weight (P : Finset ℕ) (S T : ℕ → Finset ℕ)
    (μ ν : ℕ → ℕ → ℝ) (δ E : ℝ) (hδ : 0 < δ)
    (hP : ∀ p ∈ P, p.Prime) (hS : ∀ p ∈ P, (S p).Nonempty)
    (hT : ∀ p ∈ P, (T p).Nonempty) (hcard : ∀ p ∈ P, (S p).card + (T p).card ≤ p)
    (hbudget : (∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p)) ≤ E) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) - 64 * E / δ ^ 2 ≤
      ∑ p ∈ stableBiasPrimes P S T μ ν δ, Real.log (p : ℝ) / p := by
  let w := fun p : ℕ => Real.log (p : ℝ) / p
  let cost := fun p : ℕ => (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p)
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)
  have hc (p : ℕ) (hp : p ∈ P) : 0 ≤ cost p :=
    mul_nonneg (Nat.cast_nonneg _) (collisionDefect_nonneg (S p) (T p) (μ p) (ν p)
      (hS p hp) (hT p hp) (hcard p hp))
  have hsum : (∑ p ∈ P, w p * cost p) =
      ∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    dsimp [w, cost]
    field_simp
  have hb := weighted_cost_exception_bound P w cost (δ ^ 2 / 64) hw hc
  rw [hsum] at hb
  have hbad : (∑ p ∈ P.filter (fun p => ¬ cost p ≤ δ ^ 2 / 64), w p) ≤ 64 * E / δ ^ 2 := by
    apply (le_div_iff₀ (pow_pos hδ 2)).mpr
    have hb' : δ ^ 2 / 64 * (∑ p ∈ P.filter (fun p => ¬ cost p ≤ δ ^ 2 / 64), w p) ≤ E := by
      simpa only [not_le] using hb.trans hbudget
    nlinarith only [hb']
  exact weighted_good_mass P w (fun p => cost p ≤ δ ^ 2 / 64) _ _ le_rfl hbad

theorem stableBiasPrimes_pointwise (P : Finset ℕ) (S T : ℕ → Finset ℕ)
    (μ ν f g : ℕ → ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hδU : δ ≤ 1)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card = p)
    (hf : ∀ p ∈ P, ∀ r ∈ S p, |f p r| ≤ 1)
    (hg : ∀ p ∈ P, ∀ r ∈ T p, |g p r| ≤ 1) :
    ∀ p ∈ stableBiasPrimes P S T μ ν δ,
      (p : ℝ) / 3 ≤ (S p).card ∧ ((S p).card : ℝ) ≤ 2 * p / 3 ∧
      |residueTestError (S p) (μ p) (f p)| ≤ δ / 8 ∧
      |residueTestError (T p) (ν p) (g p)| ≤ δ / 8 := by
  intro p hp
  obtain ⟨hpP, hsmall⟩ := Finset.mem_filter.mp hp
  have hsmall' : (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) ≤ 1 / 4 := by
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hbalanced := small_defect_balances_supports p (S p) (T p) (μ p) (ν p)
    (hS p hpP) (hT p hpP) (hcard p hpP) hsmall'
  have herrors := small_defect_controls_test_errors p (S p) (T p) (μ p) (ν p) (f p) (g p)
    (hS p hpP) (hT p hpP) (hcard p hpP).le (hf p hpP) (hg p hpP) δ hδ hsmall
  exact ⟨hbalanced.1, hbalanced.2, herrors.1, herrors.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SeparatedMatchingCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def sumSide {A B : Type*} : A ⊕ B → Bool := Sum.elim (fun _ => true) (fun _ => false)

noncomputable def sumSideLeftEquiv (A B : Type*) :
    A ≃ {x : A ⊕ B // sumSide x = true} :=
  Equiv.ofBijective (fun a => ⟨Sum.inl a, rfl⟩) (by
    constructor
    · intro a b h; exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨a | b, h⟩
      · exact ⟨a, rfl⟩
      · cases h)

noncomputable def sumSideRightEquiv (A B : Type*) :
    B ≃ {x : A ⊕ B // sumSide x = false} :=
  Equiv.ofBijective (fun b => ⟨Sum.inr b, rfl⟩) (by
    constructor
    · intro a b h; exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨a | b, h⟩
      · cases h
      · exact ⟨b, rfl⟩)

noncomputable def separatedMatchingLeft {A B : Type*}
    (e : PartitionMatching (@sumSide A B) (@sumSide A B)) : Equiv.Perm A :=
  ((sumSideLeftEquiv A B).trans (e.restrict true)).trans (sumSideLeftEquiv A B).symm

noncomputable def separatedMatchingRight {A B : Type*}
    (e : PartitionMatching (@sumSide A B) (@sumSide A B)) : Equiv.Perm B :=
  ((sumSideRightEquiv A B).trans (e.restrict false)).trans (sumSideRightEquiv A B).symm

theorem separatedMatching_pair_injective {A B : Type*} :
    Function.Injective (fun e : PartitionMatching (@sumSide A B) (@sumSide A B) =>
      (separatedMatchingLeft e, separatedMatchingRight e)) := by
  intro e f h
  apply PartitionMatching.restrict_injective
  funext side
  apply Equiv.ext
  intro x
  cases side with
  | false =>
    obtain ⟨b, rfl⟩ := (sumSideRightEquiv A B).surjective x
    have he := congrArg (fun z => (sumSideRightEquiv A B) (z.2 b)) h
    simpa only [separatedMatchingRight, Equiv.trans_apply, Equiv.apply_symm_apply] using he
  | true =>
    obtain ⟨a, rfl⟩ := (sumSideLeftEquiv A B).surjective x
    have he := congrArg (fun z => (sumSideLeftEquiv A B) (z.1 a)) h
    simpa only [separatedMatchingLeft, Equiv.trans_apply, Equiv.apply_symm_apply] using he


theorem bad_separated_matching_count {r m : ℕ} {N : Type*} [Fintype N] :
    Fintype.card {e : PartitionMatching (@sumSide (Fin r × Fin m) N) (@sumSide (Fin r × Fin m) N) //
      BadBulkArrangement (separatedMatchingLeft e)} ≤
      Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} *
        (Fintype.card N).factorial := by
  let f : {e : PartitionMatching (@sumSide (Fin r × Fin m) N) (@sumSide (Fin r × Fin m) N) //
      BadBulkArrangement (separatedMatchingLeft e)} →
      {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} × Equiv.Perm N :=
    fun e => (⟨separatedMatchingLeft e.val, e.property⟩, separatedMatchingRight e.val)
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    apply separatedMatching_pair_injective
    have hl : separatedMatchingLeft e.val = separatedMatchingLeft e'.val :=
      congrArg (fun z => z.1.val) h
    have hr : separatedMatchingRight e.val = separatedMatchingRight e'.val :=
      congrArg Prod.snd h
    exact Prod.ext hl hr
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_perm] using hc

theorem bad_separated_matching_bound {r m : ℕ} {N : Type*} [Fintype N]
    (hr : 1 ≤ r) (hm : 0 < m) :
    (Fintype.card {e : PartitionMatching (@sumSide (Fin r × Fin m) N) (@sumSide (Fin r × Fin m) N) //
      BadBulkArrangement (separatedMatchingLeft e)} : ℝ) ≤
      (((r + 1) * r ^ (2 * r) : ℕ) : ℝ) * (m.factorial : ℝ) ^ r *
        Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4) * (Fintype.card N).factorial := by
  have hc : (Fintype.card {e : PartitionMatching (@sumSide (Fin r × Fin m) N) (@sumSide (Fin r × Fin m) N) //
      BadBulkArrangement (separatedMatchingLeft e)} : ℝ) ≤
      (Fintype.card {e : Equiv.Perm (Fin r × Fin m) // BadBulkArrangement e} : ℝ) *
        (Fintype.card N).factorial := by exact_mod_cast (bad_separated_matching_count (N := N))
  exact hc.trans (mul_le_mul_of_nonneg_right (badBulkArrangement_count_bound hr hm) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BadMatchingHarmonicBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem factorial_harmonic_entropy (r m : ℕ) (L z : ℝ)
    (hL : 0 < L) (hz : 0 < z) (hm : (m : ℝ) ≤ z * L) :
    (m.factorial : ℝ) ^ r * (L⁻¹) ^ (r * m) ≤
      Real.exp (Real.log z * (r * m : ℕ)) := by
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hratio : (m : ℝ) * L⁻¹ ≤ z := by
    have hh := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hL.le)
    simpa only [mul_assoc, mul_inv_cancel₀ hL.ne', mul_one] using hh
  calc
    _ ≤ ((m : ℝ) ^ m) ^ r * (L⁻¹) ^ (r * m) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hfac r) (by positivity)
    _ = ((m : ℝ) * L⁻¹) ^ (r * m) := by rw [← pow_mul, Nat.mul_comm m r, mul_pow]
    _ ≤ z ^ (r * m) := pow_le_pow_left₀ (by positivity) hratio _
    _ = _ := by
      rw [← Real.exp_log hz, ← Real.exp_nat_mul]
      congr 1
      simp only [Real.log_exp]
      ring


theorem bad_separated_harmonic_bound {r m : ℕ} {N : Type*} [Fintype N]
    (hr : 1 ≤ r) (hm0 : 0 < m) (L z C : ℝ)
    (hL : 0 < L) (hz : 0 < z) (hm : (m : ℝ) ≤ z * L) :
    (Fintype.card {e : PartitionMatching (@sumSide (Fin r × Fin m) N)
      (@sumSide (Fin r × Fin m) N) // BadBulkArrangement (separatedMatchingLeft e)} : ℝ) *
      (L⁻¹) ^ (r * m) * Real.exp (C * (r * m : ℕ)) ≤
      (((r + 1) * r ^ (2 * r) : ℕ) : ℝ) * (Fintype.card N).factorial *
        Real.exp ((Real.log z + Real.log r / 4 + C + 1 / 4) * (r * m : ℕ)) := by
  have hc := bad_separated_matching_bound (N := N) hr hm0
  have hf := factorial_harmonic_entropy r m L z hL hz hm
  calc
    _ ≤ ((((r + 1) * r ^ (2 * r) : ℕ) : ℝ) * (m.factorial : ℝ) ^ r *
        Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4) * (Fintype.card N).factorial) *
        (L⁻¹) ^ (r * m) * Real.exp (C * (r * m : ℕ)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (((r + 1) * r ^ (2 * r) : ℕ) : ℝ) * (Fintype.card N).factorial *
        ((m.factorial : ℝ) ^ r * (L⁻¹) ^ (r * m)) *
        (Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4) * Real.exp (C * (r * m : ℕ))) := by ring
    _ ≤ (((r + 1) * r ^ (2 * r) : ℕ) : ℝ) * (Fintype.card N).factorial *
        Real.exp (Real.log z * (r * m : ℕ)) *
        (Real.exp ((m : ℝ) * r * (Real.log r + 1) / 4) * Real.exp (C * (r * m : ℕ))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
    _ = _ := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 3
      push_cast
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedCharacterPrimeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


def samePrimitiveRealCharacter (e : PrimitiveRealZero) (χ : PrimitiveRealCharacter) : Prop :=
  e.modulus = χ.modulus ∧ ∀ n : ℕ, e.character n = χ.character n

noncomputable def zeroComparisonConstant (P : PublishedProgressionInput) : ℝ :=
  max 5 (1 + P.kappa⁻¹)


theorem retained_character_prime_lower (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      ∀ (χ : PrimitiveRealCharacter) (Q : ℕ) (R s : ℝ),
        2 ≤ Q → χ.modulus ≤ Q → 0 ≤ R →
        2 * (A + H.errorConstant) ≤ Real.log (4 * (Q : ℝ)) →
        1 < s → s ≤ 1 + 1 / Real.log (4 * (Q : ℝ)) →
        (∀ e : PrimitiveRealZero, selectedPageZero P Q = some e →
          samePrimitiveRealCharacter e χ → (e.modulus : ℝ) ≤ R) →
        -2 * zeroComparisonConstant P * Real.log (4 * (Q : ℝ)) -
            K * R ^ ε - H.errorConstant - A ≤ ∑' n, realPrimeTerm χ.character s n := by
  obtain ⟨Ad, hAd, hderiv⟩ := exists_dirichlet_logDerivative_bound
  obtain ⟨Ap, hAp, hprime⟩ := exists_signed_prime_lower_of_zero_sum
  obtain ⟨K, hK, hEbound⟩ := exceptional_zero_sum_bound hSiegel ε hε
  let A := Ad + Ap + 1
  refine ⟨A, K, by dsimp [A]; positivity, hK, ?_⟩
  intro χ Q R s hQ hχQ hR hsize hs hss hretain
  let L := Real.log (4 * (Q : ℝ))
  let s₀ := 1 + 1 / L
  let Z := H.expansion χ
  let Cz := zeroComparisonConstant P
  have hL1 : 1 ≤ L := by
    change 2 * (A + H.errorConstant) ≤ L at hsize
    dsimp [A] at hsize
    linarith [H.errorConstant_nonneg]
  have hL : 0 < L := by linarith
  have hs₀ : 1 < s₀ := by
    have hp : 0 < 1 / L := by positivity
    dsimp [s₀]
    linarith
  have hs₀2 : s₀ ≤ 2 := by
    have hdiv : 1 / L ≤ (1 : ℝ) := (div_le_one hL).mpr hL1
    dsimp [s₀]
    linarith
  have hss₀ : s ≤ s₀ := hss
  have hlog : Real.log (χ.modulus : ℝ) ≤ L := by
    apply Real.log_le_log (by exact_mod_cast χ.positive)
    have hmod : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχQ
    linarith [show (0 : ℝ) ≤ Q from Nat.cast_nonneg Q]
  have hpole : 1 / (s₀ - 1) = L := by
    dsimp [s₀]
    field_simp
    ring
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hd := hderiv χ.modulus χ.complexCharacter s₀ hs₀ hs₀2
  change ‖deriv χ.L (s₀ : ℂ) / χ.L (s₀ : ℂ)‖ ≤ _ at hd
  rw [hpole] at hd
  have hdl : χ.logDerivative s₀ ≤ L + Ad := (Complex.re_le_norm _).trans hd
  have hanchor : (∑' i, realZeroKernel (s₀ - (Z.zeros i).re) (Z.zeros i).im) ≤ 2 * L := by
    apply realCharacterZeroExpansion_anchor Z s₀ L Ad hs₀ hs₀2 hlog hdl
    change 2 * (A + H.errorConstant) ≤ L at hsize
    dsimp [A] at hsize
    linarith
  obtain ⟨E, hcard, hEin, hEout⟩ := H.region χ Q hQ hχQ
  have hexception : (∑ i ∈ E, (s - (Z.zeros i).re)⁻¹) ≤ K * R ^ ε := by
    by_cases hnon : E.Nonempty
    · obtain ⟨i, hi⟩ := hnon
      let e := Z.realZero i (hEin i hi).1
      have hsel : selectedPageZero P Q = some e :=
        selectedPageZero_eq P Q hQ e hχQ (hEin i hi).2
      have hechar : samePrimitiveRealCharacter e χ := ⟨rfl, fun _ => rfl⟩
      have hqR : (χ.modulus : ℝ) ≤ R := hretain e hsel hechar
      have he := hEbound χ H.errorConstant Z E s hcard hs (fun i hi => (hEin i hi).1)
      exact he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hqR hε.le) hK.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon, Finset.sum_empty]
      positivity
  have hCz5 : 5 ≤ Cz := le_max_left _ _
  have hCzc : 1 + P.kappa⁻¹ ≤ Cz := le_max_right _ _
  have hCz : 0 ≤ Cz := by linarith
  have hcompare := (realZeroKernel_sum_bound Z.zeros E s s₀ P.kappa (1 / L) Cz
    (fun i => ⟨(Z.in_strip i).1.le, (Z.in_strip i).2⟩) hs hss₀ hs₀2 P.kappa_pos
    hCz5 hCzc (by dsimp [s₀]; linarith) (by
      intro i hi him
      have hz := hEout i hi him
      change (Z.zeros i).re ≤ 1 - P.kappa / L at hz
      have hh : P.kappa / L ≤ s - (Z.zeros i).re := by linarith
      simpa only [div_eq_mul_inv, one_mul] using hh)
    (Z.summable s₀ hs₀ hs₀2)).2
  have hzbound : (∑' i, realZeroKernel (s - (Z.zeros i).re) (Z.zeros i).im) ≤
      2 * Cz * L + K * R ^ ε := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hanchor hCz) hexception
    nlinarith
  have hp := hprime χ H.errorConstant Z s (2 * Cz * L + K * R ^ ε) hs
    (hss₀.trans hs₀2) hzbound
  change -2 * Cz * L - K * R ^ ε - H.errorConstant - A ≤ _
  dsimp [A]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AmplifiedRepeatRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem repeat_squared_budget (C T K X I I₀ : ℝ) (J k : ℕ)
    (hX : 0 < X) (hI₀ : 0 ≤ I₀)
    (hJ : 0 < J) (hpop : Real.exp T ≤ C * T * J)
    (hXk : X ≤ Real.exp ((k : ℝ) * T)) (hweight : I₀ ≤ C * X)
    (hmoment : Real.sqrt X * Real.exp ((2 / 125 : ℝ) * K) ≤ I)
    (hnum : (16 * C * T * (k : ℝ) ^ 3) ^ k * C ^ 2 ≤
      Real.exp ((4 / 125 : ℝ) * K)) :
    (16 * (k : ℝ) ^ 3 / J) ^ k * I₀ ^ 2 ≤ I ^ 2 := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hA : 0 ≤ 16 * (k : ℝ) ^ 3 / J := by positivity
  have ha : (16 * (k : ℝ) ^ 3 / J) * Real.exp T ≤ 16 * C * T * (k : ℝ) ^ 3 := by
    have hq : Real.exp T / J ≤ C * T := (div_le_iff₀ hJR).mpr hpop
    calc
      _ = (16 * (k : ℝ) ^ 3) * (Real.exp T / J) := by ring
      _ ≤ (16 * (k : ℝ) ^ 3) * (C * T) := by gcongr
      _ = _ := by ring
  have hap := pow_le_pow_left₀ (mul_nonneg hA (Real.exp_nonneg T)) ha k
  rw [mul_pow, ← Real.exp_nat_mul] at hap
  have hsquare := pow_le_pow_left₀ hI₀ hweight 2
  rw [mul_pow] at hsquare
  have hmoment2 := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt X * Real.exp ((2 / 125 : ℝ) * K)) hmoment 2
  rw [mul_pow, Real.sq_sqrt hX.le, ← Real.exp_nat_mul] at hmoment2
  norm_num only at hmoment2
  have he : (2 : ℝ) * ((2 / 125 : ℝ) * K) = (4 / 125 : ℝ) * K := by ring
  rw [he] at hmoment2
  calc
    _ ≤ (16 * (k : ℝ) ^ 3 / J) ^ k * (C ^ 2 * X ^ 2) := by gcongr
    _ = ((16 * (k : ℝ) ^ 3 / J) ^ k * X) * (C ^ 2 * X) := by ring
    _ ≤ ((16 * (k : ℝ) ^ 3 / J) ^ k * Real.exp ((k : ℝ) * T)) * (C ^ 2 * X) := by gcongr
    _ ≤ (16 * C * T * (k : ℝ) ^ 3) ^ k * (C ^ 2 * X) := by gcongr
    _ = ((16 * C * T * (k : ℝ) ^ 3) ^ k * C ^ 2) * X := by ring
    _ ≤ Real.exp ((4 / 125 : ℝ) * K) * X := by gcongr
    _ ≤ I ^ 2 := by simpa only [mul_comm] using hmoment2


theorem eventual_amplified_repeat_removal (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ {ι A : Type} [Fintype A] [DecidableEq A]
      (w : ι → ℝ) (y : ι → A → ℝ) (k : ℕ) (K X : ℝ),
      (∀ i, 0 ≤ w i) → (∀ i a, y i a = 0 ∨ y i a = 1 ∨ y i a = -1) →
      Summable w → 0 < k → Even k → k ≤ Fintype.card A →
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K → 0 < X →
      Real.exp T ≤ C * T * Fintype.card A → X ≤ Real.exp ((k : ℝ) * T) →
      (∑' i, w i) ≤ C * X →
      Real.sqrt X * Real.exp ((2 / 125 : ℝ) * K) ≤
        (∑' i, w i * ternaryMean (y i) ^ k) →
      (∑' i, w i * ternaryMean (y i) ^ k) / 2 ≤
        (∑' i, w i * ternaryDistinctMean (y i) k) := by
  filter_upwards [eventual_repeat_power_budget C (4 / 125) hC (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with T hnum _hT
  intro ι A _ _ w y k K X hw hy hws hk heven hkA hkU hK hX hpop hXk hweight hmoment
  let I := ∑' i, w i * ternaryMean (y i) ^ k
  let I₀ := ∑' i, w i
  have hI₀ : 0 ≤ I₀ := tsum_nonneg hw
  have hI : 0 ≤ I := le_trans (by positivity) hmoment
  have hJ : 0 < Fintype.card A := lt_of_lt_of_le hk hkA
  have hsq := repeat_squared_budget C T K X I I₀ (Fintype.card A) k
    hX hI₀ hJ hpop hXk hweight hmoment (hnum k K hkU hK)
  have hsmall := repeat_shift_of_squared_budget I I₀ hI hI₀ (Fintype.card A) k hJ hk hsq
  have hshift := moment_small_shift (I ^ (1 / (k : ℝ)))
    ((Real.sqrt ((k : ℝ) * Fintype.card A) / Fintype.card A) * I₀ ^ (1 / (k : ℝ)))
    (Real.rpow_nonneg hI _) (by positivity) k hk hsmall
  have hroot : (I ^ (1 / (k : ℝ))) ^ k = I := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow hI hk.ne'
  rw [hroot] at hshift
  have herr := (weighted_ternary_distinct_moment w y hw hy k hk heven hkA hws).2
  change |(∑' i, w i * ternaryDistinctMean (y i) k) - I| ≤ _ at herr
  have hl := (abs_le.mp herr).1
  change I / 2 ≤ _
  linarith only [hl, hshift]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DistinctMomentAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem weighted_distinct_average_le {ι A : Type*} [Fintype A] [DecidableEq A]
    (w : ι → ℝ) (y : ι → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i a, |y i a| ≤ 1) (hws : Summable w)
    (k : ℕ) (F : (Fin k ↪ A) → ℝ) (C : ℝ)
    (hF : ∀ e, 0 ≤ F e) (hC : 0 ≤ C) (hkA : k ≤ Fintype.card A)
    (hb : ∀ e, |∑' i, w i * ∏ j, y i (e j)| ≤ C * F e) :
    (∑' i, w i * ternaryDistinctMean (y i) k) ≤
      C * ((Fintype.card (Fin k ↪ A) : ℝ)⁻¹ * ∑ e, F e) := by
  have hs (e : Fin k ↪ A) : Summable (fun i => w i * ∏ j, y i (e j)) := by
    apply Summable.of_norm_bounded hws
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i), Finset.abs_prod]
    have hp : (∏ j : Fin k, |y i (e j)|) ≤ 1 := by
      exact (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hy i (e j))).trans_eq
        (Finset.prod_const_one)
    exact mul_le_of_le_one_right (hw i) hp
  have he : (∑' i, w i * ternaryDistinctMean (y i) k) =
      (∑ e : Fin k ↪ A, ∑' i, w i * ∏ j, y i (e j)) / (Fintype.card A : ℝ) ^ k := by
    simp only [ternaryDistinctMean, ← mul_div_assoc, Finset.mul_sum]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun e _ => hs e)]
  have hsum : (∑ e : Fin k ↪ A, ∑' i, w i * ∏ j, y i (e j)) ≤ C * ∑ e, F e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => (le_abs_self _).trans (hb e))
  have hn : (Fintype.card (Fin k ↪ A) : ℝ) ≤ (Fintype.card A : ℝ) ^ k := by
    exact_mod_cast (show Fintype.card (Fin k ↪ A) ≤ Fintype.card A ^ k by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_le_pow _ _)
  have hnpos : (0 : ℝ) < Fintype.card (Fin k ↪ A) := by
    exact_mod_cast (show 0 < Fintype.card (Fin k ↪ A) by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hkA)
  rw [he]
  calc
    _ ≤ (C * ∑ e, F e) / (Fintype.card A : ℝ) ^ k :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ (C * ∑ e, F e) / Fintype.card (Fin k ↪ A) :=
      div_le_div_of_nonneg_left (mul_nonneg hC (Finset.sum_nonneg (fun e _ => hF e))) hnpos hn
    _ = _ := by ring


theorem amplified_distinct_first_mean {ι A : Type*} [Fintype A] [DecidableEq A]
    (w : ι → ℝ) (y : ι → A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ i a, |y i a| ≤ 1) (hws : Summable w)
    (k : ℕ) (F : (Fin k ↪ A) → ℝ) (X K : ℝ) (hX : 0 < X) (hK : 3000 ≤ K)
    (hF : ∀ e, 0 ≤ F e) (hkA : k ≤ Fintype.card A)
    (hb : ∀ e, |∑' i, w i * ∏ j, y i (e j)| ≤ 2 * Real.sqrt X * F e)
    (hlower : Real.sqrt X * Real.exp ((2 / 125 : ℝ) * K) / 2 ≤
      ∑' i, w i * ternaryDistinctMean (y i) k) :
    Real.exp ((3 / 200 : ℝ) * K) ≤
      (Fintype.card (Fin k ↪ A) : ℝ)⁻¹ * ∑ e, F e := by
  have hh := hlower.trans (weighted_distinct_average_le w y hw hy hws k F
    (2 * Real.sqrt X) hF (by positivity) hkA hb)
  have hroot := Real.sqrt_pos.mpr hX
  have hfour : Real.exp ((2 / 125 : ℝ) * K) / 4 ≤
      (Fintype.card (Fin k ↪ A) : ℝ)⁻¹ * ∑ e, F e := by nlinarith
  apply le_trans _ hfour
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have hexp : (4 : ℝ) ≤ Real.exp (K / 1000) := by
    have h := Real.add_one_le_exp (K / 1000)
    linarith
  calc
    _ ≤ Real.exp ((3 / 200 : ℝ) * K) * Real.exp (K / 1000) := by gcongr
    _ = Real.exp ((2 / 125 : ℝ) * K) := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalFactorialBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem final_reassignment_card_exp_lower (n m : ℕ) :
    Real.exp ((2 ^ (n + 1) : ℝ) * m * ((n : ℝ) * Real.log 2 - 1)) ≤
      (Fintype.card (FinalParityReassignments n m) : ℝ) := by
  have hq : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have h := pow_le_pow_left₀ (Real.exp_nonneg _) (factorial_exp_lower hq) (2 * m)
  rw [← Real.exp_nat_mul] at h
  rw [card_finalParityReassignments]
  push_cast
  rw [← pow_mul]
  convert h using 1
  congr 1
  push_cast
  rw [Real.log_pow, pow_succ]
  ring


theorem final_diagonal_entropy_bound (n m : ℕ) (a C : ℝ)
    (ha : a ≤ (n : ℝ) * Real.log 2 - 1 - C) :
    Real.exp (C * (2 ^ (n + 1) : ℝ) * m) /
        (Fintype.card (FinalParityReassignments n m) : ℝ) ≤
      Real.exp (-a * (2 ^ (n + 1) : ℝ) * m) := by
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := FinalParityReassignments n m))).mpr
  calc
    _ ≤ Real.exp (-a * (2 ^ (n + 1) : ℝ) * m) *
        Real.exp ((2 ^ (n + 1) : ℝ) * m * ((n : ℝ) * Real.log 2 - 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht : 0 ≤ (2 ^ (n + 1) : ℝ) * m := by positivity
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (final_reassignment_card_exp_lower n m) (Real.exp_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantResidueSumBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem giant_residue_sum_error_rate (K : ℝ) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 0 < q →
      Real.log (q : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) →
      (q : ℝ) ^ 2 * K * Real.exp (-Real.exp ((125 / 10000 : ℝ) * L)) ≤
        Real.exp (-Real.exp ((1225 / 100000 : ℝ) * L)) := by
  let C := |Real.log K| + 2
  filter_upwards [arithmetic_error_absorption (12 / 1000) (125 / 10000) (1225 / 100000)
    C 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hL hL1
  intro q hq hlog
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hfactor : (q : ℝ) ^ 2 * K ≤
      Real.exp (C * L ^ 0 + C * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    rw [← Real.exp_log (mul_pos (pow_pos hq0 2) hK), Real.exp_le_exp,
      Real.log_mul (pow_ne_zero 2 hq0.ne') hK.ne', Real.log_pow]
    have hC : 2 ≤ C := by dsimp [C]; linarith [abs_nonneg (Real.log K)]
    have hClog : Real.log K ≤ C := by dsimp [C]; linarith [le_abs_self (Real.log K)]
    have hLC : 2 ≤ C * L := le_trans hC (le_mul_of_one_le_right (by positivity : 0 ≤ C) hL1)
    have he := mul_le_mul_of_nonneg_right hLC (Real.exp_pos ((12 / 1000 : ℝ) * L)).le
    simp only [pow_zero, mul_one]
    linarith
  exact (mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le).trans
    (by simpa only [one_mul, neg_mul] using hL)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SmoothMeanDecayRates.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_conductor_exponential_decay (a b C D : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      C * Real.exp (b * q - Real.exp L / 2) ≤ Real.exp (-D * L) := by
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_left (4 * b * a)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hlin := ((isLittleO_pow_exp_pos_mul_atTop 1 (show (0 : ℝ) < 1 by norm_num)).const_mul_left (4 * |D + 1|)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hsmall, hlin, Real.tendsto_exp_atTop.eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with L hs hl hcoef hL
  intro q _ hq
  have hs' : 4 * b * a * L ≤ Real.exp ((1 / 10 : ℝ) * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 4 * b * a * L), abs_of_pos (Real.exp_pos _), one_mul] using hs
  have hl' : 4 * |D + 1| * L ≤ Real.exp L := by
    simpa only [pow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 4 * |D + 1| * L), abs_of_pos (Real.exp_pos _)] using hl
  have hg : b * q ≤ Real.exp L / 4 := by
    have hm := mul_le_mul_of_nonneg_right hs' (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    have he : Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((9 / 10 : ℝ) * L) =
        Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    have hmq := mul_le_mul_of_nonneg_left hq hb
    nlinarith
  calc
    _ ≤ Real.exp L * Real.exp (b * q - Real.exp L / 2) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
    _ = Real.exp (L + b * q - Real.exp L / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (le_abs_self (D + 1)) (by linarith : 0 ≤ L)
      linarith)

theorem eventual_conductor_negative_decay (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, L ^ 2 ≤ q →
      C * Real.exp (-q) ≤ Real.exp (-D * L) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop C,
    eventually_ge_atTop (max 1 (D + 1))] with L hC' hL
  intro q hq
  have hL0 : 0 ≤ L := le_trans (by norm_num) ((le_max_left _ _).trans hL)
  have hDL : (D + 1) * L ≤ L ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hL) hL0
    nlinarith
  calc
    _ ≤ Real.exp L * Real.exp (-q) := mul_le_mul_of_nonneg_right hC' (Real.exp_nonneg _)
    _ = Real.exp (L - q) := by rw [← Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimePowerDecayRate.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_prime_power_error (a A D : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 1 ≤ Q →
      Real.log Q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      (Real.exp (A * L) * (1 + (Q : ℝ) ^ 2)) *
        (2 * Real.sqrt (Real.exp (Real.exp L)) * Real.log (Real.exp (Real.exp L))) ≤
      Real.exp (Real.exp L) * Real.exp (-D * L) := by
  filter_upwards [eventual_conductor_exponential_decay a 2 4 (D + A + 1) ha (by norm_num)]
    with L hL Q hQ hlog
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hq2 : 1 + (Q : ℝ) ^ 2 ≤ 2 * (Q : ℝ) ^ 2 := by nlinarith
  have hd := hL (Real.log Q) (Real.log_nonneg hQ1) hlog
  have hpow : (Q : ℝ) ^ 2 = Real.exp (2 * Real.log Q) := by
    rw [show (2 : ℝ) * Real.log Q = Real.log Q + Real.log Q by ring,
      Real.exp_add, Real.exp_log hQ0, pow_two]
  calc
    _ ≤ (Real.exp (A * L) * (2 * (Q : ℝ) ^ 2)) *
        (2 * Real.sqrt (Real.exp (Real.exp L)) * Real.log (Real.exp (Real.exp L))) := by
      gcongr
      rw [Real.log_exp]
      positivity
    _ = (Real.exp (Real.exp L) * Real.exp ((A + 1) * L)) *
        (4 * Real.exp (2 * Real.log Q - Real.exp L / 2)) := by
      rw [hpow, Real.sqrt_eq_rpow, ← Real.exp_mul, Real.log_exp]
      have he : Real.exp (A * L) * Real.exp (2 * Real.log Q) *
          Real.exp (Real.exp L * (1 / 2)) * Real.exp L =
          Real.exp (Real.exp L) * Real.exp ((A + 1) * L) *
            Real.exp (2 * Real.log Q - Real.exp L / 2) := by
        simp only [← Real.exp_add]
        congr 1
        ring
      calc
        _ = 4 * (Real.exp (A * L) * Real.exp (2 * Real.log Q) *
            Real.exp (Real.exp L * (1 / 2)) * Real.exp L) := by ring
        _ = _ := by rw [he]; ring
    _ ≤ (Real.exp (Real.exp L) * Real.exp ((A + 1) * L)) *
        Real.exp (-(D + A + 1) * L) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem eventual_sparse_prime_below_half :
    ∀ᶠ L : ℝ in atTop, ∀ p : ℕ, 1 ≤ p →
      Real.log p ≤ Real.exp ((9 / 10 : ℝ) * L) →
      (p : ℝ) ≤ Real.exp (Real.exp L) / 2 := by
  filter_upwards [eventual_conductor_exponential_decay 1 1 2 0 (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hdec hL p hp hlog
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hd := hdec (Real.log p) (Real.log_nonneg hp1)
    (hlog.trans (by nlinarith [Real.exp_pos ((9 / 10 : ℝ) * L)]))
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hd
  have hh := mul_le_mul_of_nonneg_right hd (Real.exp_nonneg (Real.exp L / 2))
  have hid : (2 * Real.exp (Real.log p - Real.exp L / 2)) * Real.exp (Real.exp L / 2) =
      2 * p := by
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel, Real.exp_log hp0]
  rw [hid, one_mul] at hh
  have he : Real.exp (Real.exp L / 2) ≤ Real.exp (Real.exp L) :=
    Real.exp_le_exp.mpr (by linarith [Real.exp_pos L])
  linarith

theorem eventual_sparse_prime_error_margin (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, 2 * Real.exp (-10 * L) ≤ c / 4 * Real.exp (-L) := by
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show 0 < c / 8 by positivity), eventually_ge_atTop (0 : ℝ)] with L hh hL
  have h9 : Real.exp (-9 * L) ≤ c / 8 :=
    (Real.exp_le_exp.mpr (by linarith)).trans hh
  calc
    _ = (2 * Real.exp (-9 * L)) * Real.exp (-L) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (c / 4) * Real.exp (-L) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InjectiveCoefficientTransport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def injectiveCoefficient {α β : Type*} (f : α → β) (w : α → ℂ)
    (b : β) : ℂ := if h : ∃ a, f a = b then w h.choose else 0

theorem injectiveCoefficient_apply {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (w : α → ℂ) (a : α) : injectiveCoefficient f w (f a) = w a := by
  unfold injectiveCoefficient
  rw [dite_eq_left ⟨a, rfl⟩]
  congr 1
  exact hf (Exists.choose_spec (show ∃ a', f a' = f a from ⟨a, rfl⟩))

theorem injectiveCoefficient_norm_le {α β : Type*} (f : α → β) (w : α → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hw : ∀ a, ‖w a‖ ≤ B) (b : β) :
    ‖injectiveCoefficient f w b‖ ≤ B := by
  unfold injectiveCoefficient
  split_ifs with h
  · exact hw h.choose
  · simpa only [norm_zero] using hB

theorem injectiveCoefficient_ne_zero {α β : Type*} (f : α → β) (w : α → ℂ)
    (b : β) (hb : injectiveCoefficient f w b ≠ 0) :
    ∃ a, f a = b ∧ w a ≠ 0 := by
  unfold injectiveCoefficient at hb
  split_ifs at hb with h
  · exact ⟨h.choose, h.choose_spec, hb⟩
  · exact (hb rfl).elim

theorem injectiveCoefficient_sum {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) (w : α → ℂ) (g : β → ℂ) :
    (∑ b ∈ ((Finset.univ : Finset α).filter (fun a => w a ≠ 0)).image f,
      injectiveCoefficient f w b * g b) = ∑ a, w a * g (f a) := by
  rw [Finset.sum_image (fun a _ b _ h => hf h)]
  simp_rw [injectiveCoefficient_apply f hf w]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : w a = 0 <;> simp [h]

theorem sum_option_support {β : Type*} (S : Finset (Option β)) (h : Option β → ℂ)
    (hzero : none ∉ S → h none = 0) :
    (∑ e ∈ S, h e) = h none + ∑ b ∈ S.eraseNone, h (some b) := by
  have hs : (∑ b ∈ S.eraseNone, h (some b)) = ∑ e ∈ S.erase none, h e := by
    rw [← Finset.image_some_eraseNone S, Finset.sum_image
      (fun a _ b _ hab => Option.some.inj hab)]
  rw [hs]
  by_cases hn : none ∈ S
  · exact (Finset.add_sum_erase S h hn).symm
  · rw [Finset.erase_eq_of_notMem hn, hzero hn, zero_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteLogBlockMass.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem logarithmic_block_reciprocal_bound (F : Finset ℕ) (j : ℕ) (w c : ℝ)
    (hw : 0 < w) (hlog : ∀ p ∈ F, w * (j + 1) ≤ Real.log (p : ℝ))
    (hweight : (∑ p ∈ F, Real.log (p : ℝ) / p) ≤ c * w) :
    (∑ p ∈ F, (p : ℝ)⁻¹) ≤ c / (j + 1) := by
  have hh : w * ((j + 1 : ℝ) * ∑ p ∈ F, (p : ℝ)⁻¹) ≤ c * w := by
    calc
      _ = ∑ p ∈ F, (w * (j + 1)) * (p : ℝ)⁻¹ := by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ p ∈ F, Real.log (p : ℝ) / p := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_right (hlog p hp) (by positivity : 0 ≤ (p : ℝ)⁻¹)
      _ ≤ _ := hweight
  have hh' : (j + 1 : ℝ) * ∑ p ∈ F, (p : ℝ)⁻¹ ≤ c :=
    (mul_le_mul_iff_right₀ hw).mp (by nlinarith only [hh])
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < j + 1)).mpr
  nlinarith only [hh']

theorem exists_logarithmic_heavy_fiber (F : Finset ℕ) (key : ℕ → ℕ) (N : ℕ)
    (w c : ℝ) (hw : 0 < w) (hc : 0 ≤ c)
    (hkey : ∀ p ∈ F, key p < N)
    (hlog : ∀ p ∈ F, w * (key p + 1) ≤ Real.log (p : ℝ))
    (hmass : c * (1 + Real.log N) < ∑ p ∈ F, (p : ℝ)⁻¹) :
    ∃ j ∈ Finset.range N, c * w <
      ∑ p ∈ F.filter (fun p => key p = j), Real.log (p : ℝ) / p := by
  by_contra hn
  push Not at hn
  have hbound (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ p ∈ F.filter (fun p => key p = j), (p : ℝ)⁻¹) ≤ c / (j + 1) := by
    apply logarithmic_block_reciprocal_bound _ j w c hw
    · intro p hp
      obtain ⟨hpF, hpj⟩ := Finset.mem_filter.mp hp
      simpa only [hpj] using hlog p hpF
    · exact hn j hj
  have hfib : (∑ j ∈ Finset.range N, ∑ p ∈ F.filter (fun p => key p = j), (p : ℝ)⁻¹) =
      ∑ p ∈ F, (p : ℝ)⁻¹ :=
    Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_range.mpr (hkey p hp)) _
  have hh : (∑ p ∈ F, (p : ℝ)⁻¹) ≤ c * (1 + Real.log N) := by
    calc
      _ = ∑ j ∈ Finset.range N, ∑ p ∈ F.filter (fun p => key p = j), (p : ℝ)⁻¹ := hfib.symm
      _ ≤ ∑ j ∈ Finset.range N, c / (j + 1) := Finset.sum_le_sum hbound
      _ = c * (harmonic N : ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Nat.cast_add,
          Nat.cast_one, div_eq_mul_inv, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hc
  linarith

theorem exists_logarithmic_heavy_interval (F : Finset ℕ) (a b w c : ℝ)
    (hw : 0 < w) (hw1 : 1 ≤ w) (ha : w ≤ a) (hc : 0 ≤ c)
    (hF : ∀ p ∈ F, a ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ b)
    (hmass : c * (1 + Real.log (⌊b⌋₊ + 1 : ℕ)) < ∑ p ∈ F, (p : ℝ)⁻¹) :
    ∃ lo : ℝ, a ≤ lo ∧ lo ≤ b ∧
      c * w < ∑ p ∈ F.filter (fun p : ℕ => lo ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ lo + w),
        Real.log (p : ℝ) / p := by
  let key := fun p : ℕ => ⌊(Real.log (p : ℝ) - a) / w⌋₊
  have hcell (p : ℕ) (hp : p ∈ F) :
      a + key p * w ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) < a + key p * w + w := by
    have hnon : 0 ≤ (Real.log (p : ℝ) - a) / w := div_nonneg (by linarith [(hF p hp).1]) hw.le
    have hlow := (le_div_iff₀ hw).mp (Nat.floor_le hnon)
    have hhigh := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((Real.log (p : ℝ) - a) / w))
    dsimp [key]
    constructor <;> nlinarith
  have hkey (p : ℕ) (hp : p ∈ F) : key p < ⌊b⌋₊ + 1 := by
    have hk0 : (0 : ℝ) ≤ key p := Nat.cast_nonneg _
    have hlog0 : 0 ≤ Real.log (p : ℝ) := by linarith [(hF p hp).1]
    have hk : (key p : ℝ) ≤ Real.log (p : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hw1 hk0
      linarith [(hcell p hp).1]
    exact Nat.lt_succ_of_le (Nat.le_floor (hk.trans (hF p hp).2))
  obtain ⟨j, _, hj⟩ := exists_logarithmic_heavy_fiber F key (⌊b⌋₊ + 1) w c hw hc hkey
    (fun p hp => by nlinarith [(hcell p hp).1]) hmass
  have hne : (F.filter (fun p => key p = j)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn, Finset.sum_empty] at hj
    exact (not_lt_of_ge (mul_nonneg hc hw.le)) hj
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpF, hpj⟩ := Finset.mem_filter.mp hp
  refine ⟨a + j * w, le_add_of_nonneg_right (by positivity), ?_, hj.trans_le ?_⟩
  · have hh := (hcell p hpF).1
    rw [hpj] at hh
    exact hh.trans (hF p hpF).2
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hqF, hqj⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hqF, ?_⟩
      have hh := hcell q hqF
      rw [hqj] at hh
      exact ⟨hh.1, hh.2.le⟩
    · intro q hq _
      exact div_nonneg (by linarith [(hF q (Finset.mem_filter.mp hq).1).1]) (Nat.cast_nonneg _)

end Ostmann

end OAI

end
