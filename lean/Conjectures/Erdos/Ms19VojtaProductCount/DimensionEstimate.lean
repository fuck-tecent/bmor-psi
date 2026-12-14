import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound.Geometry_JetCounting_TypicalMonomials
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound.Geometry_JetCounting_Deviation
import Conjectures.Erdos.Ms19VojtaProductCount.BoxComparison
import Mathlib.Tactic.FieldSimp

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Coefficient Spaces

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

section Path

variable {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable {A B : Submodule k V} [Module.Finite k B]

lemma path_one (hAB : A ≤ B)
    (l : List (Module.End R V))
    (hl : ∀ t ∈ l, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + l.length * (finrank k B - finrank k A) ∧
      ∀ x ∈ C, ∃ y ∈ A, l.prod y = x := by
  induction l with
  | nil => exact ⟨A, le_rfl, Nat.le_add_right _ _, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons t l ih =>
    obtain ⟨C, hCA, hr, hx⟩ := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hinj, hm⟩ := hl t (List.mem_cons_self ..)
    let f := t.restrictScalars k
    let D := C.map f
    have hDB : D ≤ B := by
      rintro _ ⟨x, hxC, rfl⟩
      exact hm (hCA hxC)
    refine ⟨A ⊓ D, inf_le_left, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hAB
      have := Submodule.finiteDimensional_of_le hDB
      have h1 := A.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hAB hDB)
      have h3 : finrank k C = finrank k D := (C.equivMapOfInjective f hinj).finrank_eq
      rw [List.length_cons, Nat.succ_mul]
      omega
    · rintro _ ⟨-, x, hxC, rfl⟩
      obtain ⟨y, hyA, rfl⟩ := hx x hxC
      exact ⟨y, hyA, by rw [List.prod_cons]; rfl⟩

variable {ι : Type} {L : ℕ}

lemma path_many (hAB : A ≤ B)
    (l : ι → List (Module.End R V))
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B)
    (s : Finset ι) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + s.card * (L * (finrank k B - finrank k A)) ∧
      ∀ i ∈ s, ∀ x ∈ C, ∃ y ∈ A, (l i).prod y = x := by
  classical
  have := Submodule.finiteDimensional_of_le hAB
  induction s using Finset.induction_on with
  | empty => exact ⟨A, le_rfl, Nat.le_add_right _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hr, hx⟩ := ih
    obtain ⟨D, hD, hr', hx'⟩ := path_one hAB (l i) (hl i)
    refine ⟨C ⊓ D, inf_le_left.trans hC, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hC
      have := Submodule.finiteDimensional_of_le hD
      have h1 := C.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hC hD)
      have h3 := Nat.mul_le_mul_right (finrank k B - finrank k A) (hlen i)
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega
    · intro j hj x hxCD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx' x hxCD.2
      · exact hx j hj x hxCD.1

lemma glue [Fintype ι] (hAB : A ≤ B)
    {K : ℕ} {A' : Submodule k V} (hA' : A' ≤ A)
    (hsize : finrank k A ≤ K * finrank k A')
    (hgap : (K * L ^ 2) * finrank k B < (K * L ^ 2 + 1) * finrank k A)
    (l : ι → List (Module.End R V)) (hi : Fintype.card ι ≤ L)
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A' ∧ ∀ i, ∃ y ∈ A, (l i).prod y = x := by
  obtain ⟨C, hC, hr, hx⟩ := path_many hAB l hlen hl Finset.univ
  have := Submodule.finiteDimensional_of_le hAB
  have := Submodule.finiteDimensional_of_le hA'
  have := Submodule.finiteDimensional_of_le hC
  have hc : 0 < finrank k ↥(A' ⊓ C) := by
    rw [Finset.card_univ, ← mul_assoc] at hr
    have hL : Fintype.card ι * L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hi
    have h1 : finrank k A ≤ finrank k C + L ^ 2 * (finrank k B - finrank k A) :=
      hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
    have h2 : L ^ 2 * (finrank k B - finrank k A) < finrank k A' := by
      have h3 := Nat.mul_le_mul_left (K * L ^ 2) (Submodule.finrank_mono hAB)
      by_contra! hh
      have h4 := hsize.trans (Nat.mul_le_mul_left K hh)
      rw [← mul_assoc, Nat.mul_sub] at h4
      rw [Nat.succ_mul] at hgap
      omega
    have h3 := Submodule.finrank_mono (sup_le hA' hC)
    have h4 := A'.finrank_sup_add_finrank_inf_eq C
    omega
  have := Module.finrank_pos_iff.mp hc
  obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(A' ⊓ C))
  exact ⟨x, fun h => hx0 (Subtype.ext h), x.prop.1, fun i => hx i (Finset.mem_univ _) x x.prop.2⟩

end Path

section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)

def space : Submodule k (MvPolynomial σ R) := {
  carrier := {f | f.support ⊆ s ∧ ∀ e, f.coeff e ∈ b e}
  zero_mem' := by simp
  , add_mem' {x y} hx hy := by
    classical
    constructor
    · exact support_add.trans (Finset.union_subset hx.1 hy.1)
    · intro e
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (b e).add_mem (hx.2 e) (hy.2 e)
  smul_mem' z x hx := by
    constructor
    · exact support_smul.trans hx.1
    · intro e
      rw [coeff_smul]
      exact (b e).smul_mem z (hx.2 e) }

def coeffsL : (space s b) →ₗ[k] (∀ e : s, b e) where
  toFun f e := ⟨f.val.coeff e.val, f.prop.2 _⟩
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext (coeff_smul _ _ _)

def coeffsEquiv : (space s b) ≃ₗ[k] (∀ e : s, b e) :=
  LinearEquiv.ofBijective (coeffsL s b) (by
    classical
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro f h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro e
      change _ = 0
      by_contra he
      exact he (congrArg Subtype.val (congrFun h ⟨e, f.prop.1 (mem_support_iff.mpr he)⟩))
    · intro z
      let Z (e) := if h : e ∈ s then (z ⟨e, h⟩).val else 0
      let f := ∑ e ∈ s, monomial e (Z e)
      have hf (e) : f.coeff e = Z e := by
        rw [coeff_sum, Finset.sum_eq_single e]
        · rw [coeff_monomial, ite_eq_left rfl]
        · intro y _ hy
          rw [coeff_monomial, ite_eq_right hy]
        · intro h
          rw [coeff_monomial, ite_eq_left rfl]
          exact dite_eq_right h
      refine ⟨⟨f, ?_⟩, ?_⟩
      · constructor
        · intro e he
          by_contra h
          exact mem_support_iff.mp he ((hf e).trans (dite_eq_right h))
        · intro e
          rw [hf]
          unfold Z
          split
          · exact (z ⟨e, ‹_›⟩).prop
          · exact (b e).zero_mem
      · exact funext fun e => Subtype.ext ((hf e.val).trans (dite_eq_left e.prop)))

instance [∀ e, Module.Finite k (b e)] : Module.Finite k (space s b) :=
  Module.Finite.equiv (coeffsEquiv s b).symm

lemma finrank_space [∀ e, Module.Finite k (b e)] :
    finrank k (space s b) = ∑ e ∈ s, finrank k (b e) := by
  rw [(coeffsEquiv s b).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_attach s (fun e => finrank k (b e))

end Spaces

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end

-- Uniform Concentration

section

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f

def LongJets' : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale' I m p (T * (p : ℝ)^m) L H δ

lemma LongJets'.weaken (h : LongJets') : LongJets := by
  intro I _ L H hH δ hδ
  obtain ⟨m₀, h⟩ := h I L H hH δ hδ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨T₀, ?_⟩
  intro T p hT hp k _ R _ _ _ S hS A _ hA
  exact h T p hT hp k S hS S (by exact subset_rfl) (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end
end

-- Dimension Estimate

section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)

lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊

variable {n : ℕ}

lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE

lemma space_typical (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E)
    (hc : S.card * (n : ℝ) ≤ δ * D) (hw : τ * D ≤ δ * D)
    {x : MvPolynomial (I × Fin m) R}
    (hx : x ∈ space (good g p D E τ) (fun _ => box k S n)) :
    Typical k S p D δ x where
  wt e he i := by
    obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
    apply le_trans _ (heτ.trans hw)
    apply le_trans _ (dev_le_err ((hg e).mp heg))
    exact Finset.single_le_sum (f := fun i => |rowWt p i e - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  coeff_mem e := cost_mono hc (box_le_cost (hx.2 e))

variable {α b : ℝ} {L : ℕ}

lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)

def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2

lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩

open Filter Topology in
lemma of_concentration (hc : Concentration) : LongJets' := by
  intro I _ L H hH δ hδ
  let α := δ / (L + 1)
  have hα : 0 < α := by unfold α; positivity
  have hαδ : L * α ≤ δ := by
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (L : ℝ)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  let b := L * H / α
  have hb : 0 ≤ b := by unfold b; positivity
  have hc0 : Continuous (fun τ => (reserve L : ℝ) * exp (b * τ)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (reserve L : ℝ) * exp (b * τ) < (reserve L : ℝ) + 1 := by
    exact ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show _ < (reserve L : ℝ) + 1 from by simp))
  obtain ⟨τ, hltτ, hτ, hτδ⟩ := (hlt.and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨m₀, h⟩ := hc I b τ _ _ hb hτ (by positivity) hltτ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨max T₀ 1, fun T p hT hp => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT
  exact atScale (by positivity) hτ hH hα hτδ hαδ rfl (h T p hT₁ hp)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

end
end
