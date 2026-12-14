import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Fields_Kaehler
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Conjectures.Erdos.Ms19VojtaProductCount.AuxiliaryCoordinates
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Mathlib.Analysis.Real.Cardinality
import Conjectures.Erdos.Ms19VojtaProductCount.TransferOfAuxiliaries
import Conjectures.Erdos.Ms19VojtaProductCount.TupleEncoding
import Conjectures.Erdos.Ms19VojtaProductCount.HeightSubfields

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Log Derivatives

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {k F I : Type} [Field k] [Field F] [Algebra k F]

def ld (D : Derivation k F F) (x : F) : F := D x / x

section
variable [Fintype I] [DecidableEq I]

def jac (D : I → Derivation k F F) (y : I → F) : F :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

variable [CharZero F] [CharZero k] {D : I → Derivation k F F} {y : I → F}

lemma ld_mul (d : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ld d (a * b) = ld d a + ld d b :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ld_mul (d.restrictScalars ℚ) ha hb

lemma ne_of_jac (h : jac D y ≠ 0) (i : I) : y i ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.ne_zero_of_jac (D := fun i => (D i).restrictScalars ℚ) h i

lemma det_diff_ne (h : jac D y ≠ 0) :
    (Matrix.of fun i j => D i (y j)).det ≠ 0 :=
  OAI.NumberTheory.Vojta.Geometry.Boundary.det_diffMatrix_ne (D := fun i => (D i).restrictScalars ℚ) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent k y := by
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  let A := Matrix.of fun i j => D i (y j)
  have he : L ∘ ((KaehlerDifferential.D k F) ∘ y) = A.col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diff_ne h)

lemma jac_expand {J : Type} [Fintype J] [DecidableEq J]
    (D : I → Derivation k F F) {E : J → Derivation k F F}
    {z : J → F} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j l, ld (E j) (z l) = if j = l then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let D' := fun i => (D i).restrictScalars ℚ
  let E' := fun j => (E j).restrictScalars ℚ
  have hDE : Sum.elim D' E' = (fun i => (Sum.elim D E i).restrictScalars ℚ) := by
    funext i; cases i <;> rfl
  have he := OAI.NumberTheory.Vojta.Geometry.Boundary.jac_expand D' (E := E') hy hz hzero hid key n
  rw [hDE] at he
  exact he

end

open IntermediateField

section Transport
variable {E : Type} [Field E] [Algebra k E]

omit [Algebra k F]

lemma det_ne [Fintype I] [DecidableEq I] [CharZero k]
    (b : Module.Basis I E Ω[E⁄k]) {x : I → E} (hx : AlgebraicIndependent k x) :
    b.det (fun i => dlog k (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have h : LinearIndependent E (fun i => dlog k (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

variable (φ : E →+* F) (K : Subfield F)
  (hk : ∀ a : k, φ (algebraMap k E a) ∈ K)
  {x : I → E} (hg : adjoin k (Set.range x) = ⊤)
include hk hg

lemma generated (z : E) : φ z ∈ adjoin K (Set.range fun i => φ (x i)) := by
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact subset_adjoin _ _ ⟨_, rfl⟩
  | algebraMap a =>
    exact (adjoin K (Set.range fun i => φ (x i))).algebraMap_mem ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | inv _ _ h => rw [map_inv₀]; exact inv_mem h
  | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

private lemma lift [CharZero F] (hi : AlgebraicIndependent K (φ ∘ x))
    (d : Derivation k E E) :
    ∃ D : Derivation K F F, ∀ z : E, D (φ z) = φ (d z) := by
  obtain ⟨D, hD⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => φ (d (x i)))
  refine ⟨D, fun z => ?_⟩
  have hm : z ∈ adjoin k (Set.range x) := by rw [hg]; trivial
  induction hm using adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact hD i
  | algebraMap a =>
    rw [d.map_algebraMap, map_zero]
    exact D.map_algebraMap ⟨_, hk a⟩
  | add _ _ _ _ h1 h2 => simp only [map_add, h1, h2]
  | inv _ _ h => simp only [map_inv₀, Derivation.leibniz_inv, smul_eq_mul, map_mul, map_neg,
      map_pow, h]
  | mul _ _ _ _ h1 h2 => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h1, h2]

lemma det_directions [Fintype I] [DecidableEq I] [CharZero F]
    (hi : AlgebraicIndependent K (φ ∘ x)) (b : Module.Basis I E Ω[E⁄k]) :
    ∃ D : I → Derivation K F F, ∀ y : I → E,
      φ (b.det (fun i => dlog k (y i))) = jac D (fun i => φ (y i)) := by
  let d i := (b.coord i).compDer (KaehlerDifferential.D k E)
  choose D hd using fun i => lift φ K hk hg hi (d i)
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog k (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D k E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

end Transport

theorem select [CharZero F] (J : Type) [Countable J] [DecidableEq J]
    {u : ℕ → F} (hi : AlgebraicIndependent k u) {s : Set F} (hs : s.Finite) :
    ∃ (f : J → ℕ) (E : J → Derivation k F F),
      (∀ j, ∀ z ∈ s, ld (E j) z = 0) ∧
      (∀ j l, ld (E j) (u (f l)) = if j = l then 1 else 0) := by
  obtain ⟨d, hd⟩ := OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun i => Finsupp.single i (u i))
  let S : Set ℕ := ⋃ z ∈ s, (d z).support
  have hS : S.Finite := hs.biUnion fun z _ => Finset.finite_toSet _
  obtain ⟨e, he⟩ := Countable.exists_injective_nat J
  let g := Set.Infinite.natEmbedding Sᶜ hS.infinite_compl
  let f : J → ℕ := fun j => g (e j)
  have hf : Function.Injective f := Subtype.val_injective.comp (g.injective.comp he)
  refine ⟨f, fun j => (Finsupp.lapply (f j)).compDer d, ?_, ?_⟩
  · intro j z hz
    have hz' : f j ∉ (d z).support := fun h => (g (e j)).property (Set.mem_biUnion hz h)
    change d z (f j) / z = 0
    rw [Finsupp.notMem_support_iff.mp hz', zero_div]
  · intro j l
    change d (u (f l)) (f j) / u (f l) = _
    simp only [hd, Finsupp.single_apply, hf.eq_iff, @eq_comm _ l j]
    split
    · exact div_self (hi.ne_zero _)
    · exact zero_div _

section

open MvPolynomial

theorem exists_independent_of_slopes {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (v : AbsoluteValue F R) (hv : IsNonarchimedean v)
    (P : Subfield F) (hk : ∀ a : k, algebraMap k F a ∈ P)
    (σ : F → ℝ)
    (he : ∀ x y, v x = v y → σ x = σ y)
    (h0 : ∀ a : k, σ (algebraMap k F a) = 0)
    (hm : ∀ x ∈ P, ∀ y ∈ P, x ≠ 0 → y ≠ 0 → σ (x * y) = σ x + σ y)
    (good : F → Prop)
    {a b : ℝ} (hab : a < b)
    (hu : ∀ r ∈ Set.Ioo a b, ∃ x ∈ P, x ≠ 0 ∧ good x ∧ σ x = r) :
    ∃ u : ℕ → F, (∀ i, good (u i)) ∧ AlgebraicIndependent k u := by
  have hunc : ¬ (Set.Ioo a b).Countable := by
    rwa [Cardinal.Real.Ioo_countable_iff, not_le]
  obtain ⟨s, hs, hi⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_indep_in ℚ ℕ hunc
  have hli : LinearIndependent ℕ s := hi.linearIndependent.restrict_scalars' ℕ
  choose u huP hu0 hgood hσ using fun i => hu (s i) (hs i)
  refine ⟨u, hgood, algebraicIndependent_iff.mpr ?_⟩
  have term (m : ℕ →₀ ℕ) (c : k) (hc : c ≠ 0) :
      aeval u (monomial m c) ∈ P ∧ aeval u (monomial m c) ≠ 0 ∧
      σ (aeval u (monomial m c)) = Finsupp.linearCombination ℕ s m := by
    induction m using Finsupp.induction_single_one with
    | zero =>
      rw [show monomial 0 c = (C c : MvPolynomial ℕ k) from rfl, aeval_C, map_zero]
      exact ⟨hk _, (map_ne_zero _).mpr hc, h0 _⟩
    | step m i ih =>
      rw [monomial_add_single, pow_one, map_mul, aeval_X, map_add,
        Finsupp.linearCombination_single, one_smul]
      refine ⟨P.mul_mem ih.1 (huP i), mul_ne_zero ih.2.1 (hu0 i), ?_⟩
      rw [hm _ ih.1 _ (huP i) ih.2.1 (hu0 i), ih.2.2, hσ]
  intro p hp
  by_contra hp0
  rw [p.as_sum, map_sum] at hp
  let t m := aeval u (monomial m (p.coeff m))
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun m => v (t m))
    (by simpa [Finset.nonempty_iff_ne_empty] using hp0)
  have ht (l) (hl : l ∈ p.support) := term l _ (mem_support_iff.mp hl)
  have hlt (l) (hl : l ∈ p.support) (hne : l ≠ m) : v (t l) < v (t m) := by
    apply lt_of_le_of_ne (hmax l hl)
    intro h
    apply hne
    apply hli
    rw [← (ht l hl).2.2, ← (ht m hm).2.2]
    exact he _ _ h
  have hv' := hv.apply_sum_eq_of_lt t (fun z => v.map_neg z) hm hlt
  rw [show ∑ l ∈ p.support, t l = 0 from hp, map_zero] at hv'
  exact (v.pos (ht m hm).2.1).ne hv'

end

lemma exists_denominator {J : Type} [Fintype J] (R : Subring F) (y : J → F)
    (hy : ∀ j, y j ∈ Subfield.closure (R : Set F)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ z ∈ R, z ≠ 0 ∧ ∀ j, z * y j ∈ R := by
  classical
  have q (j) : ∃ a ∈ R, ∃ b ∈ R, a / b = y j := by
    simpa using Subfield.mem_closure_iff.mp (hy j)
  choose a ha b hb e using q
  have hn j : b j ≠ 0 := by
    intro h; apply hy0 j
    rw [← e, h, div_zero]
  refine ⟨∏ j, b j, prod_mem (fun j _ => hb j),
    Finset.prod_ne_zero_iff.mpr (fun j _ => hn j), fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc, ← e,
    mul_div_cancel₀ _ (hn j)]
  exact mul_mem (prod_mem (fun j' _ => hb j')) (ha j)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end

-- Jet Interpretation

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} {d : ℕ} (e : I ≃ Fin d) {H : M.R} (h : Unlimited H)

section Naming

open IntermediateField

variable [Packing M .rat] [Packing M vec]

abbrev small : Subfield M.Q := M.smallField .rat h

variable (D : I → Derivation (small h) M.Q M.Q) (x : I → M.Q)

def Named (B L : M.R) (v : M.Q) : Prop :=
  Jet d (bundle e x) (bundle e fun j => bundle e fun i => D j (x i))
    B L v (bundle e fun j => D j v)

variable {e h D x} [Rules M]

private theorem named_small {v : M.Q} (hv : v ∈ small h) (hz : Whole v) :
    Named e h D x 0 (M.height v) v := by
  apply Rules.const hz
  refine all_idx M e ?_
  intro j
  rw [bundle_apply]
  exact (D j).map_algebraMap ⟨v, hv⟩

variable [AuxiliaryLaws M]
variable (e h D x)

private def namedRing : Subring M.Q := {
  carrier := {v | ∃ B L, Limited B ∧ Little H L ∧ Named e h D x B L v}
  zero_mem' := ⟨0, _, Limited.zero, show (0 : M.Q) ∈ small h from zero_mem _,
    named_small (zero_mem _) AuxiliaryLaws.zero⟩
  one_mem' := ⟨0, _, Limited.zero, show (1 : M.Q) ∈ small h from one_mem _,
    named_small (one_mem _) AuxiliaryLaws.one⟩
  neg_mem' := by
    rintro v ⟨B, L, hb, hl, hv⟩
    refine ⟨_, _, hb, hl, Rules.neg hv (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  , add_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.max hb', (Limited.one.little h).add (hl.max hl'),
      Rules.add hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply]
  mul_mem' := by
    rintro v w ⟨B, L, hb, hl, hv⟩ ⟨B', L', hb', hl', hw⟩
    refine ⟨_, _, hb.add hb', hl.add hl', Rules.mul hv hw (all_idx M e (fun j => ?_))⟩
    simp [bundle_apply] }

private theorem named_of_mem {v : M.Q} (hv : v ∈ adjoin (small h) (Set.range x)) :
    v ∈ Subfield.closure (namedRing e h D x : Set M.Q) := by
  induction hv using adjoin_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    refine Subfield.subset_closure ⟨1, 0, Limited.one, Little.zero h.nonneg, ?_⟩
    unfold Named
    nth_rw 1 [← bundle_apply e x i]
    refine Rules.coord (idx_lt M e i) (all_idx M e (fun j => ?_))
    simp [bundle_apply]
  | algebraMap a =>
    obtain ⟨r, hr, wr, hd, wn, -⟩ := AuxiliaryLaws.den (a : M.Q)
    have hr' : r ∈ small h := (show Little H _ from a.property).of_le (M.height_nonneg r) hd
    have hn : a.val * r ∈ small h := mul_mem a.property hr'
    rw [show algebraMap (small h) M.Q a = a.val * r / r by rw [mul_div_cancel_right₀ _ hr]; rfl]
    exact div_mem
      (Subfield.subset_closure ⟨_, _, Limited.zero, hn, named_small hn wn⟩)
      (Subfield.subset_closure ⟨_, _, Limited.zero, hr', named_small hr' wr⟩)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  | inv _ _ h => exact inv_mem h

theorem named {J : Type} [Fintype J] (y : J → M.Q)
    (hy : ∀ j, y j ∈ adjoin (small h) (Set.range x)) (hy0 : ∀ j, y j ≠ 0) :
    ∃ B L z, Limited B ∧ Little H L ∧ z ≠ 0 ∧ Named e h D x B L z ∧
      ∀ j, Named e h D x B L (z * y j) := by
  obtain ⟨z, hz, hz0, hn⟩ := exists_denominator _ y
    (fun j => named_of_mem e h D x (hy j)) hy0
  let f : Option J → M.Q := fun o => o.elim z (fun j => z * y j)
  have hf : ∀ o, f o ∈ namedRing e h D x := by
    rintro (_|j)
    · exact hz
    · exact hn j
  choose B L hb hl hf' using hf
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image _ B Finset.univ_nonempty
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image _ L Finset.univ_nonempty
  have hn' (o) : Named e h D x (B p) (L q) (f o) :=
    Rules.mono (hf' o) (hp _ (Finset.mem_univ o)) (hq _ (Finset.mem_univ o))
  exact ⟨_, _, _, hb p, hl q, hz0, hn' none, fun j => hn' (some j)⟩

end Naming

open MvPolynomial

theorem avoidance [Packing M .rat] [Rules M]
    (x : I → M.Q) (hi : AlgebraicIndependent (small h) x)
    {L} (hL : Little H L) (D : ℕ) (y : Vec M) :
    ∀ b, Pair d (bundle e x) y L ((D : M.N) + M.pow ((D : M.N) + 1) d) 0 b → b = 0 := by
  let y' : I → M.Q := fun i => y (idx M e i)
  have realize (n : ℕ) (a b : M.Q) (hp : Pair d (bundle e x) y L n a b) :
      ∃ p : MvPolynomial I (small h), aeval x p = a ∧ aeval y' p = b := by
    induction n generalizing a b with
    | zero =>
      rw [Nat.cast_zero] at hp
      obtain ⟨rfl, ha⟩ := Rules.pair_zero hp
      exact ⟨MvPolynomial.C ⟨a, hL.of_le (M.height_nonneg a) ha⟩, aeval_C _ _, aeval_C _ _⟩
    | succ n ih =>
      rw [Nat.cast_succ] at hp
      rcases Rules.pair_succ hp with h₁ | h₂ | h₃
      · exact ih _ _ h₁
      · obtain ⟨u, v, s, t, huv, hst, rfl, rfl⟩ := h₂
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨q, rfl, rfl⟩ := ih _ _ hst
        exact ⟨p + q, map_add .., map_add ..⟩
      · obtain ⟨u, v, k, huv, hk, rfl, rfl⟩ := h₃
        obtain ⟨p, rfl, rfl⟩ := ih _ _ huv
        obtain ⟨i, rfl⟩ := exists_idx M e hk
        exact ⟨p * X i, by simp [bundle_apply], by simp [y']⟩
  intro b hb
  obtain ⟨p, hp, rfl⟩ := realize (D + (D + 1) ^ d) 0 b (by push_cast; exact hb)
  rw [algebraicIndependent_iff.mp hi p hp, map_zero]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end
