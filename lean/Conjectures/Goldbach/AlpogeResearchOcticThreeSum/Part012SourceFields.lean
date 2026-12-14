import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part009OrderTheory

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.PoleFiltration
section

/-!
# Functions filtered by pole order at a single place

The cancellation lemma is very close to the proof in the independent
`FunctionField.RiemannSpace` (inside `step`, there used for the one-step dimension bound).
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

/-- Regular off `O`, with at most a pole of order `n` there. -/
structure Below (O : Place F) (n : ℕ) (x : F) : Prop where
  bound : -(n:ℤ) ≤ O.ord x
  reg {P} : P ≠ O → P.Reg x

/-- Regular off `O`, with **exact** order `-n` there. -/
structure Leading (O : Place F) (n : ℕ) (x : F) : Prop extends Below O n x where
  ne : x ≠ 0
  ord : O.ord x = -(n:ℤ)

variable {O : Place F} {x y : F} {m n : ℕ}

lemma Below.zero : Below O n 0 := ⟨by simp, fun _ => Place.reg_zero _⟩

lemma below_iff : Below O n x ↔ x ∈ space (Finsupp.single O (n:ℤ)) := by
  classical
  constructor
  · intro h
    refine .inr fun P => ?_
    by_cases e : P = O
    · simpa only [e, Finsupp.single_eq_same] using h.bound
    · simpa only [Finsupp.single_eq_of_ne e, neg_zero] using h.reg e
  · rintro (rfl | h)
    · exact .zero
    exact ⟨by simpa using h O, fun {P} e => by simpa [Finsupp.single_eq_of_ne e] using h P⟩

lemma Below.mono (h : Below O m x) (le : m ≤ n) : Below O n x :=
  ⟨le_trans (neg_le_neg (Int.ofNat_le.mpr le)) h.bound, h.reg⟩

lemma Below.const (c : K) : Below O n ((algebraMap K F) c) := ⟨by simp, fun _ => Place.reg_algebraMap ..⟩

lemma Below.add (hx : Below O n x) (hy : Below O n y) : Below O n (x + y) :=
  below_iff.mpr (Submodule.add_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.sub (hx : Below O n x) (hy : Below O n y) : Below O n (x - y) :=
  below_iff.mpr (Submodule.sub_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.cmul (h : Below O n x) (c : K) : Below O n ((algebraMap K F) c * x) := by
  rw [← Algebra.smul_def, below_iff]
  exact Submodule.smul_mem _ c (below_iff.mp h)

lemma Below.mul (hx : Below O m x) (hy : Below O n y) : Below O (m+n) (x*y) := by
  by_cases e : x*y = 0
  · rw [e]; exact .zero
  obtain ⟨x0, y0⟩ := mul_ne_zero_iff.mp e
  refine ⟨?_, fun ne => Place.reg_mul _ (hx.reg ne) (hy.reg ne)⟩
  rw [O.ord_mul x0 y0, Nat.cast_add, neg_add]
  exact add_le_add hx.bound hy.bound

lemma Below.reg_all (h : Below O 0 x) (P : Place F) : P.Reg x := by
  by_cases e : P = O
  · rw [e]; simpa using h.bound
  · exact h.reg e

lemma Leading.mk' (ne : x ≠ 0) (e : O.ord x = -(n:ℤ))
    (reg : ∀ {P}, P ≠ O → P.Reg x) : Leading O n x :=
  ⟨⟨e.ge, reg⟩, ne, e⟩

lemma Leading.of_pos (e : O.ord x = -(n:ℤ)) (reg : ∀ {P}, P ≠ O → P.Reg x)
    (hn : 0 < n) : Leading O n x :=
  .mk' (O.ne_zero_of_ord_ne (by omega)) e reg

lemma Leading.one : Leading O 0 1 :=
  .mk' one_ne_zero (by simp) (fun _ => Place.reg_one _)

lemma Leading.mul (hx : Leading O m x) (hy : Leading O n y) : Leading O (m+n) (x*y) :=
  ⟨hx.toBelow.mul hy.toBelow, mul_ne_zero hx.ne hy.ne,
    by rw [O.ord_mul hx.ne hy.ne, Nat.cast_add, neg_add, hx.ord, hy.ord]⟩

lemma Leading.cmul (h : Leading O n x) {c : K} (hc : c ≠ 0) : Leading O n ((algebraMap K F) c * x) :=
  ⟨h.toBelow.cmul c, mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr hc) h.ne,
    (O.ord_C_mul hc x).trans h.ord⟩

lemma Leading.pow (h : Leading O n x) (d : ℕ) : Leading O (d * n) (x ^ d) := by
  induction d with
  | zero => rw [zero_mul, pow_zero]; exact .one
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

lemma Leading.sub (hx : Leading O n x) (hy : Below O m y) (lt : m < n) :
    Leading O n (x - y) := by
  refine .of_pos ?_ (fun ne => Place.reg_sub _ (hx.reg ne) (hy.reg ne)) (by omega)
  have l : O.ord x < O.ord y := by have := hx.ord; have := hy.bound; omega
  exact (O.ord_sub_of_lt hx.ne l).trans hx.ord

lemma Leading.shift (hx : Leading O n x) (c : K) (hn : 0 < n) :
    Leading O n (x - (algebraMap K F) c) :=
  hx.sub (.const _) hn

lemma Leading.nonconstant (hx : Leading O n x) (hn : 0 < n) : Nonconstant x :=
  O.nonconstant_of_ord_ne (by rw [hx.ord]; omega)

lemma Leading.not_below (hx : Leading O (n+1) x) : ¬ Below O n x := by
  intro h
  have := hx.ord; have := h.bound; omega

lemma Below.drop (hx : Below O (n+1) x) (h : ¬ Leading O (n+1) x) : Below O n x := by
  refine ⟨?_, hx.reg⟩
  by_contra! lt
  exact h (.of_pos (by have := hx.bound; omega) hx.reg (by omega))

section
variable [PlaceTheory] [IsCurve F]

/-- Cancel a pole by subtracting a suitable multiple of a function of exact pole order. -/
lemma Below.cancel (hx : Below O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, Below O n (x - (algebraMap K F) c * y) := by
  have r : O.Reg (x/y) := by
    by_cases x0 : x = 0
    · simp [x0]
    rw [O.reg_div_iff x0 hy.ne, hy.ord]
    exact hx.bound
  obtain ⟨c, hc⟩ := PlaceTheory.residue O r
  refine ⟨c, (hx.sub (hy.toBelow.cmul c)).drop ?_⟩
  intro e
  rw [show x/y - (algebraMap K F) c = (x - (algebraMap K F) c * y)/y by rw [sub_div, mul_div_cancel_right₀ _ hy.ne],
    O.van_iff (div_ne_zero e.ne hy.ne), O.ord_div e.ne hy.ne, e.ord, hy.ord, sub_self] at hc
  exact lt_irrefl _ hc

lemma Leading.cancel (hx : Leading O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, c ≠ 0 ∧ Below O n (x - (algebraMap K F) c * y) := by
  obtain ⟨c, hc⟩ := hx.toBelow.cancel hy
  exact ⟨c, fun e => hx.not_below (by simpa [e] using hc), hc⟩

end

namespace Leading

variable [DivisorTheory] [IsCurve F]
open scoped IntermediateField

lemma poles_eq (h : Leading O n x) : poles x = Finsupp.single O (n:ℤ) :=
  poles_single_of_ord (Int.natCast_nonneg _) (below_iff.mp h.toBelow) h.ord

lemma of_poles (h : poles x = Finsupp.single O (n:ℤ)) (hn : 0 < n) :
    Leading O n x := by
  refine .of_pos ?_ ?_ hn
  · have e := poles_apply x O
    rw [h, Finsupp.single_eq_same] at e
    omega
  · intro P ne
    rw [← poles_apply_eq_zero, h, Finsupp.single_eq_of_ne ne]

lemma degree (h : Leading O n x) : fdeg x = n := by
  rw [fdeg, h.poles_eq, deg_single, Int.toNat_natCast]

lemma rank (h : Leading O n x) (hn : 0 < n) : Module.finrank K⟮x⟯ F = n := by
  rw [← (h.nonconstant hn).fdeg_eq, h.degree]

lemma of_degree (h : O.ord x ≤ -(n:ℤ)) (h' : fdeg x ≤ n) (hn : 0 < n) :
    Leading O n x := by
  have le : Finsupp.single O (n:ℤ) ≤ poles x := by
    rw [single_le_divisor (poles_nonneg x), poles_apply]
    omega
  refine of_poles (eq_of_le_of_deg_eq le (le_antisymm (deg_mono le) ?_)).symm hn
  rw [deg_poles, deg_single]
  exact_mod_cast h'

lemma exists_res (h : Leading O n x) (hn : 0 < n) (c : K) :
    ∃ P : Place F, P ≠ O ∧ P.res x = c := by
  obtain ⟨P, hp⟩ := (h.nonconstant hn).exists_value (some c)
  obtain ⟨reg, e⟩ := P.value_eq_some_iff.mp hp
  exact ⟨P, by rintro rfl; rw [Place.Reg, h.ord] at reg; omega, e⟩

lemma pos_of_res (h : Leading O n x) (hn : 0 < n)
    {P : Place F} (ne : P ≠ O) {c : K} (e : P.res x = c) :
    0 < P.ord (x - (algebraMap K F) c) :=
  (P.van_iff (h.shift c hn).ne).mp ((P.res_eq_iff (h.reg ne)).mp e)

lemma exhaust (h : Leading O n x) (hn : 0 < n) {P : Place F}
    (hp : n ≤ P.ord x) : Leading P n x⁻¹ :=
  of_degree (by rw [P.ord_inv]; exact neg_le_neg hp) (by rw [fdeg_inv, h.degree]) hn

omit [DivisorTheory] [IsCurve F] in
lemma unique_pole (h : Leading O n x) {P : Place F} (hp : P.ord x < 0) : P = O :=
  of_not_not fun ne => hp.not_ge (h.reg ne)

lemma injective_one (h : Leading O 1 x) {P Q : Place F}
    (p : P ≠ O) (q : Q ≠ O) (e : P.res x = Q.res x) : P = Q := by
  have t := h.shift (Q.res x) (by decide)
  have lp := h.pos_of_res (by decide) p e
  have lq := h.pos_of_res (by decide) q rfl
  exact (t.exhaust (by decide) (P := Q) (by omega)).unique_pole (by simpa)

end Leading

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.SourceFields
section

/-! # Field lemmas for the two source types -/

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

lemma generates_of_coprime {x y : F}
    (h : Nat.Coprime (finrank k⟮x⟯ F) (finrank k⟮y⟯ F)) :
    k⟮x,y⟯ = ⊤ := by
  apply finrank_eq_one_iff_eq_top.mp
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_left k x y)))
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_right k x y))))

lemma fixed_of_adjoin {s : Set F} (gen : adjoin k s = ⊤)
    (σ : F ≃ₐ[k] F) (fix : ∀ x ∈ s, σ x = x) (z : F) :
    σ z = z := by
  have : σ.toAlgHom.comp (⊤ : IntermediateField k F).val = (⊤ : IntermediateField k F).val :=
    algHom_ext_of_eq_adjoin k gen.symm (fun x hx => fix x hx)
  exact AlgHom.congr_fun this ⟨z, trivial⟩

lemma exists_nontrivial_aut [CharZero k] (x : F) (h : finrank k⟮x⟯ F = 2) :
    ∃ σ : F ≃ₐ[k] F, σ x = x ∧ ¬ ∀ z, σ z = z := by
  have : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsQuadraticExtension k⟮x⟯ F := ⟨h⟩
  have : Nontrivial (F ≃ₐ[k⟮x⟯] F) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, h]
    decide
  obtain ⟨σ, ne⟩ := exists_ne (1 : F ≃ₐ[k⟮x⟯] F)
  refine ⟨σ.restrictScalars k, σ.commutes ⟨x, mem_adjoin_simple_self k x⟩, ?_⟩
  intro e
  exact ne (AlgEquiv.ext e)

open Polynomial in
private lemma rank_le_two (y : F) (gen : k⟮y⟯ = ⊤)
    (t : k) (e : y ^ 2 = algebraMap k F t) :
    1 ≤ finrank k F ∧ finrank k F ≤ 2 := by
  have mon : (X^2 - C t).Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval y (X^2 - C t) = 0 := by simp [e]
  have int : IsIntegral k y := ⟨_, mon, root⟩
  rw [← finrank_top', ← gen, adjoin.finrank int]
  exact ⟨minpoly.natDegree_pos int, natDegree_le_of_degree_le
    ((minpoly.min k y mon root).trans_eq (degree_X_pow_sub_C (by decide) _))⟩

private lemma pair_rank_le_two (x y : F) (gen : k⟮x, y⟯ = ⊤) (a b : k)
    (e : y^2 = x^3 + algebraMap k F a * x + algebraMap k F b) :
    1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  let x' : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  refine rank_le_two y ?_ (x'^3 + algebraMap k _ a * x' + algebraMap k _ b) ?_
  · apply restrictScalars_injective k
    rw [restrictScalars_top, adjoin_simple_adjoin_simple, gen]
  · rw [map_add, map_add, map_pow, map_mul]; exact e

lemma exists_line_field (k : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x : F),
    (¬ ∃ c : k, algebraMap k F c = x) ∧ finrank k⟮x⟯ F = 1 := by
  refine ⟨RatFunc k, inferInstance, inferInstance, RatFunc.X, ?_,
    finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X⟩
  rintro ⟨c, hc⟩
  exact RatFunc.transcendental_X (hc ▸ (isIntegral_algebraMap).isAlgebraic)

private lemma ac_large (k : Type) [Field k] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (x : E),
    ¬ ∃ c : k, algebraMap k E c = x := by
  obtain ⟨F, _, _, x, hx, -⟩ := exists_line_field k
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, algebraMap F _ x, ?_⟩
  rintro ⟨c, hc⟩
  rw [IsScalarTower.algebraMap_apply k F] at hc
  exact hx ⟨c, (algebraMap F _).injective hc⟩

lemma exists_cubic_field (a b : k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x y : F),
      (¬ ∃ c : k, algebraMap k F c = x) ∧
      y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b ∧
      1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  obtain ⟨E, _, _, _, x, hx⟩ := ac_large k
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2)
    (x^3 + algebraMap k E a * x + algebraMap k E b) (by decide)
  let x' : k⟮x, y⟯ := ⟨x, mem_adjoin_pair_left k x y⟩
  let y' : k⟮x, y⟯ := ⟨y, mem_adjoin_pair_right k x y⟩
  have e' : y'^2 = x'^3 + algebraMap k _ a * x' + algebraMap k _ b := Subtype.ext hy
  refine ⟨k⟮x, y⟯, inferInstance, inferInstance, x', y', ?_, e', pair_rank_le_two _ _ ?_ a b e'⟩
  · rintro ⟨c, hc⟩
    exact hx ⟨c, congrArg Subtype.val hc⟩
  · apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton]

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
