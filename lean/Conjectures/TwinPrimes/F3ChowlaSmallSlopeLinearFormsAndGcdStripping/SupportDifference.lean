import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShortBound
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/- DiffPack -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Stop as soon as the accumulated degree reaches the threshold. -/
theorem diffPack_extract {r : ℕ} (hr : 0 < r) (S : Finset R3)
    (hd : ∀ P ∈ S, P.natDegree ≤ r) (hs : r ≤ ∑ P ∈ S, P.natDegree) :
    ∃ U ⊆ S, r ≤ (∑ P ∈ U, P.natDegree) ∧ (∑ P ∈ U, P.natDegree) ≤ 2*r := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty] at hs
    omega
  | @insert P S hP ih =>
    by_cases h : r ≤ ∑ Q ∈ S, Q.natDegree
    · obtain ⟨U,hu,hlo,hhi⟩ := ih (fun Q hQ => hd Q (mem_insert_of_mem hQ)) h
      exact ⟨U,hu.trans (subset_insert _ _),hlo,hhi⟩
    · refine ⟨insert P S, Subset.rfl, hs, ?_⟩
      rw [sum_insert hP]
      have := hd P (mem_insert_self _ _)
      omega

/-- Disjoint degree blocks. The only block that may fall short of the
threshold is the final remainder. No empty block is needed. -/
theorem diffPack_nonempty {r : ℕ} (hr : 0 < r) (S : Finset R3)
    (hd : ∀ P ∈ S, P.natDegree ≤ r) :
    ∃ C : Finset (Finset R3), C.biUnion id = S ∧
      Set.PairwiseDisjoint (↑C : Set (Finset R3)) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*r) ∧
      C.card ≤ (∑ P ∈ S, P.natDegree)/r + 1 ∧ (∀ U ∈ C, U.Nonempty) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : r ≤ ∑ P ∈ S, P.natDegree
    · obtain ⟨U,hu,hlo,hhi⟩ := diffPack_extract hr S hd hs
      have hne : U.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hlo
        omega
      obtain ⟨C,hcover,hdis,hsmall,hcard,hneC⟩ :=
        ih (S \ U) (sdiff_ssubset hu hne) (fun P h => hd P (mem_sdiff.mp h).1)
      refine ⟨insert U C, ?_, ?_, ?_, ?_, ?_⟩
      · rw [biUnion_insert, id_eq, hcover, union_sdiff_of_subset hu]
      · rw [coe_insert]
        apply hdis.insert
        intro V hv _
        apply disjoint_left.mpr
        intro P hPu hPv
        have h : P ∈ C.biUnion id := mem_biUnion.mpr ⟨V,hv,hPv⟩
        rw [hcover] at h
        exact (mem_sdiff.mp h).2 hPu
      · rw [forall_mem_insert]
        exact ⟨hhi,hsmall⟩
      · have hx : (∑ P ∈ S \ U, P.natDegree) + r ≤ ∑ P ∈ S, P.natDegree := by
          exact (Nat.add_le_add_left hlo _).trans (sum_sdiff hu).le
        have hy : (∑ P ∈ S \ U, P.natDegree)/r + 1 ≤ (∑ P ∈ S, P.natDegree)/r := by
          rw [← Nat.add_div_right _ hr]
          exact Nat.div_le_div_right hx
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (hcard.trans hy) 1)
      · rw [forall_mem_insert]
        exact ⟨hne,hneC⟩
    · by_cases he : S.Nonempty
      · refine ⟨{S}, by simp, by simp, ?_, ?_, ?_⟩
        · simpa using (show (∑ P ∈ S, P.natDegree) ≤ 2*r by omega)
        · rw [card_singleton]
          exact Nat.le_add_left 1 _
        · simpa using he
      · rw [not_nonempty_iff_eq_empty.mp he]
        exact ⟨∅, by simp⟩

theorem diffPack {r : ℕ} (hr : 0 < r) (S : Finset R3)
    (hd : ∀ P ∈ S, P.natDegree ≤ r) :
    ∃ C : Finset (Finset R3), C.biUnion id = S ∧
      Set.PairwiseDisjoint (↑C : Set (Finset R3)) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*r) ∧
      C.card ≤ (∑ P ∈ S, P.natDegree)/r + 1 := by
  obtain ⟨C,hcover,hdis,hsmall,hcard,_⟩ := diffPack_nonempty hr S hd
  exact ⟨C,hcover,hdis,hsmall,hcard⟩

end Chowla02

/- DiffStep -/
namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]

/-- A factor invariant under the shifts can be taken outside the inner average. -/
theorem diffStep_average (L : H →+ V) (g F : V → ℂ) (hp : ∀ v h, g (v+L h) = g v) :
    (𝔼 v : V, g v * F v) = 𝔼 v : V, g v * 𝔼 h : H, F (v+L h) := by
  have hs (h : H) : (𝔼 v : V, g v * F (v+L h)) = 𝔼 v : V, g v * F v := by
    refine Fintype.expect_equiv (Equiv.addRight (L h)) _ _ fun v => ?_
    change g v * F (v+L h) = g (v+L h) * F (v+L h)
    rw [hp]
  simp_rw [mul_expect]
  rw [expect_comm]
  simp_rw [hs]
  exact (Fintype.expect_const _).symm

/-- The mean square of the shift average equals the averaged correlation.
This identity does not require that L be injective. -/
theorem diffStep_energy (L : H →+ V) (F : V → ℂ) :
    ((𝔼 v : V, ‖𝔼 h : H, F (v+L h)‖^2 : ℝ) : ℂ) =
      𝔼 h : H, 𝔼 v : V, F (v+L h) * conj (F v) := by
  let A (v : V) := 𝔼 h : H, F (v+L h)
  have hA (v : V) (h : H) : A (v+L h) = A v := by
    refine Fintype.expect_equiv (Equiv.addLeft h) _ _ fun a => ?_
    change F (v+L h+L a) = F (v+L (h+a))
    rw [map_add, add_assoc]
  have hn (v : V) : (𝔼 h : H, conj (F (v+L h))) = conj (A v) := by
    simp only [A, expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  calc
    _ = 𝔼 v : V, A v * conj (A v) := by
      change ((𝔼 v : V, ‖A v‖^2 : ℝ) : ℂ) = _
      simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = 𝔼 v : V, A v * conj (F v) := by
      rw [diffStep_average L A (fun v => conj (F v)) hA]
      simp_rw [hn]
    _ = _ := by
      rw [expect_comm univ univ (fun h v => F (v+L h) * conj (F v))]
      exact expect_congr rfl fun v _ => expect_mul _ _ _

theorem diffStep (L : H →+ V) (g F : V → ℂ)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hp : ∀ v h, g (v+L h) = g v) :
    ‖𝔼 v : V, g v * F v‖^2 ≤ 𝔼 h : H, ‖𝔼 v : V, F (v+L h)*conj (F v)‖ := by
  let A (v : V) := 𝔼 h : H, F (v+L h)
  have hmean : ‖𝔼 v : V, g v * F v‖ ≤ 𝔼 v : V, ‖A v‖ := by
    rw [diffStep_average L g F hp]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun v _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg v)
  have hsq : (𝔼 v : V, ‖A v‖)^2 ≤ 𝔼 v : V, ‖A v‖^2 := by
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun v : V => ‖A v‖) (fun _ => (1 : ℝ))
  refine (pow_le_pow_left₀ (norm_nonneg _) hmean 2).trans (hsq.trans ?_)
  have he := congrArg (fun z : ℂ => ‖z‖) (diffStep_energy L F)
  have hpos : 0 ≤ 𝔼 v : V, ‖A v‖^2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hpos] at he
  exact he.trans_le (RCLike.norm_expect_le (K := ℂ))

end Chowla02

/- DiffAverage -/
namespace Chowla02
open Finset
open scoped BigOperators

/-- Iterated Cauchy–Schwarz for dyadic powers, with no sign restriction on f. -/
theorem diffJensen {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (n : ℕ) :
    (𝔼 x, f x)^(2^n) ≤ 𝔼 x, (f x)^(2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hsq : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hsq (2^n)).trans (ih (fun x => (f x)^2))

/-- Swapping an independent uniform variable with the i-th coordinate preserves the mean. -/
theorem diffReplace {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
    (i : J) (f : (J → H) → ℝ) :
    (𝔼 x : H, 𝔼 h : J → H, f (Function.update h i x)) = 𝔼 h : J → H, f h := by
  let s : H × (J → H) → H × (J → H) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have hs : Function.Involutive s := by
    rintro ⟨x,h⟩
    simp only [s, Function.update_self, Function.update_idem, Function.update_eq_self]
  let e : H × (J → H) ≃ H × (J → H) := ⟨s,s,hs,hs⟩
  let G : H × (J → H) → ℝ := fun z => f z.2
  have hperm := Fintype.expect_equiv e (fun z => G (e z)) G (fun _ => rfl)
  rw [← univ_product_univ, expect_product, expect_product] at hperm
  have hg : (𝔼 x : H, 𝔼 h : J → H, f (Function.update h i x)) =
      𝔼 _x : H, 𝔼 h : J → H, f h := hperm
  exact hg.trans (Fintype.expect_const _)

end Chowla02

/- DiffGrid -/
namespace Chowla02
open Finset

variable {V H J : Type} [AddCommGroup V] [AddCommGroup H]

/-- The product over the vertices indexed by subsets of the chosen directions. -/
noncomputable def diffGrid (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) : ℝ :=
  ∏ S ∈ I.powerset, f (v + ∑ j ∈ S, L j (h j))

theorem diffGrid_empty (L : J → H →+ V) (f : V → ℝ) (h : J → H) (v : V) :
    diffGrid L ∅ f h v = f v := by
  simp [diffGrid]

/-- Coordinates outside I have no effect on the product. -/
theorem diffGrid_congr (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h h' : J → H) (v : V) (hh : ∀ j ∈ I, h j = h' j) :
    diffGrid L I f h v = diffGrid L I f h' v := by
  refine prod_congr rfl fun S hS => ?_
  have he : ∑ j ∈ S, L j (h j) = ∑ j ∈ S, L j (h' j) :=
    sum_congr rfl fun j hj => congrArg (L j) (hh j (mem_powerset.mp hS hj))
  rw [he]

theorem diffGrid_abs_le_one (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) (hf : ∀ x, |f x| ≤ 1) : |diffGrid L I f h v| ≤ 1 := by
  rw [diffGrid, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _

variable [DecidableEq J]

theorem diffGrid_update (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) {i : J} (hi : i ∉ I) (x : H) :
    diffGrid L I f (Function.update h i x) v = diffGrid L I f h v := by
  apply diffGrid_congr
  exact fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

/-- Inserting i pairs the vertex at S with the vertex at insert i S. -/
theorem diffGrid_insert (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) {i : J} (hi : i ∉ I) :
    diffGrid L (insert i I) f h v =
      diffGrid L I (fun x => f (x + L i (h i)) * f x) h v := by
  unfold diffGrid
  rw [prod_powerset_insert hi, mul_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun S hS => ?_
  rw [sum_insert (notMem_mono (mem_powerset.mp hS) hi), add_comm (L i (h i)), ← add_assoc]

/-- The same recursion viewed as the product of two translated grids. -/
theorem diffGrid_insert_shift (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    (h : J → H) (v : V) {i : J} (hi : i ∉ I) :
    diffGrid L (insert i I) f h v =
      diffGrid L I f h (v + L i (h i)) * diffGrid L I f h v := by
  unfold diffGrid
  rw [prod_powerset_insert hi, mul_comm]
  congr 1
  refine prod_congr rfl fun S hS => ?_
  rw [sum_insert (notMem_mono (mem_powerset.mp hS) hi), add_assoc]

end Chowla02

/- DiffPeel -/
namespace Chowla02

open Finset
open scoped BigOperators ComplexConjugate

/-- Eliminate a bounded invariant factor by differencing all the remaining factors. -/
theorem diffPeel {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H]
    [Fintype H] [DecidableEq J] (L : J → H →+ V) (I : Finset J)
    (g : J → V → ℂ) (f : V → ℝ) {i : J} (hi : i ∉ I)
    (hg : ∀ v, ‖g i v‖ ≤ 1) (hp : ∀ v h, g i (v + L i h) = g i v) :
    ‖𝔼 v : V, (∏ j ∈ insert i I, g j v) * (f v : ℂ)‖ ^ 2 ≤
      𝔼 x : H, ‖𝔼 v : V, (∏ j ∈ I, (g j (v + L i x) * conj (g j v))) *
        ((f (v + L i x) * f v : ℝ) : ℂ)‖ := by
  simp only [prod_insert hi, mul_assoc]
  refine le_of_le_of_eq
    (diffStep (L i) (g i) (fun v => (∏ j ∈ I, g j v) * (f v : ℂ)) hg hp) ?_
  refine expect_congr rfl fun x _ => congrArg (fun z : ℂ => ‖z‖) ?_
  refine expect_congr rfl fun v _ => ?_
  rw [map_mul, map_prod, Complex.conj_ofReal, prod_mul_distrib, Complex.ofReal_mul]
  ac_rfl

end Chowla02

/- DiffTwisted -/
namespace Chowla02

open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V]

theorem diffUntwisted (F : V → ℂ) :
    (𝔼 v : V, (0 : AddChar V ℂ) v * F v) = 𝔼 v : V, F v := by
  simp only [AddChar.zero_apply, one_mul]

/-- Differencing an additive twist gives a constant phase of norm one. -/
theorem diffTwisted_corr (χ : AddChar V ℂ) (F : V → ℂ) (x : V) :
    ‖𝔼 v : V, (χ (v + x) * F (v + x)) * conj (χ v * F v)‖ =
      ‖𝔼 v : V, F (v + x) * conj (F v)‖ := by
  have he (v : V) : (χ (v + x) * F (v + x)) * conj (χ v * F v) =
      χ x * (F (v + x) * conj (F v)) := by
    rw [χ.map_add_eq_mul, map_mul]
    calc
      _ = χ x * (F (v + x) * conj (F v)) * (χ v * conj (χ v)) := by ac_rfl
      _ = _ := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
        one_pow, Complex.ofReal_one, mul_one]
  simp_rw [he]
  rw [← mul_expect, norm_mul, χ.norm_apply, one_mul]

/-- Eliminate the first invariant factor and the additive twist in the same step. -/
theorem diffTwisted [AddCommGroup H] [Fintype H] [DecidableEq J]
    (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (χ : AddChar V ℂ) {i : J} (hi : i ∉ I) (hg : ∀ v, ‖g i v‖ ≤ 1)
    (hp : ∀ v h, g i (v + L i h) = g i v) :
    ‖𝔼 v : V, χ v * ((∏ j ∈ insert i I, g j v) * (f v : ℂ))‖ ^ 2 ≤
      𝔼 x : H, ‖𝔼 v : V, (∏ j ∈ I, (g j (v + L i x) * conj (g j v))) *
        ((f (v + L i x) * f v : ℝ) : ℂ)‖ := by
  let F (v : V) := (∏ j ∈ I, g j v) * (f v : ℂ)
  have hs (v : V) : χ v * ((∏ j ∈ insert i I, g j v) * (f v : ℂ)) =
      g i v * (χ v * F v) := by
    rw [prod_insert hi, mul_assoc, mul_left_comm (χ v) (g i v)]
  simp_rw [hs]
  refine le_of_le_of_eq (diffStep (L i) (g i) (fun v => χ v * F v) hg hp) ?_
  refine expect_congr rfl fun x _ => ?_
  rw [diffTwisted_corr]
  refine congrArg (fun z : ℂ => ‖z‖) (expect_congr rfl fun v _ => ?_)
  unfold F
  rw [map_mul, map_prod, Complex.conj_ofReal, prod_mul_distrib, Complex.ofReal_mul]
  ac_rfl

end Chowla02

/- DiffIter -/
namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]
  [Fintype J] [DecidableEq J]

noncomputable def diffMean (L : J → H →+ V) (I : Finset J) (f : V → ℝ) : ℝ :=
  𝔼 h : J → H, |𝔼 v : V, diffGrid L I f h v|

theorem diffMean_insert (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    {i : J} (hi : i ∉ I) :
    (𝔼 x : H, diffMean L I (fun v => f (v+L i x)*f v)) = diffMean L (insert i I) f := by
  unfold diffMean
  rw [← diffReplace i (fun h => |𝔼 v : V, diffGrid L (insert i I) f h v|)]
  refine expect_congr rfl fun x _ => expect_congr rfl fun h _ => ?_
  apply congrArg (fun z : ℝ => |z|)
  refine expect_congr rfl fun v _ => ?_
  rw [diffGrid_insert L I _ _ _ hi, Function.update_self, diffGrid_update L I _ _ _ hi]

theorem diffAdvance (L : J → H →+ V) (I : Finset J) (f : V → ℝ)
    {i : J} (hi : i ∉ I) {U : ℝ} (A : H → ℝ)
    (he : U^2 ≤ 𝔼 x, A x)
    (hn : ∀ x, (A x)^(2^I.card) ≤ diffMean L I (fun v => f (v+L i x)*f v)) :
    U^(2^(insert i I).card) ≤ diffMean L (insert i I) f := by
  rw [card_insert_of_notMem hi, pow_succ', pow_mul, ← diffMean_insert L I f hi]
  refine (pow_le_pow_left₀ (sq_nonneg U) he _).trans ((diffJensen A I.card).trans ?_)
  exact expect_le_expect fun x _ => hn x

theorem diffIter (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v x, g j (v+L j x) = g j v) :
    ‖𝔼 v : V, (∏ j ∈ I,g j v) * (f v : ℂ)‖^(2^I.card) ≤ diffMean L I f := by
  induction I using Finset.induction_on generalizing g f with
  | empty =>
    simp only [prod_empty, one_mul, card_empty, pow_zero, pow_one, diffMean,
      diffGrid_empty, Fintype.expect_const]
    rw [show (𝔼 v : V, (f v : ℂ)) = ((𝔼 v : V, f v : ℝ) : ℂ) by
      simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sum], Complex.norm_real, Real.norm_eq_abs]
  | @insert i I hi ih =>
    refine diffAdvance L I f hi _ (diffPeel L I g f hi (hg i) (hp i)) fun x => ?_
    refine ih (fun j v => g j (v+L i x)*conj (g j v)) (fun v => f (v+L i x)*f v) ?_ ?_
    · intro j v
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)
    · intro j v y
      rw [add_right_comm v, hp j, hp j]

end Chowla02

/- DiffFull -/
namespace Chowla02
open Finset
open scoped BigOperators ComplexConjugate

variable {V H J : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]
  [Fintype J] [DecidableEq J]

theorem diffFull (L : J → H →+ V) (I : Finset J) (g : J → V → ℂ) (f : V → ℝ)
    (χ : AddChar V ℂ) (hne : I.Nonempty)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v x, g j (v+L j x) = g j v) :
    ‖𝔼 v : V, χ v * ((∏ j ∈ I,g j v) * (f v : ℂ))‖^(2^I.card) ≤
      diffMean L I f := by
  obtain ⟨i,hi⟩ := hne
  have hi' : i ∉ I.erase i := notMem_erase i I
  conv_lhs => rw [← insert_erase hi]
  conv_rhs => rw [← insert_erase hi]
  refine diffAdvance L _ f hi' _ (diffTwisted L _ g f χ hi' (hg i) (hp i)) fun x => ?_
  refine diffIter L (I.erase i) (fun j v => g j (v+L i x)*conj (g j v))
    (fun v => f (v+L i x)*f v) ?_ ?_
  · intro j v
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)
  · intro j v y
    rw [add_right_comm v, hp j, hp j]

end Chowla02

/- DiffFiber -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P Q : R3} {J : Type} [Fintype J] [DecidableEq J]

/-- A unit multiplier preserves the maximal size of a residue fiber,
including when the step box does not fill the residue field. -/
theorem diffFiber (R : ℕ) [Fintype (V3 R)] (hp : Irreducible P)
    (hq : IsCoprime P Q) (y : AdjoinRoot P) :
    (univ.filter fun x : V3 R => AdjoinRoot.mk P (Q*x.val) = y).card ≤
      3^(R-P.natDegree) := by
  have hs := step_fiber_card R hp Q (hp.coprime_iff_not_dvd.mp hq) y
  rw [degreeLT_card_three] at hs
  apply (Nat.mul_le_mul_right_iff (show 0 < 3^min R P.natDegree by positivity)).mp
  rw [← pow_add, show R-P.natDegree + min R P.natDegree = R by omega]
  exact hs

/-- The bad steps for a single prime have two coincident subset sums. -/
theorem diffCollision (R : ℕ) [Fintype (V3 R)] (hp : Irreducible P)
    (Q : J → R3) (hq : ∀ j, IsCoprime P (Q j)) :
    (univ.filter fun h : J → V3 R =>
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))).card * 3^min R P.natDegree ≤
      4^Fintype.card J * Fintype.card (J → V3 R) := by
  exact moment_collision_union_card (X := fun _ : J => V3 R)
    (fun j x => AdjoinRoot.mk P (Q j * x.val)) (3^min R P.natDegree)
    (fun j y => step_fiber_card R hp (Q j) (hp.coprime_iff_not_dvd.mp (hq j)) y)

/-- A common lower bound on the prime degrees and step length gives
a single exceptional set for all primes, with no independence assumption. -/
theorem diffCollision_union {S : Finset R3} {D : ℕ} (R : ℕ) [Fintype (V3 R)]
    (hS : ∀ P ∈ S, Irreducible P) (Q : J → R3)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j)) (hR : D ≤ R)
    (hd : ∀ P ∈ S, D ≤ P.natDegree) :
    (univ.filter fun h : J → V3 R => ∃ P ∈ S,
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))).card * 3^D ≤
      S.card * (4^Fintype.card J * Fintype.card (J → V3 R)) := by
  let B (P : R3) := univ.filter fun h : J → V3 R =>
    ¬ Function.Injective (fun I : Finset J => ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))
  have hb (P : R3) (hp : P ∈ S) :
      (B P).card * 3^D ≤ 4^Fintype.card J * Fintype.card (J → V3 R) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3)
      (le_min hR (hd P hp)))).trans (diffCollision R (hS P hp) Q (hq P hp))
  have he : (univ.filter fun h : J → V3 R => ∃ P ∈ S,
      ¬ Function.Injective (fun I : Finset J =>
        ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))) = S.biUnion B := by
    ext h
    simp [B]
  rw [he]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Nat.nsmul_eq_mul]

end Chowla02

/- DiffMoment -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J : Type} [Fintype J]

noncomputable def diffMomentSum (t : ℕ) [Fintype (V3 t)]
    (h : (P : S) → J → AdjoinRoot P.val) (x : (P : S) → AdjoinRoot P.val) : ℝ :=
  ∑ a : V3 t, ∏ P : S, ∏ I : Finset J, (quadraticChar (AdjoinRoot P.val)
    (x P + (AdjoinRoot.mk P.val a.val + ∑ j ∈ I, h P j)) : ℝ)

/-- The full family of binary shifts lies in a subgroup of size at most
3^|J| at each prime. The projection may have repeated values when t exceeds
the prime degree; its fiber size is then included in the moment bound. -/
theorem diffMoment_normalized (t r W : ℕ) [Fintype (V3 t)]
    (h : (P : S) → J → AdjoinRoot P.val)
    (hs : ∀ P : S, Function.Injective (fun I : Finset J => ∑ j ∈ I, h P j))
    (hS : ∀ P ∈ S, P.Monic) (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*W) :
    (∑ x, |((3 : ℝ)^t)⁻¹ * diffMomentSum S t h x|^(2*r)) ≤
      ((S.card : ℝ) * ((r : ℝ) * 3^Fintype.card J)^(2*r) +
        (33 * (r : ℝ) * 2^Fintype.card J)^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have hchar (P : S) : ringChar (AdjoinRoot P.val) = 3 := by
    let _ : CharP (AdjoinRoot P.val) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P.val)).injective 3
    exact ringChar.eq (AdjoinRoot P.val) 3
  choose H hH hm using fun P : S => moment_shift_subgroup (hchar P) (h P)
  let _ : ∀ P : S, Fintype (H P) := fun P => Fintype.ofFinite (H P)
  let φ (a : V3 t) (P : S) := AdjoinRoot.mk P.val a.val
  let K (P : S) := 3^(t-P.val.natDegree)
  have hf (P : S) (y : AdjoinRoot P.val) :
      (univ.filter fun a => φ a P = y).card ≤ K P := by
    refine le_trans ?_ (moment_box_fiber_card t (Fact.out : Irreducible P.val) y)
    refine card_le_card fun _ ha => ?_
    simpa only [φ, mem_filter] using ha
  have ha (P : S) : (univ.image fun a => φ a P).card * K P ≤ Fintype.card (V3 t) := by
    refine (Nat.mul_le_mul_right _ (le_trans ?_
      (moment_box_image_card t (Fact.out : Irreducible P.val)))).trans ?_
    · refine card_le_card fun _ hu => ?_
      simpa only [φ, mem_image] using hu
    · dsimp only [K]
      rw [← pow_add, degreeLT_card_three,
        show min t P.val.natDegree + (t-P.val.natDegree) = t by omega]
  have hd (P : S) : 3^W * K P ≤ Fintype.card (V3 t) := by
    dsimp only [K]
    rw [← pow_add, degreeLT_card_three]
    apply Nat.pow_le_pow_right (by decide)
    have := hWP P.val P.property
    omega
  have hh (P : S) : Fintype.card (H P) ≤ 3^Fintype.card J := by
    rw [← Nat.card_eq_fintype_card]
    exact hH P
  have hq : (∏ P : S, (Fintype.card (AdjoinRoot P.val) : ℝ)) ≤ ((3^W : ℕ) : ℝ)^(2*r) := by
    rw [shortOne_volume S hS, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm W]
    exact pow_le_pow_right₀ (by norm_num) hdeg
  have hmom := shifted_sqrt_moment (I := ↥S) (X := V3 t) (ι := Finset J)
    (F := fun P => AdjoinRoot P.val) r hchar φ K hf H
    (fun P I => ∑ j ∈ I, h P j) hs hm (3^Fintype.card J) (3^W) ha hd hh hq
  rw [shortOne_volume S hS] at hmom
  simpa only [φ, diffMomentSum, Fintype.card_finset, Fintype.card_coe,
    degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat] using hmom

/-- Complete moment over all residue-field tuples, without normalization. -/
theorem diffMoment (t r W : ℕ) [Fintype (V3 t)]
    (h : (P : S) → J → AdjoinRoot P.val)
    (hs : ∀ P : S, Function.Injective (fun I : Finset J => ∑ j ∈ I, h P j))
    (hS : ∀ P ∈ S, P.Monic) (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S, P).natDegree ≤ 2*r*W) :
    (∑ x, |diffMomentSum S t h x|^(2*r)) ≤
      (3 : ℝ)^(t*(2*r)) * ((S.card : ℝ) * ((r : ℝ) * 3^Fintype.card J)^(2*r) +
        (33 * (r : ℝ) * 2^Fintype.card J)^S.card) *
        Real.sqrt ((3 : ℝ)^(∏ P ∈ S, P).natDegree) := by
  have hmom := diffMoment_normalized S t r W h hs hS hWt hWP hdeg
  have he (x : (P : S) → AdjoinRoot P.val) :
      |diffMomentSum S t h x|^(2*r) =
        (3 : ℝ)^(t*(2*r)) * |((3 : ℝ)^t)⁻¹ * diffMomentSum S t h x|^(2*r) := by
    rw [pow_mul (3 : ℝ) t (2*r), abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 3^t),
      mul_pow, inv_pow, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [he]
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmom (by positivity)

end Chowla02

/- DiffApply -/
namespace Chowla02
open Polynomial Finset
open scoped BigOperators Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
  {t : ℕ} [Fintype (V3 t)]

noncomputable def diffRow (x : (P : S) → AdjoinRoot P.val) (a : V3 t) : ℝ :=
  ∏ P : S, (quadraticChar (AdjoinRoot P.val) (x P + AdjoinRoot.mk P.val a.val) : ℝ)

noncomputable def diffShift (L : J → H →+ V3 t) (h : J → H)
    (P : S) (j : J) : AdjoinRoot P.val := AdjoinRoot.mk P.val (L j (h j)).val

omit [DecidableEq J] [Fintype H] in
theorem diffGrid_eq (L : J → H →+ V3 t) (h : J → H) (x : (P : S) → AdjoinRoot P.val) :
    (𝔼 a : V3 t, diffGrid L univ (diffRow S x) h a) =
      ((3:ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x := by
  rw [expect_eq_sum_div_card, card_univ, degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul]
  apply congrArg ((3^t:ℝ)⁻¹ * ·)
  refine sum_congr rfl fun a _ => ?_
  rw [diffGrid, powerset_univ]
  unfold diffRow
  rw [prod_comm]
  refine prod_congr rfl fun P _ => prod_congr rfl fun I _ => ?_
  simp only [Submodule.coe_add, Submodule.coe_sum, map_add, map_sum, diffShift]

theorem diffApply [Nonempty J] (L : J → H →+ V3 t)
    (g : J → V3 t → ℂ) (χ : AddChar (V3 t) ℂ) (x : (P : S) → AdjoinRoot P.val)
    (hg : ∀ j v, ‖g j v‖ ≤ 1) (hp : ∀ j v a, g j (v+L j a) = g j v) :
    ‖𝔼 v : V3 t, χ v * ((∏ j, g j v) * (diffRow S x v : ℂ))‖^(2^Fintype.card J) ≤
      𝔼 h : J → H, |((3:ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x| := by
  have ha := diffFull L univ g (diffRow S x) χ univ_nonempty hg hp
  simpa only [card_univ, diffMean, diffGrid_eq] using ha

end Chowla02

/- Local source credit: Chowla02, Task02Difference.lean. The proof text is included here. -/
