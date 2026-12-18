import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseMoments
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/- Task02Difference -/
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

/- Task02Shifted -/
/- DiffEnergy -/
namespace Chowla02
open Finset
open scoped BigOperators

/-- Remove the exceptional shifts at their density cost. The remaining
mean is bounded by one of its summands, so the complete moment estimate
can be used before taking roots. This includes the case B = univ. -/
theorem diffEnergy {X Y H : Type} [Fintype H] [Nonempty H] [Fintype Y] [DecidableEq Y]
    (T : Finset X) (p : X → Y) (B : Finset H) (U : X → ℝ) (F : H → Y → ℝ)
    (j r : ℕ) (hr : 0 < r)
    (hU : ∀ x ∈ T, U x ^ (2^j) ≤ 𝔼 h, |F h (p x)|)
    (hB : ∀ h ∈ B, ∀ x ∈ T, |F h (p x)| ≤ 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ h, h ∉ B → (∑ y, |F h y|^(2*r)) ≤ M) :
    (max 0 ((∑ x ∈ T, U x ^ (2^j)) - (B.card : ℝ) / Fintype.card H * T.card))^(2*r) ≤
      (T.card : ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card : ℝ) * M := by
  classical
  let G (h : H) := if h ∈ B then 0 else ∑ x ∈ T, |F h (p x)|
  let E (h : H) := if h ∈ B then (T.card : ℝ) else 0
  have hE : (𝔼 h, E h) = (B.card : ℝ) / Fintype.card H * T.card := by
    have he : (∑ h, E h) = ∑ _h ∈ B, (T.card : ℝ) :=
      Fintype.sum_ite_mem B (fun _ => (T.card : ℝ))
    rw [Fintype.expect_eq_sum_div_card, he, sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  have hmain : (∑ x ∈ T, U x ^ (2^j)) - (B.card : ℝ) / Fintype.card H * T.card ≤
      𝔼 h, G h := by
    apply sub_le_iff_le_add.mpr
    rw [← hE, ← expect_add_distrib]
    refine (sum_le_sum hU).trans ?_
    rw [← expect_sum_comm univ T (fun h x => |F h (p x)|)]
    refine expect_le_expect fun h _ => ?_
    by_cases hb : h ∈ B
    · simp only [G, E, ite_eq_left hb, zero_add]
      simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_le_sum (hB h hb)
    · simp only [G, E, ite_eq_right hb, add_zero, le_refl]
  obtain ⟨h, _, hh⟩ := exists_le_of_le_expect univ_nonempty hmain
  have hn : 0 ≤ G h := by
    dsimp only [G]
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le hn hh) (2*r)).trans ?_
  by_cases hb : h ∈ B
  · simp only [G, ite_eq_left hb, zero_pow (by omega : 2*r ≠ 0)]
    positivity
  · simp only [G, ite_eq_right hb]
    exact (shortHolder_collision T p (F h) r hr).trans
      (mul_le_mul_of_nonneg_left (hg h hb) (by positivity))

end Chowla02

/- DiffPeriod -/
namespace Chowla02
open Polynomial

/-- A step of length W multiplied by Q fits into the length-t box. -/
theorem diffPeriod_degree (t W : ℕ) (Q : R3) (hQ : Q.natDegree + W ≤ t)
    (x : V3 W) : (Q*x.val).degree < ↑t := by
  by_cases h : Q = 0
  · simp [h]
  by_cases hx : x.val = 0
  · simp [hx]
  have hd := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero h hx), natDegree_mul h hx]
  omega

noncomputable def diffPeriod (t W : ℕ) (Q : R3) (hQ : Q.natDegree + W ≤ t) :
    V3 W →+ V3 t where
  toFun x := ⟨Q*x.val, mem_degreeLT.mpr (diffPeriod_degree t W Q hQ x)⟩
  map_zero' := Subtype.ext (mul_zero Q)
  map_add' x y := Subtype.ext (mul_add Q x.val y.val)

theorem diffPeriod_val (t W : ℕ) (Q : R3) (hQ : Q.natDegree + W ≤ t) (x : V3 W) :
    (diffPeriod t W Q hQ x).val = Q*x.val := rfl

/-- A factor depending only on the residue modulo Q is unchanged by
a period step, even after applying an arbitrary affine map. -/
theorem diffPeriod_invariant {t W : ℕ} {Q : R3} (hQ : Q.natDegree + W ≤ t)
    (G : R3 → ℂ) (hG : ∀ x y, Q ∣ x-y → G x = G y)
    (w b : R3) (a : V3 t) (z : V3 W) :
    G (w + (a + diffPeriod t W Q hQ z).val*b) = G (w + a.val*b) := by
  apply hG
  refine ⟨z.val*b, ?_⟩
  rw [Submodule.coe_add, diffPeriod_val]
  ring

noncomputable def diffAdd (m t : ℕ) (b : V3 (m-t)) : V3 t →+ V3 m where
  toFun a := shortMul m t a b
  map_zero' := Subtype.ext (zero_mul b.val)
  map_add' a a' := Subtype.ext (add_mul a.val a'.val b.val)

theorem diffAdd_apply (m t : ℕ) (b : V3 (m-t)) (a : V3 t) :
    diffAdd m t b a = shortMul m t a b := rfl

theorem diffAdd_val (m t : ℕ) (b : V3 (m-t)) (a : V3 t) :
    (diffAdd m t b a).val = a.val*b.val := rfl

end Chowla02

/- DiffBridge -/
namespace Chowla02
open Polynomial Finset
open scoped BigOperators Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J H : Type} [Fintype J] [DecidableEq J] [AddCommGroup H] [Fintype H]
  {t : ℕ} [Fintype (V3 t)]

omit [Fintype (V3 t)] in
theorem diffRow_bound (x : (P : S) → AdjoinRoot P.val) (v : V3 t) :
    |diffRow S x v| ≤ 1 := by
  rw [diffRow, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun P _ => ?_)
  by_cases hz : x P + AdjoinRoot.mk P.val v.val = 0
  · simp [hz]
  · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]

omit [DecidableEq J] [Fintype H] in
theorem diffGrid_bound (L : J → H →+ V3 t) (h : J → H) (x : (P : S) → AdjoinRoot P.val) :
    |((3:ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x| ≤ 1 := by
  rw [← diffGrid_eq, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [Real.norm_eq_abs]
  exact diffGrid_abs_le_one _ _ _ _ _ (diffRow_bound S x)

/-- For good directions use the complete moment. All remaining
directions are paid for once, before taking the moment. -/
theorem diffBridge {X : Type} (T : Finset X)
    (p : X → (P : S) → AdjoinRoot P.val) (L : J → H →+ V3 t)
    (B : Finset (J → H)) (U : X → ℝ) (r W : ℕ) (hr : 0 < r)
    (hS : ∀ P ∈ S, P.Monic) (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S,P).natDegree ≤ 2*r*W)
    (hU : ∀ z ∈ T, U z^(2^Fintype.card J) ≤
      𝔼 h : J → H, |((3:ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) (p z)|)
    (hg : ∀ h, h ∉ B → ∀ P : S, Function.Injective (fun I : Finset J =>
      ∑ j ∈ I, diffShift S L h P j)) :
    (max 0 ((∑ z ∈ T, U z^(2^Fintype.card J)) -
      (B.card:ℝ)/Fintype.card (J → H) * T.card))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card:ℝ) *
        (((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) *
          Real.sqrt ((3:ℝ)^(∏ P ∈ S,P).natDegree)) := by
  exact diffEnergy T p B U (fun h x => ((3:ℝ)^t)⁻¹ * diffMomentSum S t (diffShift S L h) x)
    (Fintype.card J) r hr hU (fun h _ z _ => diffGrid_bound S L h (p z))
    (by positivity) (fun h hh => diffMoment_normalized S t r W (diffShift S L h)
      (hg h hh) hS hWt hWP hdeg)

end Chowla02

/- DiffPhysical -/
namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {t W : ℕ} [Fintype (V3 t)] [Fintype (V3 W)]

noncomputable def diffBad (W : ℕ) [Fintype (V3 W)] (Q : J → R3) :=
  univ.filter fun h : J → V3 W => ∃ P ∈ S, ¬ Function.Injective (fun I : Finset J =>
    ∑ j ∈ I, AdjoinRoot.mk P (Q j * (h j).val))

noncomputable def diffInner (t : ℕ) [Fintype (V3 t)] (c : R3) (G : J → R3 → ℂ)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (z : R3 × R3) : ℝ :=
  ‖𝔼 a : V3 t, χ z a * ((∏ j, G j (z.1+a.val*z.2)) *
    (diffRow S (shortResidue S c z) a : ℂ))‖

/-- Uniform even when the additive twist and the periodic factors are
evaluated at different affine inputs for different multipliers. -/
theorem diffPhysical (T : Finset (R3 × R3)) (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (c : R3) (r : ℕ) (hr : 0 < r)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hb : ∀ z ∈ T, ∀ P ∈ S, ¬ P ∣ z.2)
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hdeg : (∏ P ∈ S,P).natDegree ≤ 2*r*W) :
    (max 0 ((∑ z ∈ T, diffInner S t c G χ z^(2^Fintype.card J)) -
      ((diffBad S W Q).card:ℝ)/Fintype.card (J → V3 W) * T.card))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * ((shortCollisions (∏ P ∈ S,P) c T).card:ℝ) *
        (((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) *
          Real.sqrt ((3:ℝ)^(∏ P ∈ S,P).natDegree)) := by
  let L (j : J) := diffPeriod t W (Q j) (hQ j)
  rw [← shortResidue_collisions hS hb]
  refine diffBridge S T (shortResidue S c) L (diffBad S W Q) (diffInner S t c G χ)
    r W hr (fun P h => (hS P h).1) hWt hWP hdeg ?_ ?_
  · intro z _
    exact diffApply S L (fun j a => G j (z.1+a.val*z.2)) (χ z) (shortResidue S c z)
      (fun j a => hG j _) (fun j => diffPeriod_invariant (hQ j) (G j) (hp j) z.1 z.2)
  · intro h hh P
    by_contra he
    exact hh (mem_filter.mpr ⟨mem_univ _, P.val, P.property, he⟩)

end Chowla02

/- Task02Periodic -/
/- DiffCost -/
namespace Chowla02

variable {m t W d r s : ℕ}

/-- Both ends of the modulus window leave room for the rounded exponents,
including when the excess length m + (m - t) - d is truncated to zero. -/
theorem diffDegreeBudget (ht : t ≤ m) (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m) :
    W/4 + (m+(m-t)-d) + (W/8+W/8) + (d+1)/2 ≤ m+(m-t) := by
  omega

theorem diffCost (hr : 0 < r) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ d) (hu : d+2*t+W ≤ 4*m)
    {K : ℝ} (hk : 0 ≤ K) (hc : ((2:ℝ)^s+1)*K ≤ 3^(W/8)) :
    ((3:ℝ)^(W/(8*r)))^(2*r) *
      (3^(m+(m-t)-d) * (2^s+3^(m/(4*r))) * K * Real.sqrt (3^d)) ≤
      3^m * 3^(m-t) := by
  have he : m/(4*r) ≤ W/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2 * (m/(4*r) * (4*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  have hd : ((2:ℝ)^s+3^(m/(4*r))) * K ≤ 3^(W/8+W/8) := by
    have hi : (1:ℝ) ≤ 3^(W/8) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ ((2:ℝ)^s*3^(W/8)+3^(W/8)) * K := mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (by positivity) hi)
          (pow_le_pow_right₀ (by norm_num) he)) hk
      _ = ((2:ℝ)^s+1)*K * 3^(W/8) := by ring
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₁ : ((3:ℝ)^(W/(8*r)))^(2*r) ≤ 3^(W/4) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [Nat.mul_assoc, show 2*r*4 = 8*r by ring]
    exact Nat.div_mul_le_self _ _
  have h₂ := shortSqrt (d := d) (a := (d+1)/2) (by omega)
  rw [mul_assoc (3^(m+(m-t)-d) : ℝ) (2^s+3^(m/(4*r)))]
  refine (mul_le_mul h₁ (mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
    h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := diffDegreeBudget ht hl hu; omega)

end Chowla02

/- DiffNormalize -/
namespace Chowla02

/-- Normalize the collision and complete moment estimate against the original
pair count. No division by the good pair count or the scaling factor is needed. -/
theorem diffNormalize {A Z U ρ C M E F N : ℝ} {p : ℕ}
    (ha : 0 < A) (hz : 0 ≤ Z) (hr : 0 ≤ ρ) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hN : 0 ≤ N) (hna : N ≤ A) (hp : 2 ≤ p) (hF : 0 ≤ F) (hco : C ≤ A*F)
    (he : Z^p * (F*M) ≤ A) (he' : ρ*Z ≤ E)
    (h : (max 0 (U-ρ*N))^p ≤ N^(p-2)*C*M) : U*Z ≤ (E+1)*A := by
  have hx : max 0 (U-ρ*N)*Z ≤ A := by
    apply le_of_pow_le_pow_left₀ (by omega : p ≠ 0) ha.le
    rw [mul_pow]
    calc
      _ ≤ N^(p-2)*C*M*Z^p := mul_le_mul_of_nonneg_right h (pow_nonneg hz _)
      _ ≤ A^(p-2)*(A*F)*M*Z^p := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
        apply mul_le_mul_of_nonneg_right _ hm
        exact mul_le_mul (pow_le_pow_left₀ hN hna _) hco hc (by positivity)
      _ = A^(p-2)*A*(Z^p*(F*M)) := by ring
      _ ≤ A^(p-2)*A*A := mul_le_mul le_rfl he
        (mul_nonneg (pow_nonneg hz _) (mul_nonneg hF hm)) (by positivity)
      _ = A^p := by rw [← pow_succ, ← pow_succ, show p-2+1+1 = p by omega]
  have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (U-ρ*N)) hz).trans hx
  have hb : ρ*Z*N ≤ E*A := mul_le_mul he' hna hN ((mul_nonneg hr hz).trans he')
  linarith only [hu, hb]

end Chowla02

/- DiffTop -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

noncomputable def diffPairs (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 (m-t))]
    (S : Finset R3) : Finset (R3 × R3) :=
  shortGoodPairs m t (⊤ : Submodule (ZMod 3) (V3 (m-t))) S

theorem diffTop_card (n : ℕ) [Fintype (V3 n)] :
    Fintype.card (⊤ : Submodule (ZMod 3) (V3 n)) = 3^n := by
  let e : (⊤ : Submodule (ZMod 3) (V3 n)) ≃ V3 n :=
    ⟨fun x => x.val, fun x => ⟨x,Submodule.mem_top⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (degreeLT_card_three n)

theorem diffPairs_card (m t : ℕ) [Fintype (V3 m)] [Fintype (V3 (m-t))] (S : Finset R3) :
    ((diffPairs m t S).card : ℝ) ≤ (3:ℝ)^m * 3^(m-t) := by
  have h := shortGoodPairs_card m t (⊤ : Submodule (ZMod 3) (V3 (m-t))) S
  rw [diffTop_card] at h
  unfold diffPairs
  exact_mod_cast h

/-- The full multiplier space permits the collision bound at divisor
parameter 4r, by applying the short estimate with parameter 2r. -/
theorem diffPairs_collision {S : Finset R3} {m r : ℕ} (t : ℕ)
    [Fintype (V3 m)] [Fintype (V3 (m-t))]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty) (hr : 0 < r)
    (hn : divThreshold 2 (4*r) ≤ m) (c : R3) :
    ((shortCollisions (∏ P ∈ S,P) c (diffPairs m t S)).card : ℝ) ≤
      (3:ℝ)^m * 3^(m-t) * (3^(m+(m-t)-(∏ P ∈ S,P).natDegree) *
        (2^S.card + 3^(m/(4*r)))) := by
  have he : 2*(2*r) = 4*r := by omega
  have h := shortMod_collision (m := m) (t := t) (r := 2*r) hS hne (by omega)
    (by rw [he]; exact hn) (⊤ : Submodule (ZMod 3) (V3 (m-t))) c
  rw [diffTop_card, he, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end Chowla02

/- DiffBudget -/
namespace Chowla02
open Finset Polynomial
open scoped BigOperators Classical

variable {J : Type} [Fintype J] [DecidableEq J] {W t m r : ℕ}
  [Fintype (V3 W)] (S : Finset R3)

theorem diffBad_ratio (Q : J → R3)
    (hS : ∀ P ∈ S, Irreducible P) (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWP : ∀ P ∈ S, W ≤ P.natDegree) (r : ℕ) :
    ((diffBad S W Q).card:ℝ)/Fintype.card (J → V3 W) * 3^(W/(8*r)) ≤
      (S.card:ℝ)*4^Fintype.card J := by
  have hh : ((diffBad S W Q).card:ℝ) * 3^W ≤
      (S.card:ℝ)*(4^Fintype.card J * Fintype.card (J → V3 W)) := by
    unfold diffBad
    exact_mod_cast diffCollision_union W hS Q hq le_rfl hWP
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (J → V3 W)),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    (Nat.div_le_self _ _)) (Nat.cast_nonneg _)).trans hh

variable [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Nonempty J] [Fintype (V3 t)] [Fintype (V3 m)] [Fintype (V3 (m-t))]

theorem diffPower (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : (R3 × R3) → AddChar (V3 t) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (ht : t ≤ m)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      3^(W/8)) :
    (∑ z ∈ diffPairs m t S, diffInner S t c G χ z^(2^Fintype.card J)) * 3^(W/(8*r)) ≤
      (S.card*4^Fintype.card J+1:ℝ) * (3^m * 3^(m-t)) := by
  let T := diffPairs m t S
  have hs (z) (hz : z ∈ T) := shortGood_unit z hz
  have hd : (∏ P ∈ S,P).natDegree ≤ 2*r*W := by rw [mul_assoc]; omega
  have h := diffPhysical S T Q hQ G hG hp χ c r hr hS hs hWt hWP hd
  have hc' := diffCost hr hm ht hl hu (by positivity) hc
  have hE := diffBad_ratio S Q (fun P hP => (hS P hP).2) hq hWP r
  refine diffNormalize (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (diffPairs_card m t S) (by omega) (by positivity)
    (diffPairs_collision t hS hne hr hn c) ?_ hE h
  simpa only [mul_assoc] using hc'

end Chowla02

/- DiffRoot -/
namespace Chowla02
open Finset

/-- Pass a power saving from a nonnegative moment to the first moment.
The estimate also holds when T is empty or the size bound N vanishes. -/
theorem diffRoot {X : Type} (T : Finset X) (U : X → ℝ) {N E : ℝ} {p k : ℕ}
    (hU : ∀ x ∈ T, 0 ≤ U x) (hp : 0 < p) (he : 1 ≤ E) (hn : (T.card:ℝ) ≤ N)
    (h : (∑ x ∈ T, U x^p)*(3:ℝ)^k ≤ E*N) :
    (∑ x ∈ T, U x)*(3:ℝ)^(k/p) ≤ E*N := by
  have hc : (T.card : ℝ) ≤ E*N :=
    hn.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hn) he)
  have hj := pow_sum_le_card_mul_sum_pow (s := T) (f := U) hU (p-1)
  rw [Nat.sub_add_cancel hp] at hj
  apply le_of_pow_le_pow_left₀ hp.ne' ((Nat.cast_nonneg _).trans hc)
  rw [mul_pow, ← pow_mul]
  have hz : (3:ℝ)^(k/p*p) ≤ 3^k :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self k p)
  refine (mul_le_mul_of_nonneg_left hz (pow_nonneg (sum_nonneg hU) p)).trans ?_
  refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (3:ℝ)^k)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (T.card:ℝ)^(p-1))).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
    ((Nat.cast_nonneg _).trans hc)).trans_eq ?_
  rw [← pow_succ, Nat.sub_add_cancel hp]

end Chowla02

/- DiffInput -/
namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

variable {J : Type} [Fintype J] {m t : ℕ}

noncomputable def diffTwist (t : ℕ) (χ : AddChar (V3 m) ℂ) (z : R3 × R3) :
    AddChar (V3 t) ℂ :=
  if h : z.2 ∈ V3 (m-t) then χ.compAddMonoidHom (diffAdd m t ⟨z.2,h⟩) else 0

theorem diffTwist_apply (χ : AddChar (V3 m) ℂ) (w : V3 m) (b : V3 (m-t)) (a : V3 t) :
    diffTwist t χ (w.val,b.val) a = χ (shortMul m t a b) := by
  rw [diffTwist, dite_eq_left b.property]
  rfl

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

noncomputable def diffWeighted (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (w : V3 m) : ℂ :=
  χ w * ((∏ j, G j w.val) * shortSingle S c w)

theorem diffWeighted_unit [Fintype (V3 m)] (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1) (w : V3 m) :
    ‖diffWeighted S c G χ w‖ ≤ 1 := by
  rw [diffWeighted, norm_mul, χ.norm_apply, one_mul, norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (shortSingle_bound S c w)
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hG j _

theorem diffWeighted_shift [Fintype (V3 m)] [Fintype (V3 t)] (c : R3) (G : J → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (w : V3 m) (b : V3 (m-t)) (hb : ∀ P ∈ S, ¬P ∣ b.val) :
    ‖∑ a : V3 t, diffWeighted S c G χ (w + shortMul m t a b)‖ =
      (3:ℝ)^t * diffInner S t c G (diffTwist t χ) (w.val,b.val) := by
  have h (P : S) : AdjoinRoot.mk P.val b.val ≠ 0 :=
    fun he => hb P.val P.property (AdjoinRoot.mk_eq_zero.mp he)
  let K : ℝ := ∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val b.val) : ℝ)
  have hk : |K| = 1 := by
    unfold K
    rw [Finset.abs_prod]
    exact prod_eq_one fun P _ => by simpa only [pow_one] using shortRatio_unit (h P) 1
  let F (a : V3 t) := diffTwist t χ (w.val,b.val) a *
    ((∏ j, G j (w.val+a.val*b.val)) * (diffRow S (shortResidue S c (w.val,b.val)) a : ℂ))
  have hh (a : V3 t) : diffWeighted S c G χ (w+shortMul m t a b) = χ w * K * F a := by
    simp only [F, diffTwist_apply, diffWeighted, χ.map_add_eq_mul,
      Submodule.coe_add, shortSingle, shortMul]
    simp_rw [fun P : S => shortRatio_term (h P) w.val a.val c, Int.cast_mul,
      prod_mul_distrib, Complex.ofReal_mul]
    unfold K diffRow shortResidue
    ac_rfl
  simp_rw [hh]
  rw [← mul_sum, norm_mul, norm_mul, χ.norm_apply, Complex.norm_real, Real.norm_eq_abs,
    hk, one_mul, one_mul]
  change ‖∑ a, F a‖ = (3:ℝ)^t * ‖𝔼 a, F a‖
  rw [expect_eq_sum_div_card, norm_div, Complex.norm_natCast, card_univ, degreeLT_card_three,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity : (3:ℝ)^t ≠ 0)]

end Chowla02

/- DiffOuter -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Remove the common amplification factors after estimating the good
and exceptional multiplier contributions separately. -/
theorem diffOuter_algebra {A B M Z F U D E S : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hm : 0 ≤ M) (hz : 0 ≤ Z)
    (ht : A*B*F ≤ A*U + M*A*D) (hs : U*Z ≤ E*(M*B)) (hd : D*Z ≤ S*B) :
    F*Z ≤ (E+S)*M := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    A*B*(F*Z) = A*B*F*Z := (mul_assoc _ _ _).symm
    _ ≤ (A*U + M*A*D)*Z := mul_le_mul_of_nonneg_right ht hz
    _ = A*(U*Z) + M*A*(D*Z) := by rw [add_mul, mul_assoc, mul_assoc (M*A)]
    _ ≤ A*(E*(M*B)) + M*A*(S*B) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hs ha.le)
        (mul_le_mul_of_nonneg_left hd (mul_nonneg hm ha.le))
    _ = A*B*((E+S)*M) := by ring

/-- For the full multiplier box the exceptional set costs one factor
of the number of moduli, without any codimension loss. -/
theorem diffOuter {m t W k : ℕ} [Fintype (V3 m)] [Fintype (V3 t)] [Fintype (V3 (m-t))]
    (S : Finset R3) (hS : ∀ P ∈ S, P ≠ 0 ∧ W ≤ P.natDegree)
    (hw : W ≤ m-t) (hk : k ≤ W) (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    (U : R3 × R3 → ℝ)
    (he : ∀ (w : V3 m) (b : V3 (m-t)), (∀ P ∈ S, ¬P ∣ b.val) →
      ‖∑ a : V3 t, f (w + shortMul m t a b)‖ = (3:ℝ)^t * U (w.val,b.val))
    {E : ℝ} (hs : (∑ z ∈ diffPairs m t S, U z)*(3:ℝ)^k ≤ E*(3^m*3^(m-t))) :
    ‖∑ w, f w‖*(3:ℝ)^k ≤ (E+S.card)*3^m := by
  let B := (⊤ : Submodule (ZMod 3) (V3 (m-t)))
  have hc : (Fintype.card B : ℝ) = 3^(m-t) := by
    exact_mod_cast diffTop_card (m-t)
  have hd : ((shortBad m t B S).card:ℝ) * 3^k ≤ (S.card:ℝ) * 3^(m-t) := by
    have hn : (shortBad m t B S).card * 3^k ≤ S.card * Fintype.card B :=
      shortBad_card (m := m-t) (t := 0) (j := k) (Nat.zero_le _) (Nat.zero_le _)
        (hk.trans hw) B (diffTop_card (m-t)).ge
        (fun P hp => ⟨(hS P hp).1, hk.trans (hS P hp).2⟩)
    rw [← hc]
    exact_mod_cast hn
  have hg : (∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B S,
      ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖) =
      (3:ℝ)^t * ∑ z ∈ diffPairs m t S, U z := by
    rw [diffPairs, shortGoodPairs_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b hb => he w b.val ?_
    intro P hp hv
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,P,hp,hv⟩)
  have ht := shortTriangle (t := t) (0 : AddChar (V3 m) ℂ) B
    (fun _ _ _ _ _ => rfl) f hf S
  simp only [AddChar.zero_apply, one_mul] at ht
  rw [hg, hc] at ht
  exact diffOuter_algebra (by positivity) (by positivity) (by positivity) (by positivity) ht hs hd

end Chowla02

/- DiffSave -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (V3 m)]

/-- Periodic weights and any additive twist. The T-shifts are averaged on
the whole box and the moment saving is divided by the number of vertices. -/
theorem diffSave (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hn : divThreshold 2 (4*r) ≤ m) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m)
    (hc : ((2:ℝ)^S.card + 1) *
      ((S.card:ℝ)*((r:ℝ)*3^Fintype.card J)^(2*r)+(33*(r:ℝ)*2^Fintype.card J)^S.card) ≤
      3^(W/8)) :
    ‖∑ w : V3 m, diffWeighted S c G χ w‖ * 3^(W/(8*r)/2^Fintype.card J) ≤
      (S.card*4^Fintype.card J+1+S.card:ℝ) * 3^m := by
  let _ := boxFintype t
  let _ := boxFintype W
  let _ := boxFintype (m-t)
  have ht : t ≤ m := by
    by_cases hz : W = 0
    · rw [hz, mul_zero] at hm
      omega
    omega
  have h := diffPower S Q hQ G hG hp (diffTwist t χ) c hS hne hq hWt hWP hr hn hm ht hl hu hc
  have h₁ := diffRoot (diffPairs m t S) (diffInner S t c G (diffTwist t χ))
    (fun _ _ => norm_nonneg _) (by positivity)
    (by exact le_add_of_nonneg_left (by positivity)) (diffPairs_card m t S) h
  exact diffOuter S (fun P hP => ⟨(hS P hP).1.ne_zero,hWP P hP⟩) hw
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)) (diffWeighted S c G χ)
    (diffWeighted_unit S c G χ hG) _ (diffWeighted_shift S c G χ) h₁

end Chowla02

/- DiffFixed -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

/-- Uniform in every family with at most j periodic factors. -/
def diffLimit (r j : ℕ) : ℕ := max (divThreshold 2 (4*r))
  ((2^(2*r)+1)*(2*r*(r*3^j)^(2*r)+(33*r*2^j)^(2*r)))

noncomputable def diffConstant (r j : ℕ) : ℝ :=
  (2*r:ℝ)*4^j + 1 + 2*r + 3^(diffLimit r j)

theorem diffConstant_pos (r j : ℕ) : 0 < diffConstant r j := by
  unfold diffConstant
  positivity

theorem diffLimit_cost {r j k s W : ℕ} (hr : 0 < r) (hk : k ≤ j) (hs : s ≤ 2*r)
    (h : diffLimit r j ≤ W/8) :
    ((2:ℝ)^s+1)*(s*((r:ℝ)*3^k)^(2*r)+(33*(r:ℝ)*2^k)^s) ≤ 3^(W/8) := by
  have hc : (2^s+1)*(s*(r*3^k)^(2*r)+(33*r*2^k)^s) ≤ (3:ℕ)^(W/8) := by
    have ht : (2^(2*r)+1)*(2*r*(r*3^j)^(2*r)+(33*r*2^j)^(2*r)) ≤ W/8 :=
      (le_max_right _ _).trans h
    refine le_trans ?_ (ht.trans (Nat.lt_pow_self (by decide : 1 < 3)).le)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hs) _)
      (Nat.add_le_add (Nat.mul_le_mul hs (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) _))
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) _).trans
          (Nat.pow_le_pow_right (by positivity) hs)))
  exact_mod_cast hc


theorem diffFixedExponent {m W r : ℕ} (hr : 0 < r) (hm : 2*m ≤ r*W) :
    m/(4*r*r) ≤ W/(8*r) ∧ W/(8*r) ≤ W/8 := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*r)).mpr
    apply (Nat.mul_le_mul_right_iff hr).mp
    calc
      _ = 2*(m/(4*r*r)*(4*r*r)) := by ring
      _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ W*r := hm.trans_eq (Nat.mul_comm _ _)
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    exact (Nat.mul_le_mul_left _ (show 8 ≤ 8*r by omega)).trans
      (Nat.div_mul_le_self _ _)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {W t m r : ℕ}
  (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  [Fintype (V3 m)]

/-- The bound now depends just on the moment order and an upper bound on
the number of blocks. This also covers the entire finite initial range. -/
theorem diffFixedBound {j : ℕ} (hj : Fintype.card J ≤ j) (Q : J → R3)
    (hQ : ∀ j, (Q j).natDegree + W ≤ t)
    (G : J → R3 → ℂ) (hG : ∀ j x, ‖G j x‖ ≤ 1)
    (hp : ∀ j x y, Q j ∣ x-y → G j x = G j y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (hWt : W ≤ t) (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : W ≤ m-t)
    (hl : W ≤ (∏ P ∈ S,P).natDegree) (hu : (∏ P ∈ S,P).natDegree+2*t+W ≤ 4*m) :
    ‖∑ w : V3 m, diffWeighted S c G χ w‖ * 3^(m/(4*r*r)/2^j) ≤
      diffConstant r j * 3^m := by
  by_cases h : m/(4*r*r) ≤ diffLimit r j
  · have hu' : ‖∑ w : V3 m, diffWeighted S c G χ w‖ ≤ (3:ℝ)^m := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun w _ => diffWeighted_unit S c G χ hG w)).trans ?_
      rw [sum_const, card_univ, degreeLT_card_three, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm (diffConstant r j)]
    refine mul_le_mul hu' ?_ (by positivity) (by positivity)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) ((Nat.div_le_self _ _).trans h)).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨he,he'⟩ := diffFixedExponent hr hm
  have hn : divThreshold 2 (4*r) ≤ m :=
    (le_max_left _ _).trans ((le_of_not_ge h).trans (Nat.div_le_self _ _))
  have ht : diffLimit r j < W/8 := (lt_of_not_ge h).trans_le (he.trans he')
  have hs : S.card ≤ 2*r := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < W)).mp
    calc
      _ = ∑ _P ∈ S, W := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum fun P hP => hWP P hP
      _ = (∏ P ∈ S, P).natDegree :=
        (natDegree_prod S (fun P => P) (fun P hp' => (hS P hp').1.ne_zero)).symm
      _ ≤ 2*(r*W) := by omega
      _ = 2*r*W := by ring
  have hex : m/(4*r*r)/2^j ≤ W/(8*r)/2^Fintype.card J := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^Fintype.card J)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans
      ((Nat.div_mul_le_self _ _).trans he)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hex)
    (norm_nonneg _)).trans ?_
  refine (diffSave S Q hQ G hG hp χ c hS hne hq hWt hWP hr hn hm hw hl hu
    (diffLimit_cost hr hj hs ht.le)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs' : (S.card:ℝ) ≤ 2*r := by exact_mod_cast hs
  have ha : (4:ℝ)^Fintype.card J ≤ 4^j := pow_le_pow_right₀ (by norm_num) hj
  exact (add_le_add (add_le_add_left (mul_le_mul hs' ha (by positivity) (by positivity)) 1)
    hs').trans (le_add_of_nonneg_right (by positivity))

end Chowla02

/- Task02Grouped -/
/- DiffGroup -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Keep at least one block for differencing, even for an empty family of factors. -/
theorem diffGroup_pack {W k : ℕ} (hW : 0 < W) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W) :
    ∃ C : Finset (Finset R3), C.Nonempty ∧ C.card ≤ k+1 ∧ C.biUnion id = T ∧
      Set.PairwiseDisjoint (↑C : Set (Finset R3)) id ∧
      (∀ U ∈ C, (∑ P ∈ U, P.natDegree) ≤ 2*W) := by
  by_cases hT : T = ∅
  · subst T
    exact ⟨{∅}, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨C,hcov,hdis,hdeg,hcard⟩ := diffPack hW T hd
  have hn : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, biUnion_empty] at hcov
    exact hT hcov.symm
  have hk : (∑ P ∈ T, P.natDegree)/W ≤ k :=
    (Nat.div_le_div_right ht).trans_eq (Nat.mul_div_cancel _ hW)
  exact ⟨C,hn,hcard.trans (Nat.add_le_add_right hk 1),hcov,hdis,hdeg⟩

/-- Group periodic factors into bounded-degree blocks while preserving the
pointwise product, the unit bound, coprimality and product periods. -/
theorem diffGroup {W k : ℕ} (hW : 0 < W) (S T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y) :
    ∃ C : Finset (Finset R3), C.Nonempty ∧ C.card ≤ k+1 ∧
      (∀ U : C, (∏ P ∈ U.val,P).natDegree + W ≤ 3*W) ∧
      (∀ P ∈ S, ∀ U : C, IsCoprime P (∏ Q ∈ U.val,Q)) ∧
      (∀ U : C, ∀ x, ‖∏ P ∈ U.val, F P x‖ ≤ 1) ∧
      (∀ U : C, ∀ x y, (∏ P ∈ U.val, P) ∣ x-y →
        (∏ P ∈ U.val,F P x) = ∏ P ∈ U.val,F P y) ∧
      (∀ x, (∏ U : C, ∏ P ∈ U.val, F P x) = ∏ P ∈ T, F P x) := by
  obtain ⟨C,hn,hcard,hcov,hdis,hdeg⟩ := diffGroup_pack hW T hd ht
  have hsub (U : C) : U.val ⊆ T := by
    intro P hP
    rw [← hcov]
    exact mem_biUnion.mpr ⟨U.val,U.property,hP⟩
  refine ⟨C,hn,hcard,?_,?_,?_,?_,?_⟩
  · intro U
    have h := (natDegree_prod_le U.val (fun P => P)).trans (hdeg _ U.property)
    omega
  · exact fun P hP U => IsCoprime.prod_right fun Q hQ => hcop P hP Q (hsub U hQ)
  · intro U x
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hP => hb P (hsub U hP) x
  · intro U x y h
    exact prod_congr rfl fun P hP =>
      hp P (hsub U hP) x y ((dvd_prod_of_mem (fun Q => Q) hP).trans h)
  · intro x
    refine (prod_coe_sort C (fun U => ∏ P ∈ U, F P x)).trans ?_
    rw [← hcov, prod_biUnion hdis]
    rfl

end Chowla02

/- DiffGrouped -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W k r : ℕ} [Fintype (V3 m)]

noncomputable def weightedRow (T : Finset R3) (F : R3 → R3 → ℂ)
    (χ : AddChar (V3 m) ℂ) (c : R3) (w : V3 m) : ℂ :=
  χ w * ((∏ P ∈ T, F P w.val) * shortSingle S c w)

/-- An arbitrary number of small periodic factors is allowed. The number
of stages depends on their total degree budget, including the empty case. -/
theorem diffGrouped (hW : 0 < W) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ W) (ht : (∑ P ∈ T,P.natDegree) ≤ k*W)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*W ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+7*W ≤ 4*m) :
    ‖∑ w : V3 m, weightedRow S T F χ c w‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hW S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : R3 => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have h := diffFixedBound S hj (fun U : C => ∏ P ∈ U.val, P) hdeg
    (fun U : C => fun x => ∏ P ∈ U.val, F P x) hb' hp' χ c hS hne hcop' (by omega)
    hWP hr hm (by omega) hl (by omega)
  simpa only [diffWeighted, weightedRow, hprod] using h

end Chowla02

/- Task02Witness -/
/- WitnessSimple -/
namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid

variable {S : Finset R3} {A : R3}

/-- A squarefree witness of degree greater than half the degree of A
contains a prime which occurs only once in A. -/
theorem witnessSimple (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (ha : A ≠ 0)
    (hd : (∏ P ∈ S, P) ∣ A) (hlt : A.natDegree < 2*(∏ P ∈ S, P).natDegree) :
    ∃ P ∈ S, P ∣ A ∧ ¬ P^2 ∣ A := by
  have hc (P : R3) (hp : P ∈ S) (Q : R3) (hq : Q ∈ S) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨hpm,hpi⟩ := hS P hp
    obtain ⟨hqm,hqi⟩ := hS Q hq
    apply hpi.coprime_iff_not_dvd.mpr
    exact fun h => hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
  by_contra h
  have hs : (∏ P ∈ S, P)^2 ∣ A := by
    rw [← prod_pow]
    refine Finset.prod_dvd_of_coprime (fun P hp Q hq hn =>
      (hc P hp Q hq hn).pow_left.pow_right) ?_
    intro P hp
    by_contra hp2
    exact h ⟨P,hp,(dvd_prod_of_mem (fun Q => Q) hp).trans hd,hp2⟩
  have he := natDegree_le_of_dvd hs ha
  rw [natDegree_pow] at he
  exact hlt.not_ge he

theorem witnessSimple_count (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (ha : A ≠ 0)
    (hd : (∏ P ∈ S, P) ∣ A) (hlt : A.natDegree < 2*(∏ P ∈ S, P).natDegree) :
    ∃ P ∈ S, (normalizedFactors A).count P = 1 := by
  obtain ⟨P,hp,h₁,h₂⟩ := witnessSimple hS ha hd hlt
  obtain ⟨hpm,hpi⟩ := hS P hp
  exact ⟨P,hp,count_normalizedFactors_eq hpi hpm.normalize_eq_self (by rwa [pow_one]) h₂⟩

end Chowla02

/- WitnessWindow -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

variable {n d e r : ℕ} {M L p f g h : R3}

theorem Window.wideA_twice (H : Window n d e r) (he : M.natDegree = e)
    (hr : p.natDegree = r) (hf : f.natDegree = n-d) :
    (W (M*p) f).natDegree < 2*Window.wideA n d e r := by
  have hb := H.budget
  have hp := H.pos
  have ht := W_natDegree_le (M*p) f
  have hm : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hr.le
  unfold Window.wideA Window.a Window.v Window.Δ Window.s Window.m
  omega

theorem witness_ord_one {P A : R3} (ha : A ≠ 0) (hm : P.Monic) (hi : Irreducible P)
    (hd : P ∣ A) (h₂ : ¬ P^2 ∣ A) : FqtPellet.ord P A = 1 := by
  have hp := (mem_primes_iff ha).mpr ⟨hm,hi,hd⟩
  rw [FqtPellet.ord_vp ha hp]
  have hle := (pow_dvd_iff_le_vp hm hi ha 1).mp (by simpa only [pow_one] using hd)
  have hlt : ¬ 2 ≤ vp P A := fun hl => h₂ ((pow_dvd_iff_le_vp hm hi ha 2).mpr hl)
  omega

/-- The first witness always contributes a usable prime, even if there
are no large odd factors. Non-divisibility of the determinant separates
the two rows and also excludes divisors of M. -/
theorem witness_active (H : Window n d e r) (he : M.natDegree = e)
    (hi : Irreducible p) (hr : p.natDegree = r) (hf : f.natDegree = n-d)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (S : Finset R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r)
    (ha : (∏ P ∈ S,P).natDegree = Window.wideA n d e r)
    (hdiv : (∏ P ∈ S,P) ∣ W (M*p) f)
    (hc : IsCoprime (∏ P ∈ S,P) (W (p*(M*L)) h)) :
    ∃ P ∈ S, P ∈ FqtPellet.avoid (W (M*p) f) (M*p) ∧
      FqtPellet.ord P (W (M*p) f) = 1 ∧ ¬ P ∣ W (L*p) g ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
  have hlt := H.wideA_twice he hr hf
  rw [← ha] at hlt
  obtain ⟨P,hP,h₁,h₂⟩ := witnessSimple (fun P hP => ⟨(hS P hP).1,(hS P hP).2.1⟩) hz hdiv hlt
  obtain ⟨hm,hpi,hlo,hhi⟩ := hS P hP
  have hn : ¬ P ∣ W (p*(M*L)) h := fun hp => hpi.not_isUnit
    (hc.isUnit_of_dvd' (dvd_prod_of_mem (fun Q => Q) hP) hp)
  have hM : ¬ P ∣ M := by
    intro hp
    apply hn
    rw [witness_det p hd]
    exact dvd_sub ((dvd_pow hp (by decide : 2 ≠ 0)).mul_right _) (h₁.mul_left _)
  have hpp : ¬ P ∣ p := by
    intro hv
    have eq := natDegree_le_of_dvd (hpi.associated_of_dvd hi hv).symm.dvd hm.ne_zero
    have := H.pos
    omega
  refine ⟨P,hP,?_,witness_ord_one hz hm hpi h₁ h₂,
    fun hp => hn (common_support_dvd hd h₁ hp),hlo,hhi⟩
  exact mem_sel.mpr ⟨(mem_primes_iff hz).mpr ⟨hm,hpi,h₁⟩,
    fun hp => (hpi.prime.dvd_or_dvd hp).elim hM hpp⟩

end Chowla02

/- SmoothCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

/-- Each translation of the target can be lifted to a translation of
the source. Averaging the translated identity gives uniformity. -/
theorem smoothCRT_average {X Y : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] (g : X → Y)
    (hg : ∀ y : Y, ∃ z : X, ∀ x : X, g (x+z) = g x + y) (f : Y → ℝ) :
    (𝔼 x, f (g x)) = 𝔼 y, f y := by
  have ht (y : Y) : (𝔼 x, f (g x+y)) = 𝔼 x, f (g x) := by
    obtain ⟨z,hz⟩ := hg y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => congrArg f (hz x).symm
  have hu (x : X) : (𝔼 y, f (g x+y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (g x)) _ _ fun _ => rfl
  calc
    _ = 𝔼 y : Y, 𝔼 x, f (g x+y) := by simp_rw [ht]; rw [Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (g x+y) := expect_comm _ _ _
    _ = _ := by simp_rw [hu]; rw [Fintype.expect_const]

/-- At the degree of the product, injectivity and equality of cardinalities
give all residue tuples. A larger box contains this box. -/
theorem smoothCRT_surjective (S : Finset R3) [∀ P : S, Fintype (AdjoinRoot P.val)]
    {m : ℕ} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q : R3) (hq : ∀ P ∈ S, IsCoprime P Q) :
    Function.Surjective (fun x : V3 m => fun P : S => AdjoinRoot.mk P.val (Q*x.val)) := by
  let L := ∏ P ∈ S, P
  have hl : L.Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  let _ := boxFintype L.natDegree
  let g (x : V3 L.natDegree) (P : S) := AdjoinRoot.mk P.val (Q*x.val)
  have hi : Function.Injective g := by
    intro x y he
    have hu : L ∣ x.val-y.val := by
      apply varShared_prod_dvd hS
      intro P hp
      have h : Q*x.val - Q*y.val = Q*(x.val-y.val) := (mul_sub _ _ _).symm
      apply (hq P hp).dvd_mul_right_iff.mp
      rw [mul_comm, ← h]
      exact AdjoinRoot.mk_eq_mk.mp (congrFun he ⟨P,hp⟩)
    apply Subtype.ext
    by_contra hn
    exact shortLock_diff hl le_rfl
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp x.property))
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp y.property)) hn hu
  have hc : Fintype.card (V3 L.natDegree) = Fintype.card ((P : S) → AdjoinRoot P.val) := by
    rw [degreeLT_card_three, Fintype.card_pi]
    exact_mod_cast (shortOne_volume S (fun P hp => (hS P hp).1)).symm
  intro y
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩).surjective y
  have hm : x.val ∈ V3 m :=
    mem_degreeLT.mpr ((mem_degreeLT.mp x.property).trans_le (Nat.cast_le.mpr hd))
  exact ⟨⟨x.val,hm⟩,hx⟩

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)]
  {m : ℕ} [Fintype (V3 m)]

theorem smoothCRT [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q c : R3) (hq : ∀ P ∈ S, IsCoprime P Q)
    (f : ((P : S) → AdjoinRoot P.val) → ℝ) :
    (𝔼 x : V3 m, f (fun P => AdjoinRoot.mk P.val (Q*x.val+c))) = 𝔼 y, f y := by
  refine smoothCRT_average (fun x : V3 m => fun P : S => AdjoinRoot.mk P.val (Q*x.val+c)) ?_ f
  intro y
  obtain ⟨z,hz⟩ := smoothCRT_surjective S hS hd Q hq y
  refine ⟨z, fun x => ?_⟩
  funext P
  change AdjoinRoot.mk P.val (Q*(x.val+z.val)+c) = AdjoinRoot.mk P.val (Q*x.val+c) + y P
  rw [mul_add, add_right_comm, map_add, ← congrFun hz P]

theorem smoothCRTSteps [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    {J : Type} [Fintype J] [DecidableEq J]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q : J → R3)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (f : ((P : S) → J → AdjoinRoot P.val) → ℝ) :
    (𝔼 h : J → V3 m, f (fun P j => AdjoinRoot.mk P.val (Q j*(h j).val))) = 𝔼 y, f y := by
  refine smoothCRT_average
    (fun h : J → V3 m => fun (P : S) j => AdjoinRoot.mk P.val (Q j*(h j).val)) ?_ f
  intro y
  have hpre (j : J) : ∃ z : V3 m, ∀ P : S, AdjoinRoot.mk P.val (Q j*z.val) = y P j := by
    obtain ⟨z,hz⟩ := smoothCRT_surjective S hS hd (Q j) (fun P hp => hq P hp j) (fun P => y P j)
    exact ⟨z,congrFun hz⟩
  choose z hz using hpre
  refine ⟨z, fun x => ?_⟩
  funext P j
  change AdjoinRoot.mk P.val (Q j*((x j).val+(z j).val)) =
    AdjoinRoot.mk P.val (Q j*(x j).val) + y P j
  rw [mul_add, map_add, hz]

end Chowla02

/- PelletRow -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

/-- A single choice of residue shifts and scalar works for the whole
degree-preserving monic fiber. The Wronskian is constant along it. -/
theorem pelletRow {mu : R3 → ℤ} (hmu : IsMobius3 mu) {A f : R3}
    (hm : A.Monic) (hx : IsCoprime f A) (hd : W A f ≠ 0) :
    ∃ (z : ℂ) (c : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : R3, (f+A*w^3).Monic →
      (f+A*w^3).natDegree = f.natDegree →
      (mu (f+A*w^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        (FqtPellet.eta P (w+c P) : ℂ)^FqtPellet.ord P (W A f) := by
  have ho : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  obtain ⟨c,hc⟩ := FqtPellet.good_exists hd A 0 f
  let m := f.natDegree
  let u := ((-1 : ZMod 3)^(m*(m-1)/2 + m*(W A f).natDegree) *
    (W A f).leadingCoeff^m) / f.resultant A
  let z : ℤ := (-1)^m * quadraticChar (ZMod 3) u *
    ∏ P ∈ primes (W A f), FqtPellet.eta P (FqtPellet.base A f P)^FqtPellet.ord P (W A f)
  refine ⟨(z : ℂ), c, ?_, ?_⟩
  · dsimp only [z]
    rw [Int.cast_mul, norm_mul, Int.cast_mul, norm_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (quad_abs_le_one u)).trans ?_
    rw [Int.cast_prod, norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hp => ?_
    obtain ⟨hP,hi,_⟩ := (mem_primes_iff hd).mp hp
    rw [← FqtPellet.eta_res ho hP hi, Int.cast_pow, norm_pow, Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · intro w hw he
    have hW : A * derivative (f+A*w^3) - derivative A * (f+A*w^3) = W A f := by
      simpa only [W, hasseDeriv_one] using W_add_cube A f w
    have ht := FqtPellet.deriv_nonzero ho (r := 0) (s := w) hm hx
    dsimp only at ht
    rw [ringChar.eq (ZMod 3) 3, zero_add, mul_zero, add_zero, hW, he] at ht
    have hz : FqtPellet.mu (f+A*w^3) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        FqtPellet.eta P (w+c P)^FqtPellet.ord P (W A f) := ht hw rfl hd c hc
    rw [mu_eq_fqtPellet hmu _ hw, hz, Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_pow]

end Chowla02

/- PelletCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The quotient used for Pellet's local factor is the residue field
underlying AdjoinRoot. The choices of decision procedures agree. -/
theorem pelletEta (P : R3) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (x : R3) :
    FqtPellet.eta P x = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x) := by
  rw [quadraticChar_apply]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

/-- One common shift realizes all local shifts simultaneously, for every
length of the summation box. -/
theorem pelletCRT (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
    [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (a : R3 → R3) :
    ∃ c : R3, ∀ {m : ℕ} (w : V3 m),
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)) = shortSingle S c w := by
  obtain ⟨c,hc⟩ := smoothCRT_surjective S hS le_rfl 1 (fun _ _ => ⟨0,1,by simp⟩)
    (fun P => AdjoinRoot.mk P.val (a P.val))
  have he (P : S) : AdjoinRoot.mk P.val c.val = AdjoinRoot.mk P.val (a P.val) := by
    simpa only [one_mul] using congrFun hc P
  refine ⟨c.val, ?_⟩
  intro m w
  rw [← prod_coe_sort S (fun P => (FqtPellet.eta P (w.val+a P) : ℂ)), shortSingle,
    Complex.ofReal_prod]
  refine prod_congr rfl fun P _ => ?_
  rw [pelletEta P.val, map_add (AdjoinRoot.mk P.val), map_add (AdjoinRoot.mk P.val), he]
  norm_cast

end Chowla02

/- Task02Pellet -/
/- WitnessDegree -/
namespace Chowla02
open Polynomial Finset

/-- The large prime factors consume degree in addition to the small-factor
witness Z. The factors defining Z need not be monic or irreducible. -/
theorem witnessLargeDegree {r : ℕ} {A Z : R3} {S T : Finset R3}
    (ha : A ≠ 0) (hZ : Z = ∏ P ∈ T, P) (ht : ∀ P ∈ T, 2*P.natDegree ≤ r)
    (hd : Z ∣ A)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ A ∧ r < 2*P.natDegree) :
    (∑ P ∈ S,P.natDegree) + Z.natDegree ≤ A.natDegree := by
  have hz := ne_zero_of_dvd_ne_zero ha hd
  have hc : IsCoprime (∏ P ∈ S,P) Z := by
    rw [hZ]
    refine IsCoprime.prod_left fun P hp => IsCoprime.prod_right fun Q hq => ?_
    have hqz : Q ∣ Z := by rw [hZ]; exact dvd_prod_of_mem (fun Q => Q) hq
    obtain ⟨_,hi,_,hgt⟩ := hs P hp
    exact resSmall_irreducible (ne_zero_of_dvd_ne_zero hz hqz) hi
      (by have := ht Q hq; omega)
  have hprod : (∏ P ∈ S,P) ∣ A :=
    varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩)
      (fun P hp => (hs P hp).2.2.1)
  have he := natDegree_le_of_dvd (hc.mul_dvd hprod hd) ha
  rw [natDegree_mul (ne_zero_of_dvd_ne_zero ha hprod) hz,
    natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero)] at he
  exact he

/-- Distinct monic primes from either polynomial all divide the product. -/
theorem witnessUnionDegree {A B : R3} {S : Finset R3} (ha : A ≠ 0) (hb : B ≠ 0)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P ∣ A ∨ P ∣ B)) :
    (∑ P ∈ S,P.natDegree) ≤ A.natDegree + B.natDegree := by
  have hprod : (∏ P ∈ S,P) ∣ A*B := by
    refine varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩) ?_
    intro P hp
    exact (hs P hp).2.2.elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)
  have he := natDegree_le_of_dvd hprod (mul_ne_zero ha hb)
  rw [natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero), natDegree_mul ha hb] at he
  exact he

end Chowla02

/- WitnessGrouped -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W U k r : ℕ} [Fintype (V3 m)]

/-- A prime extracted from the witness may have degree much smaller
than the degree limit used to group the periodic factors. -/
theorem witnessGrouped (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : V3 m, weightedRow S T F χ c w‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hU S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : R3 => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have hh : ∀ X : C, (∏ P ∈ X.val,P).natDegree + W ≤ 3*U :=
    fun X => (Nat.add_le_add_left hWU _).trans (hdeg X)
  have h := diffFixedBound S hj (fun U : C => ∏ P ∈ U.val, P) hh
    (fun U : C => fun x => ∏ P ∈ U.val, F P x) hb' hp' χ c hS hne hcop' (by omega)
    hWP hr hm (by omega) hl (by omega)
  simpa only [diffWeighted, weightedRow, hprod] using h

/-- The periodic factors and the shifts are ordinary polynomial data.
No residue-field instances are required of the caller. -/
theorem witnessShift {S : Finset R3} (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (a : R3 → R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : V3 m, χ w * ((∏ P ∈ T, F P w.val) *
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)))‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  let _ : ∀ P : S, Fact (Irreducible P.val) := fun P => ⟨(hS P.val P.property).2⟩
  let _ : ∀ P : S, Fintype (AdjoinRoot P.val) := fun P => by
    have : Module.Finite (ZMod 3) (AdjoinRoot P.val) :=
      (hS P.val P.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot P.val) := Module.finite_of_finite (ZMod 3)
    exact Fintype.ofFinite _
  let _ : ∀ P : S, DecidableEq (AdjoinRoot P.val) := fun P => Classical.decEq _
  obtain ⟨c,hc⟩ := pelletCRT S hS a
  simp_rw [hc]
  exact witnessGrouped S hU hWU T hd ht hcop F hb hp χ c hS hne hWP hr hm hw hu

end Chowla02

/- PelletAvoid -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

/-- Extend the local factor by one outside the support of the fiber. -/
noncomputable def pelletTerm (D A : R3) (a : R3 → R3) (P x : R3) : ℂ :=
  if P ∈ FqtPellet.avoid D A then
    (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D
  else 1

variable {D A P x y : R3} {S : Finset R3}

theorem pelletAvoid_iff (hd : D ≠ 0) :
    P ∈ FqtPellet.avoid D A ↔ P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬ P ∣ A := by
  rw [FqtPellet.avoid, mem_sel, mem_primes_iff hd, and_assoc, and_assoc]

private theorem pelletOddCard : Odd (Fintype.card (ZMod 3)) := by
  rw [ZMod.card]
  exact ⟨1, rfl⟩

theorem pelletTerm_unit (A : R3) (a : R3 → R3) (P x : R3) (hd : D ≠ 0) :
    ‖pelletTerm D A a P x‖ ≤ 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi, norm_pow,
      Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · rw [pelletTerm, ite_eq_right hp, norm_one]

theorem pelletTerm_periodic (A : R3) (a : R3 → R3) (hd : D ≠ 0) (hxy : P ∣ x-y) :
    pelletTerm D A a P x = pelletTerm D A a P y := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    have h : P ∣ (x+a P)-(y+a P) := by rw [add_sub_add_right_eq_sub]; exact hxy
    simp only [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi,
      FqtPellet.res_congr hm h]
  · simp only [pelletTerm, ite_eq_right hp]

theorem pelletTerm_prod (a : R3 → R3) (x : R3) (hs : FqtPellet.avoid D A ⊆ S) :
    (∏ P ∈ S, pelletTerm D A a P x) =
      ∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D := by
  have hf : (S.filter fun P => P ∈ FqtPellet.avoid D A) = FqtPellet.avoid D A := by
    ext P
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨hs hp,hp⟩⟩
  unfold pelletTerm
  rw [← prod_filter, hf]

/-- An odd valuation retains the character, including its zero value. -/
theorem pelletTerm_odd (a : R3 → R3) (x : R3) (hd : D ≠ 0)
    (hp : P ∈ FqtPellet.avoid D A) (ho : Odd (FqtPellet.ord P D)) :
    pelletTerm D A a P x = (FqtPellet.eta P (x+a P) : ℂ) := by
  obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
  rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi]
  by_cases hz : P.resultant (x+a P) = 0
  · have hn : FqtPellet.ord P D ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    rw [quadraticChar_eq_zero_iff.mpr hz, Int.cast_zero, zero_pow hn]
  rcases quadraticChar_dichotomy hz with h | h
  · rw [h, Int.cast_one, one_pow]
  · rw [h, Int.cast_neg, Int.cast_one, ho.neg_one_pow]

/-- At even valuation the only potential exception is the translated zero. -/
theorem pelletTerm_even (A : R3) (a : R3 → R3) (hd : D ≠ 0)
    (he : Even (FqtPellet.ord P D)) (hx : ¬ P ∣ x+a P) :
    pelletTerm D A a P x = 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi]
    have hz := resultant_ne_zero P (x+a P) (hi.coprime_iff_not_dvd.mpr hx)
    rcases quadraticChar_dichotomy hz with h | h
    · rw [h, Int.cast_one, one_pow]
    · rw [h, Int.cast_neg, Int.cast_one, he.neg_one_pow]
  · rw [pelletTerm, ite_eq_right hp]

end Chowla02

/- PelletDrop -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Changing a unit-bounded function on a union of exceptional residue classes
costs at most twice the sum of the cardinalities of the classes. -/
theorem pelletDrop {m W : ℕ} [Fintype (V3 m)] (E : Finset R3)
    (hE : ∀ P ∈ E, Irreducible P ∧ W ≤ P.natDegree) (hw : W ≤ m)
    (a : R3 → R3) (f g : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1)
    (he : ∀ w : V3 m, (∀ P ∈ E, ¬P ∣ w.val + a P) → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + 2*E.card*(3:ℝ)^(m-W) := by
  let D (P : R3) := univ.filter fun w : V3 m =>
    AdjoinRoot.mk P w.val = -AdjoinRoot.mk P (a P)
  let B := E.biUnion D
  have hB : B.card ≤ E.card * 3^(m-W) := by
    refine card_biUnion_le_card_mul E D _ fun P hp => ?_
    obtain ⟨hi,hd⟩ := hE P hp
    refine (moment_box_fiber_card m hi (-AdjoinRoot.mk P (a P))).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_iff_le_add.mpr
      ((Nat.sub_add_cancel hw).symm.le.trans (Nat.add_le_add_left hd _))
  have hdiff : (∑ w, (f w - g w)) = ∑ w ∈ B, (f w - g w) := by
    symm
    apply sum_subset (subset_univ B)
    intro w _ hw'
    refine sub_eq_zero.mpr (he w fun P hp hd => hw' ?_)
    refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [eq_neg_iff_add_eq_zero, ← map_add]
    exact AdjoinRoot.mk_eq_zero.mpr hd
  refine (norm_le_norm_add_norm_sub' _ (∑ w, g w)).trans (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib, hdiff]
  refine (norm_sum_le _ _).trans ?_
  have htwo (w : V3 m) (_ : w ∈ B) : ‖f w - g w‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hf w) (hg w)).trans_eq (by norm_num))
  refine (sum_le_card_nsmul _ _ _ htwo).trans ?_
  rw [nsmul_eq_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by norm_num)

theorem pelletDrop_bound {m W u : ℕ} (hw : u ≤ W) (hm : W ≤ m)
    {X Y C : ℝ} (E : ℕ) (hb : X ≤ Y + 2*E*(3:ℝ)^(m-W))
    (hs : Y*3^u ≤ C*3^m) : X*3^u ≤ (C+2*E)*3^m := by
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3^u)).trans ?_
  rw [add_mul, add_mul, mul_assoc (2*(E:ℝ)), ← pow_add]
  exact add_le_add hs (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))

end Chowla02

/- PelletSplit -/
namespace Chowla02
open Finset
open scoped Classical

/-- The prime occurs in exactly one support and its valuation there satisfies p. -/
def pelletOne (D A B C P : R3) (p : ℕ → Prop) : Prop :=
  (P ∈ FqtPellet.avoid D A ∧ P ∉ FqtPellet.avoid B C ∧ p (FqtPellet.ord P D)) ∨
  (P ∈ FqtPellet.avoid B C ∧ P ∉ FqtPellet.avoid D A ∧ p (FqtPellet.ord P B))

/-- Keep the factors on T intact. A single choice of translations works on
the odd part S and on the even part E away from its translated zeros. -/
theorem pelletSplit {D A B C : R3} {S T E : Finset R3}
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (a b : R3 → R3) :
    ∃ c : R3 → R3, ∀ x : R3, (∀ P ∈ E, ¬ P ∣ x+c P) →
      (∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D) *
      (∏ P ∈ FqtPellet.avoid B C, (FqtPellet.eta P (x+b P) : ℂ)^FqtPellet.ord P B) =
      (∏ P ∈ T, pelletTerm D A a P x * pelletTerm B C b P x) *
      (∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ)) := by
  let c (P : R3) := if P ∈ FqtPellet.avoid D A then a P else b P
  refine ⟨c, ?_⟩
  intro x hx
  have hD : FqtPellet.avoid D A ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_left
  have hB : FqtPellet.avoid B C ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_right
  have hS : (∏ P ∈ S, pelletTerm D A a P x * pelletTerm B C b P x) =
      ∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ) := by
    refine prod_congr rfl fun P hp => ?_
    rcases hs P hp with ⟨h,hn,ho⟩ | ⟨h,hn,ho⟩
    · rw [pelletTerm_odd a x hd h ho]
      simp only [pelletTerm, ite_eq_right hn, mul_one, c, ite_eq_left h]
    · rw [pelletTerm_odd b x hb h ho]
      simp only [pelletTerm, ite_eq_right hn, one_mul, c]
  have hE : (∏ P ∈ E, pelletTerm D A a P x * pelletTerm B C b P x) = 1 := by
    refine prod_eq_one fun P hp => ?_
    have hz := hx P hp
    rcases hev P hp with ⟨h,hn,ho⟩ | ⟨_,hn,ho⟩
    · simp only [c, ite_eq_left h] at hz
      rw [pelletTerm_even A a hd ho hz, one_mul, pelletTerm, ite_eq_right hn]
    · simp only [c, ite_eq_right hn] at hz
      rw [pelletTerm_even C b hb ho hz, mul_one, pelletTerm, ite_eq_right hn]
  rw [← pelletTerm_prod a x hD, ← pelletTerm_prod b x hB, ← prod_mul_distrib,
    prod_union he, prod_union hst, hE, mul_one, hS, mul_comm]

end Chowla02
