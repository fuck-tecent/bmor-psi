import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportDifference
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShortBound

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

/- Local source credit: Chowla02, Task02Shifted.lean. The proof text is included here. -/
