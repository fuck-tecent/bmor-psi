import Conjectures.Goldbach.TgfqtLong.Stepanov
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.CharP.Algebra

namespace FullMoment

alias gcd_normalized := normalize_gcd

abbrev Poly := Polynomial (ZMod 3)

def chi3 (x : ZMod 3) : ℤ := if x = 0 then 0 else if x = 1 then 1 else -1

noncomputable def jacobi3 (A B : Poly) : ℤ := by
  classical
  exact
    if B = 0 then 0 else
      let Bm : Poly := Polynomial.C B.leadingCoeff⁻¹ * B
      if Bm.natDegree = 0 then 1
      else if ¬IsCoprime A Bm then 0
      else ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors Bm).toFinset,
        let e := (UniqueFactorizationMonoid.normalizedFactors Bm).count p
        let s := chi3 (Polynomial.resultant p (A % p))
        s ^ e

lemma chi3_abs_le (x : ZMod 3) : |chi3 x| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

lemma jacobi3_abs_int_le (A B : Poly) : |jacobi3 A B| ≤ 1 := by
  classical
  unfold jacobi3
  dsimp only
  split_ifs <;> norm_num
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p _
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (chi3_abs_le _)

lemma jacobi3_abs_le (A B : Poly) : |(jacobi3 A B : ℝ)| ≤ 1 := by
  exact_mod_cast jacobi3_abs_int_le A B

end FullMoment

/- Source: Conjectures.TwinPrimes.F3ChowlaPelletDiscriminantAndCubicShiftCharacter.Weights,
   verified module d93b06ac31c2cd3b7d878f07cdb7b243d7651f7c1a7eb97ffccd4a3f1c1010fd.
   This excerpt counts tuples of even multiplicity for the weighted estimate. -/
namespace Chowla02

open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {n r : ℕ}

/-- A value in an even-multiplicity tuple occurs at least twice. -/
theorem even_tuple_support (a : Fin (2 * r) → X)
    (ha : ∀ y : X, Even ((univ.filter fun i => a i = y).card)) :
    (univ.image a).card ≤ r := by
  have h : (univ.image a).card * 2 ≤ 2 * r := by
    calc
      (univ.image a).card * 2 = ∑ _y ∈ univ.image a, 2 := by
        rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ y ∈ univ.image a, (univ.filter fun i => a i = y).card := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨i, hi, he⟩ := mem_image.mp hy
        have hp : 0 < (univ.filter fun j => a j = y).card :=
          card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
        obtain ⟨k, hk⟩ := ha y
        omega
      _ = 2 * r := by rw [← card_eq_sum_card_image, card_univ, Fintype.card_fin]
  omega

/-- Encode a tuple with at most r different values by n labels and a table
of r values. A first entry fills unused slots, so X need not be inhabited. -/
theorem tuple_card_of_small_support [Fintype X] (hn : 0 < n)
    (S : Finset (Fin n → X)) (hs : ∀ a ∈ S, (univ.image a).card ≤ r) :
    S.card ≤ r^n * (Fintype.card X)^r := by
  let decode := fun z : (Fin n → Fin r) × (Fin r → X) => z.2 ∘ z.1
  have hsub : S ⊆ univ.image decode := by
    intro a ha
    let T := univ.image a
    have hT : Fintype.card T ≤ Fintype.card (Fin r) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hs a ha
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hT
    let f := fun i : Fin n => (⟨a i, mem_image_of_mem a (mem_univ i)⟩ : T)
    let base := fun _ : Fin r => a ⟨0, hn⟩
    let g : Fin r → X := Function.extend e Subtype.val base
    refine mem_image.mpr ⟨(e ∘ f, g), mem_univ _, ?_⟩
    funext i
    exact e.injective.extend_apply Subtype.val base (f i)
  calc
    S.card ≤ (univ.image decode).card := card_le_card hsub
    _ ≤ (univ : Finset ((Fin n → Fin r) × (Fin r → X))).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]

/-- Short support alone suffices for the moment count, including r = 0. -/
theorem moment_support_card (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X => (univ.image a).card ≤ r)).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  by_cases h : r = 0
  · subst r
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  · refine tuple_card_of_small_support (by omega) _ ?_
    exact fun _ ha => (mem_filter.mp ha).2

/-- Diagonal tuples in the 2r-th moment, with the sharper label count r^(2r). -/
theorem moment_pairs_card_sharp (X : Type*) [Fintype X] [DecidableEq X] (r : ℕ) :
    (univ.filter (fun a : Fin (2 * r) → X =>
      ∀ y : X, Even ((univ.filter fun i => a i = y).card))).card ≤
        r^(2 * r) * (Fintype.card X)^r := by
  refine le_trans (card_le_card ?_) (moment_support_card X r)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, even_tuple_support a (mem_filter.mp ha).2⟩

end Chowla02

namespace FullMoment

open Finset
open scoped Classical

theorem evenMultiplicity_weight (B : Type*) [Fintype B] [DecidableEq B] (r : ℕ)
    (w : (Fin (2 * r) → B) → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ f, (∀ b : B, Even ((univ.filter fun i => f i = b).card)) → ‖w f‖ ≤ M) :
    ‖∑ f ∈ univ.filter (fun f : Fin (2 * r) → B =>
      ∀ b : B, Even ((univ.filter fun i => f i = b).card)), w f‖ ≤
      (r : ℝ) ^ (2 * r) * (Fintype.card B : ℝ) ^ r * M := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun i hi => h i (mem_filter.mp hi).2)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hM
  exact_mod_cast Chowla02.moment_pairs_card_sharp B r

end FullMoment


namespace FullMoment

variable {A : Type*}

theorem even_moment_expansion (s : Finset A) (z : A → ℂ) (r : ℕ) :
    ((‖∑ b ∈ s, z b‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ f : Fin (2 * r) → ↥s, ∏ i, (if i.val < r then z (f i) else star (z (f i))) := by
  classical
  have hsum : (∑ b : ↥s, z b) = ∑ b ∈ s, z b := by
    exact Finset.sum_attach s z
  have hnorm (w : ℂ) : ((‖w‖ ^ (2 * r) : ℝ) : ℂ) = w ^ r * (star w) ^ r := by
    rw [Complex.ofReal_pow, pow_mul, ← Complex.mul_conj', mul_pow]
    rfl
  rw [hnorm, ← hsum]
  symm
  refine (Fintype.prod_sum (κ := fun _ : Fin (2 * r) => ↥s)
    (fun i b => if i.val < r then z b else star (z b))).symm.trans ?_
  rw [two_mul, Fin.prod_univ_add]
  simp [Fin.val_castAdd]

theorem weighted_even_moment (s : Finset A) (α : A → ℂ) (χ : A → ℝ) (r : ℕ) :
    ((‖∑ b ∈ s, α b * (χ b : ℂ)‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ f : Fin (2 * r) → ↥s,
        (∏ i, (if i.val < r then α (f i) else star (α (f i)))) *
          ((∏ i, χ (f i) : ℝ) : ℂ) := by
  classical
  rw [even_moment_expansion]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split
  · rfl
  · simp [mul_comm]

end FullMoment
namespace FullMoment

open Finset
open scoped Classical
noncomputable section

variable {A D : Type} (s : Finset A) (t : Finset D) (r : ℕ)
  (α : A → ℂ) (χ : D → A → ℝ)

def phase (f : Fin (2*r) → ↥s) : ℂ :=
  ∏ i, if i.val < r then α (f i) else star (α (f i))

def corr (f : Fin (2*r) → ↥s) : ℝ :=
  ∑ x ∈ t, ∏ i, χ x (f i)

def evenTuple (f : Fin (2*r) → ↥s) : Prop :=
  ∀ b : ↥s, Even ((univ.filter fun i => f i = b).card)

def moment : ℝ := ∑ x ∈ t, ‖∑ b ∈ s, α b * (χ x b : ℂ)‖ ^ (2*r)

theorem exact_moment :
    (moment s t r α χ : ℂ) =
    ∑ f : Fin (2*r) → ↥s, phase s r α f * (corr s t r χ f : ℂ) := by
  unfold moment phase corr
  rw [Complex.ofReal_sum]
  simp_rw [weighted_even_moment, Complex.ofReal_sum, Finset.mul_sum]
  rw [sum_comm]

theorem phase_bound (hα : ∀ b ∈ s, ‖α b‖ ≤ 1) (f : Fin (2*r) → ↥s) :
    ‖phase s r α f‖ ≤ 1 := by
  unfold phase
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  split
  · exact hα _ (f i).property
  · rw [norm_star]
    exact hα _ (f i).property

theorem corr_bound (hχ : ∀ x ∈ t, ∀ b ∈ s, |χ x b| ≤ 1) (f : Fin (2*r) → ↥s) :
    |corr s t r χ f| ≤ (t.card : ℝ) := by
  unfold corr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _x ∈ t, (1 : ℝ))
  · refine sum_le_sum fun x hx => ?_
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hχ x hx _ (f i).property)
  · simp

theorem diagonal_error (hα : ∀ b ∈ s, ‖α b‖ ≤ 1)
    (hχ : ∀ x ∈ t, ∀ b ∈ s, |χ x b| ≤ 1) :
    ‖(moment s t r α χ : ℂ) -
      ∑ f ∈ univ.filter (fun f : Fin (2*r) → ↥s => ¬evenTuple s r f),
        phase s r α f * (corr s t r χ f : ℂ)‖ ≤
      (r : ℝ)^(2*r) * (s.card : ℝ)^r * (t.card : ℝ) := by
  let w := fun f : Fin (2*r) → ↥s => phase s r α f * (corr s t r χ f : ℂ)
  have he : (moment s t r α χ : ℂ) =
      (∑ f ∈ univ.filter (evenTuple s r), w f) +
        ∑ f ∈ univ.filter (fun f => ¬evenTuple s r f), w f := by
    rw [sum_filter_add_sum_filter_not]
    exact exact_moment s t r α χ
  rw [he]
  change ‖(_ + ∑ f ∈ univ.filter (fun f => ¬evenTuple s r f), w f) -
    ∑ f ∈ univ.filter (fun f => ¬evenTuple s r f), w f‖ ≤ _
  rw [add_sub_cancel_right, ← Fintype.card_coe]
  have hf : univ.filter (evenTuple s r) = univ.filter (fun f : Fin (2*r) → ↥s =>
      ∀ b : ↥s, Even ((univ.filter fun i => f i = b).card)) := by
    ext f
    simp only [mem_filter, evenTuple]
  rw [hf]
  apply evenMultiplicity_weight ↥s r w (t.card : ℝ) (by positivity)
  intro f _
  dsimp [w]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (phase_bound s r α hα f)).trans
    (corr_bound s t r χ hχ f)

end
end FullMoment

namespace FullMoment

open Finset Polynomial
open scoped Classical
noncomputable section

def vec (H : ℕ) : Finset Poly :=
  @Finset.image (Fin H → ZMod 3) Poly (Classical.decEq _)
    (fun a => ∑ i : Fin H, C (a i) * X ^ (i : ℕ)) univ

def mods (L : ℕ) : Finset Poly :=
  @Finset.filter Poly (fun Q => Squarefree Q) (Classical.decPred _)
    (@Finset.image (Fin L → ZMod 3) Poly (Classical.decEq _)
      (fun a => X ^ L + ∑ i : Fin L, C (a i) * X ^ (i : ℕ)) univ)

def rows (L : ℕ) := mods L ×ˢ vec L

def rowChar (x : Poly × Poly) (b : Poly) : ℝ := jacobi3 (x.2 + b) x.1

lemma vec_card_le (H : ℕ) : (vec H).card ≤ 3 ^ H := by
  unfold vec
  refine (@Finset.card_image_le (Fin H → ZMod 3) Poly univ _ (Classical.decEq _)).trans ?_
  simp [ZMod.card]

lemma rows_card_le (L : ℕ) : (rows L).card ≤ 3 ^ (2*L) := by
  have hm : (mods L).card ≤ 3 ^ L := by
    unfold mods
    refine (card_filter_le _ _).trans
      ((@Finset.card_image_le (Fin L → ZMod 3) Poly univ _ (Classical.decEq _)).trans ?_)
    simp [ZMod.card]
  rw [rows, card_product, two_mul, pow_add]
  exact Nat.mul_le_mul hm (vec_card_le L)

def mainSum (r L H : ℕ) (α : Poly → ℂ) : ℝ :=
  ∑ Q ∈ mods L, ∑ c ∈ vec L,
    ‖(∑ b ∈ vec H, α b * ((jacobi3 (c + b) Q : ℝ) : ℂ)) /
      ((3 : ℝ)^H : ℂ)‖^(2*r)

def oddSum (r L H : ℕ) (α : Poly → ℂ) : ℂ :=
  (∑ f ∈ univ.filter (fun f : Fin (2*r) → ↥(vec H) => ¬evenTuple (vec H) r f),
    phase (vec H) r α f * (corr (vec H) (rows L) r rowChar f : ℂ)) /
      (((3 : ℝ)^H)^(2*r) : ℝ)

lemma mainSum_eq (r L H : ℕ) (α : Poly → ℂ) :
    mainSum r L H α = moment (vec H) (rows L) r α rowChar / ((3 : ℝ)^H)^(2*r) := by
  unfold mainSum moment rows rowChar
  rw [sum_product]
  have hnorm : ‖((3 : ℝ) : ℂ)‖ = 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  simp only [norm_div, norm_pow, hnorm, div_pow]
  simp only [div_eq_mul_inv, sum_mul]

theorem full_modulus_diagonal (r L H : ℕ) (α : Poly → ℂ)
    (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    ‖(mainSum r L H α : ℂ) - oddSum r L H α‖ ≤
      (r : ℝ)^(2*r) * (3 : ℝ)^(2*(L : ℤ) - (r : ℤ)*H) := by
  have hχ : ∀ x ∈ rows L, ∀ b ∈ vec H, |rowChar x b| ≤ 1 :=
    fun x _ b _ => jacobi3_abs_le _ _
  have h := diagonal_error (vec H) (rows L) r α rowChar hα hχ
  have hv : ((vec H).card : ℝ) ≤ (3 : ℝ)^H := by exact_mod_cast vec_card_le H
  have ht : ((rows L).card : ℝ) ≤ (3 : ℝ)^(2*L) := by exact_mod_cast rows_card_le L
  rw [mainSum_eq, oddSum, Complex.ofReal_div, ← sub_div, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((3 : ℝ)^H)^(2*r))]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv r)
      (by positivity : 0 ≤ (r : ℝ)^(2*r))) ht (by positivity) (by positivity))
    (by positivity : 0 ≤ ((3 : ℝ)^H)^(2*r))).trans ?_
  have hscale : (3 : ℝ)^(2*(L : ℤ) - (r : ℤ)*H) =
      (3 : ℝ)^(2*L) / ((3 : ℝ)^H)^r := by
    rw [show 2*(L : ℤ) - (r : ℤ)*H = ((2*L : ℕ) : ℤ) - ((H*r : ℕ) : ℤ) by
      push_cast; ring]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, pow_mul 3 H r]
  rw [hscale, show ((3 : ℝ)^H)^(2*r) = (((3 : ℝ)^H)^r)^2 by
    rw [Nat.mul_comm 2 r, pow_mul ((3 : ℝ)^H) r 2]]
  exact le_of_eq (by field_simp)

end
end FullMoment

namespace FullMoment
open Finset
open scoped ComplexConjugate

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/- The two-shift calculation below is from Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound. -/
private theorem char_double {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hc : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    (∑ x : F, quadraticChar F ((x - a) * (x - b))) = -1 := by
  let e : F ≃ F :=
    (Equiv.addRight (-b)).trans <|
      ({ toFun := fun x : F => x⁻¹, invFun := fun x : F => x⁻¹,
         left_inv := inv_inv, right_inv := inv_inv } : F ≃ F).trans <|
        (Equiv.mulLeft₀ (b - a) (sub_ne_zero.mpr hab.symm)).trans (Equiv.addRight 1)
  have he (x : F) : e x = (b - a) * (x - b)⁻¹ + 1 := by
    simp [e, sub_eq_add_neg]
  have hx (x : F) :
      quadraticChar F ((x - a) * (x - b)) = quadraticChar F (e x) - if x = b then 1 else 0 := by
    by_cases h : x = b
    · subst x
      simp [he]
    · rw [ite_eq_right h, sub_zero]
      have hn : x - b ≠ 0 := sub_ne_zero.mpr h
      have hid : (x - a) * (x - b) = e x * (x - b)^2 := by
        rw [he]
        field_simp
        ring
      rw [hid, map_mul, quadraticChar_sq_one' hn, mul_one]
  simp_rw [hx]
  rw [sum_sub_distrib, Equiv.sum_comp e, quadraticChar_sum_zero hc]
  simp

lemma quadratic_gram (hc : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, (quadraticChar F (x - a) : ℂ) * (quadraticChar F (x - b) : ℂ) =
      (if a = b then (Fintype.card F : ℂ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    have ht (x : F) :
        (quadraticChar F (x - a) : ℂ) * (quadraticChar F (x - a) : ℂ) =
        1 - if x = a then 1 else 0 := by
      by_cases h : x = a
      · simp [h]
      · rw [ite_eq_right h, sub_zero, ← sq, ← Int.cast_pow, quadraticChar_sq_one (sub_ne_zero.mpr h)]
        simp
    simp_rw [ht]
    simp [sum_sub_distrib]
  · rw [ite_eq_right hab, zero_sub]
    have h := char_double hc a b hab
    simp only [map_mul] at h
    exact_mod_cast h

theorem local_second_moment (hc : ringChar F ≠ 2) (w : F → ℂ) :
    (∑ x : F, ‖∑ a : F, w a * (quadraticChar F (x - a) : ℂ)‖^2) =
      (Fintype.card F : ℝ) * (∑ a : F, ‖w a‖^2) - ‖∑ a : F, w a‖^2 := by
  have hexp (z : F → ℂ) :
      ((‖∑ a, z a‖^2 : ℝ) : ℂ) = ∑ a, ∑ b, z a * conj (z b) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    simp_rw [mul_sum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sum, hexp w]
  simp_rw [hexp, map_mul, map_intCast]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have he (b : F) :
      ∑ x : F, w a * (quadraticChar F (x - a) : ℂ) *
          (conj (w b) * (quadraticChar F (x - b) : ℂ)) =
        w a * conj (w b) * ((if a = b then (Fintype.card F : ℂ) else 0) - 1) := by
    rw [← quadratic_gram hc a b, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he, mul_sub, mul_one, mul_ite, mul_zero]
  rw [sum_sub_distrib, sum_ite_eq (s := univ)]
  simp only [mem_univ, ite_true, Complex.ofReal_pow, ← Complex.mul_conj']
  ring

def EnergyBound {A : Type} [Fintype A] (K : A → A → ℂ) : Prop :=
  ∀ w : A → ℂ, (∑ x, ‖∑ a, w a * K x a‖^2) ≤
    (Fintype.card A : ℝ) * ∑ a, ‖w a‖^2

theorem field_energy (hc : ringChar F ≠ 2) :
    EnergyBound (fun x a : F => (quadraticChar F (x - a) : ℂ)) := by
  intro w
  rw [local_second_moment hc]
  exact sub_le_self _ (sq_nonneg _)

theorem product_energy {A B : Type} [Fintype A] [Fintype B]
    {K : A → A → ℂ} {J : B → B → ℂ} (hK : EnergyBound K) (hJ : EnergyBound J) :
    EnergyBound (fun x a : A × B => K x.1 a.1 * J x.2 a.2) := by
  intro w
  let u (x : A) (b : B) := ∑ a : A, w (a,b) * K x a
  have hrow (x : A) (y : B) :
      (∑ a : A × B, w a * (K x a.1 * J y a.2)) = ∑ b, u x b * J y b := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [u, sum_mul, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [hrow]
  refine (sum_le_sum fun x _ => hJ (u x)).trans ?_
  rw [← mul_sum, sum_comm, mul_comm (Fintype.card A : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [sum_comm (f := fun a b => ‖w (a,b)‖^2), mul_sum]
  exact sum_le_sum fun b _ => hK (fun a => w (a,b))

theorem energy_fibers {A B : Type} [Fintype B] [DecidableEq B]
    {K : B → B → ℂ} (hK : EnergyBound K) (s : Finset A) (π : A → B)
    (m : ℕ) (hm : ∀ b, (s.filter fun a => π a = b).card ≤ m)
    (w : A → ℂ) (hw : ∀ a ∈ s, ‖w a‖ ≤ 1) :
    (∑ x, ‖∑ a ∈ s, w a * K x (π a)‖^2) ≤
      (Fintype.card B : ℝ) * ((m : ℝ) * s.card) := by
  let v := fun b => ∑ a ∈ s with π a = b, w a
  have he (x : B) : (∑ a ∈ s, w a * K x (π a)) = ∑ b, v b * K x b := by
    rw [← Finset.sum_fiberwise s π (fun a => w a * K x (π a))]
    refine sum_congr rfl fun b _ => ?_
    unfold v
    rw [sum_mul]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  simp_rw [he]
  refine (hK v).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hc : s.card = ∑ b : B, (s.filter fun a => π a = b).card :=
    card_eq_sum_card_fiberwise (f := π) (fun _ _ => mem_univ _)
  rw [hc, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hv : ‖v b‖ ≤ ((s.filter fun a => π a = b).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun a ha => hw a (mem_filter.mp ha).1)).trans ?_
    simp
  rw [sq]
  exact mul_le_mul (hv.trans (by exact_mod_cast hm b)) hv (norm_nonneg _) (by positivity)

end FullMoment

namespace FullMoment
open Finset
open scoped Classical

theorem box_trivial (r L H : ℕ) (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    mainSum r L H α ≤ (3 : ℝ)^(2*L) := by
  have hv : ((vec H).card : ℝ) ≤ (3 : ℝ)^H := by exact_mod_cast vec_card_le H
  have ht : ((rows L).card : ℝ) ≤ (3 : ℝ)^(2*L) := by exact_mod_cast rows_card_le L
  rw [mainSum_eq, div_le_iff₀ (by positivity)]
  refine le_trans (b := ∑ _x ∈ rows L, ((3 : ℝ)^H)^(2*r)) ?_ ?_
  · refine sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun b hb => ?_ : ∀ b ∈ vec H,
      ‖α b * (rowChar x b : ℂ)‖ ≤ 1)).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (jacobi3_abs_le _ _)).trans (hα b hb)
    · simpa using hv
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem small_degree_range (r n L H : ℕ) (ε : ℝ)
    (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1)
    (h : (L : ℝ) ≤ ε * n ∨ H = 0) :
    mainSum r L H α ≤ (3 : ℝ)^((L : ℝ) + ε * n) +
      (3 : ℝ)^(2 * (L : ℤ) - (r : ℤ) * H) := by
  refine (box_trivial r L H α hα).trans ?_
  rcases h with hL | hH
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  · subst H
    apply le_add_of_nonneg_of_le (by positivity)
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    rw [show 2 * (L : ℤ) = ((2*L : ℕ) : ℤ) by simp, zpow_natCast]

end FullMoment

namespace FullMoment

open Finset Polynomial
open scoped Classical

lemma vec_image (H : ℕ) :
    vec H = univ.image (ofFn (R := ZMod 3) H) := by
  ext A
  simp only [vec, mem_image, ofFn_eq_sum_monomial, C_mul_X_pow_eq_monomial]

lemma vec_mem (A : Poly) (H : ℕ) : A ∈ vec H ↔ A.degree < H := by
  rw [vec_image, mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact ofFn_degree_lt _
  · intro h
    by_cases hA : A = 0
    · exact ⟨0, mem_univ _, by simp [hA]⟩
    exact ⟨toFn H A, mem_univ _,
      ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_lt_iff_degree_lt hA).mpr h)⟩

lemma vec_card (H : ℕ) : (vec H).card = 3^H := by
  rw [vec_image, card_image_of_injective _ (injective_ofFn H)]
  simp [ZMod.card]

/- The degree calculation follows EEFR.mem_MS in F3bgcFracEnergyAndCubicScaling. -/
lemma mods_mem {Q : Poly} {L : ℕ} (h : Q ∈ mods L) :
    Q.Monic ∧ Q.natDegree = L ∧ Squarefree Q := by
  simp only [mods, mem_filter, mem_image] at h
  rcases h with ⟨⟨a, _, rfl⟩, hsq⟩
  have hd : (∑ i : Fin L, C (a i) * X ^ (i : ℕ)).degree < (L : WithBot ℕ) := by
    apply (vec_mem _ _).mp
    simp only [vec, mem_image]
    exact ⟨a, mem_univ _, rfl⟩
  refine ⟨monic_X_pow_add hd, ?_, hsq⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

noncomputable def red (Q : Poly) (hQ : Q.Monic) (A : Poly) : ↥(vec Q.natDegree) :=
  ⟨A % Q, by
    rw [vec_mem, ← degree_eq_natDegree hQ.ne_zero]
    exact degree_mod_lt A hQ.ne_zero⟩

lemma div_mem_vec {Q A : Poly} (hQ : Q.Monic) {H : ℕ} (h : A ∈ vec H) :
    A / Q ∈ vec (H - Q.natDegree) := by
  rw [vec_mem] at h ⊢
  by_cases hv : A / Q = 0
  · rw [hv, degree_zero]
    exact WithBot.bot_lt_coe _
  have hle : Q.degree ≤ A.degree := le_of_not_gt (mt (Polynomial.div_eq_zero_iff hQ.ne_zero).mpr hv)
  rw [← degree_add_div hQ.ne_zero hle, degree_eq_natDegree hv, degree_eq_natDegree hQ.ne_zero] at h
  rw [degree_eq_natDegree hv]
  norm_cast at h ⊢
  omega

lemma fiber_neg (Q : Poly) (hQ : Q.Monic) (H : ℕ) (a : ↥(vec Q.natDegree)) :
    ((vec H).filter fun b => red Q hQ (-b) = a).card ≤ 3^(H-Q.natDegree) := by
  rw [← vec_card]
  apply card_le_card_of_injOn (fun b : Poly => (-b) / Q)
  · intro b hb
    apply div_mem_vec hQ
    rw [vec_mem, degree_neg]
    exact (vec_mem b H).mp (mem_filter.mp hb).1
  · intro b hb c hc hd
    have he : (-b) % Q = (-c) % Q :=
      congrArg Subtype.val ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    change (-b) / Q = (-c) / Q at hd
    apply neg_injective
    calc
      -b = Q * ((-b) / Q) + (-b) % Q := (EuclideanDomain.div_add_mod _ _).symm
      _ = Q * ((-c) / Q) + (-c) % Q := by rw [hd, he]
      _ = -c := EuclideanDomain.div_add_mod _ _

lemma mk_red (Q : Poly) (hQ : Q.Monic) (A : Poly) :
    AdjoinRoot.mk Q (red Q hQ A).val = AdjoinRoot.mk Q A := by
  change AdjoinRoot.mk Q (A % Q) = _
  rw [EuclideanDomain.mod_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]

noncomputable def vecAdjoin (Q : Poly) (hQ : Q.Monic) :
    ↥(vec Q.natDegree) ≃ AdjoinRoot Q :=
  Equiv.ofBijective (fun a => AdjoinRoot.mk Q a.val) (by
    constructor
    · intro a b hab
      have ha (c : ↥(vec Q.natDegree)) : c.val % Q = c.val := by
        rw [mod_eq_self_iff hQ.ne_zero, degree_eq_natDegree hQ.ne_zero]
        exact (vec_mem _ _).mp c.property
      apply Subtype.ext
      exact (ha a).symm.trans ((mod_eq_of_dvd_sub (AdjoinRoot.mk_eq_mk.mp hab)).trans (ha b))
    · intro y
      obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective y
      exact ⟨red Q hQ A, mk_red Q hQ A⟩)

end FullMoment

namespace FullMoment

open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

/- Adapted from Conjectures.TwinPrimes.FqtPelletDerivativeFiber
   (verified source ab21a49f2aceca4ef6da030161119eefa4805688098c78ebed9c9d452b2eb234). -/
section Extension
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
omit [DecidableEq F] in
lemma char_odd (h : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro he
  have : CharP F 2 := he ▸ ringChar.charP F
  obtain ⟨n,_,hn⟩ := FiniteField.card F 2
  have hd : 2 ∣ Fintype.card F := hn.symm ▸ dvd_pow_self _ n.ne_zero
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

lemma char_int {x : F} {z : ℤ} (ho : Odd (Fintype.card F)) (hx : x ≠ 0)
    (hz : z ^ 2 = 1) (he : x ^ (Fintype.card F / 2) = (z : F)) :
    quadraticChar F x = z := by
  have hc := Ring.neg_one_ne_one_of_char_ne_two (char_odd ho)
  have hcast : ((quadraticChar F x : ℤ) : F) = (z : F) :=
    (quadraticChar_eq_pow_of_char_ne_two' (char_odd ho) x).trans he
  rcases quadraticChar_dichotomy hx with ha | ha <;>
    rcases sq_eq_one_iff.mp hz with hb | hb <;>
    rw [ha,hb] at hcast ⊢ <;> norm_num at hcast ⊢
  · exact hc hcast.symm
  · exact hc hcast
variable {E : Type} [Field E] [Fintype E] [Algebra F E] [Module.Finite F E]

lemma norm_character [DecidableEq E] (ho : Odd (Fintype.card F)) (x : E) :
    quadraticChar F (Algebra.norm F x) = quadraticChar E x := by
  by_cases hx : x = 0
  · simp [hx]
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank
  have ho' : Odd (Fintype.card E) := hcard.symm ▸ ho.pow
  apply char_int ho (Algebra.norm_ne_zero_iff.mpr hx) (quadraticChar_sq_one hx)
  apply (algebraMap F E).injective
  rw [map_pow,FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,← pow_mul,map_intCast,quadraticChar_eq_pow_of_char_ne_two' (char_odd ho')]
  have hdvd : Fintype.card F - 1 ∣ Fintype.card E - 1 := by
    rw [hcard]; exact Nat.sub_one_dvd_pow_sub_one _ _
  have hmul := Nat.div_mul_cancel hdvd
  have h1 := Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho)
  have h2 := Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho')
  nth_rw 2 [← h1] at hmul
  congr 1
  nlinarith

-- Identify the resultant with the norm by matching embeddings with distinct roots.
omit [DecidableEq F] in
lemma resultant_norm (b : PowerBasis F E) (g : Polynomial F) :
    (minpoly F b.gen).resultant g = Algebra.norm F (aeval b.gen g) := by
  let L := AlgebraicClosure E
  let i := algebraMap F L
  let f := minpoly F b.gen
  have hm : f.Monic := minpoly.monic b.isIntegral_gen
  have hn : (f.map i).roots.Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F b.gen))
  have hres : i (f.resultant g) = ((f.map i).roots.map (fun y => (g.map i).eval y)).prod := by
    have he := resultant_eq_prod_eval (f.map i) (g.map i) g.natDegree
      (natDegree_map i).le (IsAlgClosed.splits _)
    rw [natDegree_map,(hm.map i).leadingCoeff,one_pow,one_mul,resultant_map_map] at he
    exact he
  apply i.injective
  rw [hres,← Finset.prod_mk _ hn,Algebra.norm_eq_prod_embeddings F L]
  symm
  refine prod_bij (fun σ _ => σ b.gen) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_mk,mem_roots (hm.map i).ne_zero,IsRoot.def]
    rw [eval_map_algebraMap,aeval_algHom_apply]
    simp [f]
  · intro σ _ τ _ he
    exact b.algHom_ext he
  · intro y hy
    rw [Finset.mem_mk,mem_roots (hm.map i).ne_zero,IsRoot.def] at hy
    rw [eval_map_algebraMap] at hy
    exact ⟨b.lift y hy,mem_univ _,b.lift_gen y hy⟩
  · intro σ _
    rw [eval_map_algebraMap,aeval_algHom_apply]


end Extension

lemma chi3_eq_quadratic (x : ZMod 3) : chi3 x = quadraticChar (ZMod 3) x := by
  by_cases hx : x = 0
  · simp [hx, chi3]
  rw [quadraticChar_apply, quadraticCharFun_eq_pow_of_char_ne_two (by rw [ringChar.eq (ZMod 3) 3]; decide) hx]
  simp [chi3, hx, ZMod.card]

lemma chi3_resultant_prime (A p : Poly) [Fact (Irreducible p)]
    [Fintype (AdjoinRoot p)] [DecidableEq (AdjoinRoot p)] (hp : p.Monic) :
    chi3 (p.resultant A) = quadraticChar (AdjoinRoot p) (AdjoinRoot.mk p A) := by
  let : Module.Finite (ZMod 3) (AdjoinRoot p) := hp.finite_adjoinRoot
  have hn := resultant_norm (AdjoinRoot.powerBasis' hp) A
  rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hp.ne_zero,
    hp.leadingCoeff, inv_one, map_one, mul_one, AdjoinRoot.aeval_eq] at hn
  rw [chi3_eq_quadratic, hn, norm_character (by rw [ZMod.card]; decide)]

lemma jacobi_prime (A p : Poly) [Fact (Irreducible p)]
    [Fintype (AdjoinRoot p)] [DecidableEq (AdjoinRoot p)] (hp : p.Monic) :
    jacobi3 A p = quadraticChar (AdjoinRoot p) (AdjoinRoot.mk p A) := by
  have hi : Irreducible p := Fact.out
  have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  unfold jacobi3
  simp only [hp.ne_zero, ite_false, hp.leadingCoeff, inv_one, map_one, one_mul,
    hd.ne', normalizedFactors_irreducible hi, hp.normalize_eq_self]
  by_cases hc : IsCoprime A p
  · have hm : AdjoinRoot.mk p (A % p) = AdjoinRoot.mk p A := by
      symm
      rw [AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _
    simp [hc, chi3_resultant_prime (A % p) p hp, hm]
  · have hm : AdjoinRoot.mk p A = 0 := AdjoinRoot.mk_eq_zero.mpr
      (by by_contra h; exact hc (hi.coprime_iff_not_dvd.mpr h).symm)
    simp [hc, hm]

end FullMoment

namespace FullMoment
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

lemma jacobi_monic (a Q : Poly) (hQ : Q.Monic) :
    jacobi3 a Q = if IsCoprime a Q then
      ((normalizedFactors Q).map (fun p => chi3 (resultant p (a % p)))).prod else 0 := by
  classical
  by_cases hd : Q.natDegree = 0
  · rw [hQ.natDegree_eq_zero.mp hd]
    simp [jacobi3, isCoprime_one_right]
  unfold jacobi3
  rw [ite_eq_right hQ.ne_zero]
  simp only [hQ.leadingCoeff, inv_one, C_1, one_mul, hd, ite_false]
  by_cases hc : IsCoprime a Q
  · rw [ite_eq_right (not_not.mpr hc), ite_eq_left hc]
    exact (prod_multiset_map_count _ (fun p => chi3 (resultant p (a % p)))).symm
  · rw [ite_eq_left hc, ite_eq_right hc]

lemma jacobi_mul (a : Poly) {p q : Poly} (hp : p.Monic) (hq : q.Monic) :
    jacobi3 a (p * q) = jacobi3 a p * jacobi3 a q := by
  rw [jacobi_monic a _ (hp.mul hq), jacobi_monic a _ hp, jacobi_monic a _ hq,
    normalizedFactors_mul hp.ne_zero hq.ne_zero, Multiset.map_add,
    Multiset.prod_add, IsCoprime.mul_right_iff]
  split_ifs <;> simp_all

lemma jacobi_congr {a b Q : Poly} (hQ : Q.Monic) (h : Q ∣ a - b) :
    jacobi3 a Q = jacobi3 b Q := by
  have hc : IsCoprime a Q ↔ IsCoprime b Q := by
    obtain ⟨u, hu⟩ := h
    rw [show a = b + Q * u by rw [← hu]; ring]
    exact ⟨IsCoprime.of_add_mul_left_left, fun hh => hh.add_mul_left_left u⟩
  rw [jacobi_monic _ _ hQ, jacobi_monic _ _ hQ, hc]
  congr 2
  apply Multiset.map_congr rfl
  intro p hp
  rw [Polynomial.mod_eq_of_dvd_sub (dvd_trans (dvd_of_mem_normalizedFactors hp) h)]

lemma dvd_rem_sub (a Q : Poly) : Q ∣ a % Q - a := by
  exact ⟨-(a / Q), by rw [mul_neg, eq_sub_iff_add_eq.mpr (EuclideanDomain.mod_add_div a Q)]; ring⟩

theorem equiv_energy {A B : Type} [Fintype A] [Fintype B]
    {K : A → A → ℂ} {J : B → B → ℂ} (e : A ≃ B) (hJ : EnergyBound J)
    (h : ∀ x a, K x a = J (e x) (e a)) : EnergyBound K := by
  intro w
  have hw (x : A) : ∑ a, w a * K x a = ∑ b, w (e.symm b) * J (e x) b := by
    rw [← e.sum_comp (fun b => w (e.symm b) * J (e x) b)]
    simp only [h, Equiv.symm_apply_apply]
  simp_rw [hw]
  rw [e.sum_comp (fun x => ‖∑ b, w (e.symm b) * J x b‖^2), Fintype.card_congr e,
    ← e.symm.sum_comp (fun a => ‖w a‖^2)]
  exact hJ (fun b => w (e.symm b))

noncomputable def kernel (Q : Poly) (x a : ↥(vec Q.natDegree)) : ℂ :=
  (jacobi3 (x.val - a.val) Q : ℂ)

lemma mul_energy {p q : Poly} (hp : p.Monic) (hq : q.Monic)
    (e : ↥(vec (p*q).natDegree) ≃ ↥(vec p.natDegree) × ↥(vec q.natDegree))
    (he₁ : ∀ x, (e x).1.val = x.val % p) (he₂ : ∀ x, (e x).2.val = x.val % q)
    (ehp : EnergyBound (kernel p)) (ehq : EnergyBound (kernel q)) :
    EnergyBound (kernel (p*q)) := by
  apply equiv_energy e (product_energy ehp ehq)
  intro x a
  dsimp only [kernel]
  rw [jacobi_mul _ hp hq, Int.cast_mul, he₁, he₂, he₁, he₂]
  have h (Q : Poly) (hQ : Q.Monic) :
      jacobi3 (x.val - a.val) Q = jacobi3 (x.val % Q - a.val % Q) Q := by
    symm
    apply jacobi_congr hQ
    rw [sub_sub_sub_comm]
    exact dvd_sub (dvd_rem_sub _ _) (dvd_rem_sub _ _)
  rw [h p hp, h q hq]

end FullMoment

namespace FullMoment
open Polynomial

lemma dvd_sub_of_mod_eq {A B Q : Poly} (h : A % Q = B % Q) : Q ∣ A - B := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div] at h
  refine ⟨A / Q - B / Q, ?_⟩
  rw [mul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact h

section

noncomputable def splitVec (p q : Poly) (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q) :
    ↥(vec (p*q).natDegree) ≃ ↥(vec p.natDegree) × ↥(vec q.natDegree) := by
  let f : ↥(vec (p*q).natDegree) → ↥(vec p.natDegree) × ↥(vec q.natDegree) := fun x =>
    (⟨x.val % p, (vec_mem _ _).mpr (by
      rw [← degree_eq_natDegree hp.ne_zero]
      exact degree_mod_lt x.val hp.ne_zero)⟩,
     ⟨x.val % q, (vec_mem _ _).mpr (by
      rw [← degree_eq_natDegree hq.ne_zero]
      exact degree_mod_lt x.val hq.ne_zero)⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro x y h
    have h₁ : x.val % p = y.val % p := congrArg (fun z => z.1.val) h
    have h₂ : x.val % q = y.val % q := congrArg (fun z => z.2.val) h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_degree_lt (hc.mul_dvd (dvd_sub_of_mod_eq h₁) (dvd_sub_of_mod_eq h₂))
    rw [degree_eq_natDegree (hp.mul hq).ne_zero]
    exact (degree_sub_le _ _).trans_lt
      (max_lt ((vec_mem _ _).mp x.property) ((vec_mem _ _).mp y.property))
  · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      vec_card, vec_card, vec_card, natDegree_mul hp.ne_zero hq.ne_zero, pow_add]

@[simp] theorem splitVec_fst (p q : Poly) (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q)
    (x : ↥(vec (p*q).natDegree)) :
    (splitVec p q hp hq hc x).1.val = x.val % p := rfl

@[simp] theorem splitVec_snd (p q : Poly) (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q)
    (x : ↥(vec (p*q).natDegree)) :
    (splitVec p q hp hq hc x).2.val = x.val % q := rfl

end

theorem monic_squarefree_induction {P : Poly → Prop}
    (h1 : P 1)
    (hprime : ∀ p : Poly, p.Monic → Irreducible p → P p)
    (hmul : ∀ p q : Poly, p.Monic → q.Monic → Squarefree p → Squarefree q →
      IsCoprime p q → P p → P q → P (p*q))
    (Q : Poly) (hQ : Q.Monic) (hs : Squarefree Q) : P Q := by
  induction Q using WellFounded.induction (measure (fun A : Poly => A.natDegree)).wf with
  | h Q ih =>
    by_cases hu : IsUnit Q
    · rw [hQ.eq_one_of_isUnit hu]
      exact h1
    obtain ⟨p, hp, hi, q, rfl⟩ := exists_monic_irreducible_factor Q hu
    have hq := hp.of_mul_monic_left hQ
    refine hmul p q hp hq hs.of_mul_left hs.of_mul_right
      (IsRelPrime.of_squarefree_mul hs).isCoprime (hprime p hp hi) ?_
    refine ih q ?_ hq hs.of_mul_right
    change q.natDegree < (p * q).natDegree
    rw [natDegree_mul hp.ne_zero hq.ne_zero]
    exact Nat.lt_add_of_pos_left hi.natDegree_pos

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

lemma kernel_red (Q : Poly) (hQ : Q.Monic) (x : ↥(vec Q.natDegree)) (b : Poly) :
    kernel Q x (red Q hQ (-b)) = ((jacobi3 (x.val + b) Q : ℝ) : ℂ) := by
  rw [Complex.ofReal_intCast]
  unfold kernel
  congr 1
  apply jacobi_congr hQ
  change Q ∣ x.val - (-b) % Q - (x.val + b)
  rw [show x.val - (-b) % Q - (x.val + b) = -((-b) % Q - -b) by ring]
  exact dvd_neg.mpr (dvd_rem_sub _ _)

lemma kernel_second (Q : Poly) (hQ : Q.Monic) (he : EnergyBound (kernel Q))
    (H : ℕ) (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    (∑ c ∈ vec Q.natDegree, ‖∑ b ∈ vec H, α b * ((jacobi3 (c + b) Q : ℝ) : ℂ)‖^2)
      ≤ (3 : ℝ)^(Q.natDegree + (H - Q.natDegree) + H) := by
  have h := energy_fibers he (vec H) (fun b => red Q hQ (-b))
    (3^(H-Q.natDegree)) (fiber_neg Q hQ H) α hα
  simp only [kernel_red, Fintype.card_coe, vec_card, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← Finset.sum_coe_sort, pow_add, pow_add, mul_assoc]
  exact h

lemma mean_norm (Q c : Poly) (H : ℕ) (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    ‖(∑ b ∈ vec H, α b * ((jacobi3 (c + b) Q : ℝ) : ℂ)) / ((3 : ℝ)^H : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (3:ℝ))]
  rw [div_le_iff₀ (by positivity), one_mul]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _b ∈ vec H, (1 : ℝ)) (sum_le_sum fun b hb => ?_) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (jacobi3_abs_le _ _)).trans (hα b hb)
  · simp [vec_card]

theorem kernel_moment (Q : Poly) (hQ : Q.Monic) (he : EnergyBound (kernel Q))
    (r H : ℕ) (hr : 1 ≤ r) (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    (∑ c ∈ vec Q.natDegree, ‖(∑ b ∈ vec H, α b * ((jacobi3 (c + b) Q : ℝ) : ℂ)) /
      ((3 : ℝ)^H : ℂ)‖^(2*r)) ≤ (3 : ℝ)^(Q.natDegree - H) := by
  refine (sum_le_sum (fun c _ => pow_le_pow_of_le_one (norm_nonneg _)
    (mean_norm Q c H α hα) (show 2 ≤ 2*r by omega))).trans ?_
  simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : 0 < (3 : ℝ)), div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_mul (3:ℝ) H, ← pow_add,
    show Q.natDegree - H + H * 2 = Q.natDegree + (H - Q.natDegree) + H by omega]
  exact kernel_second Q hQ he H α hα

lemma one_energy : EnergyBound (kernel 1) := by
  have h : Fintype.card ↥(vec (1:Poly).natDegree) = 1 := by
    simp [vec_card]
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  have hu : (univ : Finset ↥(vec (1:Poly).natDegree)) = {x} := by
    ext y
    simp [hx y]
  intro w
  simp [hu, vec_card, kernel, jacobi3]

lemma all_kernel_bound (hker : ∀ Q : Poly, Q.Monic → Squarefree Q → EnergyBound (kernel Q))
    (r L H : ℕ) (hr : 1 ≤ r) (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    mainSum r L H α ≤ (3 : ℝ)^(L + (L - H)) := by
  have hm : (mods L).card ≤ 3 ^ L := by
    unfold mods
    refine (card_filter_le _ _).trans
      ((@Finset.card_image_le (Fin L → ZMod 3) Poly univ _ (Classical.decEq _)).trans ?_)
    simp [ZMod.card]
  refine le_trans (b := ∑ _Q ∈ mods L, (3 : ℝ)^(L - H)) (sum_le_sum fun Q hQ => ?_) ?_
  · obtain ⟨hmQ, hd, hs⟩ := mods_mem hQ
    subst L
    exact kernel_moment Q hmQ (hker Q hmQ hs) r H hr α hα
  · rw [sum_const, nsmul_eq_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

theorem prime_energy (p : Poly) (hp : p.Monic) (hi : Irreducible p) :
    EnergyBound (kernel p) := by
  let : Fact (Irreducible p) := ⟨hi⟩
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (vecAdjoin p hp)
  have ho : Odd (Fintype.card (AdjoinRoot p)) := by
    rw [← Fintype.card_congr (vecAdjoin p hp), Fintype.card_coe, vec_card]
    exact Odd.pow (by decide : Odd 3)
  apply equiv_energy (vecAdjoin p hp) (field_energy (char_odd ho))
  intro x a
  rw [kernel, jacobi_prime _ _ hp, map_sub]
  rfl

theorem squarefree_energy (Q : Poly) (hQ : Q.Monic) (hs : Squarefree Q) :
    EnergyBound (kernel Q) := by
  refine monic_squarefree_induction (P := fun t => EnergyBound (kernel t))
    one_energy prime_energy ?_ Q hQ hs
  intro p q hp hq _ _ hc h₁ h₂
  exact mul_energy hp hq (splitVec p q hp hq hc)
    (fun _ => rfl) (fun _ => rfl) h₁ h₂

theorem energy_total (r L H : ℕ) (hr : 1 ≤ r) (α : Poly → ℂ)
    (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    mainSum r L H α ≤ (3 : ℝ)^(L + (L - H)) :=
  all_kernel_bound squarefree_energy r L H hr α hα

theorem energy_range (r n L H : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε)
    (α : Poly → ℂ) (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1)
    (h : r = 1 ∨ (L : ℝ) ≤ H + ε * n ∨ H = 0) :
    mainSum r L H α ≤ (3 : ℝ)^((L : ℝ) + ε * n) +
      (3 : ℝ)^(2 * (L : ℤ) - (r : ℤ) * H) := by
  by_cases hH : H = 0
  · exact small_degree_range r n L H ε α hα (.inr hH)
  refine (energy_total r L H hr α hα).trans ?_
  by_cases hL : (L : ℝ) ≤ H + ε * n
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_add]
    apply add_le_add le_rfl
    rcases le_total H L with hle | hle
    · rw [Nat.cast_sub hle]
      linarith
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      positivity
  · have hr₁ := h.resolve_right (not_or.mpr ⟨hL, hH⟩)
    have hlt : H < L := by
      have : (H:ℝ) < L := by linarith [show 0 ≤ ε * n by positivity]
      exact_mod_cast this
    subst r
    apply le_add_of_nonneg_of_le (by positivity)
    rw [show 2 * (L : ℤ) - ((1 : ℕ) : ℤ) * H = ((L + (L - H) : ℕ) : ℤ) by omega,
        zpow_natCast]

end FullMoment

namespace FullMoment
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical

lemma gcd_classes_card (L : ℕ) {Δ : Poly} (hΔ : Δ ≠ 0) :
    ((mods L).image fun Q => gcd Q Δ).card ≤ 2 ^ (normalizedFactors Δ).toFinset.card := by
  rw [← card_powerset]
  have recov (d : Poly) (hd : d ∈ (mods L).image fun Q => gcd Q Δ) :
      ((normalizedFactors d).toFinset.val).prod = d := by
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hd
    have hs := (mods_mem hQ).2.2.squarefree_of_dvd (gcd_dvd_left Q Δ)
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
      ((squarefree_iff_nodup_normalizedFactors hs.ne_zero).mp hs),
      prod_normalizedFactors_eq hs.ne_zero, gcd_normalized]
  apply card_le_card_of_injOn (fun d : Poly => (normalizedFactors d).toFinset)
  · intro d hd
    obtain ⟨Q, _, rfl⟩ := mem_image.mp hd
    apply mem_powerset.mpr
    intro p hp
    have hdiv := gcd_dvd_right Q Δ
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
      (ne_zero_of_dvd_ne_zero hΔ hdiv) hΔ).mp hdiv
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
  · intro d hd e he h
    exact (recov d hd).symm.trans ((congrArg (fun s : Finset Poly => s.val.prod) h).trans
      (recov e he))

lemma gcd_class_card (L : ℕ) (Δ d : Poly) (hd : d.Monic) :
    ((mods L).filter fun Q => gcd Q Δ = d).card ≤ 3 ^ (L - d.natDegree) := by
  apply le_trans _ (fiber_neg d hd L (red d hd (X ^ L)))
  apply card_le_card_of_injOn (fun Q : Poly => Q - X ^ L)
  · intro Q hQ
    obtain ⟨hQ, he⟩ := mem_filter.mp hQ
    apply mem_filter.mpr
    constructor
    · simp only [mods, mem_filter, mem_image] at hQ
      obtain ⟨⟨a, _, rfl⟩, _⟩ := hQ
      simp only [add_sub_cancel_left, vec, mem_image]
      exact ⟨a, mem_univ _, rfl⟩
    · apply Subtype.ext
      apply mod_eq_of_dvd_sub
      have hdQ : d ∣ Q := he ▸ gcd_dvd_left Q Δ
      rw [neg_sub, sub_right_comm, sub_self, zero_sub]
      exact dvd_neg.mpr hdQ
  · intro d _ e _ h
    exact sub_left_inj.mp h

lemma gcd_norm_sum (L : ℕ) {Δ : Poly} (hΔ : Δ ≠ 0) :
    (∑ Q ∈ mods L, (3 : ℝ) ^ (gcd Q Δ).natDegree) ≤
      (2 : ℝ) ^ (normalizedFactors Δ).toFinset.card * (3 : ℝ) ^ L := by
  let s := (mods L).image fun Q => gcd Q Δ
  have hm (Q : Poly) (hQ : Q ∈ mods L) : gcd Q Δ ∈ s := mem_image_of_mem _ hQ
  rw [← sum_fiberwise_of_maps_to' hm (fun d => (3 : ℝ) ^ d.natDegree)]
  refine le_trans (b := ∑ _d ∈ s, (3 : ℝ) ^ L) (sum_le_sum ?_) ?_
  · intro d hd
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hd
    have hle := (natDegree_le_of_dvd (gcd_dvd_left Q Δ) (mods_mem hQ).1.ne_zero).trans
      (mods_mem hQ).2.1.le
    have hn := ne_zero_of_dvd_ne_zero hΔ (gcd_dvd_right Q Δ)
    have hmon := (normalize_eq_self_iff_monic hn).mp (gcd_normalized _ _)
    rw [sum_const, nsmul_eq_mul]
    calc
      _ ≤ (3 : ℝ) ^ (L - (gcd Q Δ).natDegree) * (3 : ℝ) ^ (gcd Q Δ).natDegree := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast gcd_class_card L Δ (gcd Q Δ) hmon
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]
  · rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast gcd_classes_card L hΔ

lemma distinct_degrees {P : Poly} (hP : P ≠ 0) :
    (∑ p ∈ (normalizedFactors P).toFinset, p.natDegree) ≤ P.natDegree := by
  have hm := (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le (normalizedFactors P))).trans
    (prod_normalizedFactors hP).dvd
  rw [← Multiset.toFinset_val] at hm
  have hv := natDegree_le_of_dvd hm hP
  rw [natDegree_multiset_prod _ (by
    simpa only [Finset.mem_val, Multiset.mem_toFinset] using zero_notMem_normalizedFactors P)] at hv
  exact hv

lemma distinct_weight (K δ : ℝ) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : Poly, P ≠ 0 →
    K ^ (normalizedFactors P).toFinset.card ≤ B * (3 : ℝ) ^ (δ * P.natDegree) := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt K (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hδ)
  refine ⟨K ^ (3 ^ D : ℕ), by positivity, fun P hP => ?_⟩
  let s := (normalizedFactors P).toFinset
  let low (p : Poly) := p.natDegree < D
  have hlow : (s.filter low).card ≤ 3 ^ D := by
    rw [← vec_card]
    apply card_le_card
    intro p hp
    rw [vec_mem]
    have h : p.natDegree < D := (mem_filter.mp hp).2
    exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
  have hhigh : D * (s.filter fun p => ¬low p).card ≤ P.natDegree := by
    calc
      _ = ∑ _p ∈ s.filter (fun p => ¬low p), D := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ s.filter (fun p => ¬low p), p.natDegree :=
        sum_le_sum fun p hp => Nat.le_of_not_lt (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ s, p.natDegree :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ _ := distinct_degrees hP
  change K ^ s.card ≤ _
  rw [← card_filter_add_card_filter_not low, pow_add]
  refine mul_le_mul (pow_le_pow_right₀ hK hlow) ?_ (by positivity) (by positivity)
  calc
    _ ≤ (((3 : ℝ) ^ δ) ^ D) ^ (s.filter fun p => ¬low p).card :=
      pow_le_pow_left₀ hk.le hD.le _
    _ = (3 : ℝ) ^ (δ * ((D * (s.filter fun p => ¬low p).card : ℕ) : ℝ)) := by
      rw [← pow_mul, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hhigh) hδ.le)

theorem modulus_weight_sum (K C ε : ℝ) (hK : 1 ≤ K) (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n L : ℕ, (L : ℝ) ≤ C * n → ∀ Δ : Poly, Δ ≠ 0 →
    (Δ.natDegree : ℝ) ≤ C * n →
    (∑ Q ∈ mods L, K ^ (normalizedFactors Q).toFinset.card *
      (3 : ℝ) ^ (((gcd Q Δ).natDegree : ℝ) / 2)) ≤ B * (3 : ℝ) ^ ((L : ℝ) + ε * n) := by
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨B, hB, hb⟩ := distinct_weight K δ hK hδ
  obtain ⟨A, hA, ha⟩ := distinct_weight 2 δ (by norm_num) hδ
  refine ⟨B * A, by positivity, fun n L hL Δ hΔ hdeg => ?_⟩
  calc
    _ ≤ ∑ Q ∈ mods L, (B * (3 : ℝ) ^ (δ * L)) * (3 : ℝ) ^ (gcd Q Δ).natDegree := by
      refine sum_le_sum fun Q hQ => ?_
      have h := hb Q (mods_mem hQ).1.ne_zero
      rw [(mods_mem hQ).2.1] at h
      refine mul_le_mul h ?_ (by positivity) (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (half_le_self (Nat.cast_nonneg _))
    _ ≤ (B * (3 : ℝ) ^ (δ * L)) *
        ((A * (3 : ℝ) ^ (δ * Δ.natDegree)) * (3 : ℝ) ^ L) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (gcd_norm_sum L hΔ).trans
        (mul_le_mul_of_nonneg_right (ha Δ hΔ) (by positivity))
    _ = B * A * (3 : ℝ) ^ ((L : ℝ) + (δ * L + δ * Δ.natDegree)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      apply add_le_add_right
      calc
        _ ≤ δ * (C * n) + δ * (C * n) := add_le_add
          (mul_le_mul_of_nonneg_left hL hδ.le) (mul_le_mul_of_nonneg_left hdeg hδ.le)
        _ = ε * n := by unfold δ; field_simp; ring

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

lemma delta_exists {r H : ℕ} (b : Fin (2*r) → ↥(vec H)) :
    ∃ Δ : Poly, Δ ≠ 0 ∧ Δ.natDegree ≤ (2*r)^2 * H ∧
    ∀ p : Poly, ¬ p ∣ Δ → ∀ i j, p ∣ (b i).val - (b j).val → (b i).val = (b j).val := by
  let f (z : Fin (2*r) × Fin (2*r)) := (b z.1).val - (b z.2).val
  let s := univ.filter (fun z => f z ≠ 0)
  have hn : ∀ z ∈ s, f z ≠ 0 := fun _ hz => (mem_filter.mp hz).2
  refine ⟨∏ z ∈ s, f z, prod_ne_zero_iff.mpr hn, ?_, ?_⟩
  · rw [natDegree_prod _ _ hn]
    have hd (i : Fin (2*r)) : (b i).val.degree < (H : WithBot ℕ) :=
      (vec_mem _ _).mp (b i).property
    calc
      _ ≤ ∑ _z ∈ s, H := by
        refine sum_le_sum fun z hz => ?_
        have h : (f z).degree < (H : WithBot ℕ) :=
          (degree_sub_le _ _).trans_lt (max_lt (hd z.1) (hd z.2))
        exact ((natDegree_lt_iff_degree_lt (hn z hz)).mpr h).le
      _ = s.card * H := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right H (by simpa [sq] using card_le_univ s)
  · intro p hp i j hij
    by_contra hne
    have hx : (i, j) ∈ s := mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hne⟩
    change p ∣ f (i, j) at hij
    have hf : f (i, j) ∣ ∏ z ∈ s, f z := Finset.dvd_prod_of_mem f hx
    exact hp (hij.trans hf)

lemma odd_coe {r H : ℕ} (b : Fin (2*r) → ↥(vec H)) (h : ¬ evenTuple (vec H) r b) :
    ¬ ∀ y : Poly, Even ((Finset.univ.filter fun i => (b i).val = y).card) := by
  intro he
  apply h
  intro y
  have hy := he y.val
  refine Eq.mp (congrArg Even ?_) hy
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, Subtype.val_inj]

end FullMoment

namespace FullMoment
open GCDMonoid
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

noncomputable def symSum {ι : Type} [Fintype ι] (b : ι → Poly) (Q : Poly) : ℝ :=
  ∑ x ∈ vec Q.natDegree, ∏ i, (jacobi3 (x + b i) Q : ℝ)

lemma symSum_triv {ι : Type} [Fintype ι] (b : ι → Poly) (Q : Poly) :
    |symSum b Q| ≤ (3 : ℝ)^Q.natDegree := by
  unfold symSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _x ∈ vec Q.natDegree, (1:ℝ)) (sum_le_sum fun x _ => ?_) ?_
  · rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => jacobi3_abs_le _ _)
  · simp [vec_card]

lemma symSum_mul {ι : Type} [Fintype ι] (b : ι → Poly) (p q : Poly)
    (hp : p.Monic) (hq : q.Monic) (hc : IsCoprime p q) :
    symSum b (p*q) = symSum b p * symSum b q := by
  let e := splitVec p q hp hq hc
  let g := fun Q : Poly => fun x : ↥(vec Q.natDegree) =>
    ∏ i, (jacobi3 (x.val + b i) Q : ℝ)
  have hh (Q : Poly) : symSum b Q = ∑ x, g Q x := (sum_coe_sort _ _).symm
  rw [hh, hh, hh, sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type (fun z => g p z.1 * g q z.2),
      ← Equiv.sum_comp e (fun z => g p z.1 * g q z.2)]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [g]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hr (Q : Poly) (hQ : Q.Monic) :
      jacobi3 (x.val % Q + b i) Q = jacobi3 (x.val + b i) Q := by
    apply jacobi_congr hQ
    rw [add_sub_add_right_eq_sub]
    exact dvd_rem_sub _ _
  rw [jacobi_mul _ hp hq, Int.cast_mul]
  change _ = (jacobi3 (x.val % p + b i) p : ℝ) * (jacobi3 (x.val % q + b i) q : ℝ)
  rw [hr p hp, hr q hq]

lemma coprime_degree {p q : Poly} (hp : p.Monic) (hq : q.Monic)
    (hc : IsCoprime p q) (Δ : Poly) :
    (gcd p Δ).natDegree + (gcd q Δ).natDegree ≤ (gcd (p*q) Δ).natDegree := by
  rw [← natDegree_mul (gcd_ne_zero_of_left hp.ne_zero) (gcd_ne_zero_of_left hq.ne_zero)]
  have h := (hc.of_isCoprime_of_dvd_left (gcd_dvd_left p Δ)).of_isCoprime_of_dvd_right
    (gcd_dvd_left q Δ)
  exact natDegree_le_of_dvd (dvd_gcd (mul_dvd_mul (gcd_dvd_left _ _) (gcd_dvd_left _ _))
    (h.mul_dvd (gcd_dvd_right _ _) (gcd_dvd_right _ _)))
      (gcd_ne_zero_of_left (hp.mul hq).ne_zero)

lemma coprime_count {p q : Poly} (hp : p.Monic) (hq : q.Monic)
    (sp : Squarefree p) (sq : Squarefree q) (hc : IsCoprime p q) :
    (normalizedFactors (p*q)).toFinset.card =
    (normalizedFactors p).toFinset.card + (normalizedFactors q).toFinset.card := by
  have h (a : Poly) (ha : Squarefree a) : (normalizedFactors a).toFinset.card =
      (normalizedFactors a).card :=
    Multiset.toFinset_card_of_nodup ((squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha)
  rw [h _ (squarefree_mul_iff.mpr ⟨hc.isRelPrime, sp, sq⟩), h _ sp, h _ sq,
      normalizedFactors_mul hp.ne_zero hq.ne_zero, Multiset.card_add]

theorem symSum_bound {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly)
    (K : ℝ) (hK : 1 ≤ K) (hpr : ∀ p : Poly, p.Monic → Irreducible p → ¬ p ∣ Δ →
      |symSum b p| ≤ K * (3 : ℝ)^((p.natDegree : ℝ)/2))
    (Q : Poly) (hQ : Q.Monic) (hs : Squarefree Q) :
    |symSum b Q| ≤ K ^ (normalizedFactors Q).toFinset.card *
      (3 : ℝ)^(((gcd Q Δ).natDegree : ℝ)/2) * (3 : ℝ)^((Q.natDegree : ℝ)/2) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine monic_squarefree_induction (P := fun M =>
    |symSum b M| ≤ K ^ (normalizedFactors M).toFinset.card *
      (3 : ℝ)^(((gcd M Δ).natDegree : ℝ)/2) * (3 : ℝ)^((M.natDegree : ℝ)/2))
      ?_ ?_ ?_ Q hQ hs
  · refine (symSum_triv b 1).trans ?_
    simp only [natDegree_one, pow_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK)
      (Real.one_le_rpow (by norm_num) (by positivity))
  · intro p hp hi
    rw [normalizedFactors_irreducible hi]
    simp only [Multiset.toFinset_singleton, card_singleton, pow_one]
    by_cases hd : p ∣ Δ
    · have hdg : p.natDegree ≤ (gcd p Δ).natDegree :=
        natDegree_le_of_dvd (dvd_gcd (dvd_refl p) hd) (gcd_ne_zero_of_left hp.ne_zero)
      refine (symSum_triv b p).trans ?_
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hK)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [show (p.natDegree:ℝ) ≤ (gcd p Δ).natDegree by exact_mod_cast hdg]
    · refine (hpr p hp hi hd).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0.le
        (Real.one_le_rpow (by norm_num) (by positivity))) (by positivity)
  · intro p q hp hq sp sq hc h₁ h₂
    rw [symSum_mul b p q hp hq hc, abs_mul, coprime_count hp hq sp sq hc, pow_add,
        natDegree_mul hp.ne_zero hq.ne_zero, Nat.cast_add, add_div,
        Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans ?_
    have hg := coprime_degree hp hq hc Δ
    have hw : (3:ℝ)^(((gcd p Δ).natDegree : ℝ)/2) * (3:ℝ)^(((gcd q Δ).natDegree : ℝ)/2) ≤
        (3:ℝ)^(((gcd (p*q) Δ).natDegree : ℝ)/2) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 3), ← add_div]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (by exact_mod_cast hg) (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity))
    exact le_of_eq (by ring)

end FullMoment

/- Excerpts from Conjectures.TwinPrimes.F3ChowlaPelletDiscriminantAndCubicShiftCharacter.Weights
   (verified source d93b06ac31c2cd3b7d878f07cdb7b243d7651f7c1a7eb97ffccd4a3f1c1010fd). -/
namespace Chowla02
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
theorem quad_abs_le_one (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- Removing a square factor loses at most one unit for each distinct
root of that square. A zero of the odd factor needs no special case. -/
theorem quad_remove_square (f g : F → F) (D : Finset F)
    (hD : ∀ x, g x = 0 → x ∈ D) :
    |∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ)| ≤
      |∑ x : F, (quadraticChar F (f x) : ℝ)| + D.card := by
  let e := fun x => (quadraticChar F (f x * (g x)^2) : ℝ) - quadraticChar F (f x)
  have he (x : F) (hx : g x ≠ 0) : e x = 0 := by
    simp only [e, map_mul, quadraticChar_sq_one' hx, mul_one, sub_self]
  have he' : ∑ x : F, e x = ∑ x ∈ D, e x :=
    (sum_subset (subset_univ D) fun x _ hx => he x fun hg => hx (hD x hg)).symm
  have hb : |∑ x : F, e x| ≤ (D.card : ℝ) := by
    rw [he']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt (x : F) (_ : x ∈ D) : |e x| ≤ 1 := by
      by_cases hx : g x = 0
      · simpa [e, hx] using quad_abs_le_one (f x)
      simp [he x hx]
    simpa using sum_le_card_nsmul D (fun x => |e x|) 1 hpt
  have hid : ∑ x : F, (quadraticChar F (f x * (g x)^2) : ℝ) =
      (∑ x : F, (quadraticChar F (f x) : ℝ)) + ∑ x : F, e x := by
    unfold e
    rw [sum_sub_distrib]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end Chowla02
/- MomentLocal -/
namespace Chowla02

open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

/-- The roots of the factors x + a i are the negatives of the shifts. -/
def momentMultiplicity (a : Fin (2 * r) → F) (y : F) : ℕ :=
  (univ.filter fun i => -a i = y).card

noncomputable def momentOddRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => ¬ Even (momentMultiplicity a y)

noncomputable def momentEvenRoots (a : Fin (2 * r) → F) : Finset F :=
  univ.filter fun y => 0 < momentMultiplicity a y ∧ Even (momentMultiplicity a y)

theorem momentOddRoots_empty_iff (a : Fin (2 * r) → F) :
    momentOddRoots a = ∅ ↔ ∀ y : F, Even ((univ.filter fun i => a i = y).card) := by
  constructor
  · intro he y
    have h : Even (momentMultiplicity a (-y)) := by
      by_contra hn
      have hm : -y ∈ momentOddRoots a := mem_filter.mpr ⟨mem_univ _, hn⟩
      rw [he] at hm
      exact (notMem_empty _ hm).elim
    simpa only [momentMultiplicity, neg_inj] using h
  · intro he
    apply eq_empty_of_forall_notMem
    intro y hy
    apply (mem_filter.mp hy).2
    simpa only [momentMultiplicity, neg_eq_iff_eq_neg] using he (-y)

theorem momentMultiplicity_sum (a : Fin (2 * r) → F) :
    ∑ y : F, momentMultiplicity a y = 2 * r := by
  simpa only [momentMultiplicity, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin]
    using sum_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun _ => (1 : ℕ))

theorem moment_root_cards (a : Fin (2 * r) → F) :
    (momentOddRoots a).card ≤ 2 * r ∧ (momentEvenRoots a).card ≤ r := by
  have count (s : Finset F) (m : ℕ) (hm : ∀ y ∈ s, m ≤ momentMultiplicity a y) :
      s.card * m ≤ 2 * r := by
    calc
      _ = ∑ _y ∈ s, m := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ s, momentMultiplicity a y := sum_le_sum hm
      _ ≤ ∑ y : F, momentMultiplicity a y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
      _ = _ := momentMultiplicity_sum a
  have hu := count (momentOddRoots a) 1 (by
    intro y hy
    have h := (mem_filter.mp hy).2
    rw [Nat.even_iff] at h
    omega)
  have he := count (momentEvenRoots a) 2 (by
    intro y hy
    obtain ⟨hp, hh⟩ := (mem_filter.mp hy).2
    rw [Nat.even_iff] at hh
    omega)
  omega

/-- At a positive even multiplicity the square retains the zero at the
root. Odd multiplicities can be replaced by one, including at zero. -/
private theorem quad_power_restrict (z : F) (m : ℕ) :
    quadraticChar F (z ^ m) =
      quadraticChar F ((if ¬ Even m then z else 1) *
        (if 0 < m ∧ Even m then z else 1) ^ 2) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases he : Even m
  · rw [ite_eq_right (not_not.mpr he), ite_eq_left (And.intro (Nat.pos_of_ne_zero hm) he), one_mul]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) := by rw [Nat.even_iff] at he; omega
    rw [h, pow_mul, map_pow, quadraticChar_sq_one' hz, one_pow]
  · rw [ite_eq_left he, ite_eq_right (fun h => he h.2), one_pow, mul_one]
    by_cases hz : z = 0
    · simp [hz, hm]
    have h : m = 2 * (m / 2) + 1 := by rw [Nat.even_iff] at he; omega
    rw [h, pow_succ, pow_mul, map_mul, map_pow, quadraticChar_sq_one' hz, one_pow, one_mul]

theorem moment_char_factor (a : Fin (2 * r) → F) (x : F) :
    quadraticChar F (∏ i, (x + a i)) =
      quadraticChar F ((∏ y ∈ momentOddRoots a, (x - y)) *
        (∏ y ∈ momentEvenRoots a, (x - y)) ^ 2) := by
  have hg : (∏ i, (x + a i)) = ∏ y : F, (x - y) ^ momentMultiplicity a y := by
    simpa only [momentMultiplicity, prod_const, sub_neg_eq_add] using
      (prod_fiberwise' (univ : Finset (Fin (2 * r))) (fun i => -a i) (fun y => x - y)).symm
  rw [hg, momentOddRoots, momentEvenRoots, prod_filter, prod_filter,
    ← prod_pow, ← prod_mul_distrib, map_prod, map_prod]
  exact prod_congr rfl fun y _ => quad_power_restrict (x - y) (momentMultiplicity a y)

/-- Distinct odd roots enter the Stepanov estimate. The loss from even
multiplicities is at most one per distinct positive even root. -/
theorem moment_local_roots (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (hU : (momentOddRoots a).Nonempty) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      16 * ((momentOddRoots a).card : ℝ) * Real.sqrt (Fintype.card F) +
        (momentEvenRoots a).card := by
  have hsq := TgfqtLongProof.Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le
    (by omega : ringChar F ≠ 2) hU
  simp_rw [moment_char_factor a]
  let g (x : F) := ∏ y ∈ momentEvenRoots a, (x - y)
  have hg (x : F) (hx : g x = 0) : x ∈ momentEvenRoots a := by
    obtain ⟨y, hy, he⟩ := prod_eq_zero_iff.mp hx
    exact (sub_eq_zero.mp he).symm ▸ hy
  exact (quad_remove_square (fun x => ∏ y ∈ momentOddRoots a, (x - y))
    g (momentEvenRoots a) hg).trans (add_le_add hsq le_rfl)

theorem moment_local (hF : ringChar F = 3) (a : Fin (2 * r) → F)
    (ha : ¬ ∀ y : F, Even ((univ.filter fun i => a i = y).card)) :
    |∑ x : F, (quadraticChar F (∏ i, (x + a i)) : ℝ)| ≤
      33 * (r : ℝ) * Real.sqrt (Fintype.card F) := by
  have hu := nonempty_iff_ne_empty.mpr (mt (momentOddRoots_empty_iff a).mp ha)
  obtain ⟨ho, he⟩ := moment_root_cards a
  have ho' : ((momentOddRoots a).card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast ho
  have he' : ((momentEvenRoots a).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast he
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fintype.card_pos (α := F)))
  refine (moment_local_roots hF a hu).trans ?_
  calc
    _ ≤ 16 * (2 * (r : ℝ)) * Real.sqrt (Fintype.card F) +
        (r : ℝ) * Real.sqrt (Fintype.card F) :=
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho' (by norm_num))
        (Real.sqrt_nonneg _)) (he'.trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hs)))
    _ = _ := by ring
end Chowla02

namespace FullMoment

open Finset Polynomial
open scoped Classical

lemma odd_after_mk {r : ℕ} (p : Poly) [DecidableEq (AdjoinRoot p)] (b : Fin (2 * r) → Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ i j, p ∣ b i - b j → b i = b j) :
    ¬ ∀ y : AdjoinRoot p, Even ((univ.filter fun i => AdjoinRoot.mk p (b i) = y).card) := by
  intro hall
  apply hodd
  intro y
  by_cases hy : ∃ j, b j = y
  · obtain ⟨j, rfl⟩ := hy
    have he : (univ.filter fun i => b i = b j) =
        (univ.filter fun i => AdjoinRoot.mk p (b i) = AdjoinRoot.mk p (b j)) := by
      refine filter_congr fun i _ => ⟨fun h => congrArg _ h, fun h => ?_⟩
      exact hsep i j (AdjoinRoot.mk_eq_mk.mp h)
    rw [he]
    exact hall _
  · have hy' : ∀ i, b i ≠ y := not_exists.mp hy
    simp [hy']

lemma jacobi_prime_moment_eq {r : ℕ} (p : Poly) [Fact (Irreducible p)]
    [Fintype (AdjoinRoot p)] [DecidableEq (AdjoinRoot p)] (hp : p.Monic)
    (b : Fin (2 * r) → Poly) :
    (∑ c ∈ vec p.natDegree, ∏ i, (jacobi3 (c + b i) p : ℝ)) =
      ∑ x : AdjoinRoot p,
        (quadraticChar (AdjoinRoot p) (∏ i, (x + AdjoinRoot.mk p (b i))) : ℝ) := by
  rw [← sum_attach, ← Equiv.sum_comp (vecAdjoin p hp)]
  refine sum_congr rfl fun x _ => ?_
  rw [map_prod, Int.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [jacobi_prime _ p hp, map_add]
  rfl

lemma jacobi_prime_moment {r : ℕ} (p : Poly) (hp : p.Monic) (hi : Irreducible p)
    (b : Fin (2 * r) → Poly)
    (hodd : ¬ ∀ y : Poly, Even ((univ.filter fun i => b i = y).card))
    (hsep : ∀ i j, p ∣ b i - b j → b i = b j) :
    |∑ c ∈ vec p.natDegree, ∏ i, (jacobi3 (c + b i) p : ℝ)| ≤
      33 * (r : ℝ) * (3 : ℝ)^((p.natDegree : ℝ) / 2) := by
  have : Fact (Irreducible p) := ⟨hi⟩
  let : Fintype (AdjoinRoot p) := Fintype.ofEquiv _ (vecAdjoin p hp)
  let : DecidableEq (AdjoinRoot p) := Classical.decEq _
  have hchar : ringChar (AdjoinRoot p) = 3 := by
    have : CharP (AdjoinRoot p) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot p)).injective 3
    exact ringChar.eq (AdjoinRoot p) 3
  have hcard : Fintype.card (AdjoinRoot p) = 3^p.natDegree := by
    rw [← Fintype.card_congr (vecAdjoin p hp), Fintype.card_coe, vec_card]
  rw [jacobi_prime_moment_eq p hp b]
  refine (Chowla02.moment_local hchar (fun i => AdjoinRoot.mk p (b i))
    (odd_after_mk p b hodd hsep)).trans ?_
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_one_div]

end FullMoment

namespace FullMoment
open Finset Polynomial
open scoped Classical

lemma oddSum_le {r L H : ℕ} {α : Poly → ℂ} (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ f : Fin (2*r) → ↥(vec H), ¬evenTuple (vec H) r f →
      |corr (vec H) (rows L) r rowChar f| ≤ B) :
    ‖oddSum r L H α‖ ≤ B := by
  let s := univ.filter (fun f : Fin (2*r) → ↥(vec H) => ¬evenTuple (vec H) r f)
  have hs : (s.card : ℝ) ≤ ((3:ℝ)^H)^(2*r) := by
    have h : s.card ≤ (3^H)^(2*r) := by
      simpa only [Fintype.card_fun, Fintype.card_coe, vec_card, Fintype.card_fin] using
        card_le_univ s
    exact_mod_cast h
  rw [oddSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((3:ℝ)^H)^(2*r)), div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ _f ∈ s, B) (sum_le_sum fun f hf => ?_) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phase_bound _ _ _ hα f)).trans
      (hc f (mem_filter.mp hf).2)
  · rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hs hB

lemma main_le_odd_add {r L H : ℕ} {α : Poly → ℂ} (hα : ∀ b ∈ vec H, ‖α b‖ ≤ 1) :
    mainSum r L H α ≤ ‖oddSum r L H α‖ +
      (r : ℝ)^(2*r) * (3 : ℝ)^(2*(L : ℤ) - (r : ℤ)*H) := by
  have h := norm_sub_le (oddSum r L H α) (oddSum r L H α - (mainSum r L H α : ℂ))
  rw [sub_sub_cancel, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans
    (add_le_add le_rfl (full_modulus_diagonal _ _ _ _ hα))

end FullMoment

namespace FullMoment
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

lemma corr_eq_sum {r L H : ℕ} (b : Fin (2*r) → ↥(vec H)) :
    corr (vec H) (rows L) r rowChar b =
      ∑ Q ∈ mods L, symSum (fun i => (b i).val) Q := by
  unfold corr rows rowChar
  rw [sum_product]
  refine sum_congr rfl fun Q hQ => ?_
  rw [symSum, (mods_mem hQ).2.1]

theorem corr_short (r : ℕ) (C δ : ℝ) (hr : 1 ≤ r) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n L H : ℕ, (L : ℝ) ≤ C * n → (H : ℝ) ≤ C * n →
      ∀ b : Fin (2*r) → ↥(vec H), ¬evenTuple (vec H) r b →
        |corr (vec H) (rows L) r rowChar b| ≤ B * (3 : ℝ)^(3 * (L : ℝ)/2 + δ * n) := by
  let K := 33 * (r : ℝ)
  have hK : 1 ≤ K := by
    have : 1 ≤ (r : ℝ) := by exact_mod_cast hr
    unfold K
    linarith
  let D := ((2 * (r : ℝ))^2 + 1) * C
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨B,hB,hg⟩ := modulus_weight_sum K D δ hK hD hδ
  refine ⟨B, hB, fun n L H hL hH b hb => ?_⟩
  obtain ⟨Δ, hΔ, hd, hsep⟩ := delta_exists b
  have hm : C * n ≤ D * n := by
    unfold D
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (2 * (r : ℝ))])
  have hdΔ : (Δ.natDegree:ℝ) ≤ D * n := by
    have h₁ : (Δ.natDegree:ℝ) ≤ (2 * (r:ℝ))^2 * H := by exact_mod_cast hd
    unfold D
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul (by linarith) hH (by positivity) (by positivity))
  rw [corr_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ Q ∈ mods L, K ^ (normalizedFactors Q).toFinset.card *
      (3 : ℝ)^(((gcd Q Δ).natDegree : ℝ)/2) * (3 : ℝ)^((L : ℝ)/2)) ?_ ?_
  · refine sum_le_sum fun Q hQ => ?_
    obtain ⟨hq, he, hs⟩ := mods_mem hQ
    rw [← he]
    exact symSum_bound _ Δ K hK
      (fun p hp hi hnd => jacobi_prime_moment p hp hi _ (odd_coe b hb) (hsep p hnd)) Q hq hs
  · rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hg n L (hL.trans hm) Δ hΔ hdΔ)
      (by positivity : 0 ≤ (3:ℝ)^((L:ℝ)/2))).trans ?_
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    exact le_of_eq (by ring_nf)

theorem moment_short (r : ℕ) (C δ : ℝ) (hr : 1 ≤ r) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C * n → (H : ℝ) ≤ C * n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      mainSum r L H α ≤ B * (3 : ℝ)^(3 * (L : ℝ)/2 + δ * n) +
        (r : ℝ)^(2*r) * (3 : ℝ)^(2 * (L : ℤ) - (r : ℤ) * H) := by
  obtain ⟨B, hB, hc⟩ := corr_short r C δ hr hC hδ
  refine ⟨B, hB, fun n L H α hL hH hα => ?_⟩
  exact (main_le_odd_add hα).trans
    (add_le_add (oddSum_le hα (by positivity) (hc n L H hL hH)) le_rfl)

theorem covered_ranges (r : ℕ) (C ε δ : ℝ) (hr : 1 ≤ r) (hC : 0 < C)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n L H : ℕ) (α : Poly → ℂ),
      (L : ℝ) ≤ C * n → (H : ℝ) ≤ C * n → (∀ b ∈ vec H, ‖α b‖ ≤ 1) →
      (r = 1 ∨ (L:ℝ) ≤ H + ε * n ∨ H = 0 ∨ (r:ℝ)*H + δ*n ≤ (L:ℝ)/2) →
      mainSum r L H α ≤ M * ((3 : ℝ)^((L : ℝ) + ε * n) +
        (3 : ℝ)^(2 * (L : ℤ) - (r : ℤ) * H)) := by
  obtain ⟨B,hB,hb⟩ := moment_short r C δ hr hC hδ
  let M := B + (r:ℝ)^(2*r) + 1
  have hM : 1 ≤ M := by unfold M; linarith [show 0 ≤ (r:ℝ)^(2*r) by positivity]
  have hm := lt_of_lt_of_le zero_lt_one hM
  refine ⟨M, hm, fun n L H α hL hH hα hs => ?_⟩
  by_cases ht : r = 1 ∨ (L:ℝ) ≤ H + ε * n ∨ H = 0
  · exact (energy_range r n L H hr ε hε α hα ht).trans
      (le_mul_of_one_le_left (by positivity) hM)
  have hg : (r:ℝ)*H + δ*n ≤ (L:ℝ)/2 := by
    rcases hs with h | h | h | h
    · exact (ht (.inl h)).elim
    · exact (ht (.inr (.inl h))).elim
    · exact (ht (.inr (.inr h))).elim
    · exact h
  have he : (3:ℝ)^(3 * (L:ℝ)/2 + δ*n) ≤ (3:ℝ)^(2 * (L : ℤ) - (r : ℤ) * H) := by
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  refine (hb n L H α hL hH hα).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left he hB.le) le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul (by unfold M; linarith) (le_add_of_nonneg_left (by positivity))
    (by positivity) hm.le

end FullMoment
