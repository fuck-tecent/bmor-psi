import Mathlib

/-!
# Box Norm Upper Bound for `Conjectures.BenGreen.U4Mixture`

Proves Step 1 of `U4Mixture`: for a nonnegative subprobability matrix mixture
`f (x, y, z) = ∑ T, μ x T * e_p (⟨T (Ψ z), y⟩)` where `Ψ` is an `(s - 2)`-multilinear
map satisfying the `κ`-nonconcentration bound, the Gowers `U^{s+1}` power is bounded by
`Γ ^ κ`, where `Γ` is the parallelogram rank-energy average:
`Γ = E_{x, a0, a1} ∑_{T00, T10, T01, T11} μ(x, T00) μ(x+a0, T10) μ(x+a1, T01) μ(x+a0+a1, T11) * p^(-rk(T00 - T10 - T01 + T11))`.
-/

namespace Conjectures.BenGreen.U4Mixture.BoxNorm

noncomputable section

open scoped BigOperators ComplexConjugate
open Finset Classical

/-! ## Section 1: Generic Box-Norm Average on a Finite Abelian Group -/

/-- The finite-difference operator along a list of increments `hs : List G`. -/
def diffList {G : Type*} [AddCommGroup G] (hs : List G) (f : G → ℂ) : G → ℂ :=
  hs.foldr (fun u g x => g x * star (g (x + u))) f

lemma diffList_nil {G : Type*} [AddCommGroup G] (f : G → ℂ) :
    diffList [] f = f := rfl

lemma diffList_cons {G : Type*} [AddCommGroup G] (u : G) (hs : List G) (f : G → ℂ) (x : G) :
    diffList (u :: hs) f x = diffList hs f x * star (diffList hs f (x + u)) := rfl

lemma diffList_map_equiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (hs : List G₁) (f : G₂ → ℂ) (x : G₁) :
    diffList hs (f ∘ e) x = diffList (hs.map e) f (e x) := by
  induction hs generalizing x with
  | nil => rfl
  | cons u hs ih =>
      simp only [List.map_cons, diffList_cons, ih, map_add]

lemma diffList_append {G : Type*} [AddCommGroup G] (hs₁ hs₂ : List G) (f : G → ℂ) :
    diffList (hs₁ ++ hs₂) f = diffList hs₁ (diffList hs₂ f) := by
  induction hs₁ with
  | nil => rfl
  | cons u hs₁ ih =>
      ext x
      simp only [List.cons_append, diffList_cons, ih]

/-- Average of `diffList` over a list of finite subgroups `Hs`. -/
def boxSum {G : Type*} [AddCommGroup G] [Fintype G]
    (Hs : List (AddSubgroup G)) (f : G → ℂ) : ℂ :=
  match Hs with
  | [] => (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x
  | H :: rest =>
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, boxSum rest (fun x => f x * star (f (x + (h : G))))

lemma boxSum_nil {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    boxSum [] f = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x := rfl

lemma boxSum_cons {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (rest : List (AddSubgroup G)) (f : G → ℂ) :
    boxSum (H :: rest) f =
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, boxSum rest (fun x => f x * star (f (x + (h : G)))) := rfl

/-- One-direction box average equals `E_x |E_{h ∈ H} f(x + h)|^2`, hence is real and nonnegative. -/
lemma boxSum_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (f : G → ℂ) :
    boxSum [H] f =
      (((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖(Nat.card H : ℂ)⁻¹ * ∑ h : H, f (x + (h : G))‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hcardH : (Nat.card H : ℂ) ≠ 0 := by
    have : 0 < Nat.card H := Nat.card_pos
    exact_mod_cast this.ne'
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  -- Rewrite RHS norm squared via `z * conj z`
  have hrhs_term : ∀ x : G,
      ((‖(Nat.card H : ℂ)⁻¹ * ∑ h : H, f (x + (h : G))‖ ^ 2 : ℝ) : ℂ) =
      (Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ∑ h₁ : H, ∑ h₂ : H, f (x + (h₁ : G)) * star (f (x + (h₂ : G))) := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_mul, map_inv₀, map_natCast, map_sum, Complex.star_def]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hrhs :
      (((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖(Nat.card H : ℂ)⁻¹ * ∑ h : H, f (x + (h : G))‖ ^ 2 : ℝ) : ℂ) =
      (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
        ∑ h₁ : H, ∑ h₂ : H, ∑ x : G, f (x + (h₁ : G)) * star (f (x + (h₂ : G))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [hrhs_term]
    rw [← Finset.mul_sum]
    have hswap1 : ∑ x : G, ∑ h₁ : H, ∑ h₂ : H, f (x + (h₁ : G)) * star (f (x + (h₂ : G))) =
        ∑ h₁ : H, ∑ h₂ : H, ∑ x : G, f (x + (h₁ : G)) * star (f (x + (h₂ : G))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    rw [hswap1]
    ring
  rw [hrhs]
  -- Reindex `x ↦ x - h₁` and `h = h₂ - h₁`
  have hinner : ∀ h₁ h₂ : H,
      ∑ x : G, f (x + (h₁ : G)) * star (f (x + (h₂ : G))) =
      ∑ x : G, f x * star (f (x + ((h₂ - h₁ : H) : G))) := by
    intro h₁ h₂
    let e : G ≃ G := Equiv.addRight (h₁ : G)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, Equiv.addRight_symm, Equiv.coe_addRight, AddSubgroup.coe_sub]
    congr 2
    · abel
    · congr 1; abel
  simp_rw [hinner]
  have hshift : ∀ h₁ : H,
      ∑ h₂ : H, ∑ x : G, f x * star (f (x + ((h₂ - h₁ : H) : G))) =
      ∑ h : H, ∑ x : G, f x * star (f (x + (h : G))) := by
    intro h₁
    let eH : H ≃ H := Equiv.addRight h₁
    rw [← Equiv.sum_comp eH]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [eH]
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  simp only [boxSum_cons, boxSum_nil]
  rw [← Finset.mul_sum, ← Nat.card_eq_fintype_card]
  have hcardG' : (Nat.card G : ℂ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; exact hcardG
  field_simp [hcardH, hcardG']

/-- Commuting any two adjacent subgroup directions in `boxSum`. -/
lemma boxSum_swap {G : Type*} [AddCommGroup G] [Fintype G]
    (H₁ H₂ : AddSubgroup G) (rest : List (AddSubgroup G)) (f : G → ℂ) :
    boxSum (H₁ :: H₂ :: rest) f = boxSum (H₂ :: H₁ :: rest) f := by
  classical
  simp only [boxSum_cons]
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm ((Nat.card H₁ : ℂ)⁻¹)]
  refine congrArg ((Nat.card H₂ : ℂ)⁻¹ * ·) (congrArg ((Nat.card H₁ : ℂ)⁻¹ * ·) ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₁ _ => ?_
  have heq : (fun x : G => (f x * star (f (x + (h₁ : G)))) *
        star (f (x + (h₂ : G)) * star (f (x + (h₂ : G) + (h₁ : G))))) =
      (fun x : G => (f x * star (f (x + (h₂ : G)))) *
        star (f (x + (h₁ : G)) * star (f (x + (h₁ : G) + (h₂ : G))))) := by
    ext x
    simp only [star_mul', star_star]
    rw [show x + (h₂ : G) + (h₁ : G) = x + (h₁ : G) + (h₂ : G) by abel]
    ring
  rw [heq]

/-- Moving the last direction to the front (general permutation via adjacent swaps). -/
lemma boxSum_cons_append_singleton {G : Type*} [AddCommGroup G] [Fintype G]
    (Hs : List (AddSubgroup G)) (H : AddSubgroup G) (f : G → ℂ) :
    boxSum (Hs ++ [H]) f = boxSum (H :: Hs) f := by
  induction Hs generalizing f with
  | nil => rfl
  | cons H₁ rest ih =>
      simp only [List.cons_append]
      rw [boxSum_cons]
      simp_rw [ih]
      rw [← boxSum_cons, boxSum_swap]

/-- `boxSum` for a nonempty list of subgroups is real and nonnegative. -/
lemma boxSum_re_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (Hs : List (AddSubgroup G)) (f : G → ℂ) :
    (boxSum (H :: Hs) f).im = 0 ∧ 0 ≤ (boxSum (H :: Hs) f).re := by
  induction Hs generalizing f with
  | nil =>
      rw [boxSum_singleton]
      exact ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  | cons H₁ rest ih =>
      rw [boxSum_swap, boxSum_cons]
      have hcard : (0 : ℝ) ≤ (Nat.card H₁ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have hsum_im : (∑ h : H₁, boxSum (H :: rest) (fun x => f x * star (f (x + (h : G))))).im = 0 := by
        rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun h _ => (ih _).1
      have hsum_re : 0 ≤ (∑ h : H₁, boxSum (H :: rest) (fun x => f x * star (f (x + (h : G))))).re := by
        rw [Complex.re_sum]
        exact Finset.sum_nonneg fun h _ => (ih _).2
      have hinv : ((Nat.card H₁ : ℂ)⁻¹) = (((Nat.card H₁ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv]
      constructor
      · rw [Complex.im_ofReal_mul, hsum_im, mul_zero]
      · rw [Complex.re_ofReal_mul]
        exact mul_nonneg hcard hsum_re

set_option maxHeartbeats 800000 in
/-- Key monotonicity: replacing a subgroup direction `H₂` by a smaller subgroup `H₁ ≤ H₂`
    can only *increase* `(boxSum ...).re` (by Cauchy–Schwarz on cosets of `H₁` in `H₂`). -/
lemma boxSum_singleton_mono {G : Type*} [AddCommGroup G] [Fintype G]
    {H₁ H₂ : AddSubgroup G} (hle : H₁ ≤ H₂) (f : G → ℂ) :
    (boxSum [H₂] f).re ≤ (boxSum [H₁] f).re := by
  classical
  rw [boxSum_singleton, boxSum_singleton, Complex.ofReal_re, Complex.ofReal_re]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  -- For every `x`, average `E_{h₂ ∈ H₂} f(x + h₂) = E_{h₂ ∈ H₂} (E_{h₁ ∈ H₁} f(x + h₂ + h₁))`
  have hpt : ∀ x : G,
      ‖(Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, f (x + (h₂ : G))‖ ^ 2 ≤
      (Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₂ : G) + (h₁ : G))‖ ^ 2 := by
    intro x
    have hcardH₁_pos : (0 : ℝ) < (Nat.card H₁ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hcardH₂_pos : (0 : ℝ) < (Nat.card H₂ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have havg_eq : (Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, f (x + (h₂ : G)) =
        (Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, ((Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₂ : G) + (h₁ : G))) := by
      congr 1
      symm
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hshift : ∀ h₁ : H₁,
          ∑ h₂ : H₂, f (x + (h₂ : G) + (h₁ : G)) = ∑ h₂ : H₂, f (x + (h₂ : G)) := by
        intro h₁
        let h₁' : H₂ := ⟨(h₁ : G), hle h₁.2⟩
        let e : H₂ ≃ H₂ := Equiv.addRight h₁'
        have hcomp := Equiv.sum_comp e (fun y : H₂ => f (x + (y : G)))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        simp only [e, h₁', Equiv.coe_addRight, AddSubgroup.coe_add]
        congr 1; abel
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hne : (Nat.card H₁ : ℂ) ≠ 0 := by exact_mod_cast hcardH₁_pos.ne'
      field_simp [hne]
    rw [havg_eq]
    set g : H₂ → ℂ := fun h₂ => (Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₂ : G) + (h₁ : G))
    have htri : ‖(Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, g h₂‖ ≤ (Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ‖g h₂‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcardH₂_pos.le)
    have hsq1 : ‖(Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, g h₂‖ ^ 2 ≤
        ((Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ‖g h₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset H₂)) (f := fun h₂ => ‖g h₂‖)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hcs
    have hsq2 : ((Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ‖g h₂‖) ^ 2 ≤
        (Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ‖g h₂‖ ^ 2 := by
      rw [mul_pow, inv_pow]
      have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg (Nat.card H₂ : ℝ)))
      refine hdiv.trans_eq ?_
      field_simp [hcardH₂_pos.ne']
    exact hsq1.trans hsq2
  calc
    ∑ x : G, ‖(Nat.card H₂ : ℂ)⁻¹ * ∑ h₂ : H₂, f (x + (h₂ : G))‖ ^ 2
        ≤ ∑ x : G, (Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂,
            ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₂ : G) + (h₁ : G))‖ ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = (Nat.card H₂ : ℝ)⁻¹ * ∑ h₂ : H₂, ∑ x : G,
            ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₂ : G) + (h₁ : G))‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Nat.card H₂ : ℝ)⁻¹ * ∑ _h₂ : H₂, ∑ x : G,
            ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₁ : G))‖ ^ 2 := by
          refine congrArg ((Nat.card H₂ : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun h₂ _ => ?_)
          let e : G ≃ G := Equiv.addRight (h₂ : G)
          exact Equiv.sum_comp e (fun y : G => ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (y + (h₁ : G))‖ ^ 2)
    _ = ∑ x : G, ‖(Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, f (x + (h₁ : G))‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
          have hne : (Nat.card H₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
          field_simp [hne]

/-- General monotonicity of `boxSum` when shrinking any direction `H₁ ≤ H₂`. -/
lemma boxSum_mono_head {G : Type*} [AddCommGroup G] [Fintype G]
    {H₁ H₂ : AddSubgroup G} (hle : H₁ ≤ H₂) (Hs : List (AddSubgroup G)) (f : G → ℂ) :
    (boxSum (H₂ :: Hs) f).re ≤ (boxSum (H₁ :: Hs) f).re := by
  induction Hs generalizing f with
  | nil => exact boxSum_singleton_mono hle f
  | cons H rest ih =>
      rw [boxSum_swap H₂ H, boxSum_swap H₁ H, boxSum_cons, boxSum_cons]
      have hinv : ((Nat.card H : ℂ)⁻¹) = (((Nat.card H : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv]
      simp only [Complex.re_ofReal_mul, Complex.re_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun h _ => ih _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Shrinking every subgroup in a list monotonically increases `(boxSum ...).re`. -/
lemma boxSum_mono_list {G : Type*} [AddCommGroup G] [Fintype G]
    (Hs₁ Hs₂ : List (AddSubgroup G)) (hlen : Hs₁.length = Hs₂.length)
    (hle : ∀ i (h1 : i < Hs₁.length) (h2 : i < Hs₂.length), Hs₁[i]'h1 ≤ Hs₂[i]'h2)
    (f : G → ℂ) :
    (boxSum Hs₂ f).re ≤ (boxSum Hs₁ f).re := by
  induction Hs₁ generalizing Hs₂ f with
  | nil =>
      cases Hs₂ with
      | nil => exact le_rfl
      | cons _ _ => simp at hlen
  | cons H₁ rest₁ ih =>
      cases Hs₂ with
      | nil => simp at hlen
      | cons H₂ rest₂ =>
          have h12 : H₁ ≤ H₂ := hle 0 (by simp) (by simp)
          have hstep1 : (boxSum (H₂ :: rest₂) f).re ≤ (boxSum (H₁ :: rest₂) f).re :=
            boxSum_mono_head h12 rest₂ f
          have hstep2 : (boxSum (H₁ :: rest₂) f).re ≤ (boxSum (H₁ :: rest₁) f).re := by
            rw [boxSum_cons, boxSum_cons]
            have hinv : ((Nat.card H₁ : ℂ)⁻¹) = (((Nat.card H₁ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
            rw [hinv]
            simp only [Complex.re_ofReal_mul, Complex.re_sum]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
            exact ih rest₂ (by simpa using hlen)
              (fun i hi1 hi2 => hle (i + 1) (by simpa using hi1) (by simpa using hi2)) _
          exact hstep1.trans hstep2

/-- Equivalence between `boxSum` along `d` copies of `⊤` and the `U^d` Gowers sum. -/
lemma boxSum_replicate_top {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (f : G → ℂ) :
    boxSum (List.replicate d (⊤ : AddSubgroup G)) f =
      (((Fintype.card G : ℂ) ^ (d + 1))⁻¹ *
        ∑ x : G, ∑ h : Fin d → G, diffList (List.ofFn h) f x) := by
  classical
  have hcardTop : (Nat.card (⊤ : AddSubgroup G) : ℂ) = (Fintype.card G : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    have : Fintype.card (⊤ : AddSubgroup G) = Fintype.card G :=
      Fintype.card_congr (AddSubgroup.topEquiv.toEquiv)
    exact_mod_cast this
  induction d generalizing f with
  | zero =>
      simp only [List.replicate_zero, boxSum_nil, zero_add, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [diffList]
  | succ d ih =>
      rw [List.replicate_succ, boxSum_cons, hcardTop]
      simp_rw [ih]
      rw [← Finset.mul_sum]
      -- Reindex `∑ h0 : ⊤, ∑ x, ∑ h : Fin d → G` to `∑ x, ∑ h : Fin (d+1) → G`
      have hsum_top :
          ∑ h0 : (⊤ : AddSubgroup G), ∑ x : G, ∑ h : Fin d → G,
            diffList (List.ofFn h) (fun y => f y * star (f (y + (h0 : G)))) x =
          ∑ x : G, ∑ h : Fin (d + 1) → G, diffList (List.ofFn h) f x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        let e : (⊤ : AddSubgroup G) × (Fin d → G) ≃ (Fin (d + 1) → G) :=
          { toFun := fun p => Fin.snoc p.2 (p.1 : G)
            invFun := fun h => (⟨h (Fin.last d), trivial⟩, Fin.init h)
            left_inv := fun ⟨⟨h0, _⟩, h⟩ => by
              ext
              · simp [Fin.snoc_last]
              · simp [Fin.init_snoc]
            right_inv := fun h => by
              simp [Fin.snoc_init_self] }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hlist : List.ofFn (e p) = List.ofFn p.2 ++ [(p.1 : G)] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            rw [List.getElem_ofFn, List.getElem_append]
            by_cases hi : i < d
            · simp only [List.length_ofFn, hi, ↓reduceDIte, List.getElem_ofFn, e, Equiv.coe_fn_mk]
              exact Fin.snoc_castSucc (α := fun _ => G) (p.1 : G) p.2 ⟨i, hi⟩
            · have hid : i = d := by
                simp only [List.length_ofFn] at hi1; omega
              simp only [List.length_ofFn, hi, ↓reduceDIte, List.getElem_cons_zero, e, Equiv.coe_fn_mk]
              have hlast : (⟨i, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hid
              have hidx : i - d = 0 := by omega
              simp only [hidx, List.getElem_cons_zero]
              rw [hlast]
              exact Fin.snoc_last (α := fun _ => G) (p.1 : G) p.2
        rw [hlist, diffList_append]
        rfl
      rw [hsum_top, pow_succ, mul_inv]
      ring

/-- Transporting `boxSum` across an additive equivalence `e : G₁ ≃+ G₂`. -/
lemma boxSum_map_equiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂] (e : G₁ ≃+ G₂)
    (Hs : List (AddSubgroup G₁)) (f : G₂ → ℂ) :
    boxSum Hs (f ∘ e) = boxSum (Hs.map (AddSubgroup.map e.toAddMonoidHom)) f := by
  classical
  induction Hs generalizing f with
  | nil =>
      simp only [List.map_nil, boxSum_nil, Function.comp_apply]
      rw [Fintype.card_congr e.toEquiv]
      congr 1
      exact Equiv.sum_comp e.toEquiv f
  | cons H rest ih =>
      simp only [List.map_cons, boxSum_cons]
      let eH : H ≃ H.map e.toAddMonoidHom :=
        { toFun := fun h => ⟨e h.1, ⟨h.1, h.2, rfl⟩⟩
          invFun := fun y => ⟨e.symm y.1, by
            rcases y.2 with ⟨x, hx, heq⟩
            have : e.symm y.1 = x := by rw [← heq]; exact e.symm_apply_apply x
            rw [this]; exact hx⟩
          left_inv := fun h => by ext; exact e.symm_apply_apply h.1
          right_inv := fun y => by ext; exact e.apply_symm_apply y.1 }
      have hcard : Nat.card (H.map e.toAddMonoidHom) = Nat.card H := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact (Fintype.card_congr eH).symm
      rw [hcard]
      congr 1
      rw [← Equiv.sum_comp eH]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hfn : (fun x : G₁ => (f ∘ e) x * star ((f ∘ e) (x + (h : G₁)))) =
          (fun y : G₂ => f y * star (f (y + ((eH h : H.map e.toAddMonoidHom) : G₂)))) ∘ e := by
        ext x
        simp only [Function.comp_apply, eH, Equiv.coe_fn_mk, map_add]
      rw [hfn]
      exact ih _

/-! ## Section 2: Gowers–Cauchy–Schwarz and Convexity for Multilinear Box Norms -/

/-- The `2^d`-th power of the box norm along `Hs` (nonnegative real). -/
def boxPow {G : Type*} [AddCommGroup G] [Fintype G]
    (Hs : List (AddSubgroup G)) (f : G → ℂ) : ℝ :=
  (boxSum Hs f).re

lemma boxPow_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (Hs : List (AddSubgroup G)) (f : G → ℂ) :
    0 ≤ boxPow (H :: Hs) f :=
  (boxSum_re_nonneg H Hs f).2

/-- Multilinear Gowers inner product along `Hs : List (AddSubgroup G)` indexed by `Fin Hs.length → Bool`. -/
def boxInner {G : Type*} [AddCommGroup G] [Fintype G] :
    (Hs : List (AddSubgroup G)) → ((Fin Hs.length → Bool) → G → ℂ) → ℂ
  | [], fs => (Fintype.card G : ℂ)⁻¹ * ∑ x : G, fs Fin.elim0 x
  | H :: rest, fs =>
      (Nat.card H : ℂ)⁻¹ * ∑ h : H,
        boxInner rest (fun ω x =>
          fs (Fin.cons false ω) x * star (fs (Fin.cons true ω) (x + (h : G))))

lemma boxInner_diag {G : Type*} [AddCommGroup G] [Fintype G]
    (Hs : List (AddSubgroup G)) (f : G → ℂ) :
    boxInner Hs (fun _ => f) = boxSum Hs f := by
  induction Hs generalizing f with
  | nil => rfl
  | cons H rest ih =>
      simp only [boxInner, boxSum_cons]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ih _

/-- Helper: swapping the first two directions in `boxInner`. -/
lemma boxInner_swap_head {G : Type*} [AddCommGroup G] [Fintype G]
    (H H₁ : AddSubgroup G) (rest : List (AddSubgroup G))
    (gs : (Fin (H :: H₁ :: rest).length → Bool) → G → ℂ) :
    boxInner (H :: H₁ :: rest) gs =
      (Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁,
        boxInner (H :: rest) (fun ω x =>
          gs (Fin.cons (ω 0) (Fin.cons false (Fin.tail ω))) x *
          star (gs (Fin.cons (ω 0) (Fin.cons true (Fin.tail ω))) (x + (h₁ : G)))) := by
  classical
  simp only [boxInner]
  simp_rw [← Finset.mul_sum]
  rw [mul_left_comm ((Nat.card H : ℂ)⁻¹)]
  refine congrArg ((Nat.card H₁ : ℂ)⁻¹ * ·) (congrArg ((Nat.card H : ℂ)⁻¹ * ·) ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h _ => ?_
  refine congrArg (boxInner rest) ?_
  ext ω x
  simp only [Fin.cons_zero, Fin.tail_cons, star_mul', star_star]
  rw [show x + (h₁ : G) + (h : G) = x + (h : G) + (h₁ : G) by abel]
  ring

set_option maxHeartbeats 800000 in
/-- One-step Cauchy–Schwarz on `boxInner` splitting along the first direction `H`, together with
    realness and nonnegativity of the two symmetrized RHS factors. -/
lemma boxInner_cauchy_head_re {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (rest : List (AddSubgroup G))
    (fs : (Fin (H :: rest).length → Bool) → G → ℂ) :
    ((boxInner (H :: rest) (fun ω => fs (Fin.cons false (Fin.tail ω)))).im = 0 ∧
     0 ≤ (boxInner (H :: rest) (fun ω => fs (Fin.cons false (Fin.tail ω)))).re) ∧
    ((boxInner (H :: rest) (fun ω => fs (Fin.cons true (Fin.tail ω)))).im = 0 ∧
     0 ≤ (boxInner (H :: rest) (fun ω => fs (Fin.cons true (Fin.tail ω)))).re) ∧
    ‖boxInner (H :: rest) fs‖ ^ 2 ≤
      (boxInner (H :: rest) (fun ω => fs (Fin.cons false (Fin.tail ω)))).re *
      (boxInner (H :: rest) (fun ω => fs (Fin.cons true (Fin.tail ω)))).re := by
  classical
  induction rest with
  | nil =>
      let f0 : G → ℂ := fs (Fin.cons false Fin.elim0)
      let f1 : G → ℂ := fs (Fin.cons true Fin.elim0)
      have hcardH : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
      have hcardG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
      have hrew : ∀ (g0 g1 : G → ℂ),
          (Nat.card H : ℂ)⁻¹ * ∑ h : H, (Fintype.card G : ℂ)⁻¹ * ∑ x : G, g0 x * star (g1 (x + (h : G))) =
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G,
            ((Nat.card H : ℂ)⁻¹ * ∑ h₁ : H, g0 (x + (h₁ : G))) *
            star ((Nat.card H : ℂ)⁻¹ * ∑ h₂ : H, g1 (x + (h₂ : G))) := by
        intro g0 g1
        have hstep : ∑ x : G, ((Nat.card H : ℂ)⁻¹ * ∑ h₁ : H, g0 (x + (h₁ : G))) *
              star ((Nat.card H : ℂ)⁻¹ * ∑ h₂ : H, g1 (x + (h₂ : G))) =
            (Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
              ∑ h₁ : H, ∑ h₂ : H, ∑ x : G, g0 (x + (h₁ : G)) * star (g1 (x + (h₂ : G))) := by
          have hterm : ∀ x : G,
              ((Nat.card H : ℂ)⁻¹ * ∑ h₁ : H, g0 (x + (h₁ : G))) *
              star ((Nat.card H : ℂ)⁻¹ * ∑ h₂ : H, g1 (x + (h₂ : G))) =
              (Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ *
                ∑ h₁ : H, ∑ h₂ : H, g0 (x + (h₁ : G)) * star (g1 (x + (h₂ : G))) := by
            intro x
            simp only [star_mul', star_inv₀, star_natCast, star_sum]
            rw [mul_mul_mul_comm, Finset.sum_mul]
            refine congrArg ((Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ * ·) ?_
            exact Finset.sum_congr rfl fun h₁ _ => Finset.mul_sum _ _ _
          simp_rw [hterm]
          rw [← Finset.mul_sum]
          refine congrArg ((Nat.card H : ℂ)⁻¹ * (Nat.card H : ℂ)⁻¹ * ·) ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
        rw [hstep]
        have hinner : ∀ h₁ h₂ : H,
            ∑ x : G, g0 (x + (h₁ : G)) * star (g1 (x + (h₂ : G))) =
            ∑ x : G, g0 x * star (g1 (x + ((h₂ - h₁ : H) : G))) := by
          intro h₁ h₂
          let e : G ≃ G := Equiv.addRight (h₁ : G)
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [e, Equiv.addRight_symm, Equiv.coe_addRight, AddSubgroup.coe_sub]
          congr 2 <;> [abel; (congr 1; abel)]
        simp_rw [hinner]
        have hshift : ∀ h₁ : H,
            ∑ h₂ : H, ∑ x : G, g0 x * star (g1 (x + ((h₂ - h₁ : H) : G))) =
            ∑ h : H, ∑ x : G, g0 x * star (g1 (x + (h : G))) := by
          intro h₁
          let eH : H ≃ H := Equiv.addRight h₁
          rw [← Equiv.sum_comp eH]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp [eH]
        simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        rw [← Finset.mul_sum]
        field_simp [hcardH, hcardG]
      have hlhs : boxInner [H] fs =
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G,
            ((Nat.card H : ℂ)⁻¹ * ∑ h₁ : H, f0 (x + (h₁ : G))) *
            star ((Nat.card H : ℂ)⁻¹ * ∑ h₂ : H, f1 (x + (h₂ : G))) := by
        simpa only [boxInner, f0, f1] using hrew f0 f1
      have h0eq : boxInner [H] (fun ω => fs (Fin.cons false (Fin.tail ω))) = boxSum [H] f0 := by
        have hfn : (fun ω : Fin [H].length → Bool => fs (Fin.cons false (Fin.tail ω))) = fun _ => f0 := by
          ext ω x
          have hω : Fin.tail ω = Fin.elim0 := funext fun i => Fin.elim0 i
          simp [f0, hω]
        rw [hfn, boxInner_diag]
      have h1eq : boxInner [H] (fun ω => fs (Fin.cons true (Fin.tail ω))) = boxSum [H] f1 := by
        have hfn : (fun ω : Fin [H].length → Bool => fs (Fin.cons true (Fin.tail ω))) = fun _ => f1 := by
          ext ω x
          have hω : Fin.tail ω = Fin.elim0 := funext fun i => Fin.elim0 i
          simp [f1, hω]
        rw [hfn, boxInner_diag]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0eq]; exact boxSum_re_nonneg H [] f0
      · rw [h1eq]; exact boxSum_re_nonneg H [] f1
      · rw [hlhs, h0eq, h1eq, boxSum_singleton, boxSum_singleton,
            Complex.ofReal_re, Complex.ofReal_re]
        set A : G → ℂ := fun x => (Nat.card H : ℂ)⁻¹ * ∑ h₁ : H, f0 (x + (h₁ : G))
        set B : G → ℂ := fun x => (Nat.card H : ℂ)⁻¹ * ∑ h₂ : H, f1 (x + (h₂ : G))
        have htri : ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, A x * star (B x)‖ ≤
            (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖A x‖ * ‖B x‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
          calc ‖∑ x : G, A x * star (B x)‖ ≤ ∑ x : G, ‖A x * star (B x)‖ := norm_sum_le _ _
            _ = ∑ x : G, ‖A x‖ * ‖B x‖ := Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun x => ‖A x‖) (fun x => ‖B x‖)
        calc
          ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, A x * star (B x)‖ ^ 2
              ≤ ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖A x‖ * ‖B x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = ((Fintype.card G : ℝ)⁻¹) ^ 2 * (∑ x : G, ‖A x‖ * ‖B x‖) ^ 2 := by ring
          _ ≤ ((Fintype.card G : ℝ)⁻¹) ^ 2 * ((∑ x : G, ‖A x‖ ^ 2) * (∑ x : G, ‖B x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖A x‖ ^ 2) *
                ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖B x‖ ^ 2) := by ring
  | cons H₁ rest' ih =>
      let F : H₁ → (Fin (H :: rest').length → Bool) → G → ℂ := fun h₁ ω x =>
        fs (Fin.cons (ω 0) (Fin.cons false (Fin.tail ω))) x *
        star (fs (Fin.cons (ω 0) (Fin.cons true (Fin.tail ω))) (x + (h₁ : G)))
      have hmain : boxInner (H :: H₁ :: rest') fs =
          (Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁, boxInner (H :: rest') (F h₁) :=
        boxInner_swap_head H H₁ rest' fs
      have h0rew : boxInner (H :: H₁ :: rest') (fun ω => fs (Fin.cons false (Fin.tail ω))) =
          (Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁,
            boxInner (H :: rest') (fun ω => F h₁ (Fin.cons false (Fin.tail ω))) := by
        rw [boxInner_swap_head H H₁ rest']
        congr 1
      have h1rew : boxInner (H :: H₁ :: rest') (fun ω => fs (Fin.cons true (Fin.tail ω))) =
          (Nat.card H₁ : ℂ)⁻¹ * ∑ h₁ : H₁,
            boxInner (H :: rest') (fun ω => F h₁ (Fin.cons true (Fin.tail ω))) := by
        rw [boxInner_swap_head H H₁ rest']
        congr 1
      have hih := fun h₁ : H₁ => ih (F h₁)
      have hinv : ((Nat.card H₁ : ℂ)⁻¹) = (((Nat.card H₁ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have hcard_nn : (0 : ℝ) ≤ (Nat.card H₁ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      refine ⟨?_, ?_, ?_⟩
      · rw [h0rew, hinv]
        have him : (∑ h₁ : H₁, boxInner (H :: rest') (fun ω => F h₁ (Fin.cons false (Fin.tail ω)))).im = 0 := by
          rw [Complex.im_sum]; exact Finset.sum_eq_zero fun h₁ _ => (hih h₁).1.1
        have hre : 0 ≤ (∑ h₁ : H₁, boxInner (H :: rest') (fun ω => F h₁ (Fin.cons false (Fin.tail ω)))).re := by
          rw [Complex.re_sum]; exact Finset.sum_nonneg fun h₁ _ => (hih h₁).1.2
        exact ⟨by rw [Complex.im_ofReal_mul, him, mul_zero],
          by rw [Complex.re_ofReal_mul]; exact mul_nonneg hcard_nn hre⟩
      · rw [h1rew, hinv]
        have him : (∑ h₁ : H₁, boxInner (H :: rest') (fun ω => F h₁ (Fin.cons true (Fin.tail ω)))).im = 0 := by
          rw [Complex.im_sum]; exact Finset.sum_eq_zero fun h₁ _ => (hih h₁).2.1.1
        have hre : 0 ≤ (∑ h₁ : H₁, boxInner (H :: rest') (fun ω => F h₁ (Fin.cons true (Fin.tail ω)))).re := by
          rw [Complex.re_sum]; exact Finset.sum_nonneg fun h₁ _ => (hih h₁).2.1.2
        exact ⟨by rw [Complex.im_ofReal_mul, him, mul_zero],
          by rw [Complex.re_ofReal_mul]; exact mul_nonneg hcard_nn hre⟩
      · rw [hmain, h0rew, h1rew, hinv]
        simp only [Complex.re_ofReal_mul, Complex.re_sum]
        set a : H₁ → ℝ := fun h₁ => (boxInner (H :: rest') (fun ω => F h₁ (Fin.cons false (Fin.tail ω)))).re
        set b : H₁ → ℝ := fun h₁ => (boxInner (H :: rest') (fun ω => F h₁ (Fin.cons true (Fin.tail ω)))).re
        have ha_nn : ∀ h₁, 0 ≤ a h₁ := fun h₁ => (hih h₁).1.2
        have hb_nn : ∀ h₁, 0 ≤ b h₁ := fun h₁ => (hih h₁).2.1.2
        have hpt : ∀ h₁, ‖boxInner (H :: rest') (F h₁)‖ ≤ Real.sqrt (a h₁) * Real.sqrt (b h₁) := by
          intro h₁
          have hsq : ‖boxInner (H :: rest') (F h₁)‖ ^ 2 ≤ (Real.sqrt (a h₁) * Real.sqrt (b h₁)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (ha_nn h₁), Real.sq_sqrt (hb_nn h₁)]
            exact (hih h₁).2.2
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have htri : ‖(((Nat.card H₁ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h₁ : H₁, boxInner (H :: rest') (F h₁)‖ ≤
            (Nat.card H₁ : ℝ)⁻¹ * ∑ h₁ : H₁, Real.sqrt (a h₁) * Real.sqrt (b h₁) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcard_nn]
          refine mul_le_mul_of_nonneg_left ?_ hcard_nn
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ => hpt h₁)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H₁)
          (fun h₁ => Real.sqrt (a h₁)) (fun h₁ => Real.sqrt (b h₁))
        simp_rw [Real.sq_sqrt (ha_nn _), Real.sq_sqrt (hb_nn _)] at hcs
        calc
          ‖(((Nat.card H₁ : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h₁ : H₁, boxInner (H :: rest') (F h₁)‖ ^ 2
              ≤ ((Nat.card H₁ : ℝ)⁻¹ * ∑ h₁ : H₁, Real.sqrt (a h₁) * Real.sqrt (b h₁)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = ((Nat.card H₁ : ℝ)⁻¹) ^ 2 * (∑ h₁ : H₁, Real.sqrt (a h₁) * Real.sqrt (b h₁)) ^ 2 := by ring
          _ ≤ ((Nat.card H₁ : ℝ)⁻¹) ^ 2 * ((∑ h₁ : H₁, a h₁) * (∑ h₁ : H₁, b h₁)) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = ((Nat.card H₁ : ℝ)⁻¹ * ∑ h₁ : H₁, a h₁) * ((Nat.card H₁ : ℝ)⁻¹ * ∑ h₁ : H₁, b h₁) := by ring

/-- Cyclic rotation of coordinates: maps `ω : Fin (Hs ++ [H]).length → Bool` to `Fin (H :: Hs).length → Bool`
    by putting the last bit at index `0` and shifting the remaining bits right by `1`. -/
def rotBits {α : Type*} (H : α) (Hs : List α)
    (ω : Fin (Hs ++ [H]).length → Bool) : Fin (H :: Hs).length → Bool :=
  Fin.cons (ω ⟨Hs.length, by simp⟩) (fun i : Fin Hs.length => ω ⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩)

/-- Rotating the head subgroup `H` to the end of the list in `boxInner`. -/
lemma boxInner_rotate {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (Hs : List (AddSubgroup G))
    (fs : (Fin (H :: Hs).length → Bool) → G → ℂ) :
    boxInner (H :: Hs) fs = boxInner (Hs ++ [H]) (fun ω => fs (rotBits H Hs ω)) := by
  classical
  induction Hs with
  | nil =>
      congr 1; ext ω x
      congr 1; ext i
      fin_cases i
      rfl
  | cons H₁ rest ih =>
      rw [boxInner_swap_head H H₁ rest fs]
      conv_rhs => simp only [List.cons_append, boxInner]
      congr 1
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [ih]
      congr 1; ext ω x
      have hfalse : rotBits H (H₁ :: rest) (Fin.cons false ω) =
          Fin.cons ((rotBits H rest ω) 0) (Fin.cons false (Fin.tail (rotBits H rest ω))) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [rotBits, Fin.cons_zero]
          exact Fin.cons_succ (α := fun _ => Bool) false ω ⟨rest.length, by simp⟩
        · refine Fin.cases ?_ (fun k => ?_) j
          · simp [rotBits]
          · simp only [rotBits, Fin.cons_succ, Fin.tail_cons]
            exact Fin.cons_succ (α := fun _ => Bool) false ω ⟨k.1, by simp [Nat.lt_succ_of_lt k.2]⟩
      have htrue : rotBits H (H₁ :: rest) (Fin.cons true ω) =
          Fin.cons ((rotBits H rest ω) 0) (Fin.cons true (Fin.tail (rotBits H rest ω))) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [rotBits, Fin.cons_zero]
          exact Fin.cons_succ (α := fun _ => Bool) true ω ⟨rest.length, by simp⟩
        · refine Fin.cases ?_ (fun k => ?_) j
          · simp [rotBits]
          · simp only [rotBits, Fin.cons_succ, Fin.tail_cons]
            exact Fin.cons_succ (α := fun _ => Bool) true ω ⟨k.1, by simp [Nat.lt_succ_of_lt k.2]⟩
      rw [hfalse, htrue]

set_option maxHeartbeats 800000 in
/-- Inductive Gowers–Cauchy–Schwarz helper: if `fs` depends only on the first `k` coordinates
    (for `k ≤ (H :: Hs).length`), then `‖boxInner (H :: Hs) fs‖ ^ (2 ^ L) ≤ ∏ ω, (boxSum (H :: Hs) (fs ω)).re`. -/
lemma boxInner_gcs_aux {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) :
    ∀ (H : AddSubgroup G) (Hs : List (AddSubgroup G))
      (hk : k ≤ (H :: Hs).length)
      (fs : (Fin (H :: Hs).length → Bool) → G → ℂ),
      (∀ ω₁ ω₂ : Fin (H :: Hs).length → Bool,
        (∀ i : Fin (H :: Hs).length, i.1 < k → ω₁ i = ω₂ i) → fs ω₁ = fs ω₂) →
      ‖boxInner (H :: Hs) fs‖ ^ (2 ^ (H :: Hs).length) ≤
        ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re := by
  classical
  induction k with
  | zero =>
      intro H Hs _ fs hconst
      let f0 : G → ℂ := fs (fun _ => false)
      have hfs : fs = fun _ => f0 := by
        ext ω x
        exact congrFun (hconst ω (fun _ => false) (fun i hi => by omega)) x
      rw [hfs, boxInner_diag]
      have hre_nn := boxSum_re_nonneg H Hs f0
      have hnorm : ‖boxSum (H :: Hs) f0‖ = (boxSum (H :: Hs) f0).re := by
        have hreal : boxSum (H :: Hs) f0 = ((boxSum (H :: Hs) f0).re : ℂ) :=
          Complex.ext (Complex.ofReal_re _).symm (by simp [hre_nn.1])
        rw [hreal, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hre_nn.2]
      rw [hnorm, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
  | succ k ih =>
      intro H Hs hk fs hconst
      have hcs := boxInner_cauchy_head_re H Hs fs
      let fs0 : (Fin (H :: Hs).length → Bool) → G → ℂ := fun ω => fs (Fin.cons false (Fin.tail ω))
      let fs1 : (Fin (H :: Hs).length → Bool) → G → ℂ := fun ω => fs (Fin.cons true (Fin.tail ω))
      have hre0_eq : (boxInner (H :: Hs) fs0).re = ‖boxInner (H :: Hs) fs0‖ := by
        have hreal : boxInner (H :: Hs) fs0 = ((boxInner (H :: Hs) fs0).re : ℂ) :=
          Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hcs.1.1)
        rw [hreal, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hcs.1.2]
      have hre1_eq : (boxInner (H :: Hs) fs1).re = ‖boxInner (H :: Hs) fs1‖ := by
        have hreal : boxInner (H :: Hs) fs1 = ((boxInner (H :: Hs) fs1).re : ℂ) :=
          Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hcs.2.1.1)
        rw [hreal, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg hcs.2.1.2]
      have hrot_bound : ∀ (b : Bool),
          let fsb : (Fin (H :: Hs).length → Bool) → G → ℂ := fun ω => fs (Fin.cons b (Fin.tail ω))
          ‖boxInner (H :: Hs) fsb‖ ^ (2 ^ (H :: Hs).length) ≤
            ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fsb ω)).re := by
        intro b fsb
        cases Hs with
        | nil =>
            have hk0 : k = 0 := by simp at hk; omega
            have hconst_b : ∀ ω₁ ω₂ : Fin [H].length → Bool, fsb ω₁ = fsb ω₂ := by
              intro ω₁ ω₂
              refine hconst _ _ (fun i hi => ?_)
              fin_cases i
              simp
            exact ih H [] (by omega) fsb (fun ω₁ ω₂ _ => hconst_b ω₁ ω₂)
        | cons H₁ rest =>
            have hlen_eq : (H₁ :: (rest ++ [H])).length = (H :: H₁ :: rest).length := by simp
            let g_rot : (Fin (H₁ :: (rest ++ [H])).length → Bool) → G → ℂ :=
              fun ω => fsb (rotBits H (H₁ :: rest) ω)
            have hrot_eq : boxInner (H :: H₁ :: rest) fsb =
                boxInner (H₁ :: (rest ++ [H])) g_rot := by
              simpa [g_rot] using boxInner_rotate H (H₁ :: rest) fsb
            have hg_const : ∀ ω₁ ω₂ : Fin (H₁ :: (rest ++ [H])).length → Bool,
                (∀ i : Fin (H₁ :: (rest ++ [H])).length, i.1 < k → ω₁ i = ω₂ i) →
                g_rot ω₁ = g_rot ω₂ := by
              intro ω₁ ω₂ hagree
              refine hconst _ _ (fun i => Fin.cases (fun _ => by simp) (fun j hi => ?_) i)
              simp only [Fin.cons_succ, Fin.tail_cons, rotBits]
              have hj : j.1 < k := by
                simp only [Fin.val_succ] at hi; omega
              have hj_lt : j.1 < (H₁ :: (rest ++ [H])).length := by
                have h1 : j.1 < rest.length + 1 := j.2
                simp only [List.length_cons, List.length_append]
                omega
              exact hagree ⟨j.1, hj_lt⟩ hj
            have hih := ih H₁ (rest ++ [H]) (by rw [hlen_eq]; omega) g_rot hg_const
            rw [hrot_eq]
            have h2pow : 2 ^ (H₁ :: (rest ++ [H])).length = 2 ^ (H :: H₁ :: rest).length := by
              rw [hlen_eq]
            rw [h2pow] at hih
            refine hih.trans_eq ?_
            let eRot : (Fin (H₁ :: (rest ++ [H])).length → Bool) ≃ (Fin (H :: H₁ :: rest).length → Bool) :=
              { toFun := rotBits H (H₁ :: rest)
                invFun := fun ω i =>
                  if hi : i.1 < (H₁ :: rest).length then
                    ω ⟨i.1 + 1, by simp only [List.length_cons] at hi ⊢; omega⟩
                  else ω 0
                left_inv := by
                  intro ω; ext i
                  by_cases hi : i.1 < (H₁ :: rest).length
                  · simp only [hi, ↓reduceDIte, rotBits]
                    have hsucc : (⟨i.1 + 1, by simp only [List.length_cons] at hi ⊢; omega⟩ :
                        Fin (H :: H₁ :: rest).length) = Fin.succ ⟨i.1, hi⟩ := rfl
                    rw [hsucc, Fin.cons_succ]
                    rfl
                  · have hi_eq : i.1 = (H₁ :: rest).length := by
                      have h1 := i.2
                      simp only [List.length_cons, List.length_append, List.length_nil] at h1 hi ⊢
                      omega
                    simp only [rotBits, hi, ↓reduceDIte, Fin.cons_zero]
                    congr 1; exact Fin.ext hi_eq.symm
                right_inv := by
                  intro ω; ext i
                  refine Fin.cases ?_ (fun j => ?_) i
                  · simp [rotBits]
                  · simp only [rotBits, Fin.cons_succ, j.2, ↓reduceDIte]
                    rfl }
            rw [← Equiv.prod_comp eRot (fun ω => (boxSum (H :: H₁ :: rest) (fsb ω)).re)]
            refine Finset.prod_congr rfl fun ω _ => ?_
            have hbox_eq : boxSum (H₁ :: (rest ++ [H])) (g_rot ω) =
                boxSum (H :: H₁ :: rest) (fsb (eRot ω)) := by
              simpa [List.cons_append, g_rot, eRot] using
                boxSum_cons_append_singleton (H₁ :: rest) H (fsb (rotBits H (H₁ :: rest) ω))
            rw [hbox_eq]
      have hb0 := hrot_bound false
      have hb1 := hrot_bound true
      have hprod_split :
          (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs0 ω)).re) *
          (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs1 ω)).re) =
          (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re) ^ 2 := by
        let eSplit : (Bool × (Fin Hs.length → Bool)) ≃ (Fin (H :: Hs).length → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun ω => (ω 0, Fin.tail ω)
            left_inv := fun ⟨b, ω'⟩ => by ext <;> simp
            right_inv := fun ω => by ext i; exact Fin.cases (by simp) (fun j => rfl) i }
        have h0 : ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs0 ω)).re =
            (∏ ω' : Fin Hs.length → Bool, (boxSum (H :: Hs) (fs (Fin.cons false ω'))).re) ^ 2 := by
          rw [← Equiv.prod_comp eSplit, Fintype.prod_prod_type]
          simp [eSplit, fs0, sq]
        have h1 : ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs1 ω)).re =
            (∏ ω' : Fin Hs.length → Bool, (boxSum (H :: Hs) (fs (Fin.cons true ω'))).re) ^ 2 := by
          rw [← Equiv.prod_comp eSplit, Fintype.prod_prod_type]
          simp [eSplit, fs1, sq]
        have hall : ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re =
            (∏ ω' : Fin Hs.length → Bool, (boxSum (H :: Hs) (fs (Fin.cons false ω'))).re) *
            (∏ ω' : Fin Hs.length → Bool, (boxSum (H :: Hs) (fs (Fin.cons true ω'))).re) := by
          rw [← Equiv.prod_comp eSplit, Fintype.prod_prod_type]
          simp [eSplit, mul_comm]
        rw [h0, h1, hall]; ring
      have hrhs_nn : 0 ≤ ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re :=
        Finset.prod_nonneg fun ω _ => (boxSum_re_nonneg H Hs (fs ω)).2
      have hsq : (‖boxInner (H :: Hs) fs‖ ^ (2 ^ (H :: Hs).length)) ^ 2 ≤
          (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re) ^ 2 := by
        calc
          (‖boxInner (H :: Hs) fs‖ ^ (2 ^ (H :: Hs).length)) ^ 2
              = (‖boxInner (H :: Hs) fs‖ ^ 2) ^ (2 ^ (H :: Hs).length) := by ring
          _ ≤ ((boxInner (H :: Hs) fs0).re * (boxInner (H :: Hs) fs1).re) ^ (2 ^ (H :: Hs).length) :=
                pow_le_pow_left₀ (sq_nonneg _) hcs.2.2 (2 ^ (H :: Hs).length)
          _ = ‖boxInner (H :: Hs) fs0‖ ^ (2 ^ (H :: Hs).length) *
              ‖boxInner (H :: Hs) fs1‖ ^ (2 ^ (H :: Hs).length) := by
                rw [hre0_eq, hre1_eq, mul_pow]
          _ ≤ (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs0 ω)).re) *
              (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs1 ω)).re) :=
                mul_le_mul hb0 hb1 (pow_nonneg (norm_nonneg _) _)
                  (Finset.prod_nonneg fun ω _ => (boxSum_re_nonneg H Hs (fs0 ω)).2)
          _ = (∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re) ^ 2 := hprod_split
      exact le_of_sq_le_sq hsq hrhs_nn

/-- Full Gowers–Cauchy–Schwarz inequality for `boxInner`:
    `‖boxInner (H :: Hs) fs‖ ^ (2 ^ (H :: Hs).length) ≤ ∏ ω, (boxSum (H :: Hs) (fs ω)).re`. -/
theorem boxInner_gcs {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (Hs : List (AddSubgroup G))
    (fs : (Fin (H :: Hs).length → Bool) → G → ℂ) :
    ‖boxInner (H :: Hs) fs‖ ^ (2 ^ (H :: Hs).length) ≤
      ∏ ω : Fin (H :: Hs).length → Bool, (boxSum (H :: Hs) (fs ω)).re :=
  boxInner_gcs_aux (H :: Hs).length H Hs le_rfl fs (fun ω₁ ω₂ h => congrArg fs (funext fun i => h i i.2))

set_option maxHeartbeats 800000 in
/-- Multilinearity of `boxInner` in nonnegative real linear combinations of functions. -/
lemma boxInner_sum_real {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (Ls : List (AddSubgroup G))
    (c : (Fin Ls.length → Bool) → I → ℝ)
    (h : (Fin Ls.length → Bool) → I → G → ℂ) :
    boxInner Ls (fun ω x => ∑ i : I, (c ω i : ℂ) * h ω i x) =
      ∑ ι : (Fin Ls.length → Bool) → I,
        (∏ ω : Fin Ls.length → Bool, (c ω (ι ω) : ℂ)) * boxInner Ls (fun ω => h ω (ι ω)) := by
  classical
  induction Ls generalizing I with
  | nil =>
      simp only [boxInner, List.length_nil]
      have hswap : ∑ x : G, ∑ i : I, (c Fin.elim0 i : ℂ) * h Fin.elim0 i x =
          ∑ i : I, (c Fin.elim0 i : ℂ) * ∑ x : G, h Fin.elim0 i x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]
      let eI : I ≃ ((Fin 0 → Bool) → I) :=
        { toFun := fun i _ => i
          invFun := fun ι => ι Fin.elim0
          left_inv := fun _ => rfl
          right_inv := fun ι => funext fun ω => congrArg ι (Subsingleton.elim _ _) }
      rw [← Equiv.sum_comp eI]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∏ ω : Fin 0 → Bool, (c ω (eI i ω) : ℂ) = (c Fin.elim0 i : ℂ) := by
        have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
          ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact funext fun i => i.elim0
        rw [huniq, Finset.prod_singleton]; rfl
      rw [hprod]
      simp only [eI, Equiv.coe_fn_mk]
      ring
  | cons H rest ih =>
      simp only [boxInner]
      have hterm : ∀ (hr : H),
          boxInner rest (fun ω x =>
            (∑ i : I, (c (Fin.cons false ω) i : ℂ) * h (Fin.cons false ω) i x) *
            star (∑ j : I, (c (Fin.cons true ω) j : ℂ) * h (Fin.cons true ω) j (x + (hr : G)))) =
          ∑ ι' : (Fin rest.length → Bool) → I × I,
            (∏ ω : Fin rest.length → Bool,
              ((c (Fin.cons false ω) (ι' ω).1 * c (Fin.cons true ω) (ι' ω).2 : ℝ) : ℂ)) *
            boxInner rest (fun ω x =>
              h (Fin.cons false ω) (ι' ω).1 x *
              star (h (Fin.cons true ω) (ι' ω).2 (x + (hr : G)))) := by
        intro hr
        have hrew : (fun ω x =>
            (∑ i : I, (c (Fin.cons false ω) i : ℂ) * h (Fin.cons false ω) i x) *
            star (∑ j : I, (c (Fin.cons true ω) j : ℂ) * h (Fin.cons true ω) j (x + (hr : G)))) =
          (fun ω x => ∑ p : I × I,
            ((c (Fin.cons false ω) p.1 * c (Fin.cons true ω) p.2 : ℝ) : ℂ) *
            (h (Fin.cons false ω) p.1 x * star (h (Fin.cons true ω) p.2 (x + (hr : G))))) := by
          ext ω x
          simp only [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hrew]
        exact ih (I := I × I) (fun ω p => c (Fin.cons false ω) p.1 * c (Fin.cons true ω) p.2)
          (fun ω p x => h (Fin.cons false ω) p.1 x * star (h (Fin.cons true ω) p.2 (x + (hr : G))))
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      let ePair : ((Fin rest.length → Bool) → I × I) ≃ ((Fin (H :: rest).length → Bool) → I) :=
        { toFun := fun ι' ω => if ω 0 then (ι' (Fin.tail ω)).2 else (ι' (Fin.tail ω)).1
          invFun := fun ι ω' => (ι (Fin.cons false ω'), ι (Fin.cons true ω'))
          left_inv := fun ι' => by ext ω' <;> simp
          right_inv := fun ι => by
            ext ω
            cases h0 : ω 0
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact congrArg ι (funext fun i => Fin.cases (by simp [h0]) (fun j => rfl) i)
            · simp only [h0, ↓reduceIte]
              exact congrArg ι (funext fun i => Fin.cases (by simp [h0]) (fun j => rfl) i) }
      rw [← Equiv.sum_comp ePair]
      refine Finset.sum_congr rfl fun ι' _ => ?_
      rw [← Finset.mul_sum]
      have hprod : ∏ ω : Fin (H :: rest).length → Bool, (c ω (ePair ι' ω) : ℂ) =
          ∏ ω' : Fin rest.length → Bool,
            ((c (Fin.cons false ω') (ι' ω').1 * c (Fin.cons true ω') (ι' ω').2 : ℝ) : ℂ) := by
        let eSplit : (Bool × (Fin rest.length → Bool)) ≃ (Fin (H :: rest).length → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun ω => (ω 0, Fin.tail ω)
            left_inv := fun ⟨b, ω'⟩ => by ext <;> simp
            right_inv := fun ω => by ext i; exact Fin.cases (by simp) (fun j => rfl) i }
        rw [← Equiv.prod_comp eSplit, Fintype.prod_prod_type]
        simp only [Fintype.prod_bool, eSplit, Equiv.coe_fn_mk, ePair, Fin.cons_zero, Fin.tail_cons,
          ↓reduceIte, Bool.false_eq_true, Complex.ofReal_mul]
        rw [Finset.prod_mul_distrib, mul_comm]
      rw [hprod]
      have hfun : ∀ hr : H,
          boxInner rest (fun ω x =>
            h (Fin.cons false ω) (ι' ω).1 x *
            star (h (Fin.cons true ω) (ι' ω).2 (x + (hr : G)))) =
          boxInner rest (fun ω x =>
            h (Fin.cons false ω) (ePair ι' (Fin.cons false ω)) x *
            star (h (Fin.cons true ω) (ePair ι' (Fin.cons true ω)) (x + (hr : G)))) := by
        intro hr; congr 1
      simp_rw [hfun]
      ring

private lemma prod_rpow_eq {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (∏ a ∈ s, f a) ^ r = ∏ a ∈ s, (f a) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
            (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb)),
          ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

/-- Convexity of `boxPow` for nonnegative subprobability combinations (`w ≥ 0`, `∑ w ≤ 1`). -/
theorem boxPow_convex_combo {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (H : AddSubgroup G) (Hs : List (AddSubgroup G))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : I, w i ≤ 1)
    (g : I → G → ℂ) :
    boxPow (H :: Hs) (fun x => ∑ i : I, (w i : ℂ) * g i x) ≤
      ∑ i : I, w i * boxPow (H :: Hs) (g i) := by
  classical
  set L := (H :: Hs).length
  set D : ℕ := 2 ^ L
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_ge1 : 1 ≤ D := Nat.one_le_two_pow
  -- Expand via `boxInner_sum_real`
  have hexp : boxSum (H :: Hs) (fun x => ∑ i : I, (w i : ℂ) * g i x) =
      ∑ ι : (Fin L → Bool) → I,
        (∏ ω : Fin L → Bool, (w (ι ω) : ℂ)) * boxInner (H :: Hs) (fun ω => g (ι ω)) := by
    rw [← boxInner_diag]
    exact boxInner_sum_real (H :: Hs) (fun _ => w) (fun _ => g)
  have hprod_real : ∀ ι : (Fin L → Bool) → I,
      (∏ ω : Fin L → Bool, (w (ι ω) : ℂ)) = ((∏ ω : Fin L → Bool, w (ι ω) : ℝ) : ℂ) := by
    intro ι; push_cast; rfl
  have hre_exp : boxPow (H :: Hs) (fun x => ∑ i : I, (w i : ℂ) * g i x) =
      ∑ ι : (Fin L → Bool) → I,
        (∏ ω : Fin L → Bool, w (ι ω)) * (boxInner (H :: Hs) (fun ω => g (ι ω))).re := by
    unfold boxPow
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [hprod_real, Complex.re_ofReal_mul]
  -- Bound each term using `boxInner_gcs`
  have hterm_le : ∀ ι : (Fin L → Bool) → I,
      (∏ ω : Fin L → Bool, w (ι ω)) * (boxInner (H :: Hs) (fun ω => g (ι ω))).re ≤
      ∏ ω : Fin L → Bool, (w (ι ω) * (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹)) := by
    intro ι
    have hw_prod_nn : 0 ≤ ∏ ω : Fin L → Bool, w (ι ω) := Finset.prod_nonneg fun ω _ => hw _
    have hre_le : (boxInner (H :: Hs) (fun ω => g (ι ω))).re ≤
        ‖boxInner (H :: Hs) (fun ω => g (ι ω))‖ := Complex.re_le_norm _
    have hgcs := boxInner_gcs H Hs (fun ω => g (ι ω))
    have hnorm_le : ‖boxInner (H :: Hs) (fun ω => g (ι ω))‖ ≤
        ∏ ω : Fin L → Bool, (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹) := by
      have hprod_nn : 0 ≤ ∏ ω : Fin L → Bool, boxPow (H :: Hs) (g (ι ω)) :=
        Finset.prod_nonneg fun ω _ => boxPow_nonneg H Hs _
      have hrpow : ‖boxInner (H :: Hs) (fun ω => g (ι ω))‖ =
          (‖boxInner (H :: Hs) (fun ω => g (ι ω))‖ ^ D) ^ ((D : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hD_pos.ne',
            Real.rpow_one]
      rw [hrpow]
      calc (‖boxInner (H :: Hs) (fun ω => g (ι ω))‖ ^ D) ^ ((D : ℝ)⁻¹)
          ≤ (∏ ω : Fin L → Bool, boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hgcs (inv_nonneg.mpr hD_pos.le)
        _ = ∏ ω : Fin L → Bool, (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹) :=
            prod_rpow_eq _ _ (fun ω _ => boxPow_nonneg H Hs _) _
    calc (∏ ω : Fin L → Bool, w (ι ω)) * (boxInner (H :: Hs) (fun ω => g (ι ω))).re
        ≤ (∏ ω : Fin L → Bool, w (ι ω)) *
            ∏ ω : Fin L → Bool, (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hre_le.trans hnorm_le) hw_prod_nn
      _ = ∏ ω : Fin L → Bool, (w (ι ω) * (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹)) :=
          (Finset.prod_mul_distrib).symm
  -- Factor the sum of products as `(∑ i, w i * (boxPow (g i))^(1/D))^D`
  have hsum_le_pow : boxPow (H :: Hs) (fun x => ∑ i : I, (w i : ℂ) * g i x) ≤
      (∑ i : I, w i * (boxPow (H :: Hs) (g i)) ^ ((D : ℝ)⁻¹)) ^ D := by
    rw [hre_exp]
    calc ∑ ι : (Fin L → Bool) → I,
            (∏ ω : Fin L → Bool, w (ι ω)) * (boxInner (H :: Hs) (fun ω => g (ι ω))).re
        ≤ ∑ ι : (Fin L → Bool) → I,
            ∏ ω : Fin L → Bool, (w (ι ω) * (boxPow (H :: Hs) (g (ι ω))) ^ ((D : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun ι _ => hterm_le ι
      _ = ∏ _ω : Fin L → Bool, ∑ i : I, w i * (boxPow (H :: Hs) (g i)) ^ ((D : ℝ)⁻¹) :=
          (Fintype.prod_sum (fun (_ : Fin L → Bool) (i : I) =>
            w i * (boxPow (H :: Hs) (g i)) ^ ((D : ℝ)⁻¹))).symm
      _ = (∑ i : I, w i * (boxPow (H :: Hs) (g i)) ^ ((D : ℝ)⁻¹)) ^ D := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin]
  -- Apply convexity of `t ↦ t^D` on `[0, ∞)`
  refine hsum_le_pow.trans ?_
  set S := ∑ i : I, w i
  set a : I → ℝ := fun i => (boxPow (H :: Hs) (g i)) ^ ((D : ℝ)⁻¹)
  have ha_nn : ∀ i, 0 ≤ a i := fun i => Real.rpow_nonneg (boxPow_nonneg H Hs _) _
  have ha_pow : ∀ i, (a i) ^ D = boxPow (H :: Hs) (g i) := fun i => by
    simp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (boxPow_nonneg H Hs _), inv_mul_cancel₀ hD_pos.ne',
        Real.rpow_one]
  by_cases hS : S = 0
  · have hw0 : ∀ i, w i = 0 := fun i =>
      le_antisymm (by
        have hle := Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)
        linarith) (hw i)
    simp [hw0, zero_pow (Nat.pos_iff_ne_zero.mp (by omega : 0 < D))]
  · have hS_pos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw i) (Ne.symm hS)
    have hconv := (convexOn_pow D).map_sum_le (t := Finset.univ)
      (w := fun i => w i / S) (p := a)
      (fun i _ => div_nonneg (hw i) hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      (fun i _ => Set.mem_Ici.mpr (ha_nn i))
    simp only [smul_eq_mul] at hconv
    have hrew_l : ∑ i : I, w i / S * a i = (∑ i : I, w i * a i) / S := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    have hrew_r : ∑ i : I, w i / S * (a i) ^ D = (∑ i : I, w i * (a i) ^ D) / S := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew_l, hrew_r, div_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_right hconv (pow_nonneg hS_pos.le D)
    have hcancel_l : (∑ i : I, w i * a i) ^ D / S ^ D * S ^ D = (∑ i : I, w i * a i) ^ D :=
      div_mul_cancel₀ _ (pow_ne_zero D hS_pos.ne')
    have hcancel_r : (∑ i : I, w i * (a i) ^ D) / S * S ^ D =
        S ^ (D - 1) * ∑ i : I, w i * (a i) ^ D := by
      have hSD : S ^ D = S * S ^ (D - 1) := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hSD]
      field_simp [hS_pos.ne']
    rw [hcancel_l, hcancel_r] at hmul
    have hSD_le : S ^ (D - 1) ≤ 1 := pow_le_one₀ hS_pos.le hw_sum
    have hrhs_nn : 0 ≤ ∑ i : I, w i * (a i) ^ D :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (ha_nn i) D)
    calc (∑ i : I, w i * a i) ^ D
        ≤ S ^ (D - 1) * ∑ i : I, w i * (a i) ^ D := hmul
      _ ≤ 1 * ∑ i : I, w i * (a i) ^ D := mul_le_mul_of_nonneg_right hSD_le hrhs_nn
      _ = ∑ i : I, w i * boxPow (H :: Hs) (g i) := by
          rw [one_mul]; refine Finset.sum_congr rfl fun i _ => by rw [ha_pow]

/-! ## Section 3: Exact Box-Sum Evaluation for Multilinear Phase Functions -/

/-- Matrix rank over `ZMod p` for `A : Fin j → Fin k → ZMod p`. -/
def matRank {p j k : ℕ} [Fact p.Prime] (A : Fin j → Fin k → ZMod p) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' A))

/-- Conjugation identity for `ZMod.stdAddChar`. -/
lemma star_stdAddChar {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    star (ZMod.stdAddChar t : ℂ) = (ZMod.stdAddChar (-t) : ℂ) := by
  have hunit : (ZMod.stdAddChar t : ℂ) * (ZMod.stdAddChar (-t) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hnorm : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
    simp [ZMod.stdAddChar_apply]
  have hmul : (ZMod.stdAddChar t : ℂ) * star (ZMod.stdAddChar t : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at hunit; exact zero_ne_one hunit)
    (hmul.trans hunit.symm)

/-- Character orthogonality on `Fin j → ZMod p`. -/
lemma avg_stdAddChar_dot {p j : ℕ} [Fact p.Prime] (v : Fin j → ZMod p) :
    (Fintype.card (Fin j → ZMod p) : ℂ)⁻¹ *
      ∑ y : Fin j → ZMod p, (ZMod.stdAddChar (∑ a : Fin j, v a * y a) : ℂ) =
      if v = 0 then 1 else 0 := by
  classical
  have hcard : (Fintype.card (Fin j → ZMod p) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Fin j → ZMod p)).ne'
  by_cases hv : v = 0
  · subst hv
    simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ a₀ : Fin j, v a₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    rcases hex with ⟨a₀, ha₀⟩
    set S : ℂ := ∑ y : Fin j → ZMod p, (ZMod.stdAddChar (∑ a : Fin j, v a * y a) : ℂ)
    have hshift : (ZMod.stdAddChar (v a₀) : ℂ) * S = S := by
      rw [Finset.mul_sum]
      let e : (Fin j → ZMod p) ≃ (Fin j → ZMod p) := Equiv.addRight (Pi.single a₀ (1 : ZMod p))
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      have hdot : ∑ a : Fin j, v a * ((y - Pi.single a₀ (1 : ZMod p) : Fin j → ZMod p) a) =
          (∑ a : Fin j, v a * y a) - v a₀ := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      have harg : e.symm y = y - Pi.single a₀ (1 : ZMod p) := by
        simp [e, sub_eq_add_neg]
      rw [harg, hdot]
      ring
    have hchar_ne : (ZMod.stdAddChar (v a₀) : ℂ) ≠ 1 := by
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      exact ZMod.injective_stdAddChar.ne ha₀
    have hS0 : S = 0 := by
      have : ((ZMod.stdAddChar (v a₀) : ℂ) - 1) * S = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hchar_ne)
    rw [hS0, mul_zero]

/-- Subgroup `Y × {0}` inside `Y × Z`. -/
def subY (Y Z : Type*) [AddCommGroup Y] [AddCommGroup Z] : AddSubgroup (Y × Z) :=
  AddSubgroup.map (AddMonoidHom.inl Y Z) ⊤

/-- Subgroup `{0} × (single b (U b))` inside `Y × Z`. -/
def subU {m : ℕ} (Y : Type*) [AddCommGroup Y] (U : Fin m → Type*) [∀ b, AddCommGroup (U b)]
    (b : Fin m) : AddSubgroup (Y × ((c : Fin m) → U c)) :=
  AddSubgroup.map ((AddMonoidHom.inr Y ((c : Fin m) → U c)).comp (AddMonoidHom.single U b)) ⊤

/-- Helper: `boxSum` of `ZMod.stdAddChar (Φ z)` along a `Nodup` list of coordinate subgroups `subU b`,
    where `Φ : Z → ZMod p` is additive in every coordinate `b ∈ l` (fixing other coordinates). -/
lemma boxSum_subU_multilinear {p m : ℕ} [Fact p.Prime]
    (Y : Type*) [AddCommGroup Y] [Fintype Y]
    (U : Fin m → Type*) [∀ b, AddCommGroup (U b)] [∀ b, Fintype (U b)]
    (l : List (Fin m)) (hl : l.Nodup)
    (Φ : ((c : Fin m) → U c) → ZMod p)
    (hadd : ∀ b ∈ l, ∀ (z : (c : Fin m) → U c) (u : U b),
      Φ (Function.update z b (z b + u)) = Φ z + Φ (Function.update z b u)) :
    boxSum (l.map (subU Y U)) (fun yz : Y × ((c : Fin m) → U c) => (ZMod.stdAddChar (Φ yz.2) : ℂ)) =
      (Fintype.card ((c : Fin m) → U c) : ℂ)⁻¹ *
        ∑ z : (c : Fin m) → U c,
          (ZMod.stdAddChar (((-1 : ZMod p) ^ l.length) * Φ z) : ℂ) := by
  classical
  induction l generalizing Φ with
  | nil =>
      simp only [List.map_nil, List.length_nil, pow_zero, one_mul, boxSum_nil]
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcardY : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Y)).ne'
      field_simp [hcardY]
  | cons b rest ih =>
      simp only [List.map_cons, boxSum_cons, List.length_cons]
      have hb_not_mem : b ∉ rest := (List.nodup_cons.mp hl).1
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hl).2
      -- Reindex `h : subU Y U b` by `u : U b`
      have hinj : Function.Injective ((AddMonoidHom.inr Y ((c : Fin m) → U c)).comp (AddMonoidHom.single U b)) := by
        intro u₁ u₂ h
        have h2 : Pi.single b u₁ = Pi.single b u₂ := congrArg Prod.snd h
        have h3 := congrFun h2 b
        simpa using h3
      let eU : U b ≃ subU Y U b :=
        { toFun := fun u => ⟨(0, Pi.single b u), ⟨u, trivial, rfl⟩⟩
          invFun := fun h => h.1.2 b
          left_inv := fun u => by simp
          right_inv := fun ⟨⟨y, z⟩, ⟨u, _, hu⟩⟩ => by
            ext
            · simpa using congrArg Prod.fst hu
            · have hz : Pi.single b u = z := congrArg Prod.snd hu
              subst hz; simp }
      have hcard_eq : (Nat.card (subU Y U b) : ℂ) = (Fintype.card (U b) : ℂ) := by
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast (Fintype.card_congr eU.symm)
      rw [hcard_eq, ← Equiv.sum_comp eU]
      -- Simplify the integrand for each `u : U b`
      have hstep : ∀ u : U b,
          boxSum (rest.map (subU Y U))
            (fun yz : Y × ((c : Fin m) → U c) =>
              (ZMod.stdAddChar (Φ yz.2) : ℂ) *
              star (ZMod.stdAddChar (Φ (yz + (eU u : Y × ((c : Fin m) → U c))).2) : ℂ)) =
          (Fintype.card ((c : Fin m) → U c) : ℂ)⁻¹ *
            ∑ z : (c : Fin m) → U c,
              (ZMod.stdAddChar (((-1 : ZMod p) ^ rest.length) * (- Φ (Function.update z b u))) : ℂ) := by
        intro u
        have hfn : (fun yz : Y × ((c : Fin m) → U c) =>
              (ZMod.stdAddChar (Φ yz.2) : ℂ) *
              star (ZMod.stdAddChar (Φ (yz + (eU u : Y × ((c : Fin m) → U c))).2) : ℂ)) =
            (fun yz : Y × ((c : Fin m) → U c) =>
              (ZMod.stdAddChar (- Φ (Function.update yz.2 b u)) : ℂ)) := by
          ext ⟨y, z⟩
          have hupd : z + Pi.single b u = Function.update z b (z b + u) := by
            ext c
            by_cases hc : c = b
            · subst hc; simp
            · simp [hc]
          have hadd_b := hadd b List.mem_cons_self z u
          simp only [eU, Equiv.coe_fn_mk, Prod.snd_add, hupd, hadd_b]
          rw [AddChar.map_add_eq_mul, star_mul', star_stdAddChar, star_stdAddChar]
          rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
        rw [hfn]
        refine ih hrest_nodup (fun z => - Φ (Function.update z b u)) ?_
        intro b' hb' z v
        have hne : b' ≠ b := fun h => hb_not_mem (h ▸ hb')
        have hcomm1 : Function.update (Function.update z b' (z b' + v)) b u =
            Function.update (Function.update z b u) b' ((Function.update z b u) b' + v) := by
          rw [Function.update_comm hne, Function.update_of_ne hne]
        have hcomm2 : Function.update (Function.update z b' v) b u =
            Function.update (Function.update z b u) b' v :=
          Function.update_comm hne _ _ z
        rw [hcomm1, hcomm2, hadd b' (List.mem_cons_of_mem _ hb') (Function.update z b u) v]
        ring
      simp_rw [hstep]
      rw [← Finset.mul_sum, Finset.sum_comm]
      -- In `∑ z, ∑ u : U b, F (Function.update z b u)`, `Function.update z b u` visits each `z'` exactly `card (U b)` times!
      have havg_upd : ∀ f : ((c : Fin m) → U c) → ℂ,
          ∑ z : (c : Fin m) → U c, ∑ u : U b, f (Function.update z b u) =
          (Fintype.card (U b) : ℂ) * ∑ z : (c : Fin m) → U c, f z := by
        intro f
        let eUpd : (((c : Fin m) → U c) × U b) ≃ (((c : Fin m) → U c) × U b) :=
          { toFun := fun ⟨z, u⟩ => (Function.update z b u, z b)
            invFun := fun ⟨z, u⟩ => (Function.update z b u, z b)
            left_inv := fun ⟨z, u⟩ => by
              ext c
              · by_cases hc : c = b <;> simp [hc]
              · simp
            right_inv := fun ⟨z, u⟩ => by
              ext c
              · by_cases hc : c = b <;> simp [hc]
              · simp }
        calc ∑ z, ∑ u : U b, f (Function.update z b u)
            = ∑ p : ((c : Fin m) → U c) × U b, f (eUpd p).1 :=
                (Fintype.sum_prod_type (fun p : ((c : Fin m) → U c) × U b => f (eUpd p).1)).symm
          _ = ∑ p : ((c : Fin m) → U c) × U b, f p.1 := Equiv.sum_comp eUpd (fun p => f p.1)
          _ = ∑ z, ∑ _u : U b, f z := Fintype.sum_prod_type _
          _ = (Fintype.card (U b) : ℂ) * ∑ z, f z := by
              simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      rw [havg_upd (fun z => (ZMod.stdAddChar (((-1 : ZMod p) ^ rest.length) * (- Φ z)) : ℂ))]
      have hcardUb : (Fintype.card (U b) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := U b)).ne'
      have hpow : ∀ z, ((-1 : ZMod p) ^ rest.length) * (- Φ z) = (-1 : ZMod p) ^ (rest.length + 1) * Φ z := by
        intro z; rw [pow_succ]; ring
      simp_rw [hpow]
      field_simp [hcardUb]

/-- Exact evaluation of `boxPow` of a multilinear phase function along `[subY, subU 0, ..., subU (m-1)]`. -/
theorem multilinear_phase_boxPow {p m j k : ℕ} [Fact p.Prime]
    (d : Fin m → ℕ)
    (Ψ : MultilinearMap (RingHom.id (ZMod p)) (fun b => Fin (d b) → ZMod p) (Fin k → ZMod p))
    (A : Fin j → Fin k → ZMod p) :
    let U := fun b => Fin (d b) → ZMod p
    let Y := Fin j → ZMod p
    let Z := (b : Fin m) → U b
    let Hs : List (AddSubgroup (Y × Z)) := subY Y Z :: (List.finRange m).map (subU Y U)
    boxPow Hs (fun yz : Y × Z =>
      (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ yz.2 b) * yz.1 a) : ℂ)) =
    ((Finset.univ.filter (fun z : Z => Ψ z ∈ LinearMap.ker (Matrix.toLin' A))).card : ℝ) /
      (Fintype.card Z : ℝ) := by
  classical
  intro U Y Z Hs
  unfold boxPow
  simp only [Hs, boxSum_cons]
  -- Reindex `h : subY Y Z` by `dy : Y`
  let eY : Y ≃ subY Y Z :=
    { toFun := fun dy => ⟨(dy, 0), ⟨dy, trivial, rfl⟩⟩
      invFun := fun h => h.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨y, z⟩, ⟨dy, _, hdy⟩⟩ => by
        ext
        · simp [congrArg Prod.fst hdy]
        · exact congrFun (congrFun (congrArg Prod.snd hdy) _) _ }
  have hcardY : (Nat.card (subY Y Z) : ℂ) = (Fintype.card Y : ℂ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast (Fintype.card_congr eY.symm)
  rw [hcardY, ← Equiv.sum_comp eY]
  have hinner : ∀ dy : Y,
      boxSum ((List.finRange m).map (subU Y U))
        (fun yz : Y × Z =>
          (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ yz.2 b) * yz.1 a) : ℂ) *
          star (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ (yz + (eY dy : Y × Z)).2 b) *
            (yz + (eY dy : Y × Z)).1 a) : ℂ)) =
      (Fintype.card Z : ℂ)⁻¹ *
        ∑ z : Z, (ZMod.stdAddChar
          (((-1 : ZMod p) ^ m) * (- ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * dy a)) : ℂ) := by
    intro dy
    have hfn : (fun yz : Y × Z =>
          (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ yz.2 b) * yz.1 a) : ℂ) *
          star (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ (yz + (eY dy : Y × Z)).2 b) *
            (yz + (eY dy : Y × Z)).1 a) : ℂ)) =
        (fun yz : Y × Z => (ZMod.stdAddChar (- ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ yz.2 b) * dy a) : ℂ)) := by
      ext ⟨y, z⟩
      simp only [eY, Equiv.coe_fn_mk, Prod.snd_add, add_zero, Prod.fst_add, star_stdAddChar]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      have hdiff : ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * (y + dy) a =
          (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * y a) +
          (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * dy a) := by
        have hadd : ∀ a : Fin j, (y + dy) a = y a + dy a := fun _ => rfl
        simp_rw [hadd, mul_add, Finset.sum_add_distrib]
      rw [hdiff]; ring
    rw [hfn]
    have hml := boxSum_subU_multilinear (p := p) Y U (List.finRange m) (List.nodup_finRange m)
      (fun z => - ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * dy a)
      (fun b _ z u => by
        simp only [Ψ.map_update_add, Function.update_eq_self, Pi.add_apply, mul_add,
          Finset.sum_add_distrib, add_mul]
        ring)
    rw [List.length_finRange] at hml
    exact hml
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  have hsum_dy : ∀ z : Z,
      (Fintype.card Y : ℂ)⁻¹ *
        ∑ dy : Y, (ZMod.stdAddChar
          (((-1 : ZMod p) ^ m) * (- ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * dy a)) : ℂ) =
      if Ψ z ∈ LinearMap.ker (Matrix.toLin' A) then 1 else 0 := by
    intro z
    set v : Fin j → ZMod p := fun a => (-1 : ZMod p) ^ (m + 1) * ∑ b : Fin k, A a b * Ψ z b
    have hdot : ∀ dy : Y,
        ((-1 : ZMod p) ^ m) * (- ∑ a : Fin j, (∑ b : Fin k, A a b * Ψ z b) * dy a) =
        ∑ a : Fin j, v a * dy a := by
      intro dy
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [v, pow_succ]; ring
    simp_rw [hdot]
    rw [avg_stdAddChar_dot v]
    have hiff : v = 0 ↔ Ψ z ∈ LinearMap.ker (Matrix.toLin' A) := by
      rw [LinearMap.mem_ker]
      have hsign : (-1 : ZMod p) ^ (m + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hlin_eq : ∀ a : Fin j, (Matrix.toLin' A) (Ψ z) a = ∑ b : Fin k, A a b * Ψ z b := fun a => rfl
      constructor
      · intro hv
        ext a
        rw [hlin_eq]
        have ha : v a = 0 := congrFun hv a
        simp only [v, mul_eq_zero] at ha
        exact ha.resolve_left hsign
      · intro hker
        ext a
        have ha : ∑ b : Fin k, A a b * Ψ z b = 0 := by
          rw [← hlin_eq]; exact congrFun hker a
        simp [v, ha]
    simp [hiff]
  simp_rw [hsum_dy]
  rw [Finset.sum_boole, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]

/-! ## Section 4: Step 1 Main Theorem (`δ^{2^{s+1}} ≤ Γ^κ`) -/

/-- The parallelogram rank-energy `Γ` of a nonnegative matrix mixture `μ`. -/
def gammaEnergy {p i j k : ℕ} [Fact p.Prime]
    (μ : (Fin i → ZMod p) → (Fin j → Fin k → ZMod p) → ℝ) : ℝ :=
  ((Fintype.card (Fin i → ZMod p) : ℝ) ^ 3)⁻¹ *
    ∑ x : Fin i → ZMod p, ∑ a₀ : Fin i → ZMod p, ∑ a₁ : Fin i → ZMod p,
      ∑ T₀₀ : Fin j → Fin k → ZMod p, ∑ T₁₀ : Fin j → Fin k → ZMod p,
      ∑ T₀₁ : Fin j → Fin k → ZMod p, ∑ T₁₁ : Fin j → Fin k → ZMod p,
        μ x T₀₀ * μ (x + a₀) T₁₀ * μ (x + a₁) T₀₁ * μ (x + a₀ + a₁) T₁₁ *
          (p : ℝ) ^ (-((matRank (T₀₀ - T₁₀ - T₀₁ + T₁₁) : ℕ) : ℝ))

/-- Subgroup `X × {0}` inside `X × (Y × Z)`. -/
def subX (X YZ : Type*) [AddCommGroup X] [AddCommGroup YZ] : AddSubgroup (X × YZ) :=
  AddSubgroup.map (AddMonoidHom.inl X YZ) ⊤

/-- Lifting a subgroup of `YZ` into `{0} × YZ ≤ X × YZ`. -/
def liftYZ {X YZ : Type*} [AddCommGroup X] [AddCommGroup YZ]
    (H : AddSubgroup YZ) : AddSubgroup (X × YZ) :=
  AddSubgroup.map (AddMonoidHom.inr X YZ) H

/-- `boxSum` on `X × YZ` along lifted subgroups `Hs.map liftYZ` splits as an `X`-average of `boxSum` on `YZ`. -/
lemma boxSum_liftYZ {X YZ : Type*} [AddCommGroup X] [Fintype X] [AddCommGroup YZ] [Fintype YZ]
    (Hs : List (AddSubgroup YZ)) (g : X × YZ → ℂ) :
    boxSum (Hs.map (liftYZ (X := X))) g =
      (Fintype.card X : ℂ)⁻¹ * ∑ x : X, boxSum Hs (fun yz => g (x, yz)) := by
  classical
  induction Hs generalizing g with
  | nil =>
      simp only [List.map_nil, boxSum_nil]
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      ring_nf
  | cons H rest ih =>
      simp only [List.map_cons, boxSum_cons]
      let eH : H ≃ liftYZ (X := X) H :=
        { toFun := fun h => ⟨(0, h.1), ⟨h.1, h.2, rfl⟩⟩
          invFun := fun h => ⟨h.1.2, by rcases h.2 with ⟨y, hy, heq⟩; rw [← congrArg Prod.snd heq]; exact hy⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨x, y⟩, ⟨y', hy', heq⟩⟩ =>
            Subtype.ext (Prod.ext (by simpa using congrArg Prod.fst heq) rfl) }
      have hcard : (Nat.card (liftYZ (X := X) H) : ℂ) = (Nat.card H : ℂ) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact_mod_cast (Fintype.card_congr eH.symm)
      rw [hcard, ← Equiv.sum_comp eH]
      have hstep : ∀ h : H,
          boxSum (rest.map (liftYZ (X := X))) (fun p => g p * star (g (p + (eH h : X × YZ)))) =
          (Fintype.card X : ℂ)⁻¹ *
            ∑ x : X, boxSum rest (fun yz => g (x, yz) * star (g (x, yz + (h : YZ)))) := by
        intro h
        simpa [eH] using ih (fun p => g p * star (g (p + (eH h : X × YZ))))
      simp_rw [hstep]
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]

/-- Concavity of `t ↦ t ^ κ` (`0 < κ ≤ 1`) for nonnegative subprobability weights (`∑ w ≤ 1`). -/
lemma sum_mul_rpow_le_rpow_sum {I : Type*} [Fintype I]
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) (hw_sum : ∑ i : I, w i ≤ 1) :
    ∑ i : I, w i * (y i) ^ κ ≤ (∑ i : I, w i * y i) ^ κ := by
  classical
  by_cases hκ1 : κ = 1
  · subst hκ1; simp
  · have hκ_lt : κ < 1 := lt_of_le_of_ne hκ_le hκ1
    have hp : 1 < κ⁻¹ := one_lt_inv₀ hκ_pos |>.mpr hκ_lt
    have hq : 1 < (1 - κ)⁻¹ := one_lt_inv₀ (sub_pos.mpr hκ_lt) |>.mpr (by linarith)
    have hconj : Real.HolderConjugate (κ⁻¹) ((1 - κ)⁻¹) :=
      Real.holderConjugate_iff.mpr ⟨hp, by simp [inv_inv]⟩
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun i => (w i * y i) ^ κ) (fun i => (w i) ^ (1 - κ)) hconj
    have hlhs : ∑ i : I, w i * (y i) ^ κ =
        ∑ i : I, (w i * y i) ^ κ * (w i) ^ (1 - κ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.mul_rpow (hw i) (hy i)]
      by_cases hwi : w i = 0
      · simp [hwi, Real.zero_rpow hκ_pos.ne']
      · have hwi_pos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
        rw [mul_right_comm, ← Real.rpow_add hwi_pos]
        simp
    have hterm1 : (∑ i : I, |(w i * y i) ^ κ| ^ (κ⁻¹)) ^ (1 / κ⁻¹) =
        (∑ i : I, w i * y i) ^ κ := by
      rw [one_div, inv_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnn : 0 ≤ w i * y i := mul_nonneg (hw i) (hy i)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
          mul_inv_cancel₀ hκ_pos.ne', Real.rpow_one]
    have hterm2 : (∑ i : I, |(w i) ^ (1 - κ)| ^ ((1 - κ)⁻¹)) ^ (1 / (1 - κ)⁻¹) =
        (∑ i : I, w i) ^ (1 - κ) := by
      rw [one_div, inv_inv]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hw i) _), ← Real.rpow_mul (hw i),
          mul_inv_cancel₀ (sub_pos.mpr hκ_lt).ne', Real.rpow_one]
    rw [hlhs]
    refine hholder.trans ?_
    rw [hterm1, hterm2]
    have hpow_le : (∑ i : I, w i) ^ (1 - κ) ≤ 1 :=
      Real.rpow_le_one (Finset.sum_nonneg fun i _ => hw i) hw_sum (sub_nonneg.mpr hκ_le)
    have h1_nn : 0 ≤ (∑ i : I, w i * y i) ^ κ :=
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hy i)) _
    calc (∑ i : I, w i * y i) ^ κ * (∑ i : I, w i) ^ (1 - κ)
        ≤ (∑ i : I, w i * y i) ^ κ * 1 := mul_le_mul_of_nonneg_left hpow_le h1_nn
      _ = (∑ i : I, w i * y i) ^ κ := mul_one _

set_option maxHeartbeats 1500000 in
/-- **Step 1 Main Theorem**: Under the hypotheses of `U4Mixture`, the `U^{s+1}` power is
    bounded above by `(gammaEnergy μ) ^ κ`, and hence `δ ^ (2 ^ (s + 1) / κ) ≤ gammaEnergy μ`. -/
theorem u_pow_le_gamma_rpow {s p : ℕ} [Fact p.Prime] (hs : 3 ≤ s)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1)
    {i j k : ℕ} {d : Fin (s - 2) → ℕ}
    (Ψ : MultilinearMap (RingHom.id (ZMod p)) (fun b => Fin (d b) → ZMod p) (Fin k → ZMod p))
    (μ : (Fin i → ZMod p) → (Fin j → Fin k → ZMod p) → ℝ)
    (hΨ : ∀ H : Submodule (ZMod p) (Fin k → ZMod p),
      ((Finset.univ.filter (fun z : (b : Fin (s - 2)) → Fin (d b) → ZMod p => Ψ z ∈ H)).card : ℝ) ≤
        (Fintype.card ((b : Fin (s - 2)) → Fin (d b) → ZMod p) : ℝ) *
          (p : ℝ) ^ (-(κ * ((k - Module.finrank (ZMod p) H : ℕ) : ℝ))))
    (hμ_nn : ∀ x T, 0 ≤ μ x T)
    (hμ_sum : ∀ x, (∑ T, μ x T) ≤ 1)
    {n : ℕ}
    (L : (Fin n → ZMod p) ≃ₗ[ZMod p]
      ((Fin i → ZMod p) × (Fin j → ZMod p) × ((b : Fin (s - 2)) → Fin (d b) → ZMod p))) :
    let V := Fin n → ZMod p
    let f := fun v : V => ∑ T : Fin j → Fin k → ZMod p, (μ (L v).1 T : ℂ) * ZMod.stdAddChar
      (∑ a, (∑ b, T a b * Ψ (L v).2.2 b) * (L v).2.1 a)
    let D := fun h : Fin (s + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
    ((((p : ℂ) ^ n) ^ (s + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (s + 1) → V, D h x).re ≤
      (gammaEnergy μ) ^ κ := by
  classical
  intro V f D
  let X := Fin i → ZMod p
  let Y := Fin j → ZMod p
  let Z := (b : Fin (s - 2)) → Fin (d b) → ZMod p
  let M := Fin j → Fin k → ZMod p
  letI : Fintype X := inferInstanceAs (Fintype (Fin i → ZMod p))
  letI : Fintype Y := inferInstanceAs (Fintype (Fin j → ZMod p))
  letI : Fintype Z := inferInstanceAs (Fintype ((b : Fin (s - 2)) → Fin (d b) → ZMod p))
  letI : Fintype M := inferInstanceAs (Fintype (Fin j → Fin k → ZMod p))
  let fProd : X × (Y × Z) → ℂ := fun p =>
    ∑ T : M, (μ p.1 T : ℂ) * ZMod.stdAddChar (∑ a, (∑ b, T a b * Ψ p.2.2 b) * p.2.1 a)
  have hf_eq : f = fProd ∘ L.toAddEquiv := by
    ext v; rfl
  -- Step A: Express the Gowers sum as `boxSum` on `X × (Y × Z)`
  have hcardV : (Fintype.card V : ℂ) = (p : ℂ) ^ n := by
    simp [V, ZMod.card]
  have hgowers_eq : ((((p : ℂ) ^ n) ^ (s + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (s + 1) → V, D h x) =
      boxSum (List.replicate (s + 1) (⊤ : AddSubgroup (X × (Y × Z)))) fProd := by
    have h1 := boxSum_replicate_top (s + 1) f
    rw [hcardV] at h1
    have hD_eq : ∀ x h, diffList (List.ofFn h) f x = D h x := fun _ _ => rfl
    simp_rw [hD_eq] at h1
    rw [show s + 1 + 1 = s + 2 by omega] at h1
    rw [← h1, hf_eq, boxSum_map_equiv L.toAddEquiv]
    congr 1
    rw [List.map_replicate]
    congr 1
    exact AddSubgroup.map_top_of_surjective _ L.toAddEquiv.surjective
  rw [hgowers_eq]
  -- Step B: Shrink the `s + 1` subgroup directions to `[subX, subX, liftYZ subY, liftYZ (subU 0), ...]`
  let Hs_YZ : List (AddSubgroup (Y × Z)) :=
    subY Y Z :: (List.finRange (s - 2)).map (subU Y (fun b => Fin (d b) → ZMod p))
  let Hs_full : List (AddSubgroup (X × (Y × Z))) :=
    subX X (Y × Z) :: subX X (Y × Z) :: Hs_YZ.map (liftYZ (X := X))
  have hlen : Hs_full.length = (List.replicate (s + 1) (⊤ : AddSubgroup (X × (Y × Z)))).length := by
    simp [Hs_full, Hs_YZ]; omega
  have hmono : (boxSum (List.replicate (s + 1) (⊤ : AddSubgroup (X × (Y × Z)))) fProd).re ≤
      (boxSum Hs_full fProd).re :=
    boxSum_mono_list Hs_full _ hlen (fun _ _ _ => by simp [List.getElem_replicate]) fProd
  refine hmono.trans ?_
  -- Step C: Peel off the two `subX` directions and split out the `X`-average
  let eX : X ≃ subX X (Y × Z) :=
    { toFun := fun x => ⟨(x, 0), ⟨x, trivial, rfl⟩⟩
      invFun := fun h => h.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨x, yz⟩, ⟨x', _, hx'⟩⟩ =>
        Subtype.ext (Prod.ext rfl (by simpa using congrArg Prod.snd hx')) }
  have hcardX : (Nat.card (subX X (Y × Z)) : ℂ) = (Fintype.card X : ℂ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast (Fintype.card_congr eX.symm)
  have hpeel : (boxSum Hs_full fProd).re =
      ((Fintype.card X : ℝ) ^ 3)⁻¹ *
        ∑ x : X, ∑ a₀ : X, ∑ a₁ : X,
          boxPow Hs_YZ (fun yz =>
            fProd (x, yz) * star (fProd (x + a₀, yz)) *
            star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) := by
    simp only [Hs_full, boxSum_cons, hcardX]
    rw [← Equiv.sum_comp eX]
    simp_rw [← Equiv.sum_comp eX, boxSum_liftYZ]
    have hinv3 : (Fintype.card X : ℂ)⁻¹ *
        ∑ a₀ : X, (Fintype.card X : ℂ)⁻¹ *
          ∑ a₁ : X, (Fintype.card X : ℂ)⁻¹ *
            ∑ x : X, boxSum Hs_YZ (fun yz =>
              (fProd (x, yz) * star (fProd ((x, yz) + (eX a₀ : X × (Y × Z))))) *
              star (fProd ((x, yz) + (eX a₁ : X × (Y × Z))) *
                star (fProd ((x, yz) + (eX a₁ : X × (Y × Z)) + (eX a₀ : X × (Y × Z)))))) =
        (((Fintype.card X : ℝ) ^ 3)⁻¹ : ℝ) *
          ∑ x : X, ∑ a₀ : X, ∑ a₁ : X,
            boxSum Hs_YZ (fun yz =>
              fProd (x, yz) * star (fProd (x + a₀, yz)) *
              star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) := by
      simp_rw [← Finset.mul_sum]
      have hreorder : ∀ F : X → X → X → ℂ,
          ∑ a₀ : X, ∑ a₁ : X, ∑ x : X, F x a₀ a₁ = ∑ x : X, ∑ a₀ : X, ∑ a₁ : X, F x a₀ a₁ := by
        intro F
        calc ∑ a₀, ∑ a₁, ∑ x, F x a₀ a₁
            = ∑ a₀, ∑ x, ∑ a₁, F x a₀ a₁ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x, ∑ a₀, ∑ a₁, F x a₀ a₁ := Finset.sum_comm
      have harg : ∀ x a₀ a₁ : X,
          (fun yz : Y × Z =>
            (fProd (x, yz) * star (fProd ((x, yz) + (eX a₀ : X × (Y × Z))))) *
            star (fProd ((x, yz) + (eX a₁ : X × (Y × Z))) *
              star (fProd ((x, yz) + (eX a₁ : X × (Y × Z)) + (eX a₀ : X × (Y × Z)))))) =
          (fun yz : Y × Z =>
            fProd (x, yz) * star (fProd (x + a₀, yz)) *
            star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) := by
        intro x a₀ a₁; ext yz
        simp only [eX, Equiv.coe_fn_mk, Prod.mk_add_mk, add_zero, star_mul', star_star]
        rw [show x + a₁ + a₀ = x + a₀ + a₁ by abel]
        ring
      simp_rw [harg]
      rw [hreorder]
      push_cast; ring
    rw [hinv3, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, boxPow]
  rw [hpeel]
  -- Step D: For each `(x, a₀, a₁)`, expand the 4-fold product as a subprobability combination of phases
  let Q := (Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p) ×
    (Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p)
  letI : Fintype Q := inferInstanceAs (Fintype ((Fin j → Fin k → ZMod p) ×
    (Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p) × (Fin j → Fin k → ZMod p)))
  let wQ : X → X → X → Q → ℝ := fun x a₀ a₁ q =>
    μ x q.1 * μ (x + a₀) q.2.1 * μ (x + a₁) q.2.2.1 * μ (x + a₀ + a₁) q.2.2.2
  let altQ : Q → M := fun q => q.1 - q.2.1 - q.2.2.1 + q.2.2.2
  have hwQ_nn : ∀ x a₀ a₁ q, 0 ≤ wQ x a₀ a₁ q := fun x a₀ a₁ q =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ_nn _ _) (hμ_nn _ _)) (hμ_nn _ _)) (hμ_nn _ _)
  have hwQ_sum : ∀ x a₀ a₁, ∑ q : Q, wQ x a₀ a₁ q ≤ 1 := by
    intro x a₀ a₁
    have hsum4 : ∀ (f₁ f₂ f₃ f₄ : M → ℝ),
        (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d) =
          ∑ a, ∑ b, ∑ c, ∑ d, f₁ a * f₂ b * f₃ c * f₄ d := by
      intro f₁ f₂ f₃ f₄
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum (s := Finset.univ) (f := f₂), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum (s := Finset.univ) (f := f₃), Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.mul_sum _ _ _
    have hfac : ∑ q : Q, wQ x a₀ a₁ q =
        (∑ T, μ x T) * (∑ T, μ (x + a₀) T) * (∑ T, μ (x + a₁) T) * (∑ T, μ (x + a₀ + a₁) T) := by
      simp only [wQ, Q, Fintype.sum_prod_type]
      exact (hsum4 (μ x) (μ (x + a₀)) (μ (x + a₁)) (μ (x + a₀ + a₁))).symm
    rw [hfac]
    have h0 := hμ_sum x; have h1 := hμ_sum (x + a₀); have h2 := hμ_sum (x + a₁); have h3 := hμ_sum (x + a₀ + a₁)
    have hn0 : 0 ≤ ∑ T, μ x T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
    have hn1 : 0 ≤ ∑ T, μ (x + a₀) T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
    have hn2 : 0 ≤ ∑ T, μ (x + a₁) T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
    have hn3 : 0 ≤ ∑ T, μ (x + a₀ + a₁) T := Finset.sum_nonneg fun _ _ => hμ_nn _ _
    nlinarith [mul_le_mul h0 h1 hn1 (by linarith), mul_le_mul h2 h3 hn3 (by linarith),
      mul_nonneg hn0 hn1, mul_nonneg hn2 hn3]
  have hphase_bound : ∀ A : M,
      boxPow Hs_YZ (fun yz : Y × Z =>
        (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, A a b * Ψ yz.2 b) * yz.1 a) : ℂ)) ≤
      ((p : ℝ) ^ (-((matRank A : ℕ) : ℝ))) ^ κ := by
    intro A
    rw [multilinear_phase_boxPow d Ψ A]
    have hcardZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hnc := hΨ (LinearMap.ker (Matrix.toLin' A))
    have hrk : k - Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' A)) = matRank A := by
      have htot := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
      rw [Module.finrank_fin_fun] at htot
      unfold matRank; omega
    rw [hrk] at hnc
    have hdiv : ((Finset.univ.filter (fun z : Z => Ψ z ∈ LinearMap.ker (Matrix.toLin' A))).card : ℝ) /
        (Fintype.card Z : ℝ) ≤ (p : ℝ) ^ (-(κ * ((matRank A : ℕ) : ℝ))) :=
      (div_le_iff₀ hcardZ_pos).mpr (by rw [mul_comm]; exact hnc)
    refine hdiv.trans_eq ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have htriple_bound : ∀ x a₀ a₁ : X,
      boxPow Hs_YZ (fun yz =>
        fProd (x, yz) * star (fProd (x + a₀, yz)) *
        star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) ≤
      ∑ q : Q, wQ x a₀ a₁ q * ((p : ℝ) ^ (-((matRank (altQ q) : ℕ) : ℝ))) ^ κ := by
    intro x a₀ a₁
    have hF_eq : (fun yz : Y × Z =>
        fProd (x, yz) * star (fProd (x + a₀, yz)) *
        star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) =
      (fun yz : Y × Z => ∑ q : Q, (wQ x a₀ a₁ q : ℂ) *
        (ZMod.stdAddChar (∑ a : Fin j, (∑ b : Fin k, altQ q a b * Ψ yz.2 b) * yz.1 a) : ℂ)) := by
      ext ⟨y, z⟩
      have hst : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
      simp only [fProd, star_sum, star_mul', hst, star_stdAddChar, Q, wQ, altQ, Fintype.sum_prod_type]
      have hsum4 : ∀ (f₁ f₂ f₃ f₄ : M → ℂ),
          (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d) =
            ∑ a, ∑ b, ∑ c, ∑ d, f₁ a * f₂ b * f₃ c * f₄ d := by
        intro f₁ f₂ f₃ f₄
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := f₂), Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := f₃), Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        exact Finset.mul_sum _ _ _
      rw [hsum4]
      refine Finset.sum_congr rfl fun T₀₀ _ => Finset.sum_congr rfl fun T₁₀ _ =>
        Finset.sum_congr rfl fun T₀₁ _ => Finset.sum_congr rfl fun T₁₁ _ => ?_
      have hphase : (ZMod.stdAddChar (∑ a, (∑ b, T₀₀ a b * Ψ z b) * y a) : ℂ) *
            (ZMod.stdAddChar (-(∑ a, (∑ b, T₁₀ a b * Ψ z b) * y a)) : ℂ) *
            (ZMod.stdAddChar (-(∑ a, (∑ b, T₀₁ a b * Ψ z b) * y a)) : ℂ) *
            (ZMod.stdAddChar (∑ a, (∑ b, T₁₁ a b * Ψ z b) * y a) : ℂ) =
          (ZMod.stdAddChar (∑ a, (∑ b, (T₀₀ - T₁₀ - T₀₁ + T₁₁) a b * Ψ z b) * y a) : ℂ) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        have hmat : ∀ a b, (T₀₀ - T₁₀ - T₀₁ + T₁₁) a b = T₀₀ a b - T₁₀ a b - T₀₁ a b + T₁₁ a b :=
          fun _ _ => rfl
        simp only [hmat, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      push_cast
      rw [← hphase]; ring
    rw [hF_eq]
    have hconv := boxPow_convex_combo (subY Y Z)
      ((List.finRange (s - 2)).map (subU Y (fun b => Fin (d b) → ZMod p)))
      (wQ x a₀ a₁) (hwQ_nn x a₀ a₁) (hwQ_sum x a₀ a₁)
      (fun q yz => (ZMod.stdAddChar (∑ a, (∑ b, altQ q a b * Ψ yz.2 b) * yz.1 a) : ℂ))
    exact hconv.trans (Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left (hphase_bound (altQ q)) (hwQ_nn x a₀ a₁ q))
  -- Step E: Apply concavity of `t ↦ t ^ κ` on the grand average over `X × X × X × Q`
  have hinv_nn : (0 : ℝ) ≤ ((Fintype.card X : ℝ) ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3)
  have hgrand_le : ((Fintype.card X : ℝ) ^ 3)⁻¹ *
      ∑ x : X, ∑ a₀ : X, ∑ a₁ : X,
        boxPow Hs_YZ (fun yz =>
          fProd (x, yz) * star (fProd (x + a₀, yz)) *
          star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz)) ≤
      ∑ u : X × X × X × Q,
        (((Fintype.card X : ℝ) ^ 3)⁻¹ * wQ u.1 u.2.1 u.2.2.1 u.2.2.2) *
          ((p : ℝ) ^ (-((matRank (altQ u.2.2.2) : ℕ) : ℝ))) ^ κ := by
    calc ((Fintype.card X : ℝ) ^ 3)⁻¹ *
          ∑ x : X, ∑ a₀ : X, ∑ a₁ : X,
            boxPow Hs_YZ (fun yz =>
              fProd (x, yz) * star (fProd (x + a₀, yz)) *
              star (fProd (x + a₁, yz)) * fProd (x + a₀ + a₁, yz))
        ≤ ((Fintype.card X : ℝ) ^ 3)⁻¹ *
          ∑ x : X, ∑ a₀ : X, ∑ a₁ : X,
            ∑ q : Q, wQ x a₀ a₁ q * ((p : ℝ) ^ (-((matRank (altQ q) : ℕ) : ℝ))) ^ κ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a₀ _ => Finset.sum_le_sum fun a₁ _ =>
              htriple_bound x a₀ a₁) hinv_nn
      _ = ∑ u : X × X × X × Q,
            (((Fintype.card X : ℝ) ^ 3)⁻¹ * wQ u.1 u.2.1 u.2.2.1 u.2.2.2) *
              ((p : ℝ) ^ (-((matRank (altQ u.2.2.2) : ℕ) : ℝ))) ^ κ := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a₀ _ =>
            Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun q _ => by ring
  refine hgrand_le.trans ?_
  have hW_sum : ∑ u : X × X × X × Q,
      ((Fintype.card X : ℝ) ^ 3)⁻¹ * wQ u.1 u.2.1 u.2.2.1 u.2.2.2 ≤ 1 := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    have hle : ∑ x : X, ∑ a₀ : X, ∑ a₁ : X, ∑ q : Q, wQ x a₀ a₁ q ≤ (Fintype.card X : ℝ) ^ 3 := by
      calc ∑ x : X, ∑ a₀ : X, ∑ a₁ : X, ∑ q : Q, wQ x a₀ a₁ q
          ≤ ∑ _x : X, ∑ _a₀ : X, ∑ _a₁ : X, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a₀ _ =>
              Finset.sum_le_sum fun a₁ _ => hwQ_sum x a₀ a₁
        _ = (Fintype.card X : ℝ) ^ 3 := by simp [pow_three]
    have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3
    calc ((Fintype.card X : ℝ) ^ 3)⁻¹ * ∑ x : X, ∑ a₀ : X, ∑ a₁ : X, ∑ q : Q, wQ x a₀ a₁ q
        ≤ ((Fintype.card X : ℝ) ^ 3)⁻¹ * (Fintype.card X : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hle hinv_nn
      _ = 1 := inv_mul_cancel₀ hcardX_pos.ne'
  have hconc := sum_mul_rpow_le_rpow_sum hκ_pos hκ_le
    (fun u : X × X × X × Q => ((Fintype.card X : ℝ) ^ 3)⁻¹ * wQ u.1 u.2.1 u.2.2.1 u.2.2.2)
    (fun u : X × X × X × Q => (p : ℝ) ^ (-((matRank (altQ u.2.2.2) : ℕ) : ℝ)))
    (fun u => mul_nonneg hinv_nn (hwQ_nn _ _ _ _))
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hW_sum
  refine hconc.trans_eq ?_
  congr 1
  unfold gammaEnergy
  simp only [Fintype.sum_prod_type, Q, wQ, altQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a₀ _ =>
    Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun T₀₀ _ =>
    Finset.sum_congr rfl fun T₁₀ _ => Finset.sum_congr rfl fun T₀₁ _ =>
    Finset.sum_congr rfl fun T₁₁ _ => by ring

end

end Conjectures.BenGreen.U4Mixture.BoxNorm
