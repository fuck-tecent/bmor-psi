import Mathlib.RingTheory.Localization.FractionRing
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior008
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior004
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Witt.WeightsCoeffL
section
section
noncomputable section

variable {σ τ υ R S : Type*}

namespace OAI.NumberTheory.ABC.Witt

open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl

open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)

theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl

theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]

@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f

theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f

theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]

@[simp] theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]

theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map_apply]

theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C_apply]
  simp only [@eq_comm _ 0 m]

theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul_apply]
  rfl

theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _

variable {m n f g}

theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)

variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}

theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n

theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n

theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n

theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)

theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n

theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map_apply]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl

theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]

variable [Algebra R S]

theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, MvPolynomial.algebraMap_apply, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl

theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]

theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Extract
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)

def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)

lemma waeval_extract (x : ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u * W.map C (x i) + δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i : ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL_coeff, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]

lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]

lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]

variable (p)

def affine : WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (), 1]

def slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f

lemma pull_slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R)
    (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f

private abbrev Split (s : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R

lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f : WP (Fin 2) s R} (hf : f ≠ 0) :
    ∃ n, affine p (slice p n f) ≠ 0 := by
  let U : W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T : W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U * T, U] f
  have hP : P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj : Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy : IsUnit y := by
      rw [W.isUnit_iff, W.base_map, base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t, ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ : Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu : W.map φ U = y := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have ht' : W.map φ T = t := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have he : φ P = g f := by
      unfold P
      rw [algHom_waeval, algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_, hu⟩) f
      rw [Matrix.cons_val_zero, map_mul, hu, ht', ht]
    intro h
    apply inj.ne hf
    rw [← he, h, map_zero, map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n, affine, slice, waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U, T]
  · simp [U]

variable {p}

def scaledDiff (v : W p s R) (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (), 0] n f

lemma waeval_scaledDiff (v x y : W p s R) (hy : v * y = 1)
    (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    waeval ![x, y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff, waeval_extract, affine, algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul, hy]

end OAI.NumberTheory.ABC.Vanishing
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Ops
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

section
open AddMonoidAlgebra

private theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero

private def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) :=
  { add_mem' hx hy a := (hx a).add (hy a)
    carrier := {F | ∀ a, Deg w a (F.coeff a)}
    zero_mem' := fun _ => Deg.zero
    one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
    neg_mem' hx a := (hx a).neg
    mul_mem' hx hy a := by
      rw [coeff_mul_apply_left]
      unfold Finsupp.sum
      refine Deg.sum fun b _ => ?_
      simpa using (hx b).mul (hy (-b+a)) }

variable [Fact p.Prime]

private theorem mem_witt_subring {A : Type*} [CommRing A] (S : Subring A) (z : W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩

private theorem wdeg_iff_rees : WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm

theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    WDeg w d (x + y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy

theorem WDeg.neg (hx : WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg, mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx

theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    WDeg w (d+e) (x * y) := by
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy

end

theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]

theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg

theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low

theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)

theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))

theorem WLow.mono (hx : WLow w d x) (h : e ≤ d) : WLow w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))

theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw

variable [Fact p.Prime]

theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x + y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy

theorem WLow.neg (hx : WLow w d x) : WLow w d (-x) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.neg

theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) : WLow w (d+e) (x * y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy

theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x + y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)

theorem WHomog.neg (hx : WHomog w d x) : WHomog w d (-x) :=
  .of hx.deg.neg hx.low.neg

theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[simp] theorem WDeg.zero : WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero

theorem WDeg.sub (hx : WDeg w d x) (hy : WDeg w d y) : WDeg w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem WDeg.sum (h : ∀ i ∈ t, WDeg w d (z i)) : WDeg w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h

theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl

theorem WDeg.one : WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C

theorem WDeg.prod {c : ι → ℝ} (h : ∀ i ∈ t, WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WDeg.mul WDeg.one h

theorem WDeg.pow (hx : WDeg w d x) (n : ℕ) : WDeg w (n * d) (x ^ n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

@[simp] theorem WLow.zero : WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero

theorem WLow.sub (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) : WLow w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h

theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl

theorem WLow.one : WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C

theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WLow.mul WLow.one h

theorem WLow.pow (hx : WLow w d x) (n : ℕ) : WLow w (n * d) (x ^ n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

@[simp] theorem WHomog.zero : WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero

theorem WHomog.sub (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h

theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl

theorem WHomog.one : WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C

theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WHomog.mul WHomog.one h

theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) : WHomog w (n * d) (x ^ n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)

theorem WDeg.teich {f : MvPolynomial τ R} (hf : Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero

omit [Fact p.Prime] in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0

omit [Fact p.Prime] in
theorem WDeg.add_weight {w' : τ → ℝ} (hx : WDeg w d x) (hx' : WDeg w' e x) :
    WDeg (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)

omit [Fact p.Prime] in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc

theorem WLow.teich {f : MvPolynomial τ R} (hf : Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero

omit [Fact p.Prime] in
theorem WLow.slot_zero [NeZero s] (hx : WLow w d x) :
    Low w d (x.slot 0) := by simpa using hx 0

omit [Fact p.Prime] in
theorem WLow.add_weight {w' : τ → ℝ} (hx : WLow w d x) (hx' : WLow w' e x) :
    WLow (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)

omit [Fact p.Prime] in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc

theorem WHomog.teich {f : MvPolynomial τ R} (hf : Homog w d f) :
    WHomog w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Homog.zero

omit [Fact p.Prime] in
theorem WHomog.slot_zero [NeZero s] (hx : WHomog w d x) :
    Homog w d (x.slot 0) := by simpa using hx 0

omit [Fact p.Prime] in
theorem WHomog.add_weight {w' : τ → ℝ} (hx : WHomog w d x) (hx' : WHomog w' e x) :
    WHomog (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)

omit [Fact p.Prime] in
theorem WHomog.scaled (hx : WHomog w d x) (c : ℝ) :
    WHomog (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled c

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Energy
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}

namespace WEnergy
variable [Fact p.Prime]

theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)

theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)

theorem neg (hx : WEnergy w x) : WEnergy w (-x) := by
  refine of_trunc fun j => ?_
  rw [map_neg]; exact (hx.trunc j).neg

theorem sub (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j

@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero

theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C

theorem one : WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one

variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}

theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero

variable [CharP R p]

theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring

theorem prod (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∏ i ∈ t, z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem pow (hx : WEnergy w x) (n : ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

end WEnergy
end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Witt.Bounds
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial

variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}

theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _

theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _

theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)

theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)

theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)

section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}

theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl

protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

theorem WLow.wx_scaled :
    WLow (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Low.X le_rfl

protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl

protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx

theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

theorem WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl

protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl

protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2

theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx

theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j

protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl

theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx

end

variable [Fact p.Prime] {f : WP σ s R}

protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx

theorem Deg.shift_scaled (hf : Deg (scaledWt p v) d f)
    (hv : ∀ i, 0 ≤ v i) (z : σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled

theorem Deg.shift_energy (hf : Deg (energy p) d f) (z : σ → W p s R) :
    Deg (energy p) d (Witt.shift z f) :=
  hf.waeval_energy fun _ => WEnergy.map_C.add WEnergy.wx

end OAI.NumberTheory.ABC.Witt
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Bounds
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}

private lemma degree_left {τ : Type} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl

lemma deg_extract {ι : Type} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl

lemma deg_affine (hf : Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx, WDeg.one.mono zero_le_one⟩)

variable {w : σ → ℝ}

omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, ite_eq_right h]
    exact Low.any hw

private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl

section

variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}

lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])

variable [NeZero s] [CharP R p]

private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ

lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)

end

variable [NeZero s] {ε D L : ℝ}

variable (p) in

def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)

lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩

lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]

variable [CharP R p]

lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ

lemma loss_slice (hf : WithLoss p ε D L f) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n

lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)

lemma loss_pull_scaledDiff {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D 0 (pull c f))
    (v : W p s R) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx, WLow.zero⟩

end OAI.NumberTheory.ABC.Vanishing
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Target
section
section
namespace OAI.NumberTheory.ABC.Vanishing

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

section Powers

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R ι : Type*} [CommRing R]
variable {ε D : ℝ} {f : WP (Fin 2) s R}

lemma DirGood.pow (hf : DirGood p ε D f) (n : ℕ) : DirGood p ε (n*D) (f ^ n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm, map_pow]
  exact (hf.2 e he hep).pow n

lemma TargetGood.pow {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf : TargetGood ε D c f) (n : ℕ) :
    TargetGood ε (n*D) c (f ^ n) :=
  ⟨hf.1.pow n, fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩

end Powers

theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D : ℝ := T₀ * P
  obtain ⟨f₀, hne, hd, hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c

  obtain ⟨n, hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd' : Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i : WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S, hcard, hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S, hcard, ?_⟩

  intro x y hy hxy
  obtain ⟨v, hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z : Unit → W p s K := fun _ => v*x
  have hr : x.slot 0 / y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm, hv, one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low, OnSupp, mem_support_iff, not_forall, not_le] at hnot
  obtain ⟨m, hm, hw⟩ := hnot

  let f₁ := scaledDiff v m f
  have htarget : waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood : TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _, fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)

  rintro T ⟨k, rfl⟩
  refine ⟨f₁ ^ k, ?_, ?_⟩
  · rw [mul_comm T₀, Nat.cast_mul, mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget

end OAI.NumberTheory.ABC.Vanishing
end
end
