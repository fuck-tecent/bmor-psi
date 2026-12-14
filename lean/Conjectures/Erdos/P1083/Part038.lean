import Mathlib
import Conjectures.Erdos.P1083.Part033

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.Directional
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
variable {d : ℕ}
def DirMem (Y : ProjectiveVariety d) (p q : RPoint d) : Prop :=
  ∃ h : cplx q ≠ cplx p, radialProjection (cplx p) (cplx q) h ∈ Y.points
def SpansAtMostPlane (γ : ProjectiveVariety d) : Prop :=
  ∃ W : Submodule ℂ (Point d), Module.finrank ℂ W ≤ 3 ∧ ∀ z ∈ γ.points, z.submodule ≤ W
def IsDirectionalFamily (C : ProjectiveFamily.Family d) : Prop :=
  ∀ γ ∈ C, γ.IsIrreducible ∧ γ.dimension = 1 ∧ SpansAtMostPlane γ
def DirCovered (C : RPoint d → ProjectiveFamily.Family d) (p q : RPoint d) : Prop :=
  ∃ γ ∈ C p, DirMem γ p q
open Classical in
def uncoveredPairs (P : Finset (RPoint d)) (C : RPoint d → ProjectiveFamily.Family d) :
    Finset (RPoint d × RPoint d) :=
  P.offDiag.filter fun e => ¬ DirCovered C e.1 e.2 ∧ ¬ DirCovered C e.2 e.1
end
end DistinctDistances
end

-- DistinctDistances.TrackD.Basic
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def toC (x : Pt d) : Point d := fun i => ((x i : ℝ) : ℂ)
def cfgN (P : Finset (Pt d)) : ℝ := (P.card : ℝ)
def cfgM (P : Finset (Pt d)) : ℝ := (distinctDistances P : ℝ) + 1
def cfgB (P : Finset (Pt d)) : ℝ := (P.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))
def cfgA (P : Finset (Pt d)) : ℝ := (P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ))
def RealFlatCap (P : Finset (Pt d)) (c₀ : ℝ) : Prop :=
  ∀ F : AffineSubspace ℝ (Pt d), F ≠ ⊤ →
    ((P.filter (· ∈ F)).card : ℝ) ≤ cfgN P * cfgB P ^ (-c₀)
def massOn (P : Finset (Pt d)) (T : Set (Point d)) : ℕ := (P.filter (fun x => toC x ∈ T)).card
theorem complexFlatCap_of_real (P : Finset (Pt d)) (c₀ : ℝ) (h : RealFlatCap P c₀)
    (F : AffineSubspace ℂ (Point d)) (hF : F ≠ ⊤) :
    (massOn P (F : Set (Point d)) : ℝ) ≤ cfgN P * cfgB P ^ (-c₀) := by
  let toCfun : Pt d → Point d := toC
  let G : AffineSubspace ℝ (Pt d) :=
    { carrier := {x | toCfun x ∈ F}
      smul_vsub_vadd_mem' := by
        rintro t p₁ p₂ p₃ hp₁ hp₂ hp₃
        change toCfun p₁ ∈ F at hp₁
        change toCfun p₂ ∈ F at hp₂
        change toCfun p₃ ∈ F at hp₃
        have ht := F.smul_vsub_vadd_mem' (t : ℂ) hp₁ hp₂ hp₃
        change toCfun (t • (p₁ -ᵥ p₂) +ᵥ p₃) ∈ F
        have hmap : toCfun (t • (p₁ -ᵥ p₂) +ᵥ p₃) =
            (t : ℂ) • (toCfun p₁ -ᵥ toCfun p₂) +ᵥ toCfun p₃ := by
          ext i
          simp [toCfun, toC, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
        rw [hmap]
        exact ht
      }
  have hspan : vectorSpan ℂ (Set.range toCfun) = ⊤ := by
    apply top_unique
    intro z hz
    have hsingle : ∀ i : Fin d,
        (Pi.single i (1 : ℂ) : Point d) ∈ vectorSpan ℂ (Set.range toCfun) := by
      intro i
      have hp₁ : toCfun (EuclideanSpace.single i (1 : ℝ)) ∈ Set.range toCfun :=
        Set.mem_range_self _
      have hp₂ : toCfun (0 : Pt d) ∈ Set.range toCfun := Set.mem_range_self _
      have hi := vsub_mem_vectorSpan ℂ hp₁ hp₂
      have hdiff : toCfun (EuclideanSpace.single i (1 : ℝ)) -
          toCfun (0 : Pt d) = (Pi.single i (1 : ℂ) : Point d) := by
        ext j
        by_cases hji : j = i <;> simp [toCfun, toC, hji]
      simpa [vsub_eq_sub, hdiff] using hi
    have hzsum : z = ∑ i : Fin d, z i • (Pi.single i (1 : ℂ) : Point d) := by
      ext j
      simp [Pi.single_apply]
    rw [hzsum]
    exact Submodule.sum_mem _ fun i hi => (vectorSpan ℂ (Set.range toCfun)).smul_mem _ (hsingle i)
  have hspanAff : affineSpan ℂ (Set.range toCfun) = ⊤ := by
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      (k := ℂ) (V := Point d) (P := Point d) (s := Set.range toCfun)
      (show (Set.range toCfun).Nonempty from ⟨toCfun 0, Set.mem_range_self 0⟩)).2 hspan
  have hG : G ≠ ⊤ := by
    intro htop
    have hall : ∀ x : Pt d, toCfun x ∈ F := by
      intro x
      have hx : x ∈ G := by rw [htop]; simp
      exact hx
    have hle : affineSpan ℂ (Set.range toCfun) ≤ F :=
      (affineSpan_le).2 fun z hz => by rcases hz with ⟨x, rfl⟩; exact hall x
    have htopF : (⊤ : AffineSubspace ℂ (Point d)) ≤ F := by
      rw [hspanAff] at hle
      exact hle
    exact hF (le_antisymm le_top htopF)
  have hGmem (x : Pt d) : x ∈ G ↔ toCfun x ∈ F := Iff.rfl
  have hmass : massOn P (F : Set (Point d)) = (P.filter (· ∈ G)).card := by
    apply congrArg Finset.card
    ext x
    simp [Finset.mem_filter, hGmem, toCfun]
  rw [hmass]
  exact h G hG
def ForGeneralPoint (X : AffineVariety d) (Q : Point d → Prop) : Prop :=
  ∃ g : Poly d, (∃ x ∈ X, MvPolynomial.eval x g ≠ 0) ∧
    ∀ x ∈ X, MvPolynomial.eval x g ≠ 0 → Q x
def pairPt (x y : Point d) : Fin d ⊕ Fin d → ℂ := Sum.elim x y
abbrev PairPoly (d : ℕ) := MvPolynomial (Fin d ⊕ Fin d) ℂ
def ForGeneralPair (X Y : AffineVariety d) (Q : Point d → Point d → Prop) : Prop :=
  ∃ g : PairPoly d, (∃ x ∈ X, ∃ y ∈ Y, MvPolynomial.eval (pairPt x y) g ≠ 0) ∧
    ∀ x ∈ X, ∀ y ∈ Y, MvPolynomial.eval (pairPt x y) g ≠ 0 → Q x y
def VanishesOnProduct (F : PairPoly d) (X Y : AffineVariety d) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, MvPolynomial.eval (pairPt x y) F = 0
def IsFlat (Z : AffineVariety d) : Prop :=
  ∃ F : AffineSubspace ℂ (Point d), Z.points = (F : Set (Point d))
def IsLine (Z : AffineVariety d) : Prop :=
  ∃ a v : Point d, v ≠ 0 ∧ Z.points = {z | ∃ t : ℂ, z = a + t • v}
def IsRealFlat (Z : AffineVariety d) : Prop :=
  ∃ F : AffineSubspace ℝ (Pt d), (F : Set (Pt d)).Nonempty ∧
    Z.points = (AffineVariety.closure (toC '' (F : Set (Pt d)))).points
def complexSpan (Z : AffineVariety d) : AffineSubspace ℂ (Point d) := affineSpan ℂ Z.points
def SpansAtMostPlane (γ : ProjectiveVariety d) : Prop :=
  ∃ W : Submodule ℂ (Point d), Module.finrank ℂ W ≤ 3 ∧ ∀ z ∈ γ.points, z.submodule ≤ W
def IsDirectionalFamily (C : ProjectiveFamily.Family d) : Prop :=
  ∀ γ ∈ C, γ.IsIrreducible ∧ γ.dimension = 1 ∧ SpansAtMostPlane γ
def familyPoints (C : ProjectiveFamily.Family d) : Set (ProjectivePoint d) :=
  ⋃ γ ∈ C, γ.points
def DirIn (C : ProjectiveFamily.Family d) (p q : Pt d) : Prop :=
  ∃ h : toC q ≠ toC p, radialProjection (toC p) (toC q) h ∈ familyPoints C
def ProjectsInto (C : ProjectiveFamily.Family d) (p : Pt d) (Y : AffineVariety d) : Prop :=
  (radialImage (toC p) Y).points ⊆ familyPoints C
structure Assignment (P : Finset (Pt d)) (𝒴 : Finset (AffineVariety d))
    (S : AffineVariety d → Finset (Pt d)) : Prop where
  subset : ∀ Y ∈ 𝒴, S Y ⊆ P
  mem : ∀ Y ∈ 𝒴, ∀ q ∈ S Y, toC q ∈ Y
  disjoint : (𝒴 : Set (AffineVariety d)).PairwiseDisjoint S
def IsCurve (Y : AffineVariety d) : Prop := Y.IsIrreducible ∧ Y.dimension = 1
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Genericity
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem mem_ideal_iff_eval_zero (X : AffineVariety d) (f : Poly d) :
    f ∈ X.ideal ↔ ∀ x ∈ X, MvPolynomial.eval x f = 0 := by
  rw [← X.vanishingIdeal_points]
  rfl
theorem exists_eval_mul_ne_zero (X : AffineVariety d) (hX : X.IsIrreducible)
    (f g : Poly d) (hf : ∃ x ∈ X, MvPolynomial.eval x f ≠ 0)
    (hg : ∃ x ∈ X, MvPolynomial.eval x g ≠ 0) :
    ∃ x ∈ X, MvPolynomial.eval x (f * g) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hfg := (mem_ideal_iff_eval_zero X (f * g)).mpr hn
  rcases hX.mem_or_mem hfg with hf' | hg'
  · obtain ⟨x, hx, hfx⟩ := hf
    exact hfx ((mem_ideal_iff_eval_zero X f).mp hf' x hx)
  · obtain ⟨x, hx, hgx⟩ := hg
    exact hgx ((mem_ideal_iff_eval_zero X g).mp hg' x hx)
theorem ForGeneralPoint.exists {X : AffineVariety d} {Q : Point d → Prop}
    (h : ForGeneralPoint X Q) : ∃ x ∈ X, Q x := by
  obtain ⟨g, ⟨x, hx, hg⟩, hQ⟩ := h
  exact ⟨x, hx, hQ x hx hg⟩
theorem ForGeneralPoint.mono {X : AffineVariety d} {Q R : Point d → Prop}
    (h : ForGeneralPoint X Q) (hQR : ∀ x ∈ X, Q x → R x) : ForGeneralPoint X R := by
  obtain ⟨g, hg, hQ⟩ := h
  exact ⟨g, hg, fun x hx hn => hQR x hx (hQ x hx hn)⟩
theorem ForGeneralPoint.and {X : AffineVariety d} (hX : X.IsIrreducible)
    {Q R : Point d → Prop} (hQ : ForGeneralPoint X Q) (hR : ForGeneralPoint X R) :
    ForGeneralPoint X (fun x => Q x ∧ R x) := by
  obtain ⟨f, hf, hQ⟩ := hQ
  obtain ⟨g, hg, hR⟩ := hR
  refine ⟨f * g, exists_eval_mul_ne_zero X hX f g hf hg, ?_⟩
  intro x hx hn
  rw [map_mul, mul_ne_zero_iff] at hn
  exact ⟨hQ x hx hn.1, hR x hx hn.2⟩
theorem ForGeneralPoint.eval_zero {X : AffineVariety d} (hX : X.IsIrreducible)
    (f : Poly d) (h : ForGeneralPoint X (fun x => MvPolynomial.eval x f = 0)) :
    ∀ x ∈ X, MvPolynomial.eval x f = 0 := by
  obtain ⟨g, hg, h⟩ := h
  have hgf : g * f ∈ X.ideal := (mem_ideal_iff_eval_zero X _).mpr (by
    intro x hx
    rw [map_mul]
    by_cases hn : MvPolynomial.eval x g = 0
    · rw [hn, zero_mul]
    · rw [h x hx hn, mul_zero])
  rcases hX.mem_or_mem hgf with hg' | hf
  · obtain ⟨x, hx, hn⟩ := hg
    exact False.elim (hn ((mem_ideal_iff_eval_zero X g).mp hg' x hx))
  · exact (mem_ideal_iff_eval_zero X f).mp hf
def pairFixRight (g : PairPoly d) (y : Point d) : Poly d :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (y i))) g
def pairFixLeft (g : PairPoly d) (x : Point d) : Poly d :=
  MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (x i)) MvPolynomial.X) g
@[simp] theorem eval_pairFixRight (g : PairPoly d) (x y : Point d) :
    MvPolynomial.eval x (pairFixRight g y) = MvPolynomial.eval (pairPt x y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [pairFixRight]
  | add f g hf hg => simp_all [pairFixRight]
  | mul_X f i hf => cases i <;> simp_all [pairFixRight, pairPt]
@[simp] theorem eval_pairFixLeft (g : PairPoly d) (x y : Point d) :
    MvPolynomial.eval y (pairFixLeft g x) = MvPolynomial.eval (pairPt x y) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [pairFixLeft]
  | add f g hf hg => simp_all [pairFixLeft]
  | mul_X f i hf => cases i <;> simp_all [pairFixLeft, pairPt]
theorem ForGeneralPair.fiber_right {X Y : AffineVariety d}
    {Q : Point d → Point d → Prop} (h : ForGeneralPair X Y Q) :
    ForGeneralPoint Y (fun y => ForGeneralPoint X (fun x => Q x y)) := by
  obtain ⟨g, ⟨x₀, hx₀, y₀, hy₀, hg₀⟩, hQ⟩ := h
  refine ⟨pairFixLeft g x₀, ⟨y₀, hy₀, by simpa using hg₀⟩, ?_⟩
  intro y hy hn
  refine ⟨pairFixRight g y, ⟨x₀, hx₀, ?_⟩, ?_⟩
  · simpa using hn
  · intro x hx hn'
    exact hQ x hx y hy (by simpa using hn')
theorem ForGeneralPair.swap {X Y : AffineVariety d}
    {Q : Point d → Point d → Prop} (h : ForGeneralPair X Y Q) :
    ForGeneralPair Y X (fun y x => Q x y) := by
  obtain ⟨g, ⟨x₀, hx₀, y₀, hy₀, hg₀⟩, hQ⟩ := h
  have heval : ∀ x y : Point d,
      MvPolynomial.eval (pairPt y x) (MvPolynomial.rename Sum.swap g) =
        MvPolynomial.eval (pairPt x y) g := by
    intro x y
    rw [MvPolynomial.eval_rename]
    have hp : pairPt y x ∘ Sum.swap = pairPt x y := by
      funext i
      cases i <;> rfl
    rw [hp]
  refine ⟨MvPolynomial.rename Sum.swap g, ⟨y₀, hy₀, x₀, hx₀, ?_⟩, ?_⟩
  · simpa only [heval] using hg₀
  · intro y hy x hx hn
    exact hQ x hx y hy (by simpa only [heval] using hn)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.PairGenericity
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
theorem ForGeneralPair.exists {X Y : AffineVariety d}
    {Q : Point d → Point d → Prop} (h : ForGeneralPair X Y Q) :
    ∃ x ∈ X, ∃ y ∈ Y, Q x y := by
  obtain ⟨g, ⟨x, hx, y, hy, hg⟩, hQ⟩ := h
  exact ⟨x, hx, y, hy, hQ x hx y hy hg⟩
theorem ForGeneralPair.mono {X Y : AffineVariety d}
    {Q R : Point d → Point d → Prop} (h : ForGeneralPair X Y Q)
    (hQR : ∀ x ∈ X, ∀ y ∈ Y, Q x y → R x y) : ForGeneralPair X Y R := by
  obtain ⟨g, hg, hQ⟩ := h
  exact ⟨g, hg, fun x hx y hy hn => hQR x hx y hy (hQ x hx y hy hn)⟩
theorem ForGeneralPair.and {X Y : AffineVariety d}
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    {Q R : Point d → Point d → Prop}
    (hQ : ForGeneralPair X Y Q) (hR : ForGeneralPair X Y R) :
    ForGeneralPair X Y (fun x y => Q x y ∧ R x y) := by
  obtain ⟨f, hf, hQ⟩ := hQ
  obtain ⟨g, hg, hR⟩ := hR
  have hfgen : ForGeneralPair X Y (fun x y => MvPolynomial.eval (pairPt x y) f ≠ 0) :=
    ⟨f, hf, fun _ _ _ _ hn => hn⟩
  have hggen : ForGeneralPair X Y (fun x y => MvPolynomial.eval (pairPt x y) g ≠ 0) :=
    ⟨g, hg, fun _ _ _ _ hn => hn⟩
  obtain ⟨y, hy, hfy, hgy⟩ :=
    (hfgen.fiber_right.and hY hggen.fiber_right).exists
  obtain ⟨x, hx, hfx, hgx⟩ := (hfy.and hX hgy).exists
  refine ⟨f * g, ⟨x, hx, y, hy, ?_⟩, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hfx hgx
  · intro x hx y hy hn
    rw [map_mul, mul_ne_zero_iff] at hn
    exact ⟨hQ x hx y hy hn.1, hR x hx y hy hn.2⟩
theorem ForGeneralPoint.on_left {X Y : AffineVariety d}
    {Q : Point d → Prop} (h : ForGeneralPoint X Q) (hY : Y.points.Nonempty) :
    ForGeneralPair X Y (fun x _ => Q x) := by
  obtain ⟨f, ⟨x, hx, hfx⟩, hQ⟩ := h
  obtain ⟨y, hy⟩ := hY
  refine ⟨MvPolynomial.rename Sum.inl f, ⟨x, hx, y, hy, ?_⟩, ?_⟩
  · simpa [MvPolynomial.eval_rename, pairPt, Function.comp_def] using hfx
  · intro x hx y hy hn
    apply hQ x hx
    simpa [MvPolynomial.eval_rename, pairPt, Function.comp_def] using hn
theorem ForGeneralPoint.on_right {X Y : AffineVariety d}
    {Q : Point d → Prop} (h : ForGeneralPoint Y Q) (hX : X.points.Nonempty) :
    ForGeneralPair X Y (fun _ y => Q y) := by
  exact (h.on_left hX).swap
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.ProductGeometry
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
def productPoint (x y : Point d) : Point (d + d) :=
  pairPt x y ∘ finSumFinEquiv.symm
def productLeft (p : Point (d + d)) : Point d := fun i => p (finSumFinEquiv (Sum.inl i))
def productRight (p : Point (d + d)) : Point d := fun i => p (finSumFinEquiv (Sum.inr i))
@[simp] theorem productPoint_left_right (p : Point (d + d)) :
    productPoint (productLeft p) (productRight p) = p := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp only [productPoint, productLeft, productRight,
    Function.comp_apply, Equiv.symm_apply_apply, pairPt, Sum.elim_inl, Sum.elim_inr]
@[simp] theorem eval_product_rename (f : Poly (d + d)) (x y : Point d) :
    MvPolynomial.eval (pairPt x y) (MvPolynomial.rename finSumFinEquiv.symm f) =
      MvPolynomial.eval (productPoint x y) f := by
  rw [MvPolynomial.eval_rename]
  rfl
@[simp] theorem eval_product_left_rename (f : Poly d) (x y : Point d) :
    MvPolynomial.eval (productPoint x y)
      (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inl i)) f) = MvPolynomial.eval x f := by
  rw [MvPolynomial.eval_rename]
  have heq : productPoint x y ∘ (fun i : Fin d => finSumFinEquiv (Sum.inl i)) = x := by
    funext i
    change pairPt x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = x i
    rw [Equiv.symm_apply_apply]
    rfl
  rw [heq]
@[simp] theorem eval_product_right_rename (f : Poly d) (x y : Point d) :
    MvPolynomial.eval (productPoint x y)
      (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inr i)) f) = MvPolynomial.eval y f := by
  rw [MvPolynomial.eval_rename]
  have heq : productPoint x y ∘ (fun i : Fin d => finSumFinEquiv (Sum.inr i)) = y := by
    funext i
    change pairPt x y (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = y i
    rw [Equiv.symm_apply_apply]
    rfl
  rw [heq]
def productVariety (X Y : AffineVariety d) : AffineVariety (d + d) :=
  AffineVariety.closure {p | ∃ x ∈ X, ∃ y ∈ Y, productPoint x y = p}
theorem irreducible_points_nonempty (X : AffineVariety d) (hX : X.IsIrreducible) :
    X.points.Nonempty := by
  by_contra h
  have he : X.points = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  have hI := X.vanishingIdeal_points
  rw [he, MvPolynomial.vanishingIdeal_empty] at hI
  exact hX.ne_top hI.symm
@[simp] theorem productVariety_points (X Y : AffineVariety d) :
    (productVariety X Y).points = {p | productLeft p ∈ X ∧ productRight p ∈ Y} := by
  ext p
  constructor
  · intro hp
    constructor
    · intro f hf
      let F : Poly (d + d) := MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inl i)) f
      have hF : F ∈ (productVariety X Y).ideal := by
        intro q hq
        obtain ⟨x, hx, y, hy, rfl⟩ := hq
        change MvPolynomial.eval (productPoint x y)
          (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inl i)) f) = 0
        rw [eval_product_left_rename]
        exact hx f hf
      have hh := hp F hF
      change MvPolynomial.eval p F = 0 at hh
      change MvPolynomial.eval (fun i => p (finSumFinEquiv (Sum.inl i))) f = 0
      simpa only [F, MvPolynomial.eval_rename, Function.comp_def] using hh
    · intro f hf
      let F : Poly (d + d) := MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inr i)) f
      have hF : F ∈ (productVariety X Y).ideal := by
        intro q hq
        obtain ⟨x, hx, y, hy, rfl⟩ := hq
        change MvPolynomial.eval (productPoint x y)
          (MvPolynomial.rename (fun i => finSumFinEquiv (Sum.inr i)) f) = 0
        rw [eval_product_right_rename]
        exact hy f hf
      have hh := hp F hF
      change MvPolynomial.eval p F = 0 at hh
      change MvPolynomial.eval (fun i => p (finSumFinEquiv (Sum.inr i))) f = 0
      simpa only [F, MvPolynomial.eval_rename, Function.comp_def] using hh
  · rintro ⟨hx, hy⟩
    apply AffineVariety.subset_closure
    exact ⟨productLeft p, hx, productRight p, hy, productPoint_left_right p⟩
theorem productVariety_irreducible (X Y : AffineVariety d)
    (hX : X.IsIrreducible) (hY : Y.IsIrreducible) :
    (productVariety X Y).IsIrreducible := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · obtain ⟨x, hx⟩ := irreducible_points_nonempty X hX
    obtain ⟨y, hy⟩ := irreducible_points_nonempty Y hY
    intro htop
    have hone : (1 : Poly (d + d)) ∈ (productVariety X Y).ideal := by rw [htop]; trivial
    have h := hone (productPoint x y) ⟨x, hx, y, hy, rfl⟩
    simpa using h
  · intro f g hfg
    by_contra h
    push Not at h
    have hf : ∃ x ∈ X, ∃ y ∈ Y,
        MvPolynomial.eval (productPoint x y) f ≠ 0 := by
      by_contra hh
      push Not at hh
      apply h.1
      intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      exact hh x hx y hy
    have hg : ∃ x ∈ X, ∃ y ∈ Y,
        MvPolynomial.eval (productPoint x y) g ≠ 0 := by
      by_contra hh
      push Not at hh
      apply h.2
      intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      exact hh x hx y hy
    have hfgen : ForGeneralPair X Y (fun x y => MvPolynomial.eval (productPoint x y) f ≠ 0) := by
      refine ⟨MvPolynomial.rename finSumFinEquiv.symm f, ?_, ?_⟩
      · simpa using hf
      · intro x hx y hy hn
        simpa using hn
    have hggen : ForGeneralPair X Y (fun x y => MvPolynomial.eval (productPoint x y) g ≠ 0) := by
      refine ⟨MvPolynomial.rename finSumFinEquiv.symm g, ?_, ?_⟩
      · simpa using hg
      · intro x hx y hy hn
        simpa using hn
    obtain ⟨x, hx, y, hy, hfx, hgx⟩ := (hfgen.and hX hY hggen).exists
    have hz := hfg (productPoint x y) ⟨x, hx, y, hy, rfl⟩
    rw [map_mul] at hz
    exact (mul_ne_zero hfx hgx) hz
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackA.AffineFiberPointSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
def affineFiberIdeal {n k : ℕ} (V : AffineVariety n) (φ : AffineProjection n k)
    (y : Point k) : Ideal (Poly n) :=
  V.ideal ⊔ Ideal.span (Set.range (fun i : Fin k =>
    φ.pullback (MvPolynomial.X i) - MvPolynomial.C (y i)))
theorem affineFiberIdeal_zeroLocus {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (y : Point k) :
    MvPolynomial.zeroLocus ℂ (affineFiberIdeal V φ y) = φ.fiber V y := by
  ext x
  change (∀ f ∈ affineFiberIdeal V φ y, MvPolynomial.eval x f = 0) ↔
    x ∈ V.points ∧ φ.apply x = y
  constructor
  · intro h
    refine ⟨fun f hf => h f (Ideal.mem_sup_left hf), ?_⟩
    funext i
    have hi := h _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
    change MvPolynomial.aeval x
      (φ.pullback (MvPolynomial.X i) - MvPolynomial.C (y i)) = 0 at hi
    simpa only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
      φ.eval_pullback, MvPolynomial.aeval_X, sub_eq_zero] using hi
  · rintro ⟨hx, hxy⟩
    have hI : affineFiberIdeal V φ y ≤ RingHom.ker (MvPolynomial.eval x) := by
      apply sup_le
      · exact hx
      · apply Ideal.span_le.mpr
        rintro f ⟨i, rfl⟩
        change MvPolynomial.aeval x _ = 0
        simp only [map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
          φ.eval_pullback, MvPolynomial.aeval_X, hxy, sub_self]
    exact hI
def quotientAlgHomEquivZeroLocus {n : ℕ} (I : Ideal (Poly n)) :
    ((Poly n ⧸ I) →ₐ[ℂ] ℂ) ≃ MvPolynomial.zeroLocus ℂ I where
  toFun h := ⟨fun i => h (Ideal.Quotient.mk I (MvPolynomial.X i)), by
    intro f hf
    have he : (MvPolynomial.aeval (fun i => h (Ideal.Quotient.mk I (MvPolynomial.X i)))) =
        h.comp (Ideal.Quotient.mkₐ ℂ I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    change MvPolynomial.aeval _ f = 0
    rw [he, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]⟩
  invFun x := Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.1) x.2
  left_inv h := by
    apply AlgHom.ext
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (Ideal.Quotient.liftₐ I (MvPolynomial.aeval
      (fun i => h (Ideal.Quotient.mk I (MvPolynomial.X i)))) _)
        (Ideal.Quotient.mk I f) = _
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    have he : (MvPolynomial.aeval (fun i => h (Ideal.Quotient.mk I (MvPolynomial.X i)))) =
        h.comp (Ideal.Quotient.mkₐ ℂ I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    simpa using congrArg (fun a : Poly n →ₐ[ℂ] ℂ => a f) he
  right_inv x := by
    apply Subtype.ext
    funext i
    change (Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.1) x.2)
      (Ideal.Quotient.mk I (MvPolynomial.X i)) = x.1 i
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    exact MvPolynomial.aeval_X x.1 i
def affineFiberAlgHomEquiv {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (y : Point k) :
    ((Poly n ⧸ affineFiberIdeal V φ y) →ₐ[ℂ] ℂ) ≃ φ.fiber V y :=
  (quotientAlgHomEquivZeroLocus _).trans (Set.equivOfEq (affineFiberIdeal_zeroLocus V φ y))
theorem finite_etale_complex_algHom_count (A : Type*) [CommRing A] [Algebra ℂ A]
    [Algebra.Etale ℂ A] :
    Finite (A →ₐ[ℂ] ℂ) ∧ Nat.card (A →ₐ[ℂ] ℂ) = Module.finrank ℂ A := by
  let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum ℂ A
  let ep := Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ A
  haveI : Module.Finite ℂ A := Algebra.FormallyUnramified.finite_of_free ℂ A
  haveI : IsArtinianRing A := isArtinian_of_tower ℂ inferInstance
  letI : Fintype (PrimeSpectrum A) := Fintype.ofFinite _
  haveI : Finite (A →ₐ[ℂ] ℂ) := Finite.of_equiv (PrimeSpectrum A) e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr e, ep.toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi, Nat.card_eq_fintype_card]
theorem affineFiber_count_of_etale {n k : ℕ} (V : AffineVariety n)
    (φ : AffineProjection n k) (y : Point k)
    [Algebra.Etale ℂ (Poly n ⧸ affineFiberIdeal V φ y)] :
    (φ.fiber V y).Finite ∧ (φ.fiber V y).ncard =
      Module.finrank ℂ (Poly n ⧸ affineFiberIdeal V φ y) := by
  let e := affineFiberAlgHomEquiv V φ y
  obtain ⟨hfinite, hcard⟩ := finite_etale_complex_algHom_count
    (Poly n ⧸ affineFiberIdeal V φ y)
  letI := hfinite
  haveI : Finite (φ.fiber V y) := Finite.of_equiv _ e
  refine ⟨Set.toFinite _, ?_⟩
  exact (Nat.card_congr e.symm).trans hcard
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackD.SecantsChart
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
def dirChart (lam : Point d →ₗ[ℂ] ℂ) (u : Point d) : Point d := (lam u)⁻¹ • u
def dirChartDeriv (lam : Point d →ₗ[ℂ] ℂ) (u : Point d) : Point d →ₗ[ℂ] Point d :=
  (lam u)⁻¹ • LinearMap.id - ((lam u) ^ 2)⁻¹ • (lam.smulRight u)
def labelDeriv (lam : Point d →ₗ[ℂ] ℂ) (x y : Point d) :
    (Point d × Point d) →ₗ[ℂ] (Point d × Point d) :=
  LinearMap.prod (LinearMap.fst ℂ (Point d) (Point d))
    ((dirChartDeriv lam (y - x)).comp
      (LinearMap.snd ℂ (Point d) (Point d) - LinearMap.fst ℂ (Point d) (Point d)))
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.SecantsSpan
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def covectorPoly (f : Point d →ₗ[ℂ] ℂ) (y : Point d) : Poly d :=
  (∑ i : Fin d, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i) - MvPolynomial.C (f y)
theorem covector_sum (f : Point d →ₗ[ℂ] ℂ) (x : Point d) :
    (∑ i : Fin d, f (Pi.single i 1) * x i) = f x := by
  have hs : (∑ i : Fin d, x i • Pi.single i (1 : ℂ)) = x := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = f (∑ i : Fin d, x i • Pi.single i (1 : ℂ)) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = f x := congrArg f hs
@[simp] theorem eval_covectorPoly (f : Point d →ₗ[ℂ] ℂ) (y x : Point d) :
    MvPolynomial.eval x (covectorPoly f y) = f (x - y) := by
  simp only [covectorPoly, map_sub, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, covector_sum]
@[simp] theorem differential_covectorPoly (f : Point d →ₗ[ℂ] ℂ) (y x v : Point d) :
    differential (covectorPoly f y) x v = f v := by
  have hp : ∀ i : Fin d, MvPolynomial.pderiv i (covectorPoly f y) =
      MvPolynomial.C (f (Pi.single i 1)) := by
    intro i
    simp [covectorPoly, MvPolynomial.pderiv_X, Pi.single_apply]
  simp only [differential, hp, MvPolynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, covector_sum]
def TangentConstancy (d : ℕ) : Prop :=
  ∀ (X : AffineVariety d), X.IsIrreducible → ∀ a b : Poly d,
    (∃ x ∈ X, MvPolynomial.eval x b ≠ 0) →
    ForGeneralPoint X (fun x => ∀ v ∈ X.tangentSpace x,
      MvPolynomial.eval x b * differential a x v -
        MvPolynomial.eval x a * differential b x v = 0) →
    ∃ c : ℂ, ∀ x ∈ X, MvPolynomial.eval x a = c * MvPolynomial.eval x b
theorem tangent_integration (zeroDiff : TangentConstancy d)
    (X : AffineVariety d) (hX : X.IsIrreducible) (y : Point d)
    (U : Submodule ℂ (Point d))
    (h : ForGeneralPoint X (fun x => X.tangentSpace x ≤ U ⊔ (ℂ ∙ (x - y)))) :
    ∃ F : AffineSubspace ℂ (Point d),
      Module.finrank ℂ F.direction ≤ Module.finrank ℂ U + 1 ∧
      X.points ⊆ F ∧ y ∈ F ∧ U ≤ F.direction := by
  by_cases hc : ∀ x ∈ X, x - y ∈ U
  · refine ⟨AffineSubspace.mk' y U, ?_, ?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
    · rw [AffineSubspace.direction_mk']; exact Nat.le_succ _
    · intro x hx
      exact AffineSubspace.mem_mk'.mpr (hc x hx)
    · simp
  · push Not at hc
    obtain ⟨x₀, hx₀, hu₀⟩ := hc
    obtain ⟨lam, hlam, hUlam⟩ := U.exists_dual_map_eq_bot_of_notMem hu₀ inferInstance
    have hlamU : ∀ u ∈ U, lam u = 0 := by
      intro u hu
      have hm : lam u ∈ U.map lam := Submodule.mem_map.mpr ⟨u, hu, rfl⟩
      rw [hUlam, Submodule.mem_bot] at hm
      exact hm
    let W := U ⊔ (ℂ ∙ (x₀ - y))
    have hXW : ∀ x ∈ X, x - y ∈ W := by
      intro x hx
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (x - y)).mp
      intro f hf
      have hfU : ∀ u ∈ U, f u = 0 := by
        intro u hu
        exact ((Submodule.mem_dualAnnihilator f).mp hf) u ((le_sup_left : U ≤ W) hu)
      have hfx₀ : f (x₀ - y) = 0 :=
        ((Submodule.mem_dualAnnihilator f).mp hf) _ ((le_sup_right : (ℂ ∙ (x₀ - y)) ≤ W) (Submodule.mem_span_singleton_self _))
      obtain ⟨c, hc⟩ := zeroDiff X hX (covectorPoly f y) (covectorPoly lam y)
        ⟨x₀, hx₀, by simpa using hlam⟩ (h.mono (by
          intro z hz hzinc v hv
          obtain ⟨u, hu, w, hw, hvw⟩ := Submodule.mem_sup.mp (hzinc hv)
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
          simp only [eval_covectorPoly, differential_covectorPoly]
          rw [← hvw, map_add, map_add, hfU u hu, hlamU u hu, map_smul, map_smul]
          simp only [zero_add, smul_eq_mul]
          ring))
      have hc0 : c = 0 := by
        have heq := hc x₀ hx₀
        simp only [eval_covectorPoly, hfx₀] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_right hlam
      simpa [hc0] using hc x hx
    refine ⟨AffineSubspace.mk' y W, ?_, ?_, AffineSubspace.self_mem_mk' _ _, ?_⟩
    · rw [AffineSubspace.direction_mk']
      exact le_of_eq (Submodule.finrank_sup_span_singleton hu₀)
    · intro x hx
      exact AffineSubspace.mem_mk'.mpr (hXW x hx)
    · simpa only [AffineSubspace.direction_mk'] using (le_sup_left : U ≤ W)
theorem tangent_le_complexSpan (X : AffineVariety d) (x : Point d) (hx : x ∈ X) :
    X.tangentSpace x ≤ (complexSpan X).direction := by
  intro v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ v).mp
  intro f hf
  have hfI : covectorPoly f x ∈ X.ideal := (mem_ideal_iff_eval_zero X _).mpr (by
    intro z hz
    simp only [eval_covectorPoly]
    apply ((Submodule.mem_dualAnnihilator f).mp hf)
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℂ X.points hz)
      (subset_affineSpan ℂ X.points hx))
  have h : differential (covectorPoly f x) x v = 0 := by
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker] at hv
    exact hv ⟨covectorPoly f x, hfI⟩
  simpa using h
theorem ForGeneralPoint.subset_flat {X : AffineVariety d} (hX : X.IsIrreducible)
    (F : AffineSubspace ℂ (Point d)) (h : ForGeneralPoint X (fun x => x ∈ F)) :
    X.points ⊆ F := by
  obtain ⟨y, hy, hyF⟩ := h.exists
  intro x hx
  apply (AffineSubspace.vsub_right_mem_direction_iff_mem hyF x).mp
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ (x - y)).mp
  intro f hf
  have he : ∀ z ∈ X, MvPolynomial.eval z (covectorPoly f y) = 0 :=
    ForGeneralPoint.eval_zero hX (covectorPoly f y) (h.mono (fun z hz hzF => by
      simp only [eval_covectorPoly]
      exact ((Submodule.mem_dualAnnihilator f).mp hf) _
        (AffineSubspace.vsub_mem_direction hzF hyF)))
  simpa only [eval_covectorPoly] using he x hx
theorem flat_eq_complexSpan (X : AffineVariety d) (F : AffineSubspace ℂ (Point d))
    (hXF : X.points ⊆ F) (hne : X.points.Nonempty)
    (hdim : Module.finrank ℂ F.direction ≤ Module.finrank ℂ (complexSpan X).direction) :
    F = complexSpan X := by
  have hle : complexSpan X ≤ F := affineSpan_le.mpr hXF
  have hdir : (complexSpan X).direction ≤ F.direction := AffineSubspace.direction_le hle
  have heq : (complexSpan X).direction = F.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir (by
      have := Submodule.finrank_mono hdir
      omega)
  obtain ⟨x, hx⟩ := hne
  exact (AffineSubspace.ext_of_direction_eq heq
    ⟨x, subset_affineSpan ℂ X.points hx, hXF hx⟩).symm
theorem span_sub_rev (x y : Point d) :
    (ℂ ∙ (x - y) : Submodule ℂ (Point d)) = (ℂ ∙ (y - x)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    change x - y ∈ (ℂ ∙ (y - x) : Submodule ℂ (Point d))
    have hh : -(y - x) ∈ (ℂ ∙ (y - x) : Submodule ℂ (Point d)) :=
      Submodule.neg_mem _ (Submodule.mem_span_singleton_self (y - x))
    rwa [neg_sub] at hh
  · apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    change y - x ∈ (ℂ ∙ (x - y) : Submodule ℂ (Point d))
    have hh : -(x - y) ∈ (ℂ ∙ (x - y) : Submodule ℂ (Point d)) :=
      Submodule.neg_mem _ (Submodule.mem_span_singleton_self (x - y))
    rwa [neg_sub] at hh
theorem finrank_join_line_le (U : Submodule ℂ (Point d)) (v : Point d) :
    Module.finrank ℂ ↥(U ⊔ (ℂ ∙ v)) ≤ Module.finrank ℂ U + 1 := by
  by_cases hv : v ∈ U
  · have hs : (ℂ ∙ v) ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
    rw [sup_eq_left.mpr hs]
    omega
  · exact le_of_eq (Submodule.finrank_sup_span_singleton hv)
theorem common_flat_of_equal_tangents (zeroDiff : TangentConstancy d)
    (X Y : AffineVariety d) (k : ℕ) (hX : X.IsIrreducible) (hY : Y.IsIrreducible)
    (hTX : ForGeneralPoint X (fun x => Module.finrank ℂ (X.tangentSpace x) = k))
    (hTY : ForGeneralPoint Y (fun y => Module.finrank ℂ (Y.tangentSpace y) = k))
    (heq : ForGeneralPair X Y (fun x y =>
      X.tangentSpace x ⊔ (ℂ ∙ (y - x)) = Y.tangentSpace y ⊔ (ℂ ∙ (y - x)))) :
    ∃ F : AffineSubspace ℂ (Point d),
      Module.finrank ℂ F.direction ≤ k + 1 ∧ X.points ⊆ F ∧ Y.points ⊆ F := by
  have hneX : X.points.Nonempty := by
    obtain ⟨x, hx, _⟩ := hTX.exists
    exact ⟨x, hx⟩
  have hneY : Y.points.Nonempty := by
    obtain ⟨y, hy, _⟩ := hTY.exists
    exact ⟨y, hy⟩
  have hEqRev : ForGeneralPair Y X (fun y x =>
      Y.tangentSpace y ⊔ (ℂ ∙ (x - y)) = X.tangentSpace x ⊔ (ℂ ∙ (x - y))) := by
    obtain ⟨g, hg, h⟩ := heq.swap
    refine ⟨g, hg, ?_⟩
    intro y hy x hx hn
    rw [span_sub_rev x y]
    exact (h y hy x hx hn).symm
  have integ : ∀ (A B : AffineVariety d), A.IsIrreducible → ∀ y : Point d,
      Module.finrank ℂ (B.tangentSpace y) = k →
      ForGeneralPoint A (fun x =>
        A.tangentSpace x ⊔ (ℂ ∙ (y - x)) = B.tangentSpace y ⊔ (ℂ ∙ (y - x))) →
      ∃ F : AffineSubspace ℂ (Point d), Module.finrank ℂ F.direction ≤ k + 1 ∧
        A.points ⊆ F ∧ y ∈ F := by
    intro A B hA y hdim hs
    obtain ⟨F, hFdim, hAF, hyF, _⟩ := tangent_integration zeroDiff A hA y
      (B.tangentSpace y) (hs.mono (by
        intro x hx hxEq
        rw [span_sub_rev x y, ← hxEq]
        exact le_sup_left))
    exact ⟨F, by simpa only [hdim] using hFdim, hAF, hyF⟩
  have bounds : ∀ (A B : AffineVariety d), A.IsIrreducible → B.IsIrreducible →
      ForGeneralPoint B (fun y => Module.finrank ℂ (B.tangentSpace y) = k) →
      ForGeneralPair A B (fun x y =>
        A.tangentSpace x ⊔ (ℂ ∙ (y - x)) = B.tangentSpace y ⊔ (ℂ ∙ (y - x))) →
      Module.finrank ℂ (complexSpan A).direction ≤ k + 1 := by
    intro A B hA hB hTB hEq
    obtain ⟨y, hy, hyDim, hySlice⟩ := (hTB.and hB hEq.fiber_right).exists
    obtain ⟨F, hFdim, hAF, _⟩ := integ A B hA y hyDim hySlice
    exact (Submodule.finrank_mono
      (AffineSubspace.direction_le (affineSpan_le.mpr hAF))).trans hFdim
  have hboundX := bounds X Y hX hY hTY heq
  have hboundY := bounds Y X hY hX hTX hEqRev
  have fullSpan : ∀ (A B : AffineVariety d), A.IsIrreducible → B.IsIrreducible →
      A.points.Nonempty → Module.finrank ℂ (complexSpan A).direction = k + 1 →
      ForGeneralPoint B (fun y => Module.finrank ℂ (B.tangentSpace y) = k) →
      ForGeneralPair A B (fun x y =>
        A.tangentSpace x ⊔ (ℂ ∙ (y - x)) = B.tangentSpace y ⊔ (ℂ ∙ (y - x))) →
      B.points ⊆ complexSpan A := by
    intro A B hA hB hne hdim hTB hEq
    apply ForGeneralPoint.subset_flat hB
    apply (hTB.and hB hEq.fiber_right).mono
    intro y hy hys
    obtain ⟨F, hFdim, hAF, hyF⟩ := integ A B hA y hys.1 hys.2
    have hFeq := flat_eq_complexSpan A F hAF hne (by simpa only [hdim] using hFdim)
    simpa only [hFeq] using hyF
  by_cases hfullX : Module.finrank ℂ (complexSpan X).direction = k + 1
  · exact ⟨complexSpan X, hboundX, subset_affineSpan ℂ X.points,
      fullSpan X Y hX hY hneX hfullX hTY heq⟩
  by_cases hfullY : Module.finrank ℂ (complexSpan Y).direction = k + 1
  · exact ⟨complexSpan Y, hboundY, fullSpan Y X hY hX hneY hfullY hTX hEqRev,
      subset_affineSpan ℂ Y.points⟩
  have hdimX : Module.finrank ℂ (complexSpan X).direction ≤ k := by omega
  have hdimY : Module.finrank ℂ (complexSpan Y).direction ≤ k := by omega
  obtain ⟨y, hy, hyDim, hySlice⟩ := (hTY.and hY heq.fiber_right).exists
  obtain ⟨x, hx, hxDim, hxy⟩ := (hTX.and hX hySlice).exists
  have hdirX : X.tangentSpace x = (complexSpan X).direction :=
    Submodule.eq_of_le_of_finrank_le (tangent_le_complexSpan X x hx) (by
      simpa only [hxDim] using hdimX)
  have hdirY : Y.tangentSpace y = (complexSpan Y).direction :=
    Submodule.eq_of_le_of_finrank_le (tangent_le_complexSpan Y y hy) (by
      simpa only [hyDim] using hdimY)
  let W := X.tangentSpace x ⊔ (ℂ ∙ (y - x))
  let F := AffineSubspace.mk' x W
  have hxF : x ∈ F := AffineSubspace.self_mem_mk' _ _
  have hyF : y ∈ F := AffineSubspace.mem_mk'.mpr
    ((le_sup_right : (ℂ ∙ (y - x)) ≤ W) (Submodule.mem_span_singleton_self (y - x)))
  have hXF : complexSpan X ≤ F := AffineSubspace.le_of_direction_le (by
    rw [AffineSubspace.direction_mk', ← hdirX]
    exact le_sup_left) ⟨x, subset_affineSpan ℂ X.points hx, hxF⟩
  have hYF : complexSpan Y ≤ F := AffineSubspace.le_of_direction_le (by
    rw [AffineSubspace.direction_mk', ← hdirY]
    change Y.tangentSpace y ≤ X.tangentSpace x ⊔ (ℂ ∙ (y - x))
    rw [hxy]
    exact le_sup_left) ⟨y, subset_affineSpan ℂ Y.points hy, hyF⟩
  refine ⟨F, ?_, fun z hz => hXF (subset_affineSpan ℂ X.points hz),
    fun z hz => hYF (subset_affineSpan ℂ Y.points hz)⟩
  rw [AffineSubspace.direction_mk']
  simpa only [hxDim] using finrank_join_line_le (X.tangentSpace x) (y - x)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.GenericCotangent
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def coordinateFieldMap (I : Ideal (Poly d)) (K : Type*) [Field K]
    [Algebra ℂ K] [Algebra (Poly d ⧸ I) K] [IsScalarTower ℂ (Poly d ⧸ I) K] :
    Poly d →ₐ[ℂ] K :=
  (IsScalarTower.toAlgHom ℂ (Poly d ⧸ I) K).comp (Ideal.Quotient.mkₐ ℂ I)
theorem coordinateFieldMap_kernel (I : Ideal (Poly d)) (K : Type*) [Field K]
    [Algebra ℂ K] [Algebra (Poly d ⧸ I) K] [IsScalarTower ℂ (Poly d ⧸ I) K]
    [IsFractionRing (Poly d ⧸ I) K] : RingHom.ker (coordinateFieldMap I K) = I := by
  ext f
  change algebraMap (Poly d ⧸ I) K (Ideal.Quotient.mk I f) = 0 ↔ f ∈ I
  rw [← (algebraMap (Poly d ⧸ I) K).map_zero,
    (IsFractionRing.injective (Poly d ⧸ I) K).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem
theorem polynomial_fraction_representation (I : Ideal (Poly d)) (K : Type*) [Field K]
    [Algebra ℂ K] [Algebra (Poly d ⧸ I) K] [IsScalarTower ℂ (Poly d ⧸ I) K]
    [IsFractionRing (Poly d ⧸ I) K] (z : K) :
    ∃ a b : Poly d, coordinateFieldMap I K b ≠ 0 ∧
      coordinateFieldMap I K a = coordinateFieldMap I K b * z := by
  letI : Nontrivial (Poly d ⧸ I) := (algebraMap (Poly d ⧸ I) K).domain_nontrivial
  obtain ⟨r, s, hs, heq⟩ := IsFractionRing.div_surjective (Poly d ⧸ I) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hb : coordinateFieldMap I K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  refine ⟨a, b, hb, ?_⟩
  change coordinateFieldMap I K a / coordinateFieldMap I K b = z at heq
  exact ((div_eq_iff hb).mp heq).trans (mul_comm _ _)
theorem polynomial_common_denominator (I : Ideal (Poly d)) (K : Type*) [Field K]
    [Algebra ℂ K] [Algebra (Poly d ⧸ I) K] [IsScalarTower ℂ (Poly d ⧸ I) K]
    [IsFractionRing (Poly d ⧸ I) K] {ι : Type*} (s : Finset ι) (z : ι → K) :
    ∃ q : Poly d, ∃ a : ι → Poly d, coordinateFieldMap I K q ≠ 0 ∧
      ∀ i ∈ s, coordinateFieldMap I K (a i) = coordinateFieldMap I K q * z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q, a, hq, ha⟩ := ih
    obtain ⟨r, t, ht, hrt⟩ := polynomial_fraction_representation I K (z i)
    refine ⟨q * t, fun j => if j = i then q * r else t * a j, ?_, ?_⟩
    · simpa only [map_mul] using mul_ne_zero hq ht
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [ite_true, map_mul, hrt]
        ring
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp only [hji, ite_false, map_mul, ha j hj]
        ring
theorem derivation_poly_eval (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly d →ₐ[ℂ] K) (δ : Derivation ℂ K K) (f : Poly d) :
    δ (φ f) = ∑ i : Fin d, φ (MvPolynomial.pderiv i f) * δ (φ (MvPolynomial.X i)) := by
  letI : Algebra (Poly d) K := φ.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (Poly d) K := IsScalarTower.of_algHom φ
  let δ' := δ.compAlgebraMap (Poly d)
  have hs := (KaehlerDifferential.mvPolynomialBasis ℂ (Fin d)).sum_repr
    (KaehlerDifferential.D ℂ (Poly d) f)
  have he := congrArg δ'.liftKaehlerDifferential hs
  simp only [map_sum, map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    Derivation.liftKaehlerDifferential_comp_D] at he
  simp only [δ', Derivation.compAlgebraMap_apply, Algebra.smul_def] at he
  change (∑ i : Fin d, φ (MvPolynomial.pderiv i f) * δ (φ (MvPolynomial.X i))) = δ (φ f) at he
  exact he.symm
def velocityPairing (f : Poly d) (a : Fin d → Poly d) : Poly d :=
  ∑ i, MvPolynomial.pderiv i f * a i
@[simp] theorem eval_velocityPairing (f : Poly d) (a : Fin d → Poly d) (x : Point d) :
    MvPolynomial.eval x (velocityPairing f a) =
      differential f x (fun i => MvPolynomial.eval x (a i)) := by
  simp [velocityPairing, differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
theorem image_velocityPairing (K : Type*) [Field K] [Algebra ℂ K]
    (φ : Poly d →ₐ[ℂ] K) (δ : Derivation ℂ K K) (q : Poly d) (a : Fin d → Poly d)
    (ha : ∀ i, φ (a i) = φ q * δ (φ (MvPolynomial.X i))) (f : Poly d) :
    φ (velocityPairing f a) = φ q * δ (φ f) := by
  rw [derivation_poly_eval K φ δ f, Finset.mul_sum]
  simp only [velocityPairing, map_sum, map_mul, ha]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem generic_tangent_scalar_pairing (X : AffineVariety d) (hX : X.IsIrreducible)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly d ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly d ⧸ X.ideal) K] [IsFractionRing (Poly d ⧸ X.ideal) K]
    (δ : Derivation ℂ K K) (a b : Poly d)
    (h : ForGeneralPoint X (fun x => ∀ v ∈ X.tangentSpace x,
      MvPolynomial.eval x b * differential a x v -
        MvPolynomial.eval x a * differential b x v = 0)) :
    coordinateFieldMap X.ideal K b * δ (coordinateFieldMap X.ideal K a) -
      coordinateFieldMap X.ideal K a * δ (coordinateFieldMap X.ideal K b) = 0 := by
  let φ := coordinateFieldMap X.ideal K
  have hker : RingHom.ker φ = X.ideal := coordinateFieldMap_kernel X.ideal K
  obtain ⟨q, nums, hq, hnums⟩ := polynomial_common_denominator X.ideal K
    (Finset.univ : Finset (Fin d)) (fun i => δ (φ (MvPolynomial.X i)))
  have hn : ∀ i, φ (nums i) = φ q * δ (φ (MvPolynomial.X i)) :=
    fun i => hnums i (Finset.mem_univ i)
  have ht : ∀ x ∈ X, (fun i => MvPolynomial.eval x (nums i)) ∈ X.tangentSpace x := by
    intro x hx
    simp only [AffineVariety.tangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro f
    have hfmem : f.val ∈ RingHom.ker φ := by
      rw [hker]
      exact f.property
    have hf : φ f.val = 0 := RingHom.mem_ker.mp hfmem
    have hv : φ (velocityPairing f.val nums) = 0 := by
      rw [image_velocityPairing K φ δ q nums hn, hf, map_zero, mul_zero]
    have hi : velocityPairing f.val nums ∈ X.ideal :=
      (SetLike.ext_iff.mp hker _).mp (RingHom.mem_ker.mpr hv)
    simpa only [eval_velocityPairing] using
      (mem_ideal_iff_eval_zero X _).mp hi x hx
  let F := b * velocityPairing a nums - a * velocityPairing b nums
  have hFG : ForGeneralPoint X (fun x => MvPolynomial.eval x F = 0) :=
    h.mono (fun x hx hxs => by
      simpa only [F, map_sub, map_mul, eval_velocityPairing] using
        hxs (fun i => MvPolynomial.eval x (nums i)) (ht x hx))
  have hFI : F ∈ X.ideal :=
    (mem_ideal_iff_eval_zero X F).mpr (ForGeneralPoint.eval_zero hX F hFG)
  have hFmem : F ∈ RingHom.ker φ := by
    rw [hker]
    exact hFI
  have hF0 : φ F = 0 := RingHom.mem_ker.mp hFmem
  have hm : φ q * (φ b * δ (φ a) - φ a * δ (φ b)) = 0 := by
    calc
      _ = φ F := by
        simp only [F, map_sub, map_mul, image_velocityPairing K φ δ q nums hn]
        ring
      _ = 0 := hF0
  exact (mul_eq_zero.mp hm).resolve_left hq
theorem generic_tangent_differential (X : AffineVariety d) (hX : X.IsIrreducible)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra (Poly d ⧸ X.ideal) K]
    [IsScalarTower ℂ (Poly d ⧸ X.ideal) K] [IsFractionRing (Poly d ⧸ X.ideal) K]
    (a b : Poly d)
    (h : ForGeneralPoint X (fun x => ∀ v ∈ X.tangentSpace x,
      MvPolynomial.eval x b * differential a x v -
        MvPolynomial.eval x a * differential b x v = 0)) :
    coordinateFieldMap X.ideal K b •
        KaehlerDifferential.D ℂ K (coordinateFieldMap X.ideal K a) -
      coordinateFieldMap X.ideal K a •
        KaehlerDifferential.D ℂ K (coordinateFieldMap X.ideal K b) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro l
  have hs := generic_tangent_scalar_pairing X hX K
    (l.compDer (KaehlerDifferential.D ℂ K)) a b h
  change coordinateFieldMap X.ideal K b *
      l (KaehlerDifferential.D ℂ K (coordinateFieldMap X.ideal K a)) -
    coordinateFieldMap X.ideal K a *
      l (KaehlerDifferential.D ℂ K (coordinateFieldMap X.ideal K b)) = 0 at hs
  simpa only [map_sub, map_smul, smul_eq_mul] using hs
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.FunctionFieldConstancy
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
variable {d : ℕ}
theorem polynomial_ratio_constancy (X : AffineVariety d)
    (K : Type*) [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
    (φ : Poly d →ₐ[ℂ] K) (hker : RingHom.ker φ = X.ideal)
    (a b : Poly d) (hb : ∃ x ∈ X, MvPolynomial.eval x b ≠ 0)
    (hD : φ b • KaehlerDifferential.D ℂ K (φ a) -
      φ a • KaehlerDifferential.D ℂ K (φ b) = 0) :
    ∃ c : ℂ, ∀ x ∈ X, MvPolynomial.eval x a = c * MvPolynomial.eval x b := by
  have hφb : φ b ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hb⟩ := hb
    have hi : b ∈ X.ideal := hker ▸ (RingHom.mem_ker.mpr hz)
    exact hb ((mem_ideal_iff_eval_zero X b).mp hi x hx)
  have hratio : KaehlerDifferential.D ℂ K (φ a / φ b) = 0 := by
    rw [Derivation.leibniz_div, hD, smul_zero]
  obtain ⟨c, hc⟩ := differential_zero_is_constant K (φ a / φ b) hratio
  have hrel : φ (a - MvPolynomial.C c * b) = 0 := by
    have hquot := (div_eq_iff hφb).mp hc
    have hC : φ (MvPolynomial.C c) = algebraMap ℂ K c := φ.commutes c
    rwa [map_sub, map_mul, hC, sub_eq_zero]
  have hI : a - MvPolynomial.C c * b ∈ X.ideal := hker ▸ (RingHom.mem_ker.mpr hrel)
  refine ⟨c, ?_⟩
  intro x hx
  have := (mem_ideal_iff_eval_zero X _).mp hI x hx
  simpa only [map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero] using this
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackA.PlaneEquationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
theorem projective_equation_invariants {n : ℕ} (C : ProjectiveVariety (n+1))
    (hne : C.points.Nonempty) (f : Poly (n+1)) (hf : f ≠ 0)
    (hC : C.ideal = Ideal.span {f}) :
    1 ≤ f.totalDegree ∧ (f.totalDegree : ℚ) = C.degree ∧ Squarefree f := by
  obtain ⟨p, hp⟩ := hne
  have heval : MvPolynomial.eval p.rep f = 0 := by
    have hrep := hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
    have hmem : f ∈ C.ideal := by rw [hC]; exact Ideal.subset_span rfl
    simpa only [MvPolynomial.aeval_eq_eval] using hrep f hmem
  have hpos : 0 < f.totalDegree := by
    by_contra hnot
    have hzero : f.totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
    have hconstant := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
    rw [hconstant, MvPolynomial.eval_C] at heval
    apply hf
    rw [hconstant, heval, map_zero]
  refine ⟨hpos, ?_, ?_⟩
  · rw [← C.degree_cone]
    change (f.totalDegree : ℚ) = OAI.QuarticPowerFree.affineDegree C.ideal
    rw [hC, OAI.QuarticPowerFree.affineDegree_hypersurface f hf hpos]
  · apply (isRadical_iff_squarefree_of_ne_zero hf).mp
    apply isRadical_iff_span_singleton.mpr
    rw [← hC]
    exact C.isRadical
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackE.MixedFiber
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators
noncomputable section
open Classical in
theorem mixed_fiber_degree_bound {d n : ℕ} (X : AffineVariety d) (Z : AffineVariety n)
    (S : Finset (Point d)) (F : AffineFamily.Family d)
    (fiberDegree : Point d → ℝ) (mapDegree : Point d → AffineVariety d → ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hsource : (S.card : ℝ) = (X.degree : ℝ))
    (hfiber : ∀ x ∈ S, 0 ≤ fiberDegree x)
    (hprojection : ∀ x ∈ S, ∀ Y ∈ F,
      (Y.degree : ℝ) ≤ 2 * (mapDegree x Y : ℝ) * fiberDegree x)
    (hdepth : ∀ x ∈ S, (∑ Y ∈ F, (mapDegree x Y : ℝ)) ≤ R)
    (hsection : (∑ x ∈ S, fiberDegree x) ≤ (Z.degree : ℝ)) :
    (X.degree : ℝ) * (∑ Y ∈ F, (Y.degree : ℝ)) ≤ 2 * R * (Z.degree : ℝ) := by
  classical
  have hpoint : ∀ x ∈ S, (∑ Y ∈ F, (Y.degree : ℝ)) ≤ 2 * R * fiberDegree x := by
    intro x hx
    calc
      _ ≤ ∑ Y ∈ F, 2 * (mapDegree x Y : ℝ) * fiberDegree x :=
        Finset.sum_le_sum (hprojection x hx)
      _ = 2 * (∑ Y ∈ F, (mapDegree x Y : ℝ)) * fiberDegree x := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 2 * R * fiberDegree x := by
        apply mul_le_mul_of_nonneg_right _ (hfiber x hx)
        exact mul_le_mul_of_nonneg_left (hdepth x hx) (by norm_num)
  calc
    _ = ∑ _ ∈ S, (∑ Y ∈ F, (Y.degree : ℝ)) := by rw [← hsource]; simp
    _ ≤ ∑ x ∈ S, 2 * R * fiberDegree x := Finset.sum_le_sum hpoint
    _ = 2 * R * (∑ x ∈ S, fiberDegree x) := by rw [Finset.mul_sum]
    _ ≤ 2 * R * (Z.degree : ℝ) := mul_le_mul_of_nonneg_left hsection (by positivity)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackD.GeoTangent
noncomputable section
namespace DistinctDistances
namespace TrackD
namespace GeoTangent
open Classical
variable {d : ℕ}
set_option maxHeartbeats 1000000 in
theorem totalDegree_pderiv_lt (f : Poly d) (j : Fin d)
    (hne : MvPolynomial.pderiv j f ≠ 0) :
    (MvPolynomial.pderiv j f).totalDegree < f.totalDegree := by
  have hmem : ∀ m ∈ (MvPolynomial.pderiv j f).support,
      m.sum (fun _ e => e) < f.totalDegree := by
    intro m hm
    have hcoeff : (MvPolynomial.pderiv j f).coeff m ≠ 0 :=
      Finsupp.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hfac : ((m j : ℂ) + 1) ≠ 0 := by
      have h1 : ((m j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hg : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
      intro hz
      exact hcoeff (by rw [hz, zero_mul])
    have hsupp : (m + Finsupp.single j 1) ∈ f.support :=
      Finsupp.mem_support_iff.mpr hg
    have hle := MvPolynomial.le_totalDegree hsupp
    have hsum : (m + Finsupp.single j 1).sum (fun _ e => e)
        = m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    omega
  have hT : 1 ≤ f.totalDegree := by
    have hsup0 : ∃ m, m ∈ (MvPolynomial.pderiv j f).support := by
      by_contra hc
      apply hne
      have hempty : (MvPolynomial.pderiv j f).support = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => hc ⟨m, hm⟩)
      simpa using hempty
    obtain ⟨m, hm⟩ := hsup0
    have := hmem m hm
    omega
  have hle2 : (MvPolynomial.pderiv j f).support.sup (fun s => s.sum fun _ e => e)
      ≤ f.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro m hm
    have := hmem m hm
    omega
  have hsub : f.totalDegree - 1 < f.totalDegree := by omega
  unfold MvPolynomial.totalDegree
  exact lt_of_le_of_lt hle2 hsub
set_option maxHeartbeats 1000000 in
theorem totalDegree_eq_zero_of_pderiv_eq_zero (f : Poly d)
    (h : ∀ j, MvPolynomial.pderiv j f = 0) : f.totalDegree = 0 := by
  rcases eq_or_ne f.totalDegree 0 with h0 | hpos
  · exact h0
  · exfalso
    have hpos' : 0 < f.totalDegree := Nat.pos_of_ne_zero hpos
    have hsup : ∃ m ∈ f.support, 0 < m.sum (fun _ e => e) := by
      by_contra hc
      have hzero : f.totalDegree = 0 := by
        unfold MvPolynomial.totalDegree
        apply Nat.le_zero.mp
        apply Finset.sup_le_iff.mpr
        intro m hm
        by_contra hle
        exact hc ⟨m, hm, not_le.mp hle⟩
      omega
    obtain ⟨m, hm, hmsum⟩ := hsup
    have hm0 : m ≠ 0 := by
      intro hz
      simp [hz] at hmsum
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      apply hm0
      apply Finsupp.ext
      intro j
      simp only [Finsupp.zero_apply]
      exact not_not.mp (fun hj => hc ⟨j, hj⟩)
    have hcoeff : f.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hle : Finsupp.single j 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr hj
    set s := m - Finsupp.single j 1 with hs
    have hadd : s + Finsupp.single j 1 = m := by
      ext i
      simp only [hs, Finsupp.add_apply]
      by_cases hij : i = j
      · subst hij
        simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)]
      · simp [hij]
    have hsj : s j + 1 = m j := by
      have hsub : s j = m j - 1 := by
        simp [hs]
      omega
    have hzero : (MvPolynomial.pderiv j f).coeff s = 0 := by
      rw [h j]
      rfl
    rw [MvPolynomial.coeff_pderiv, hadd] at hzero
    have hfac : ((s j : ℂ) + 1) ≠ 0 := by
      have h1 : ((s j + 1 : ℕ) : ℂ) ≠ 0 := by
        rw [hsj]
        exact Nat.cast_ne_zero.mpr hj
      simpa [Nat.cast_add, Nat.cast_one] using h1
    rcases mul_eq_zero.mp hzero with h | h
    · exact hcoeff h
    · exact hfac h
set_option maxHeartbeats 1000000 in
theorem affineDimension_bot :
    OAI.QuarticPowerFree.affineDimension (⊥ : Ideal (Poly d)) = d := by
  classical
  apply le_antisymm
  · obtain ⟨j, hj, -⟩ := OAI.QuarticPowerFree.affineDimension_independent_coordinates
      (⊥ : Ideal (Poly d)) (by
        intro h
        have h1 : (1 : Poly d) ∈ (⊥ : Ideal (Poly d)) := by
          rw [h]
          trivial
        rw [Submodule.mem_bot] at h1
        exact one_ne_zero h1)
    have hcard := Fintype.card_le_of_injective j hj
    simpa using hcard
  · have hdim : OAI.QuarticPowerFree.affineDimension (⊥ : Ideal (Poly d))
        = (OAI.QuarticPowerFree.coordinateHilbert
          (⊥ : Ideal (MvPolynomial (Fin d) ℂ))).natDegree := rfl
    rw [hdim]
    have hRdeg : (Polynomial.C ((d.factorial : ℚ))⁻¹ * Polynomial.X ^ d :
        Polynomial ℚ).natDegree = d := by
      apply Polynomial.natDegree_C_mul_X_pow
      exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero d)
    conv_lhs => rw [← hRdeg]
    apply OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
    · filter_upwards with T
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      positivity
    · have hev := OAI.QuarticPowerFree.coordinateHilbert_eventually
        (⊥ : Ideal (Poly d))
      have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (Poly d))) :=
        (Ideal.Quotient.mk_bijective_iff_eq_bot _ |>.mpr rfl).1
      have hcomp : MvPolynomial.aeval
            (fun a : Fin d => Ideal.Quotient.mk (⊥ : Ideal (Poly d))
              (MvPolynomial.X a))
          = (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (Poly d))).comp
            (MvPolynomial.aeval MvPolynomial.X) := by
        apply MvPolynomial.algHom_ext
        intro a
        simp only [MvPolynomial.aeval_X, AlgHom.comp_apply,
          Ideal.Quotient.mkₐ_eq_mk]
      have hid2 : MvPolynomial.aeval (MvPolynomial.X : Fin d → Poly d)
          = AlgHom.id ℂ (Poly d) := MvPolynomial.aeval_X_left
      have hid : AlgebraicIndependent ℂ (fun a : Fin d =>
          Ideal.Quotient.mk (⊥ : Ideal (Poly d)) (MvPolynomial.X a)) := by
        show Function.Injective (MvPolynomial.aeval _)
        rw [hcomp, hid2, AlgHom.comp_id]
        have hfn : ⇑(Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (Poly d)))
            = ⇑(Ideal.Quotient.mk (⊥ : Ideal (Poly d))) :=
          Ideal.Quotient.mkₐ_eq_mk ℂ _
        rw [hfn]
        exact hinj
      filter_upwards [hev] with T hT
      have hcho := OAI.QuarticPowerFree.independent_coordinates_hilbert_lower
        (⊥ : Ideal (Poly d)) (id : Fin d → Fin d) hid T
      have hcast : ((Polynomial.C ((d.factorial : ℚ))⁻¹ * Polynomial.X ^ d :
          Polynomial ℚ).eval (T : ℚ)) ≤ (((T + d).choose d : ℕ) : ℚ) := by
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        have hposM : (0 : ℚ) < (d.factorial : ℚ) * (T.factorial : ℚ) := by
          apply mul_pos <;> exact_mod_cast Nat.factorial_pos _
        have hTd : d ≤ T + d := Nat.le_add_left _ _
        have hmul : ((T + d).choose d : ℚ) * ((d.factorial : ℚ) * (T.factorial : ℚ))
            = ((T + d).factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hTd
          rw [show T + d - d = T by omega, mul_assoc] at h
          exact_mod_cast h
        have hchoose : ((T + d).choose d : ℚ)
            = ((T + d).factorial : ℚ) / ((d.factorial : ℚ) * (T.factorial : ℚ)) := by
          rw [eq_div_iff (ne_of_gt hposM)]
          exact hmul
        have hfact : ((T + d).factorial : ℚ)
            = (T.factorial : ℚ) * ∏ i ∈ Finset.range d, ((T : ℚ) + 1 + i) := by
          have h1 : ∏ i ∈ Finset.range (T + d), ((i : ℚ) + 1)
              = ((T + d).factorial : ℚ) := by
            exact_mod_cast Finset.prod_range_add_one_eq_factorial (T + d)
          have h2 : ∏ i ∈ Finset.range T, ((i : ℚ) + 1)
              = (T.factorial : ℚ) := by
            exact_mod_cast Finset.prod_range_add_one_eq_factorial T
          rw [← h2, ← h1, Finset.prod_range_add (fun i : ℕ => ((i : ℚ) + 1)) T d]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          push_cast
          ring
        have hprod : ((T : ℚ)) ^ d
            ≤ ∏ i ∈ Finset.range d, ((T : ℚ) + 1 + i) := by
          calc ((T : ℚ)) ^ d = ∏ _i ∈ Finset.range d, (T : ℚ) := by
                rw [Finset.prod_const, Finset.card_range]
            _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
                (fun i _ => by
                  have h1 : (0 : ℚ) ≤ 1 + ((i : ℕ) : ℚ) := by positivity
                  have h2 : (T : ℚ) + (1 + ((i : ℕ) : ℚ))
                      = (T : ℚ) + 1 + ((i : ℕ) : ℚ) := by ring
                  rw [← h2]
                  exact le_add_of_nonneg_right h1)
        rw [hchoose, le_div_iff₀ hposM]
        have hne : ((d.factorial : ℚ)) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero d
        have hsimp : ((d.factorial : ℚ))⁻¹ * (T : ℚ) ^ d
            * ((d.factorial : ℚ) * T.factorial)
            = (T : ℚ) ^ d * T.factorial := by
          calc ((d.factorial : ℚ))⁻¹ * (T : ℚ) ^ d
                * ((d.factorial : ℚ) * T.factorial)
              = ((d.factorial : ℚ))⁻¹ * (d.factorial : ℚ)
                * ((T : ℚ) ^ d * T.factorial) := by ring
            _ = (T : ℚ) ^ d * T.factorial := by
                rw [inv_mul_cancel₀ hne, one_mul]
        rw [hsimp, hfact, mul_comm ((T : ℚ) ^ d) (T.factorial)]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      exact le_trans hcast (le_trans (by exact_mod_cast hcho) (le_of_eq hT))
noncomputable def pairDeriv (f : Poly d) : PairPoly d :=
  ∑ j : Fin d, MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j f) *
    (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))
theorem eval_pairDeriv (f : Poly d) (x y : Point d) :
    MvPolynomial.eval (pairPt x y) (pairDeriv f) = differential f y (y - x) := by
  unfold pairDeriv differential
  rw [MvPolynomial.eval_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp : (pairPt x y ∘ Sum.inr) = y := rfl
  have hinr : pairPt x y (Sum.inr j) = y j := rfl
  have hinl : pairPt x y (Sum.inl j) = x j := rfl
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_rename, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_X, hcomp, hinr, hinl,
    ← MvPolynomial.aeval_eq_eval, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.sub_apply, smul_eq_mul]
noncomputable def pairDerivSrc (f : Poly d) : PairPoly d :=
  ∑ j : Fin d, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv j f) *
    (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl j))
theorem eval_pairDerivSrc (f : Poly d) (x y : Point d) :
    MvPolynomial.eval (pairPt x y) (pairDerivSrc f) = differential f x (y - x) := by
  unfold pairDerivSrc differential
  rw [MvPolynomial.eval_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp : (pairPt x y ∘ Sum.inl) = x := rfl
  have hinr : pairPt x y (Sum.inr j) = y j := rfl
  have hinl : pairPt x y (Sum.inl j) = x j := rfl
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_rename, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_X, hcomp, hinr, hinl,
    ← MvPolynomial.aeval_eq_eval, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.sub_apply, smul_eq_mul]
theorem differential_add (f g : Poly d) (x v : Point d) :
    differential (f + g) x v = differential f x v + differential g x v := by
  simp only [differential, LinearMap.sum_apply,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.map_add _ f g, map_add, add_smul, LinearMap.add_apply]
theorem differential_mul (a b : Poly d) (x v : Point d) :
    differential (a * b) x v
      = MvPolynomial.aeval x a • differential b x v
        + MvPolynomial.aeval x b • differential a x v := by
  simp only [differential, LinearMap.sum_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.pderiv_mul, map_add, add_smul]
  simp only [map_mul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring
set_option maxHeartbeats 1000000 in
theorem exists_diffNonzero (Z : AffineVariety d) (m : ℕ)
    (hZ : Z.IsIrreducible) (hdim : Z.dimension = m) (hlt : m < d)
    (hne : Z.points.Nonempty) :
    ∃ x0 ∈ Z.points, ∃ f0 ∈ Z.ideal, differential f0 x0 ≠ 0 := by
  classical
  have hdim' : OAI.QuarticPowerFree.affineDimension Z.ideal = m := hdim
  have htop : Z.ideal ≠ ⊤ := by
    intro htop
    have hempty : Z.points = ∅ := by
      rw [AffineVariety.points, htop, MvPolynomial.zeroLocus_top]
      rfl
    exact hne.ne_empty hempty
  have hbot : Z.ideal ≠ ⊥ := by
    intro hbot
    rw [hbot] at hdim'
    rw [affineDimension_bot] at hdim'
    omega
  have hex : ∃ g ∈ Z.ideal, g ≠ 0 := by
    by_contra hc
    apply hbot
    rw [eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    by_contra hne2
    exact hc ⟨g, hg, hne2⟩
  have hexn : ∃ n, ∃ g ∈ Z.ideal, g ≠ 0 ∧ g.totalDegree = n := by
    obtain ⟨g, hg, hg0⟩ := hex
    exact ⟨g.totalDegree, g, hg, hg0, rfl⟩
  obtain ⟨g, hgI, hg0, hgn⟩ := Nat.find_spec hexn
  have hmin : ∀ g' ∈ Z.ideal, g' ≠ 0 → Nat.find hexn ≤ g'.totalDegree := fun g' hg' hne' =>
    Nat.find_min' hexn ⟨g', hg', hne', rfl⟩
  have hconst : ∀ c : ℂ, MvPolynomial.C c ∈ Z.ideal → c = 0 := by
    intro c hc
    by_contra hcc
    have h1mem : (1 : Poly d) ∈ Z.ideal := by
      have hmem : MvPolynomial.C c⁻¹ • MvPolynomial.C c ∈ Z.ideal :=
        Submodule.smul_mem _ _ hc
      rwa [smul_eq_mul, ← map_mul, inv_mul_cancel₀ hcc, map_one] at hmem
    have hle : Ideal.span ({1} : Set (Poly d)) ≤ Z.ideal :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1mem)
    rw [Ideal.span_singleton_one] at hle
    exact htop (top_unique hle)
  have hdeg0 : g.totalDegree ≠ 0 := by
    intro hz
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz
    rw [hz] at hgI
    have hc0 : g.coeff 0 = 0 := hconst _ hgI
    rw [hz, hc0] at hg0
    exact hg0 (by simp)
  have hpart0 : ∃ j, MvPolynomial.pderiv j g ≠ 0 := by
    by_contra hc
    apply hdeg0
    apply totalDegree_eq_zero_of_pderiv_eq_zero
    intro j
    by_contra hj
    exact hc ⟨j, hj⟩
  have hpartout : ∃ j, MvPolynomial.pderiv j g ∉ Z.ideal := by
    by_contra hc
    obtain ⟨j0, hj0⟩ := hpart0
    have hmem : MvPolynomial.pderiv j0 g ∈ Z.ideal := by
      by_contra hmem
      exact hc ⟨j0, hmem⟩
    have hlt' := totalDegree_pderiv_lt g j0 hj0
    have hle := hmin _ hmem hj0
    omega
  obtain ⟨j, hjout⟩ := hpartout
  have hvan : MvPolynomial.pderiv j g ∉ MvPolynomial.vanishingIdeal ℂ Z.points := by
    rw [AffineVariety.vanishingIdeal_points]
    exact hjout
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hvan
  have hex2 : ∃ x0 ∈ Z.points,
      MvPolynomial.aeval x0 (MvPolynomial.pderiv j g) ≠ 0 := by
    by_contra hc2
    apply hvan
    intro x hx
    by_contra hne2
    exact hc2 ⟨x, hx, hne2⟩
  obtain ⟨x0, hx0, hx0ne⟩ := hex2
  refine ⟨x0, hx0, g, hgI, ?_⟩
  intro hzero
  apply hx0ne
  have hval : differential g x0 (Pi.single j 1)
      = MvPolynomial.aeval x0 (MvPolynomial.pderiv j g) := by
    have hsum : ∀ i : Fin d, (MvPolynomial.aeval x0 (MvPolynomial.pderiv i g))
          • ((LinearMap.proj i : (Point d) →ₗ[ℂ] ℂ)) (Pi.single j 1 : Point d)
        = if i = j then MvPolynomial.aeval x0 (MvPolynomial.pderiv j g) else 0 := by
      intro i
      rw [LinearMap.proj_apply]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        simp
      · rw [if_neg hij]
        simp [hij]
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, hsum]
    rw [Finset.sum_eq_single j (fun b _ hbj => by rw [if_neg hbj])
      (fun hcon => by simp at hcon)]
    simp
  rw [hzero, LinearMap.zero_apply] at hval
  exact hval.symm
set_option maxHeartbeats 1000000 in
theorem perW (Z : AffineVariety d) (x0 : Point d) (hx0 : x0 ∈ Z.points)
    (W : AffineVariety d) :
    ForGeneralPair W Z (fun x y => y - x ∉ Z.tangentSpace y) ∨
      W.points ⊆ ↑(AffineSubspace.mk' x0 (Z.tangentSpace x0)) := by
  classical
  have hFG : Z.ideal.FG := Ideal.fg_of_isNoetherianRing Z.ideal
  obtain ⟨s, hs⟩ := hFG
  by_cases hex : ∃ x ∈ W.points, ∃ y ∈ Z.points, ∃ k ∈ s,
      MvPolynomial.eval (pairPt x y) (pairDeriv k) ≠ 0
  · obtain ⟨x, hx, y, hy, k, hks, hne⟩ := hex
    refine Or.inl ⟨pairDeriv k, ⟨x, hx, y, hy, hne⟩, ?_⟩
    intro x' hx' y' hy' hne'
    rw [eval_pairDeriv] at hne'
    intro hmem
    have hkmem : k ∈ Z.ideal := by
      have hks' : k ∈ Ideal.span (↑s : Set (Poly d)) := Ideal.subset_span hks
      rwa [hs] at hks'
    have hsub : Z.tangentSpace y' ≤ LinearMap.ker (differential k y') := by
      have hle := iInf_le (fun f : ↥Z.ideal => LinearMap.ker (differential ↑f y'))
        ⟨k, hkmem⟩
      show (⨅ f : ↥Z.ideal, LinearMap.ker (differential ↑f y')) ≤ _
      exact hle
    exact hne' (LinearMap.mem_ker.mp (hsub hmem))
  · have hall : ∀ x ∈ W.points, ∀ y ∈ Z.points, ∀ k ∈ s,
        MvPolynomial.eval (pairPt x y) (pairDeriv k) = 0 := by
      intro x hx y hy k hks
      by_contra hne2
      exact hex ⟨x, hx, y, hy, k, hks, hne2⟩
    refine Or.inr ?_
    intro w hw
    have hmem : w ∈ AffineSubspace.mk' x0 (Z.tangentSpace x0) := by
      rw [AffineSubspace.mem_mk']
      have hvsub : w -ᵥ x0 = w - x0 := rfl
      rw [hvsub]
      show (w - x0) ∈ (⨅ f : ↥Z.ideal, LinearMap.ker (differential ↑f x0))
      rw [Submodule.mem_iInf]
      intro f
      rw [LinearMap.mem_ker]
      set v : Point d := w - x0 with hv
      have hvan : ∀ f ∈ Ideal.span (↑s : Set (Poly d)),
          MvPolynomial.aeval x0 f = 0 := by
        intro f hf
        rw [hs] at hf
        have hmemI : f ∈ MvPolynomial.vanishingIdeal ℂ Z.points := by
          rw [AffineVariety.vanishingIdeal_points]
          exact hf
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hmemI
        exact hmemI x0 hx0
      have hfi : f.val ∈ Ideal.span (↑s : Set (Poly d)) := by
        rw [hs]
        exact f.property
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hfi
      · intro x hx
        have h0 := hall w hw x0 hx0 x (Finset.mem_coe.mp hx)
        rw [eval_pairDeriv] at h0
        have hvv : v = -(x0 - w) := by rw [hv]; abel
        rw [hvv, map_neg, h0, neg_zero]
      · simp [differential]
      · intro x y hx hy ihx ihy
        rw [differential_add, ihx, ihy, add_zero]
      · intro a x hx ih
        have hxvan := hvan x hx
        rw [smul_eq_mul, differential_mul, ih, hxvan]
        simp
    exact hmem
set_option maxHeartbeats 1000000 in
theorem perW_source (Z : AffineVariety d) (x0 : Point d) (hx0 : x0 ∈ Z.points)
    (W : AffineVariety d) :
    ForGeneralPair Z W (fun x y => y - x ∉ Z.tangentSpace x) ∨
      W.points ⊆ ↑(AffineSubspace.mk' x0 (Z.tangentSpace x0)) := by
  classical
  have hFG : Z.ideal.FG := Ideal.fg_of_isNoetherianRing Z.ideal
  obtain ⟨s, hs⟩ := hFG
  by_cases hex : ∃ x ∈ Z.points, ∃ y ∈ W.points, ∃ k ∈ s,
      MvPolynomial.eval (pairPt x y) (pairDerivSrc k) ≠ 0
  · obtain ⟨x, hx, y, hy, k, hks, hne⟩ := hex
    refine Or.inl ⟨pairDerivSrc k, ⟨x, hx, y, hy, hne⟩, ?_⟩
    intro x' hx' y' hy' hne'
    rw [eval_pairDerivSrc] at hne'
    intro hmem
    have hkmem : k ∈ Z.ideal := by
      have hks' : k ∈ Ideal.span (↑s : Set (Poly d)) := Ideal.subset_span hks
      rwa [hs] at hks'
    have hsub : Z.tangentSpace x' ≤ LinearMap.ker (differential k x') := by
      have hle2 := iInf_le
        (fun f : ↥Z.ideal => LinearMap.ker (differential ↑f x')) ⟨k, hkmem⟩
      show (⨅ f : ↥Z.ideal, LinearMap.ker (differential ↑f x')) ≤ _
      exact hle2
    exact hne' (LinearMap.mem_ker.mp (hsub hmem))
  · have hall : ∀ x ∈ Z.points, ∀ y ∈ W.points, ∀ k ∈ s,
        MvPolynomial.eval (pairPt x y) (pairDerivSrc k) = 0 := by
      intro x hx y hy k hks
      by_contra hne2
      exact hex ⟨x, hx, y, hy, k, hks, hne2⟩
    refine Or.inr ?_
    intro w hw
    have hmem : w ∈ AffineSubspace.mk' x0 (Z.tangentSpace x0) := by
      rw [AffineSubspace.mem_mk']
      have hvsub : w -ᵥ x0 = w - x0 := rfl
      rw [hvsub]
      show (w - x0) ∈ (⨅ f : ↥Z.ideal, LinearMap.ker (differential ↑f x0))
      rw [Submodule.mem_iInf]
      intro f
      rw [LinearMap.mem_ker]
      have hvan : ∀ f ∈ Ideal.span (↑s : Set (Poly d)),
          MvPolynomial.aeval x0 f = 0 := by
        intro f hf
        rw [hs] at hf
        have hmemI : f ∈ MvPolynomial.vanishingIdeal ℂ Z.points := by
          rw [AffineVariety.vanishingIdeal_points]
          exact hf
        rw [MvPolynomial.mem_vanishingIdeal_iff] at hmemI
        exact hmemI x0 hx0
      have hfi : f.val ∈ Ideal.span (↑s : Set (Poly d)) := by
        rw [hs]
        exact f.property
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hfi
      · intro g hg
        have h0 := hall x0 hx0 w hw g (Finset.mem_coe.mp hg)
        rwa [eval_pairDerivSrc] at h0
      · simp [differential]
      · intro x y hx hy ihx ihy
        rw [differential_add, ihx, ihy, add_zero]
      · intro a x hx ih
        have hxvan := hvan x hx
        rw [smul_eq_mul, differential_mul, ih, hxvan]
        simp
    exact hmem
end GeoTangent
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.TripleDefs
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : ℕ}
def radialMapDegree (p : Point d) (Y : AffineVariety d) : ℕ :=
  if h : ∃ r, GenericallyFiniteRadialDegree p Y r then Nat.find h else 0
def CurveTripleValid (p : Point 3) (Y₁ Y₂ Y₃ : AffineVariety 3) : Prop :=
  radialImage p Y₁ = radialImage p Y₂ ∧ radialImage p Y₁ = radialImage p Y₃ ∧
  (radialImage p Y₁).dimension = 1 ∧ 2 ≤ (radialImage p Y₁).degree ∧
  (∀ Y ∈ ({Y₁, Y₂, Y₃} : Finset (AffineVariety 3)), Y.multiplicity p ≤ Y.degree / 2) ∧
  ∀ Y ∈ ({Y₁, Y₂, Y₃} : Finset (AffineVariety 3)),
    ((if Y₁ = Y then 1 else 0) + (if Y₂ = Y then 1 else 0) + (if Y₃ = Y then 1 else 0) : ℕ) ≤
      radialMapDegree p Y
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.TripleCore
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem residual_map_degree_half (t δ : ℕ) (ht : 2 * δ ≤ t) :
    (t : ℝ) / 2 ≤ ((t - δ : ℕ) : ℝ) := by
  have hnat : t ≤ 2 * (t - δ) := by omega
  have hreal : (t : ℝ) ≤ 2 * ((t - δ : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith
theorem residual_branch_degree_lower (D e μ : ℝ) (t δ : ℕ) (he : 0 ≤ e)
    (ht : 2 * δ ≤ t) (hdegree : D / 2 ≤ (t : ℝ) * e)
    (hbranches : ((t - δ : ℕ) : ℝ) ≤ μ) :
    D ≤ 4 * e * μ := by
  have hhalf : (t : ℝ) / 2 ≤ μ := (residual_map_degree_half t δ ht).trans hbranches
  have hmul := mul_le_mul_of_nonneg_right hhalf he
  nlinarith
theorem inverse_square_sum_of_multiplicity_budget {α : Type*}
    (Pc : Finset α) (e μ ν : α → ℝ) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B)
    (he : ∀ p ∈ Pc, 0 < e p)
    (hμ : ∀ p ∈ Pc, 0 ≤ μ p) (hν : ∀ p ∈ Pc, 0 ≤ ν p)
    (hlowerμ : ∀ p ∈ Pc, A ≤ 4 * e p * μ p)
    (hlowerν : ∀ p ∈ Pc, B ≤ 4 * e p * ν p)
    (hbudget : ∑ p ∈ Pc, μ p * ν p ≤ C * A * B) :
    ∑ p ∈ Pc, (e p)⁻¹ ^ 2 ≤ 16 * C := by
  have hterm : ∀ p ∈ Pc, (e p)⁻¹ ^ 2 * (A * B) ≤ 16 * (μ p * ν p) := by
    intro p hp
    have hpμ := hμ p hp
    have hpν := hν p hp
    have hpe := he p hp
    have hprod : A * B ≤ (4 * e p * μ p) * (4 * e p * ν p) :=
      mul_le_mul (hlowerμ p hp) (hlowerν p hp) hB.le (by positivity)
    have hinv : (e p)⁻¹ ^ 2 * (e p) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hpe.ne']
      norm_num
    calc
      (e p)⁻¹ ^ 2 * (A * B) ≤
          (e p)⁻¹ ^ 2 * ((4 * e p * μ p) * (4 * e p * ν p)) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = 16 * ((e p)⁻¹ ^ 2 * (e p) ^ 2) * (μ p * ν p) := by ring
      _ = 16 * (μ p * ν p) := by rw [hinv]; ring
  have hsum : (∑ p ∈ Pc, (e p)⁻¹ ^ 2) * (A * B) ≤ (16 * C) * (A * B) := by
    calc
      (∑ p ∈ Pc, (e p)⁻¹ ^ 2) * (A * B) =
          ∑ p ∈ Pc, (e p)⁻¹ ^ 2 * (A * B) := Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ Pc, 16 * (μ p * ν p) := Finset.sum_le_sum hterm
      _ = 16 * ∑ p ∈ Pc, μ p * ν p := (Finset.mul_sum _ _ _).symm
      _ ≤ 16 * (C * A * B) := mul_le_mul_of_nonneg_left hbudget (by norm_num)
      _ = (16 * C) * (A * B) := by ring
  exact (mul_le_mul_iff_of_pos_right (mul_pos hA hB)).mp hsum
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.PerspectiveCentersGeometry
noncomputable section
namespace DistinctDistances.TrackD
open scoped Classical
noncomputable section
variable {d : ℕ}
theorem complex_pair_line_dimension (p q : Point d) (hpq : p ≠ q) :
    Module.finrank ℂ (affineSpan ℂ {p, q}).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  apply finrank_span_singleton
  exact fun h => hpq (vsub_eq_zero_iff_eq.mp h)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.TripleViewpoint
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem ForGeneralPoint.avoid_flat {X : AffineVariety d}
    (F : AffineSubspace ℂ (Point d)) (hproper : ¬ X.points ⊆ F) :
    ForGeneralPoint X (fun v => v ∉ F) := by
  obtain ⟨a, ha, haF⟩ := Set.not_subset.mp hproper
  by_cases hF : (F : Set (Point d)).Nonempty
  · obtain ⟨b, hb⟩ := hF
    have hab : a - b ∉ F.direction := by
      intro h
      exact haF ((AffineSubspace.vsub_right_mem_direction_iff_mem hb a).mp h)
    obtain ⟨lam, hlam, hmap⟩ := F.direction.exists_dual_map_eq_bot_of_notMem hab inferInstance
    refine ⟨covectorPoly lam b, ⟨a, ha, ?_⟩, ?_⟩
    · rw [eval_covectorPoly]
      exact hlam
    · intro v hv hpoly hvF
      have hvmem : lam (v - b) ∈ F.direction.map lam :=
        Submodule.mem_map.mpr ⟨v - b, AffineSubspace.vsub_mem_direction hvF hb, rfl⟩
      have hzero : lam (v - b) = 0 := by simpa [hmap] using hvmem
      exact hpoly (by rw [eval_covectorPoly]; exact hzero)
  · have hempty : (F : Set (Point d)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    refine ⟨1, ⟨a, ha, by simp⟩, ?_⟩
    intro v hv hpoly hvF
    change v ∈ (F : Set (Point d)) at hvF
    rw [hempty] at hvF
    simpa using hvF
theorem ForGeneralPoint.finset_all {ι : Type*} {X : AffineVariety d}
    (hX : X.IsIrreducible) (hne : X.points.Nonempty) (I : Finset ι)
    (Q : ι → Point d → Prop) (hI : ∀ i ∈ I, ForGeneralPoint X (Q i)) :
    ForGeneralPoint X (fun v => ∀ i ∈ I, Q i v) := by
  classical
  revert hI
  induction I using Finset.induction_on with
  | empty =>
      intro hI
      obtain ⟨v, hv⟩ := hne
      exact ⟨1, ⟨v, hv, by simp⟩, by simp⟩
  | @insert i I hi ih =>
      intro hI
      have hhead := hI i (Finset.mem_insert_self i I)
      have htail := ih (fun j hj => hI j (Finset.mem_insert_of_mem hj))
      apply (hhead.and hX htail).mono
      intro v hv h j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h.1
      · exact h.2 j hj
theorem equal_radial_directions_center_on_line
    (v p q : Point d) (hp : p ≠ v) (hq : q ≠ v) (hpq : p ≠ q)
    (heq : radialProjection v p hp = radialProjection v q hq) :
    v ∈ affineSpan ℂ {p, q} := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ (p - v) (q - v)
    (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hq)).mp heq
  have ha1 : a ≠ 1 := by
    intro h
    rw [h, one_smul] at ha
    have hqp : q = p := by
      have h := congrArg (fun w : Point d => w + v) ha
      simpa using h
    exact hpq hqp.symm
  have hden : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hform : (-((a - 1)⁻¹)) • (p - q) + q = v := by
    ext i
    have h := congrFun ha i
    change a * (q i - v i) = p i - v i at h
    change -((a - 1)⁻¹) * (p i - q i) + q i = v i
    field_simp [hden]
    linear_combination h
  have hmem := (affineSpan ℂ {p, q}).smul_vsub_vadd_mem' (-((a - 1)⁻¹))
    (left_mem_affineSpan_pair ℂ p q) (right_mem_affineSpan_pair ℂ p q)
    (right_mem_affineSpan_pair ℂ p q)
  have hmem' : (-((a - 1)⁻¹)) • (p - q) + q ∈ affineSpan ℂ {p, q} := hmem
  rw [hform] at hmem'
  exact hmem'
theorem general_viewpoint_centers_separated (X : AffineVariety 3)
    (hX : X.IsIrreducible) (hne : X.points.Nonempty)
    (hproper : ∀ L : AffineSubspace ℂ (Point 3), Module.finrank ℂ L.direction = 1 →
      ¬ X.points ⊆ L) (Pc : Finset (Point 3)) :
    ForGeneralPoint X (fun v =>
      (∀ p ∈ Pc, v ≠ p) ∧ ∀ p ∈ Pc, ∀ q ∈ Pc, p ≠ q →
        ∀ (hp : p ≠ v) (hq : q ≠ v), radialProjection v p hp ≠ radialProjection v q hq) := by
  let u : Point 3 := Pi.single (0 : Fin 3) 1
  have hu : u ≠ 0 := by
    intro h
    have hi := congrFun h (0 : Fin 3)
    simpa [u] using hi
  let axis (p : Point 3) : AffineSubspace ℂ (Point 3) := AffineSubspace.mk' p (ℂ ∙ u)
  have haxis : ∀ p, Module.finrank ℂ (axis p).direction = 1 := by
    intro p
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton hu
  have hpoints := ForGeneralPoint.finset_all hX hne Pc
    (fun p v => v ∉ axis p) (fun p hp => ForGeneralPoint.avoid_flat (axis p) (hproper _ (haxis p)))
  let pairs := (Pc ×ˢ Pc).filter (fun pq => pq.1 ≠ pq.2)
  have hpair := ForGeneralPoint.finset_all hX hne pairs
    (fun pq v => v ∉ affineSpan ℂ {pq.1, pq.2}) (by
      intro pq hpq
      apply ForGeneralPoint.avoid_flat
      exact hproper _ (complex_pair_line_dimension pq.1 pq.2 (Finset.mem_filter.mp hpq).2))
  apply (hpoints.and hX hpair).mono
  intro v hv h
  constructor
  · intro p hp hEq
    subst v
    exact h.1 p hp (AffineSubspace.self_mem_mk' _ _)
  · intro p hp q hq hpq hpv hqv heq
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    exact h.2 (p, q) hmem (equal_radial_directions_center_on_line v p q hpv hqv hpq heq)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackB.TangentLineSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def lineRestriction {n : ℕ} (p v : Point n) : Poly n →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X)
theorem eval_lineRestriction {n : ℕ} (p v : Point n) (t : ℂ) (f : Poly n) :
    Polynomial.eval t (lineRestriction p v f) = MvPolynomial.aeval (p + t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [lineRestriction]
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
      rw [map_mul, Polynomial.eval_mul, hf]
      simp only [lineRestriction, MvPolynomial.aeval_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        map_mul, MvPolynomial.aeval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
theorem coeff_zero_lineRestriction {n : ℕ} (p v : Point n) (f : Poly n) :
    (lineRestriction p v f).coeff 0 = MvPolynomial.aeval p f := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simpa using eval_lineRestriction p v 0 f
theorem differential_add {n : ℕ} (f g : Poly n) (p v : Point n) :
    differential (f + g) p v = differential f p v + differential g p v := by
  simp [differential, LinearMap.sum_apply, LinearMap.smul_apply, add_mul,
    Finset.sum_add_distrib]
theorem differential_mul_X {n : ℕ} (f : Poly n) (i : Fin n) (p v : Point n) :
    differential (f * MvPolynomial.X i) p v =
      p i * differential f p v + MvPolynomial.aeval p f * v i := by
  classical
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    ring
  · simp [Pi.single_apply]
theorem coeff_one_lineRestriction {n : ℕ} (p v : Point n) (f : Poly n) :
    (lineRestriction p v f).coeff 1 = differential f p v := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [lineRestriction, differential, LinearMap.sum_apply]
  | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg, differential_add]
  | mul_X f i hf =>
      rw [map_mul, Polynomial.mul_coeff_one, coeff_zero_lineRestriction, hf]
      simp [lineRestriction, differential_mul_X] <;> ring
theorem line_direction_mem_tangent {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hline : ∀ t : ℂ, p + t • v ∈ V.points) : v ∈ V.tangentSpace p := by
  change v ∈ ⨅ f : V.ideal, LinearMap.ker (differential f.val p)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro f
  have hz : lineRestriction p v f.val = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hall : {t : ℂ | Polynomial.IsRoot (lineRestriction p v f.val) t} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      change Polynomial.eval t (lineRestriction p v f.val) = 0
      rw [eval_lineRestriction]
      exact hline t f.val f.property
    rw [hall]
    exact Set.infinite_univ
  rw [← coeff_one_lineRestriction, hz, Polynomial.coeff_zero]
theorem zero_mem_projective_cone {n : ℕ} (T : Set (ProjectivePoint n))
    (hT : T.Nonempty) : (0 : Point n) ∈ (ProjectiveVariety.closure T).affineCone.points := by
  obtain ⟨p, hp⟩ := hT
  intro f hf
  have hpoly : lineRestriction 0 p.rep f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := ({(0 : ℂ)} : Set ℂ)ᶜ)
      ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have htv : t • p.rep ≠ 0 := smul_ne_zero ht0 p.rep_nonzero
    have heq : Projectivization.mk ℂ (t • p.rep) htv = p := by
      calc
        _ = Projectivization.mk ℂ p.rep p.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' ℂ (t • p.rep) p.rep htv p.rep_nonzero).2 ⟨t, rfl⟩
        _ = p := p.mk_rep
    change Polynomial.eval t (lineRestriction 0 p.rep f) = 0
    rw [eval_lineRestriction, zero_add]
    exact hf (t • p.rep) ⟨htv, heq.symm ▸ hp⟩
  have hz := congrArg (Polynomial.eval (0 : ℂ)) hpoly
  simpa only [eval_lineRestriction, zero_smul, zero_add, Polynomial.eval_zero] using hz
theorem parameterValue_smul {e : ℕ} (t : ℂ) (w : Point (e + e)) :
    parameterValue (t • w) = t ^ 2 * parameterValue w := by
  simp only [parameterValue, covectorOfPoint, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, firstPoint, secondPoint,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem parameterQuadric_mk {e : ℕ} (w : Point (e + e)) (hw : w ≠ 0)
    (hq : parameterValue w = 0) : Projectivization.mk ℂ w hw ∈ parameterQuadric e := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  have hrep : (Projectivization.mk ℂ w hw).rep = (u : ℂ) • w := by
    simpa only [Units.smul_def] using hu.symm
  change parameterValue (Projectivization.mk ℂ w hw).rep = 0
  rw [hrep, parameterValue_smul, hq, mul_zero]
theorem covector_point_inverse {e : ℕ} (f : Module.Dual ℂ (Point e)) :
    covectorOfPoint (pointOfCovector f) = f := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : Fin e, v i • Pi.single i 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hv]
  simp [covectorOfPoint, pointOfCovector, Pi.single_apply]
theorem point_covector_inverse {e : ℕ} (v : Point e) :
    pointOfCovector (covectorOfPoint v) = v := by
  ext i
  simp [pointOfCovector, covectorOfPoint, Pi.single_apply]
theorem joinPoints_eta {n m : ℕ} (w : Point (n + m)) :
    joinPoints (firstPoint w) (secondPoint w) = w := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j; simp [joinPoints, firstPoint]
  · intro j; simp [joinPoints, secondPoint]
theorem joinPoints_add {n m : ℕ} (v w : Point n) (y z : Point m) :
    joinPoints (v + w) (y + z) = joinPoints v y + joinPoints w z := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [joinPoints]
theorem joinPoints_smul {n m : ℕ} (t : ℂ) (v : Point n) (y : Point m) :
    joinPoints (t • v) (t • y) = t • joinPoints v y := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [joinPoints]
theorem pointOfCovector_add {e : ℕ} (f g : Module.Dual ℂ (Point e)) :
    pointOfCovector (f + g) = pointOfCovector f + pointOfCovector g := by
  rfl
theorem pointOfCovector_smul {e : ℕ} (t : ℂ) (f : Module.Dual ℂ (Point e)) :
    pointOfCovector (t • f) = t • pointOfCovector f := by
  rfl
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.PolynomialImageSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
def polynomialProjectiveImage {n m : ℕ} (X : AffineVariety n) (g : Poly n)
    (F : Fin m → Poly n) : Set (ProjectivePoint m) :=
  {p | ∃ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 ∧
    ∃ hF : (fun i => MvPolynomial.aeval x (F i)) ≠ 0,
      Projectivization.mk ℂ (fun i => MvPolynomial.aeval x (F i)) hF = p}
def polynomialProjectiveFiber {n m : ℕ} (X : AffineVariety n) (g : Poly n)
    (F : Fin m → Poly n) (p : ProjectivePoint m) : Set (Point n) :=
  {x | x ∈ X.points ∧ MvPolynomial.aeval x g ≠ 0 ∧
    ∃ hF : (fun i => MvPolynomial.aeval x (F i)) ≠ 0,
      Projectivization.mk ℂ (fun i => MvPolynomial.aeval x (F i)) hF = p}
def scalarPolynomialPullback {n m : ℕ} (F : Fin m → Poly n) :
    Poly m →ₐ[ℂ] Polynomial (Poly n) :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (F i))
theorem eval_scalarPolynomialPullback {n m : ℕ} (F : Fin m → Poly n)
    (x : Point n) (t : ℂ) (f : Poly m) :
    ((scalarPolynomialPullback F f).map (MvPolynomial.aeval x).toRingHom).eval t =
      MvPolynomial.aeval (t • (fun i => MvPolynomial.aeval x (F i))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scalarPolynomialPullback]
  | add f h hf hh => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hh]
  | mul_X f i hf =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf]
      simp only [scalarPolynomialPullback, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, map_mul, MvPolynomial.aeval_X, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] <;> ring
theorem principal_open_vanishing {n : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (g f : Poly n) (hg : g ∉ X.ideal)
    (hf : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 → MvPolynomial.aeval x f = 0) :
    f ∈ X.ideal := by
  have hgf : g * f ∈ X.ideal := by
    rw [← X.vanishingIdeal_points]
    intro x hx
    rw [map_mul]
    by_cases hzero : MvPolynomial.aeval x g = 0
    · rw [hzero, zero_mul]
    · rw [hf x hx hzero, mul_zero]
  exact (hX.mem_or_mem hgf).resolve_left hg
theorem polynomialProjectiveImage_irreducible {n m : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0) :
    (ProjectiveVariety.closure (polynomialProjectiveImage X g F)).IsIrreducible := by
  letI : X.ideal.IsPrime := hX
  let q : Poly n →+* Poly n ⧸ X.ideal := Ideal.Quotient.mk X.ideal
  let ψ : Poly m →+* Polynomial (Poly n ⧸ X.ideal) :=
    (Polynomial.mapRingHom q).comp (scalarPolynomialPullback F).toRingHom
  have hmem (f : Poly m) :
      f ∈ ProjectiveVariety.vanishingIdeal (polynomialProjectiveImage X g F) ↔ ψ f = 0 := by
    constructor
    · intro hf
      have hcoeff (k : ℕ) : (scalarPolynomialPullback F f).coeff k ∈ X.ideal := by
        apply principal_open_vanishing X hX g _ hg
        intro x hx hxg
        let P : Polynomial ℂ :=
          (scalarPolynomialPullback F f).map (MvPolynomial.aeval x).toRingHom
        have hP : P = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot
          apply Set.Infinite.mono (s := ({(0 : ℂ)} : Set ℂ)ᶜ)
            ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
          intro t ht
          have ht0 : t ≠ 0 := by simpa using ht
          let w : Point m := fun i => MvPolynomial.aeval x (F i)
          have hw : w ≠ 0 := hF x hx hxg
          have htw : t • w ≠ 0 := smul_ne_zero ht0 hw
          have heq : Projectivization.mk ℂ (t • w) htw = Projectivization.mk ℂ w hw :=
            (Projectivization.mk_eq_mk_iff' ℂ (t • w) w htw hw).2 ⟨t, rfl⟩
          have hp : Projectivization.mk ℂ w hw ∈ polynomialProjectiveImage X g F :=
            ⟨x, hx, hxg, hw, rfl⟩
          change P.eval t = 0
          rw [eval_scalarPolynomialPullback]
          exact hf (t • w) ⟨htw, heq.symm ▸ hp⟩
        have hz := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hP
        simpa [P] using hz
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      change ((scalarPolynomialPullback F f).map q).coeff k = 0
      rw [Polynomial.coeff_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcoeff k)
    · intro hf
      rintro w ⟨hw, hp⟩
      obtain ⟨x, hx, hxg, hv, he⟩ := hp
      let v : Point m := fun i => MvPolynomial.aeval x (F i)
      have hcoeff (k : ℕ) : (scalarPolynomialPullback F f).coeff k ∈ X.ideal := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hz := congrArg (fun Q : Polynomial (Poly n ⧸ X.ideal) => Q.coeff k) hf
        simpa [ψ, q] using hz
      have hP : (scalarPolynomialPullback F f).map (MvPolynomial.aeval x).toRingHom = 0 := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        exact hx _ (hcoeff k)
      have he' : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv := he.symm
      obtain ⟨t, ht⟩ :=
        (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp he'
      have hz := congrArg (Polynomial.eval t) hP
      simpa only [eval_scalarPolynomialPullback, Polynomial.eval_zero, ← ht] using hz
  have hker : ProjectiveVariety.vanishingIdeal (polynomialProjectiveImage X g F) =
      RingHom.ker ψ := by
    ext f
    exact hmem f
  change (ProjectiveVariety.vanishingIdeal (polynomialProjectiveImage X g F)).IsPrime
  rw [hker]
  exact RingHom.ker_isPrime ψ
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.AffineFlatGeometry
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def affineLinearPullback {n m : ℕ} (a : Point n) (φ : Point m →ₗ[ℂ] Point n) :
    Poly n →ₐ[ℂ] Poly m :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    ∑ j : Fin m, MvPolynomial.C (φ (Pi.single j 1) i) * MvPolynomial.X j)
theorem eval_affineLinearPullback {n m : ℕ} (a : Point n)
    (φ : Point m →ₗ[ℂ] Point n) (t : Point m) (f : Poly n) :
    MvPolynomial.aeval t (affineLinearPullback a φ f) =
      MvPolynomial.aeval (a + φ t) f := by
  have ht : (∑ j : Fin m, t j • Pi.single j (1 : ℂ)) = t := by
    simpa using (Pi.basisFun ℂ (Fin m)).sum_repr t
  have hφ (i : Fin n) : φ t i = ∑ j : Fin m, φ (Pi.single j 1) i * t j := by
    conv_lhs => rw [← ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [affineLinearPullback, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : Point n => MvPolynomial.aeval g f)
  funext i
  simp [hφ, Pi.add_apply]
theorem vanishingIdeal_affineLinearImage_prime {n m : ℕ} (a : Point n)
    (φ : Point m →ₗ[ℂ] Point n) :
    (MvPolynomial.vanishingIdeal ℂ {x | ∃ t : Point m, x = a + φ t}).IsPrime := by
  let ψ := affineLinearPullback a φ
  have hmem (f : Poly n) :
      f ∈ MvPolynomial.vanishingIdeal ℂ {x | ∃ t : Point m, x = a + φ t} ↔ ψ f = 0 := by
    constructor
    · intro hf
      apply MvPolynomial.funext
      intro t
      change MvPolynomial.aeval t (ψ f) = MvPolynomial.aeval t 0
      rw [eval_affineLinearPullback]
      simpa using hf (a + φ t) ⟨t, rfl⟩
    · intro hf x hx
      obtain ⟨t, rfl⟩ := hx
      have hz := congrArg (MvPolynomial.aeval t) hf
      simpa only [ψ, eval_affineLinearPullback, map_zero] using hz
  have hI : MvPolynomial.vanishingIdeal ℂ {x | ∃ t : Point m, x = a + φ t} =
      RingHom.ker ψ.toRingHom := by
    ext f
    exact hmem f
  rw [hI]
  exact RingHom.ker_isPrime _
theorem evaluationFlat_vanishingIdeal_prime {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (hp : p ∈ affineParameters e) :
    (MvPolynomial.vanishingIdeal ℂ (evaluationFlat C p)).IsPrime := by
  let v := firstPoint p.rep
  let y := covectorOfPoint (secondPoint p.rep)
  have hv : v ≠ 0 := hp.2
  have hy : y v = 0 := hp.1
  obtain ⟨D, hD, hDv⟩ := alternating_evaluation_surjective v hv y hy
  let z0 := C.decode.symm ⟨D, hD⟩
  have hz0 : z0 ∈ evaluationFlat C p := by
    change (C.decode z0).val v = y
    simpa [z0] using hDv
  let E : Point (skewDim e) →ₗ[ℂ] Module.Dual ℂ (Point e) :=
    (alternatingEvaluation v).comp C.decode.toLinearMap
  let K := LinearMap.ker E
  let b := Module.finBasis ℂ K
  let φ : Point (Module.finrank ℂ K) →ₗ[ℂ] Point (skewDim e) :=
    K.subtype.comp b.equivFun.symm.toLinearMap
  have hset : evaluationFlat C p =
      {z | ∃ t : Point (Module.finrank ℂ K), z = z0 + φ t} := by
    ext z
    constructor
    · intro hz
      have hEz : E z = y := hz
      have hE0 : E z0 = y := hz0
      have hk : z - z0 ∈ K := by
        rw [LinearMap.mem_ker, map_sub, hEz, hE0, sub_self]
      let k : K := ⟨z - z0, hk⟩
      refine ⟨b.equivFun k, ?_⟩
      have hφk : φ (b.equivFun k) = z - z0 := by simp [φ, k]
      rw [hφk]
      abel
    · rintro ⟨t, rfl⟩
      have hk : E (φ t) = 0 := by
        exact (b.equivFun.symm t).property
      change E (z0 + φ t) = y
      rw [map_add, hk, add_zero]
      exact hz0
  rw [hset]
  exact vanishingIdeal_affineLinearImage_prime z0 φ
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.PencilPolynomialOpen
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open LinearMap (BilinForm)
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
theorem linear_pencil_bijective_polynomial_open (C J : M →ₗ[ℂ] N)
    (hC : Function.Bijective C) (f : Polynomial ℂ) (hf : f ≠ 0) :
    ∃ t : ℂ, f.eval t ≠ 0 ∧ Function.Bijective (C + t • J) := by
  classical
  let E : M ≃ₗ[ℂ] N := LinearEquiv.ofBijective C hC
  let T : Module.End ℂ M := E.symm.toLinearMap.comp J
  let bad : Set ℂ := ({0} ∪ ((fun z : ℂ => -(z⁻¹)) '' spectrum ℂ T)) ∪ {t | f.IsRoot t}
  have hbad : bad.Finite :=
    ((Set.finite_singleton (0 : ℂ)).union ((Module.End.finite_spectrum T).image _)).union
      (Polynomial.finite_setOfPred_isRoot hf)
  obtain ⟨t, ht⟩ := hbad.exists_notMem
  have ht0 : t ≠ 0 := by
    intro h
    apply ht
    exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr h))
  have hspec : -(t⁻¹) ∉ spectrum ℂ T := by
    intro h
    apply ht
    exact Or.inl (Or.inr ⟨-(t⁻¹), h, by simp⟩)
  have hft : f.eval t ≠ 0 := by
    intro h
    apply ht
    exact Or.inr h
  let Q : Module.End ℂ M := algebraMap ℂ (Module.End ℂ M) (-(t⁻¹)) - T
  have hunit : IsUnit Q := by
    simpa only [Q, spectrum.mem_iff, not_not] using hspec
  have hinjQ : Function.Injective Q :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hunit)
  have hinj : Function.Injective (C + t • J) := by
    intro x y hxy
    apply hinjQ
    apply E.injective
    have hs := congrArg (fun z : N => -(t⁻¹) • z) hxy
    have hc : -(t⁻¹) • C x - J x = -(t⁻¹) • C y - J y := by
      simpa [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
        neg_mul, ht0, neg_smul, sub_eq_add_neg] using hs
    simpa [Q, T, E, Algebra.algebraMap_eq_smul_one] using hc
  exact ⟨t, hft, hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank E.finrank_eq).mp hinj⟩
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
theorem skewPencil_singular_of_polynomial_open {m : ℕ}
    (Θ : Submodule ℂ (U × Module.Dual ℂ U))
    (φ : Point m →ₗ[ℂ] alternatingForms (U := U)) (hφ : Function.Surjective φ)
    (g : Poly m) (t0 : Point m) (h0 : MvPolynomial.aeval t0 g ≠ 0)
    (hbad : ∀ t : Point m, MvPolynomial.aeval t g ≠ 0 →
      ¬ Function.Bijective (skewPencil Θ (φ t).val)) :
    ∀ B : BilinForm ℂ U, B.IsAlt → ¬ Function.Bijective (skewPencil Θ B) := by
  intro B hB hbij
  obtain ⟨tstar, htstar⟩ := hφ ⟨B, hB⟩
  let dir := t0 - tstar
  let D := φ dir
  let C := skewPencil Θ B
  let J := skewPencil Θ (B + D.val) - C
  let f := lineRestriction tstar dir g
  have hline : tstar + (1 : ℂ) • dir = t0 := by dsimp [dir]; rw [one_smul]; abel
  have hf : f ≠ 0 := by
    intro hf0
    apply h0
    calc
      MvPolynomial.aeval t0 g = f.eval 1 := by
        change MvPolynomial.aeval t0 g = (lineRestriction tstar dir g).eval 1
        rw [eval_lineRestriction, hline]
      _ = 0 := by rw [hf0, Polynomial.eval_zero]
  obtain ⟨s, hs, hreg⟩ := linear_pencil_bijective_polynomial_open C J hbij f hf
  have hpencil : skewPencil Θ (φ (tstar + s • dir)).val = C + s • J := by
    have hform : (φ (tstar + s • dir)).val = B + s • D.val := by
      rw [map_add, map_smul, htstar]
      rfl
    rw [hform]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change x.1.2 y - (B + s • D.val) x.1.1 y =
      (x.1.2 y - B x.1.1 y) + s •
        ((x.1.2 y - (B + D.val) x.1.1 y) - (x.1.2 y - B x.1.1 y))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hg : MvPolynomial.aeval (tstar + s • dir) g ≠ 0 := by
    simpa only [f, eval_lineRestriction] using hs
  apply hbad _ hg
  rw [hpencil]
  exact hreg
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackE.RequestsWideFlat
noncomputable section
namespace DistinctDistances.Request
noncomputable section
open scoped BigOperators
private def affineForms {n m : ℕ} (a : Point n)
    (L : Point m →ₗ[ℂ] Point n) : Fin n → Poly m :=
  fun i => MvPolynomial.C (a i) +
    ∑ j : Fin m, MvPolynomial.C (L (Pi.single j (1 : ℂ)) i) * MvPolynomial.X j
private theorem affineForms_degree {n m : ℕ} (a : Point n)
    (L : Point m →ₗ[ℂ] Point n) (i : Fin n) :
    (affineForms a L i).totalDegree ≤ 1 := by
  unfold affineForms
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le_iff.mpr ⟨?_, ?_⟩)
  · simp
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    apply Finset.sup_le
    intro j _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp
private theorem totalDegree_aeval_linear_le {n m : ℕ} (L : Fin n → Poly m)
    (hL : ∀ i, (L i).totalDegree ≤ 1) (p : Poly n) :
    (MvPolynomial.aeval L p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  apply Finset.sup_le
  intro s hs
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [MvPolynomial.aeval_monomial]
  calc (algebraMap ℂ (Poly m) (p.coeff s) * s.prod _).totalDegree
        ≤ (algebraMap ℂ (Poly m) (p.coeff s)).totalDegree +
          (s.prod fun i k => L i ^ k).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + s.sum (fun _ e => e) := by
          apply add_le_add _ _
          · have hC : algebraMap ℂ (Poly m) (p.coeff s) = MvPolynomial.C (p.coeff s) := by
              rw [MvPolynomial.algebraMap_eq]
            rw [hC, MvPolynomial.totalDegree_C]
          · calc (s.prod fun i k => L i ^ k).totalDegree
                  ≤ ∑ i ∈ s.support, ((L i ^ s i)).totalDegree :=
                    MvPolynomial.totalDegree_finsetProd _ _
                _ ≤ ∑ i ∈ s.support, s i := by
                    apply Finset.sum_le_sum
                    intro i _
                    calc ((L i ^ s i)).totalDegree ≤ s i * (L i).totalDegree :=
                              MvPolynomial.totalDegree_pow _ _
                        _ ≤ s i * 1 := mul_le_mul_of_nonneg_left (hL i) (Nat.zero_le _)
                        _ = s i := Nat.mul_one _
                _ = s.sum (fun _ e => e) := rfl
      _ = s.sum (fun _ e => e) := zero_add _
private theorem affineForms_eval {n m : ℕ} (a : Point n)
    (L : Point m →ₗ[ℂ] Point n) (t : Point m) (i : Fin n) :
    MvPolynomial.aeval t (affineForms a L i) = (a + L t) i := by
  have ht : t = ∑ j : Fin m, t j • (Pi.single j (1 : ℂ) : Point m) := by
    funext j
    simp [Pi.single_apply]
  have hLt : L t = ∑ j : Fin m, t j • L (Pi.single j (1 : ℂ)) := by
    calc
      L t = L (∑ j : Fin m, t j • (Pi.single j (1 : ℂ) : Point m)) := congrArg L ht
      _ = ∑ j : Fin m, L (t j • (Pi.single j (1 : ℂ) : Point m)) := map_sum _ _ _
      _ = ∑ j : Fin m, t j • L (Pi.single j (1 : ℂ)) := by simp
  have hLi : (L t) i = ∑ j : Fin m, t j * L (Pi.single j (1 : ℂ)) i := by
    rw [hLt]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [affineForms, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  simp only [Pi.add_apply]
  rw [hLi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [mul_comm]
theorem affine_flat_degree_one {d : ℕ} (Z : AffineVariety d)
    (hZ : Z.IsIrreducible) (hflat : TrackD.IsFlat Z) : Z.degree = 1 := by
  classical
  rcases hflat with ⟨F, hZF⟩
  obtain ⟨x₀, hx₀⟩ := Z.points_nonempty_of_isIrreducible hZ
  have hFne : (F : Set (Point d)).Nonempty := ⟨x₀, by simpa [hZF] using hx₀⟩
  rcases hFne with ⟨a, ha⟩
  let V := F.direction
  let k := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let e : Point k ≃ₗ[ℂ] V := b.equivFun.symm
  let φ : Point k →ₗ[ℂ] Point d := V.subtype.comp e.toLinearMap
  have hφinj : Function.Injective φ := V.subtype_injective.comp e.injective
  have hparam (x : Point d) : x ∈ F ↔ ∃ t : Point k, x = a + φ t := by
    constructor
    · intro hx
      have hxV : x - a ∈ V := by
        have h := (AffineSubspace.vsub_right_mem_direction_iff_mem ha x).2 hx
        simpa [vsub_eq_sub] using h
      let y : V := ⟨x - a, hxV⟩
      refine ⟨b.equivFun y, ?_⟩
      have hy : e (b.equivFun y) = y := by simp [e]
      change x = a + (e (b.equivFun y) : Point d)
      rw [hy]
      change x = a + (x - a)
      abel
    · rintro ⟨t, rfl⟩
      have hv : φ t ∈ V := (e t).property
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hv ha
      simpa [vadd_eq_add, add_comm] using hmem
  let pull : Poly d →ₐ[ℂ] Poly k := MvPolynomial.aeval (affineForms a φ)
  have hpull_eval (t : Point k) (p : Poly d) :
      MvPolynomial.aeval t (pull p) = MvPolynomial.aeval (a + φ t) p := by
    change MvPolynomial.aeval t (MvPolynomial.aeval (affineForms a φ) p) = _
    rw [MvPolynomial.comp_aeval_apply]
    apply congrArg (fun z : Point d => MvPolynomial.aeval z p)
    funext i
    exact affineForms_eval a φ t i
  have hIdeal : Z.ideal = MvPolynomial.vanishingIdeal ℂ (F : Set (Point d)) := by
    calc
      Z.ideal = MvPolynomial.vanishingIdeal ℂ Z.points := Z.vanishingIdeal_points.symm
      _ = MvPolynomial.vanishingIdeal ℂ (F : Set (Point d)) := by rw [hZF]
  have hker : RingHom.ker pull.toRingHom = Z.ideal := by
    ext p
    rw [RingHom.mem_ker]
    change pull p = 0 ↔ p ∈ Z.ideal
    constructor
    · intro hp
      rw [hIdeal, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      obtain ⟨t, rfl⟩ := (hparam x).mp hx
      have he := congrArg (MvPolynomial.aeval t) hp
      simpa only [hpull_eval, map_zero] using he
    · intro hp
      rw [hIdeal] at hp
      apply MvPolynomial.funext
      intro t
      change MvPolynomial.aeval t (pull p) = 0
      rw [hpull_eval]
      exact (MvPolynomial.mem_vanishingIdeal_iff.mp hp) (a + φ t) ((hparam _).2 ⟨t, rfl⟩)
  have hIle (p : Poly d) (hp : p ∈ Z.ideal) : pull p = 0 := by
    have hp' : p ∈ RingHom.ker pull.toRingHom := by rw [hker]; exact hp
    exact RingHom.mem_ker.mp hp'
  let q : (Poly d ⧸ Z.ideal) →ₐ[ℂ] Poly k := Ideal.Quotient.liftₐ Z.ideal pull hIle
  have hq_mk (p : Poly d) : q (Ideal.Quotient.mk Z.ideal p) = pull p := by
    change (q.comp (Ideal.Quotient.mkₐ ℂ Z.ideal)) p = pull p
    rw [Ideal.Quotient.liftₐ_comp]
  have hqinj : Function.Injective q := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    have hpr : pull p = pull r := by
      calc
        pull p = q (Ideal.Quotient.mk Z.ideal p) := (hq_mk p).symm
        _ = q (Ideal.Quotient.mk Z.ideal r) := hxy
        _ = pull r := hq_mk r
    have hpull : pull (p - r) = 0 := by rw [map_sub, sub_eq_zero.mpr hpr]
    have hmem : p - r ∈ RingHom.ker pull.toRingHom := RingHom.mem_ker.mpr hpull
    rw [hker] at hmem
    exact hmem
  let ρ : Point d →ₗ[ℂ] Point k := φ.leftInverse
  have hρφ (t : Point k) : ρ (φ t) = t := by
    exact DFunLike.congr_fun (LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr hφinj)) t
  let expand : Poly k →ₐ[ℂ] Poly d := MvPolynomial.aeval (affineForms (-ρ a) ρ)
  have hexpand_eval (x : Point d) (p : Poly k) :
      MvPolynomial.aeval x (expand p) = MvPolynomial.aeval ((-ρ a) + ρ x) p := by
    change MvPolynomial.aeval x (MvPolynomial.aeval (affineForms (-ρ a) ρ) p) = _
    rw [MvPolynomial.comp_aeval_apply]
    apply congrArg (fun z : Point k => MvPolynomial.aeval z p)
    funext i
    exact affineForms_eval (-ρ a) ρ x i
  have hpull_expand (p : Poly k) : pull (expand p) = p := by
    apply MvPolynomial.funext
    intro t
    have hcoord : (-ρ a) + ρ (a + φ t) = t := by
      calc
        (-ρ a) + ρ (a + φ t) = (-ρ a) + (ρ a + ρ (φ t)) := by rw [map_add]
        _ = t := by rw [hρφ]; abel
    calc
      MvPolynomial.aeval t (pull (expand p)) =
          MvPolynomial.aeval (a + φ t) (expand p) := hpull_eval t (expand p)
      _ = MvPolynomial.aeval ((-ρ a) + ρ (a + φ t)) p := hexpand_eval (a + φ t) p
      _ = MvPolynomial.aeval t p := by rw [hcoord]
  have hHilbert (D : ℕ) : Z.hilbert D = (D + k).choose k := by
    let H : Submodule ℂ (Poly k) := OAI.QuarticPowerFree.totalSpace D
    let S : Submodule ℂ (Poly d ⧸ Z.ideal) := Z.restrictionSpace D
    letI := OAI.QuarticPowerFree.totalSpace_finite (n := k) (K := ℂ) D
    let upper : S →ₗ[ℂ] H :=
      { toFun := fun x => ⟨q.toLinearMap x.1, by
          rcases x.2 with ⟨p, hp, hpx⟩
          change q x.1 ∈ OAI.QuarticPowerFree.totalSpace D
          have hqrep : q x.1 = pull p := by
            calc
              q x.1 = q ((Ideal.Quotient.mkₐ ℂ Z.ideal).toLinearMap p) :=
                congrArg q hpx.symm
              _ = q (Ideal.Quotient.mk Z.ideal p) := rfl
              _ = pull p := hq_mk p
          rw [hqrep]
          exact OAI.QuarticPowerFree.mem_totalSpace.mpr
            ((totalDegree_aeval_linear_le (affineForms a φ)
              (fun i => affineForms_degree a φ i) p).trans
                (OAI.QuarticPowerFree.mem_totalSpace.mp hp))
        ⟩
        map_add' := by intro x y; apply Subtype.ext; simp
        map_smul' := by intro c x; apply Subtype.ext; simp }
    have hupper : Function.Injective upper := by
      intro x y hxy
      apply Subtype.ext
      apply hqinj
      exact congrArg Subtype.val hxy
    let lower : H →ₗ[ℂ] S :=
      { toFun := fun p => ⟨(Ideal.Quotient.mkₐ ℂ Z.ideal).toLinearMap (expand p.1), by
          refine Submodule.mem_map.mpr ⟨expand p.1, ?_, rfl⟩
          exact OAI.QuarticPowerFree.mem_totalSpace.mpr
            ((totalDegree_aeval_linear_le (affineForms (-ρ a) ρ)
              (fun i => affineForms_degree (-ρ a) ρ i) p.1).trans
                (OAI.QuarticPowerFree.mem_totalSpace.mp p.2))
        ⟩
        map_add' := by intro x y; apply Subtype.ext; simp [expand]
        map_smul' := by intro c x; apply Subtype.ext; simp [expand] }
    have hlower : Function.Injective lower := by
      intro x y hxy
      apply Subtype.ext
      have hclass : Ideal.Quotient.mk Z.ideal (expand x.1) =
          Ideal.Quotient.mk Z.ideal (expand y.1) := congrArg Subtype.val hxy
      have hpoly := congrArg q hclass
      rw [hq_mk, hq_mk, hpull_expand, hpull_expand] at hpoly
      exact hpoly
    have hrank : Module.finrank ℂ S = Module.finrank ℂ H :=
      Nat.le_antisymm
        (LinearMap.finrank_le_finrank_of_injective hupper)
        (LinearMap.finrank_le_finrank_of_injective hlower)
    rw [OAI.QuarticPowerFree.totalSpace_finrank] at hrank
    simpa [S, AffineVariety.hilbert] using hrank
  have hpoly : Z.hilbertPolynomial = Polynomial.preHilbertPoly ℚ k 0 := by
    apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
    filter_upwards [Z.hilbert_eventually] with D hD
    rw [← hD, hHilbert D]
    rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ k (Nat.zero_le (D + k))]
    simp only [Nat.sub_zero]
  change ((Z.hilbertPolynomial.natDegree).factorial : ℚ) *
    Z.hilbertPolynomial.coeff Z.hilbertPolynomial.natDegree = 1
  rw [hpoly, Polynomial.natDegree_preHilbertPoly, Polynomial.coeff_preHilbertPoly_self]
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k)
end
end DistinctDistances.Request
end

-- DistinctDistances.TrackB.RefinementHelpers
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
theorem least_degree_equation {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (seed : Poly n) (hseed : seed ≠ 0) (hseedV : seed ∈ V.ideal) :
    ∃ q : Poly n, q ≠ 0 ∧ q ∈ V.ideal ∧ 0 < q.totalDegree ∧
      ∀ f : Poly n, f ≠ 0 → f ∈ V.ideal → q.totalDegree ≤ f.totalDegree := by
  classical
  let P : ℕ → Prop := fun d => ∃ q : Poly n, q ≠ 0 ∧ q ∈ V.ideal ∧ q.totalDegree = d
  have hP : ∃ d, P d := ⟨seed.totalDegree, seed, hseed, hseedV, rfl⟩
  let d := Nat.find hP
  have hd : P d := by
    exact Nat.find_spec hP
  obtain ⟨q, hq, hqV, hqd⟩ := hd
  have hmin : ∀ f : Poly n, f ≠ 0 → f ∈ V.ideal → d ≤ f.totalDegree := by
    intro f hf hVf
    apply Nat.find_min' hP
    exact ⟨f, hf, hVf, rfl⟩
  have hpos : 0 < q.totalDegree := by
    by_contra hnot
    have hzero : q.totalDegree = 0 := by omega
    have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
    have ha : q.coeff 0 ≠ 0 := by
      intro hz
      apply hq
      rw [heq, hz, MvPolynomial.C_0]
    have hunit : IsUnit (MvPolynomial.C (q.coeff 0) : Poly n) :=
      (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
    exact hV.ne_top (V.ideal.eq_top_of_isUnit_mem (heq ▸ hqV) hunit)
  refine ⟨q, hq, hqV, hpos, ?_⟩
  intro f hf hfV
  rw [hqd]
  exact hmin f hf hfV
def constantPrefixCombination {n c : ℕ} (f : Fin c → Poly n) (i : Fin c)
    (a : Fin c → ℂ) : Poly n :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.val ≤ i.val), MvPolynomial.C (a j) * f j
theorem constantPrefixCombination_bounds {n c : ℕ} (V : AffineVariety n)
    (f : Fin c → Poly n) (d : Fin c → ℕ) (hd : Monotone d)
    (hdegree : ∀ j, (f j).totalDegree ≤ d j) (hvanish : ∀ j, f j ∈ V.ideal)
    (i : Fin c) (a : Fin c → ℂ) :
    (constantPrefixCombination f i a).totalDegree ≤ d i ∧
      constantPrefixCombination f i a ∈ V.ideal := by
  constructor
  · unfold constantPrefixCombination
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    have hj' : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
    have hdeg : (f j).totalDegree ≤ d i := (hdegree j).trans (hd hj')
    calc
      (MvPolynomial.C (a j) * f j).totalDegree ≤
          (MvPolynomial.C (a j)).totalDegree + (f j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = (f j).totalDegree := by simp
      _ ≤ d i := hdeg
  · unfold constantPrefixCombination
    apply Ideal.sum_mem
    intro j hj
    exact Ideal.mul_mem_left _ _ (hvanish j)
theorem constantPrefixCombination_avoid {n c : ℕ} (f : Fin c → Poly n) (i : Fin c)
    (S : Finset (Ideal (Poly n)))
    (hproper : ∀ Q ∈ S, ∃ j : Fin c, j.val ≤ i.val ∧ f j ∉ Q) :
    ∃ a : Fin c → ℂ, ∀ Q ∈ S, constantPrefixCombination f i a ∉ Q := by
  classical
  let L : (Fin c → ℂ) →ₗ[ℂ] Poly n :=
    { toFun := fun a =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin c => j.val ≤ i.val), a j • f j
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
          RingHom.id_apply] }
  have hL (a : Fin c → ℂ) : L a = constantPrefixCombination f i a := by
    simp [L, constantPrefixCombination, MvPolynomial.C_mul']
  let bad : {Q : Ideal (Poly n) // Q ∈ S} → Submodule ℂ (Fin c → ℂ) :=
    fun Q => Submodule.comap L (Q.1.restrictScalars ℂ)
  have hbad : ∀ Q, bad Q ≠ ⊤ := by
    intro Q htop
    obtain ⟨j, hj, hjnot⟩ := hproper Q.1 Q.2
    let e : Fin c → ℂ := fun k => if k = j then 1 else 0
    have hjmem : j ∈ Finset.univ.filter (fun k : Fin c => k.val ≤ i.val) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hLe : L e = f j := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, e]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hkj
        simp [hkj]
      · intro hnot
        exact (hnot (by simpa using hjmem)).elim
    have he : e ∈ bad Q := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : f j ∈ Q.1 := by
      have he' : L e ∈ Q.1 := by simpa [bad] using he
      exact hLe ▸ he'
    exact hjnot hmem
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨a, ?_⟩
  intro Q hQ hmem
  have haQ : a ∉ bad ⟨Q, hQ⟩ := ha ⟨Q, hQ⟩
  apply haQ
  simpa only [bad, Submodule.mem_comap, Submodule.restrictScalars_mem, hL] using hmem
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackD.PerspectiveCore
noncomputable section
namespace DistinctDistances.TrackD.PerspectiveCore
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]
theorem scalar_injective (χ : G →* ℂˣ) (b : G → Point 2)
    (hfaithful : ∀ g, χ g = 1 → b g = 0 → g = 1)
    (htranslation : ∀ g, χ g = 1 → b g = 0) : Function.Injective χ := by
  apply (injective_iff_map_eq_one χ).mpr
  intro g hg
  exact hfaithful g hg (htranslation g hg)
theorem center_exists (χ : G →* ℂˣ) (b : G → Point 2)
    (hinj : Function.Injective χ)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g) :
    ∃ c : Point 2, ∀ g, b g = (1 - (χ g : ℂ)) • c := by
  have hcomm : ∀ g h : G, g * h = h * g := by
    intro g h
    apply hinj
    simp only [map_mul, mul_comm]
  by_cases hn : ∃ g : G, χ g ≠ 1
  · obtain ⟨g₀, hg₀⟩ := hn
    have hscalar : (χ g₀ : ℂ) ≠ 1 := by
      intro h
      exact hg₀ (Units.ext h)
    have hden : (1 : ℂ) - (χ g₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hscalar.symm
    refine ⟨((1 : ℂ) - (χ g₀ : ℂ))⁻¹ • b g₀, ?_⟩
    intro g
    have he : (χ g₀ : ℂ) • b g + b g₀ = (χ g : ℂ) • b g₀ + b g := by
      rw [← hcomp, ← hcomp, hcomm g₀ g]
    ext i
    have hi := congrFun he i
    change (χ g₀ : ℂ) * b g i + b g₀ i = (χ g : ℂ) * b g₀ i + b g i at hi
    change b g i = (1 - (χ g : ℂ)) * (((1 : ℂ) - (χ g₀ : ℂ))⁻¹ * b g₀ i)
    field_simp [hden]
    linear_combination -hi
  · push Not at hn
    have hg : ∀ g : G, g = 1 := fun g => hinj ((hn g).trans χ.map_one.symm)
    have hb0 : b 1 = 0 := by
      have h := hcomp 1 1
      simp only [one_mul, map_one, Units.val_one, one_smul] at h
      exact add_left_cancel (show b 1 + b 1 = b 1 + 0 by simpa only [add_zero] using h.symm)
    refine ⟨0, ?_⟩
    intro g
    rw [hg g, hb0]
    simp
def orbit (χ : G →* ℂˣ) (b : G → Point 2) (p : Point 2) (g : G) : Point 2 :=
  (χ g : ℂ) • p + b g
theorem orbit_form (χ : G →* ℂˣ) (b : G → Point 2) (c p : Point 2)
    (hcenter : ∀ g, b g = (1 - (χ g : ℂ)) • c) (g : G) :
    orbit χ b p g = (χ g : ℂ) • (p - c) + c := by
  ext i
  simp only [orbit, hcenter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
theorem orbit_injective (χ : G →* ℂˣ) (b : G → Point 2) (c p : Point 2)
    (hinj : Function.Injective χ) (hcenter : ∀ g, b g = (1 - (χ g : ℂ)) • c)
    (hp : p ≠ c) : Function.Injective (orbit χ b p) := by
  intro g h he
  rw [orbit_form χ b c p hcenter, orbit_form χ b c p hcenter] at he
  have hs : ((χ g : ℂ) - (χ h : ℂ)) • (p - c) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_right_cancel he
  have hsc : (χ g : ℂ) = (χ h : ℂ) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hp))
  exact hinj (Units.ext hsc)
theorem orbit_on_line (χ : G →* ℂˣ) (b : G → Point 2) (c p : Point 2)
    (hcenter : ∀ g, b g = (1 - (χ g : ℂ)) • c) (g : G) :
    orbit χ b p g ∈ AffineSubspace.mk' c (ℂ ∙ (p - c)) := by
  rw [orbit_form χ b c p hcenter, AffineSubspace.mem_mk']
  change (χ g : ℂ) • (p - c) + c - c ∈ (ℂ ∙ (p - c) : Submodule ℂ (Point 2))
  rw [add_sub_cancel_right]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (p - c))
theorem orbit_line_dimension (c p : Point 2) (hp : p ≠ c) :
    Module.finrank ℂ (AffineSubspace.mk' c (ℂ ∙ (p - c))).direction = 1 := by
  rw [AffineSubspace.direction_mk']
  exact finrank_span_singleton (sub_ne_zero.mpr hp)
theorem stabilizer_bound (χ : G →* ℂˣ) (b : G → Point 2) (c p : Point 2)
    (hinj : Function.Injective χ) (hcenter : ∀ g, b g = (1 - (χ g : ℂ)) • c)
    (hp : p ≠ c) (T : Set (Point 2)) (hT : T.Finite)
    (hmem : ∀ g, orbit χ b p g ∈ T) :
    (Set.univ : Set G).Finite ∧ (Set.univ : Set G).ncard ≤ T.ncard := by
  have horbit := orbit_injective χ b c p hinj hcenter hp
  have hpre : orbit χ b p ⁻¹' T = Set.univ := Set.eq_univ_of_forall hmem
  refine ⟨?_, ?_⟩
  · have hf := hT.preimage horbit.injOn
    rwa [hpre] at hf
  · exact Set.ncard_le_ncard_of_injOn (orbit χ b p)
      (fun g hg => hmem g) horbit.injOn hT
end
end DistinctDistances.TrackD.PerspectiveCore
end

-- DistinctDistances.TrackD.PerspectiveTranslation
noncomputable section
namespace DistinctDistances.TrackD.PerspectiveCore
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]
theorem offset_one (χ : G →* ℂˣ) (b : G → Point 2)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g) : b 1 = 0 := by
  have h := hcomp 1 1
  simp only [one_mul, map_one, Units.val_one, one_smul] at h
  exact add_left_cancel (show b 1 + b 1 = b 1 + 0 by simpa only [add_zero] using h.symm)
theorem translation_orbit_form (χ : G →* ℂˣ) (b : G → Point 2)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g)
    (g : G) (hscalar : χ g = 1) (p : Point 2) (n : ℕ) :
    orbit χ b p (g ^ n) = p + n • b g := by
  have hpow : ∀ n : ℕ, b (g ^ n) = n • b g := by
    intro n
    induction n with
    | zero => simp [offset_one χ b hcomp]
    | succ n ih =>
      rw [pow_succ', hcomp, hscalar]
      simp only [Units.val_one, one_smul, ih, Nat.succ_eq_add_one, add_nsmul, one_nsmul]
  simp [orbit, map_pow, hscalar, hpow]
theorem translation_orbit_injective (χ : G →* ℂˣ) (b : G → Point 2)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g)
    (g : G) (hscalar : χ g = 1) (p : Point 2) (hb : b g ≠ 0) :
    Function.Injective (fun n : ℕ => orbit χ b p (g ^ n)) := by
  intro n m he
  change orbit χ b p (g ^ n) = orbit χ b p (g ^ m) at he
  rw [translation_orbit_form χ b hcomp g hscalar p,
    translation_orbit_form χ b hcomp g hscalar p] at he
  have hnsmul := add_left_cancel he
  have hs : ((n : ℂ) - (m : ℂ)) • b g = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa only [Nat.cast_smul_eq_nsmul] using hnsmul
  have hnm : (n : ℂ) = (m : ℂ) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hb)
  exact_mod_cast hnm
theorem translation_zero_of_finite_orbit (χ : G →* ℂˣ) (b : G → Point 2)
    (hcomp : ∀ g h, b (g * h) = (χ g : ℂ) • b h + b g)
    (g : G) (hscalar : χ g = 1) (p : Point 2) (T : Set (Point 2))
    (hT : T.Finite) (hmem : ∀ n : ℕ, orbit χ b p (g ^ n) ∈ T) : b g = 0 := by
  by_contra hb
  have hinj := translation_orbit_injective χ b hcomp g hscalar p hb
  have hpre : (fun n : ℕ => orbit χ b p (g ^ n)) ⁻¹' T = Set.univ :=
    Set.eq_univ_of_forall hmem
  have hf := hT.preimage hinj.injOn
  rw [hpre] at hf
  exact Set.infinite_univ hf
end
end DistinctDistances.TrackD.PerspectiveCore
end
